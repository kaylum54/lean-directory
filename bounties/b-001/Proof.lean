import TokenSwap

open TokenSwap

/-!
# LP share value never decreases

Proof for Lean Directory bounty b-001: for every successful handler step on a valid pool,
`effectiveA * effectiveB / (lpSupply + MINIMUM_LIQUIDITY) ^ 2` does not decrease, stated
cross-multiplied over `Nat`.

The argument is one factor inequality per reserve. Writing `S = lpSupply + MINIMUM_LIQUIDITY`
and `S'` for the same quantity after the step, each handler satisfies
`effectiveA * S' ≤ effectiveA' * S` and `effectiveB * S' ≤ effectiveB' * S`:
- deposit: minted liquidity `liq ≤ useA * S / effectiveA` (and likewise for B), so
  `effectiveA * (S + liq) ≤ (effectiveA + useA) * S`;
- withdraw: the payout `outA = amount * effectiveA / S` satisfies `outA * S ≤ amount * effectiveA`,
  so `effectiveA * (S - amount) ≤ (effectiveA - outA) * S`;
- swap: `lpSupply` is unchanged and the handler itself checks `k` does not decrease;
- claim: effective reserves and `lpSupply` are unchanged.
Multiplying the two factor inequalities gives the claim.
-/

private theorem combine {a b a' b' s s' : Nat} (ha : a * s' ≤ a' * s) (hb : b * s' ≤ b' * s) :
    a * b * s' ^ 2 ≤ a' * b' * s ^ 2 := by
  have h := Nat.mul_le_mul ha hb
  have e1 : a * b * s' ^ 2 = (a * s') * (b * s') := by
    rw [Nat.pow_succ, Nat.pow_one]; ac_rfl
  have e2 : a' * b' * s ^ 2 = (a' * s) * (b' * s) := by
    rw [Nat.pow_succ, Nat.pow_one]; ac_rfl
  omega

private theorem deposit_key {effA effB useA useB S liq : Nat} (heA : 0 < effA) (heB : 0 < effB)
    (hliqA : liq ≤ useA * S / effA) (hliqB : liq ≤ useB * S / effB) :
    effA * effB * (S + liq) ^ 2 ≤ (effA + useA) * (effB + useB) * S ^ 2 := by
  apply combine
  · have h1 : liq * effA ≤ useA * S := (Nat.le_div_iff_mul_le heA).1 hliqA
    have h2 : effA * liq = liq * effA := Nat.mul_comm _ _
    rw [Nat.mul_add, Nat.add_mul]; omega
  · have h1 : liq * effB ≤ useB * S := (Nat.le_div_iff_mul_le heB).1 hliqB
    have h2 : effB * liq = liq * effB := Nat.mul_comm _ _
    rw [Nat.mul_add, Nat.add_mul]; omega

private theorem withdraw_key {effA effB amt outA outB S : Nat}
    (houtA : outA * S ≤ amt * effA) (houtB : outB * S ≤ amt * effB) (_hamt : amt ≤ S) :
    effA * effB * (S - amt) ^ 2 ≤ (effA - outA) * (effB - outB) * S ^ 2 := by
  apply combine
  · have h2 : effA * amt = amt * effA := Nat.mul_comm _ _
    rw [Nat.mul_sub, Nat.sub_mul]; omega
  · have h2 : effB * amt = amt * effB := Nat.mul_comm _ _
    rw [Nat.mul_sub, Nat.sub_mul]; omega

theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  cases hs with
  | deposit w w' amountA amountB minimumLpOut h =>
    have eA := hp.effectiveA_pos; have eB := hp.effectiveB_pos
    have oA := hp.owedA_le; have oB := hp.owedB_le
    simp only [Pool.effectiveA, Pool.effectiveB] at eA eB ⊢
    unfold depositLiquidity depositAndMint at h
    ok_facts h
    · -- clamp branch 1: useA = amountA, useB = amountA * effB / effA
      try subst pool'
      generalize amountA * (pool.vaultB - pool.owedB) / (pool.vaultA - pool.owedA) = uB at *
      try dsimp only
      have hA : (pool.vaultA + amountA) - pool.owedA = (pool.vaultA - pool.owedA) + amountA := by omega
      have hB : (pool.vaultB + uB) - pool.owedB = (pool.vaultB - pool.owedB) + uB := by omega
      rw [hA, hB]
      have key := deposit_key (effA := pool.vaultA - pool.owedA) (effB := pool.vaultB - pool.owedB)
        (useA := amountA) (useB := uB) (S := pool.lpSupply + MINIMUM_LIQUIDITY)
        (liq := min (amountA * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
          (uB * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)))
        eA eB (Nat.min_le_left _ _) (Nat.min_le_right _ _)
      have hS : (pool.lpSupply + min (amountA * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
            (uB * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB))) + MINIMUM_LIQUIDITY
          = (pool.lpSupply + MINIMUM_LIQUIDITY) + min (amountA * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
            (uB * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)) := by omega
      rw [hS]; exact key
    · -- clamp branch 2: useA = amountB * effA / effB, useB = amountB
      try subst pool'
      generalize amountB * (pool.vaultA - pool.owedA) / (pool.vaultB - pool.owedB) = uA at *
      try dsimp only
      have hA : (pool.vaultA + uA) - pool.owedA = (pool.vaultA - pool.owedA) + uA := by omega
      have hB : (pool.vaultB + amountB) - pool.owedB = (pool.vaultB - pool.owedB) + amountB := by omega
      rw [hA, hB]
      have key := deposit_key (effA := pool.vaultA - pool.owedA) (effB := pool.vaultB - pool.owedB)
        (useA := uA) (useB := amountB) (S := pool.lpSupply + MINIMUM_LIQUIDITY)
        (liq := min (uA * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
          (amountB * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)))
        eA eB (Nat.min_le_left _ _) (Nat.min_le_right _ _)
      have hS : (pool.lpSupply + min (uA * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
            (amountB * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB))) + MINIMUM_LIQUIDITY
          = (pool.lpSupply + MINIMUM_LIQUIDITY) + min (uA * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
            (amountB * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)) := by omega
      rw [hS]; exact key
  | withdraw w w' amount minimumAOut minimumBOut h =>
    have eA := hp.effectiveA_pos; have eB := hp.effectiveB_pos
    have oA := hp.owedA_le; have oB := hp.owedB_le
    simp only [Pool.effectiveA, Pool.effectiveB] at eA eB ⊢
    unfold withdrawLiquidity at h
    ok_facts h
    have hamt : amount ≤ pool.lpSupply := by omega
    generalize houtAdef : amount * (pool.vaultA - pool.owedA) / (pool.lpSupply + MINIMUM_LIQUIDITY) = outA
    generalize houtBdef : amount * (pool.vaultB - pool.owedB) / (pool.lpSupply + MINIMUM_LIQUIDITY) = outB
    have houtA : outA * (pool.lpSupply + MINIMUM_LIQUIDITY) ≤ amount * (pool.vaultA - pool.owedA) := by
      have h1 := Nat.div_mul_le_self (amount * (pool.vaultA - pool.owedA)) (pool.lpSupply + MINIMUM_LIQUIDITY)
      rwa [houtAdef] at h1
    have houtB : outB * (pool.lpSupply + MINIMUM_LIQUIDITY) ≤ amount * (pool.vaultB - pool.owedB) := by
      have h1 := Nat.div_mul_le_self (amount * (pool.vaultB - pool.owedB)) (pool.lpSupply + MINIMUM_LIQUIDITY)
      rwa [houtBdef] at h1
    try dsimp only
    have hA : (pool.vaultA - outA) - pool.owedA = (pool.vaultA - pool.owedA) - outA := by omega
    have hB : (pool.vaultB - outB) - pool.owedB = (pool.vaultB - pool.owedB) - outB := by omega
    have hS : (pool.lpSupply - amount) + MINIMUM_LIQUIDITY
        = (pool.lpSupply + MINIMUM_LIQUIDITY) - amount := by omega
    rw [hA, hB, hS]
    exact withdraw_key houtA houtB (by omega)
  | swap w w' inputIsA input minimumOutput h =>
    have eA := hp.effectiveA_pos; have eB := hp.effectiveB_pos
    have oA := hp.owedA_le; have oB := hp.owedB_le
    simp only [Pool.effectiveA, Pool.effectiveB] at eA eB ⊢
    cases inputIsA <;> unfold swapTokens feeSplit swapOutput at h <;>
      simp only [Bool.false_eq_true, false_and, true_and, not_false_eq_true,
        not_true_eq_false, ↓reduceIte] at h <;> ok_facts h
    all_goals
      try subst pool'
      dsimp only
      exact Nat.mul_le_mul (by omega) (Nat.le_refl _)
  | claim w w' h =>
    have eA := hp.effectiveA_pos; have eB := hp.effectiveB_pos
    have oA := hp.owedA_le; have oB := hp.owedB_le
    simp only [Pool.effectiveA, Pool.effectiveB] at eA eB ⊢
    unfold claimAdminFees at h
    simp only [debit, credit] at h
    repeat' (first | (split at h) | (split at *))
    all_goals simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
    all_goals
      obtain ⟨rfl, -⟩ := h
      dsimp only
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.le_refl _)
