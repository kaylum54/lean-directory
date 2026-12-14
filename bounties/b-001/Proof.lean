import TokenSwap

namespace TokenSwap

private theorem share_key {A B A' B' S S' : Nat}
    (hA : A * S' ≤ S * A') (hB : B * S' ≤ S * B') :
    A * B * S' ^ 2 ≤ A' * B' * S ^ 2 := by
  have h := Nat.mul_le_mul hA hB
  have e1 : A * B * S' ^ 2 = (A * S') * (B * S') := by rw [Nat.pow_two]; ac_rfl
  have e2 : A' * B' * S ^ 2 = (S * A') * (S * B') := by rw [Nat.pow_two]; ac_rfl
  rw [e1, e2]
  exact h

private theorem mint_le {A S use L : Nat} (h : L * A ≤ use * S) :
    A * (S + L) ≤ S * (A + use) := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm S A, Nat.mul_comm S use, Nat.mul_comm A L]
  omega

private theorem burn_le {A S x out : Nat} (h : S * out ≤ x * A) :
    A * (S - x) ≤ S * (A - out) := by
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm S A, Nat.mul_comm A x]
  omega

private theorem div_bound {L use S A : Nat} (h : L ≤ use * S / A) : L * A ≤ use * S :=
  Nat.le_trans (Nat.mul_le_mul_right A h) (Nat.div_mul_le_self (use * S) A)

private theorem deposit_spec (pool pool' : Pool) (w w' : Wallet)
    (amountA amountB minimumLpOut : Nat) (hp : pool.Inv)
    (h : depositLiquidity pool w amountA amountB minimumLpOut = .ok (pool', w')) :
    ∃ useA useB L : Nat,
      pool'.effectiveA = pool.effectiveA + useA ∧
      pool'.effectiveB = pool.effectiveB + useB ∧
      pool'.lpSupply = pool.lpSupply + L ∧
      L ≤ useA * (pool.lpSupply + MINIMUM_LIQUIDITY) / pool.effectiveA ∧
      L ≤ useB * (pool.lpSupply + MINIMUM_LIQUIDITY) / pool.effectiveB := by
  have oA := hp.owedA_le
  have oB := hp.owedB_le
  unfold depositLiquidity depositAndMint at h
  ok_facts h
  · try subst pool'
    simp only [Pool.effectiveA, Pool.effectiveB]
    exact ⟨amountA, amountA * (pool.vaultB - pool.owedB) / (pool.vaultA - pool.owedA),
      min (amountA * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
        (amountA * (pool.vaultB - pool.owedB) / (pool.vaultA - pool.owedA) *
          (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)),
      Nat.sub_add_comm oA, Nat.sub_add_comm oB, rfl,
      Nat.min_le_left _ _, Nat.min_le_right _ _⟩
  · try subst pool'
    simp only [Pool.effectiveA, Pool.effectiveB]
    exact ⟨amountB * (pool.vaultA - pool.owedA) / (pool.vaultB - pool.owedB), amountB,
      min (amountB * (pool.vaultA - pool.owedA) / (pool.vaultB - pool.owedB) *
          (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
        (amountB * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)),
      Nat.sub_add_comm oA, Nat.sub_add_comm oB, rfl,
      Nat.min_le_left _ _, Nat.min_le_right _ _⟩

private theorem withdraw_spec (pool pool' : Pool) (w w' : Wallet)
    (amount minimumAOut minimumBOut : Nat) (hp : pool.Inv)
    (h : withdrawLiquidity pool w amount minimumAOut minimumBOut = .ok (pool', w')) :
    ∃ outA outB : Nat,
      pool'.effectiveA = pool.effectiveA - outA ∧
      pool'.effectiveB = pool.effectiveB - outB ∧
      pool'.lpSupply = pool.lpSupply - amount ∧ amount ≤ pool.lpSupply ∧
      (pool.lpSupply + MINIMUM_LIQUIDITY) * outA ≤ amount * pool.effectiveA ∧
      (pool.lpSupply + MINIMUM_LIQUIDITY) * outB ≤ amount * pool.effectiveB := by
  have oA := hp.owedA_le
  have oB := hp.owedB_le
  unfold withdrawLiquidity at h
  ok_facts h
  all_goals
    try subst pool'
    simp only [Pool.effectiveA, Pool.effectiveB]
    refine ⟨amount * (pool.vaultA - pool.owedA) / (pool.lpSupply + MINIMUM_LIQUIDITY),
      amount * (pool.vaultB - pool.owedB) / (pool.lpSupply + MINIMUM_LIQUIDITY),
      Nat.sub_right_comm _ _ _, Nat.sub_right_comm _ _ _, trivial, by omega, ?_, ?_⟩
    · rw [Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    · rw [Nat.mul_comm]
      exact Nat.div_mul_le_self _ _

private theorem swap_spec (config : Config) (pool pool' : Pool) (w w' : Wallet)
    (inputIsA : Bool) (input minimumOutput : Nat)
    (h : swapTokens config pool w inputIsA input minimumOutput = .ok (pool', w')) :
    pool'.lpSupply = pool.lpSupply ∧
    pool.effectiveA * pool.effectiveB ≤ pool'.effectiveA * pool'.effectiveB := by
  cases inputIsA <;> unfold swapTokens feeSplit swapOutput at h <;> ok_facts h
  all_goals
    try subst pool'
    simp only [Pool.effectiveA, Pool.effectiveB]
    exact ⟨trivial, by omega⟩

private theorem claim_spec (pool pool' : Pool) (w w' : Wallet) (hp : pool.Inv)
    (h : claimAdminFees pool w = .ok (pool', w')) :
    pool'.lpSupply = pool.lpSupply ∧
    pool'.effectiveA = pool.effectiveA ∧ pool'.effectiveB = pool.effectiveB := by
  have oA := hp.owedA_le
  have oB := hp.owedB_le
  unfold claimAdminFees at h
  simp only [debit, credit] at h
  repeat' (first | (split at h) | (split at *))
  all_goals simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
  all_goals
    obtain ⟨rfl, -⟩ := h
    refine ⟨rfl, ?_, ?_⟩ <;> simp only [Pool.effectiveA, Pool.effectiveB] <;> omega

end TokenSwap

theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  cases hs with
  | deposit w w' amountA amountB minimumLpOut h =>
    obtain ⟨useA, useB, L, hA, hB, hlp, hLA, hLB⟩ :=
      TokenSwap.deposit_spec pool pool' w w' amountA amountB minimumLpOut hp h
    rw [hA, hB, hlp]
    have e : pool.lpSupply + L + MINIMUM_LIQUIDITY =
        (pool.lpSupply + MINIMUM_LIQUIDITY) + L := by omega
    rw [e]
    exact TokenSwap.share_key (TokenSwap.mint_le (TokenSwap.div_bound hLA))
      (TokenSwap.mint_le (TokenSwap.div_bound hLB))
  | withdraw w w' amount minimumAOut minimumBOut h =>
    obtain ⟨outA, outB, hA, hB, hlp, hamt, houtA, houtB⟩ :=
      TokenSwap.withdraw_spec pool pool' w w' amount minimumAOut minimumBOut hp h
    rw [hA, hB, hlp]
    have e : pool.lpSupply - amount + MINIMUM_LIQUIDITY =
        (pool.lpSupply + MINIMUM_LIQUIDITY) - amount := by omega
    rw [e]
    exact TokenSwap.share_key (TokenSwap.burn_le houtA) (TokenSwap.burn_le houtB)
  | swap w w' inputIsA input minimumOutput h =>
    obtain ⟨hlp, hk⟩ := TokenSwap.swap_spec config pool pool' w w' inputIsA input minimumOutput h
    rw [hlp]
    exact Nat.mul_le_mul_right _ hk
  | claim w w' h =>
    obtain ⟨hlp, hA, hB⟩ := TokenSwap.claim_spec pool pool' w w' hp h
    rw [hlp, hA, hB]
    exact Nat.le_refl _
