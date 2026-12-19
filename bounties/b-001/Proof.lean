import TokenSwap

open TokenSwap

private theorem aux_deposit (eA eB uA uB T L : Nat)
    (hA : L * eA ≤ uA * T) (hB : L * eB ≤ uB * T) :
    eA * eB * (T + L) ^ 2 ≤ (eA + uA) * (eB + uB) * T ^ 2 := by
  have h1 : eA * (T + L) ≤ T * (eA + uA) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm eA L, Nat.mul_comm T uA, Nat.mul_comm eA T]
    omega
  have h2 : eB * (T + L) ≤ T * (eB + uB) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm eB L, Nat.mul_comm T uB, Nat.mul_comm eB T]
    omega
  have h := Nat.mul_le_mul h1 h2
  rw [Nat.pow_two, Nat.pow_two]
  have eL : eA * eB * ((T + L) * (T + L)) = (eA * (T + L)) * (eB * (T + L)) := by ac_rfl
  have eR : (eA + uA) * (eB + uB) * (T * T) = (T * (eA + uA)) * (T * (eB + uB)) := by ac_rfl
  rw [eL, eR]
  exact h

private theorem aux_withdraw (eA eB oA oB T amt : Nat)
    (hA : oA * T ≤ amt * eA) (hB : oB * T ≤ amt * eB) :
    eA * eB * (T - amt) ^ 2 ≤ (eA - oA) * (eB - oB) * T ^ 2 := by
  have h1 : eA * (T - amt) ≤ T * (eA - oA) := by
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm eA amt, Nat.mul_comm T oA, Nat.mul_comm eA T]
    omega
  have h2 : eB * (T - amt) ≤ T * (eB - oB) := by
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm eB amt, Nat.mul_comm T oB, Nat.mul_comm eB T]
    omega
  have h := Nat.mul_le_mul h1 h2
  rw [Nat.pow_two, Nat.pow_two]
  have eL : eA * eB * ((T - amt) * (T - amt)) = (eA * (T - amt)) * (eB * (T - amt)) := by ac_rfl
  have eR : (eA - oA) * (eB - oB) * (T * T) = (T * (eA - oA)) * (T * (eB - oB)) := by ac_rfl
  rw [eL, eR]
  exact h

private theorem aux_mono {eA eB eA' eB' S S' : Nat}
    (hprod : eA * eB ≤ eA' * eB') (hS : S' = S) :
    eA * eB * (S' + MINIMUM_LIQUIDITY) ^ 2 ≤ eA' * eB' * (S + MINIMUM_LIQUIDITY) ^ 2 := by
  rw [hS]
  exact Nat.mul_le_mul hprod (Nat.le_refl _)

private theorem deposit_goal (pool pool' : Pool) (w w' : Wallet)
    (amountA amountB minimumLpOut : Nat) (hp : pool.Inv)
    (h : depositLiquidity pool w amountA amountB minimumLpOut = .ok (pool', w')) :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  have oA := hp.owedA_le; have oB := hp.owedB_le
  have eA := hp.effectiveA_pos; have eB := hp.effectiveB_pos
  simp only [Pool.effectiveA, Pool.effectiveB] at eA eB
  unfold depositLiquidity depositAndMint at h
  ok_facts h
  all_goals
    try subst pool'
    simp only [Pool.effectiveA, Pool.effectiveB]
    rw [show ∀ x y z : Nat, x + y + z = (x + z) + y from fun x y z => by omega,
      (show ∀ v u o : Nat, o ≤ v → v + u - o = (v - o) + u from
        fun v u o _ => by omega) pool.vaultA _ pool.owedA oA,
      (show ∀ v u o : Nat, o ≤ v → v + u - o = (v - o) + u from
        fun v u o _ => by omega) pool.vaultB _ pool.owedB oB]
    exact aux_deposit _ _ _ _ _ _
      ((Nat.le_div_iff_mul_le eA).1 (Nat.min_le_left _ _))
      ((Nat.le_div_iff_mul_le eB).1 (Nat.min_le_right _ _))

private theorem withdraw_goal (pool pool' : Pool) (w w' : Wallet)
    (amount minimumAOut minimumBOut : Nat)
    (h : withdrawLiquidity pool w amount minimumAOut minimumBOut = .ok (pool', w')) :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  unfold withdrawLiquidity at h
  ok_facts h
  all_goals
    try subst pool'
    simp only [Pool.effectiveA, Pool.effectiveB]
    rw [Nat.sub_right_comm pool.vaultA _ pool.owedA,
      Nat.sub_right_comm pool.vaultB _ pool.owedB,
      (show ∀ s a m : Nat, a ≤ s → s - a + m = (s + m) - a from
        fun s a m _ => by omega) pool.lpSupply amount MINIMUM_LIQUIDITY (by omega)]
    exact aux_withdraw _ _ _ _ _ _ (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

private theorem swap_goal (config : Config) (pool pool' : Pool) (w w' : Wallet)
    (inputIsA : Bool) (input minimumOutput : Nat)
    (h : swapTokens config pool w inputIsA input minimumOutput = .ok (pool', w')) :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  unfold swapTokens feeSplit swapOutput at h
  cases inputIsA <;>
    simp only [Bool.false_eq_true, false_and, true_and, not_false_eq_true,
      not_true_eq_false, ↓reduceIte] at h <;>
    ok_facts h
  all_goals
    try subst pool'
    apply aux_mono
    · simp only [Pool.effectiveA, Pool.effectiveB]
      omega
    · rfl

private theorem claim_goal (pool pool' : Pool) (w w' : Wallet)
    (h : claimAdminFees pool w = .ok (pool', w')) :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  unfold claimAdminFees at h
  simp only [debit, credit] at h
  repeat' (first | (split at h) | (split at *))
  all_goals simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
  all_goals
    obtain ⟨rfl, -⟩ := h
    apply aux_mono
    · apply Nat.mul_le_mul <;>
        simp only [Pool.effectiveA, Pool.effectiveB] <;> omega
    · rfl

theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  cases hs with
  | deposit w w' a b m h => exact deposit_goal pool pool' w w' a b m hp h
  | withdraw w w' a ma mb h => exact withdraw_goal pool pool' w w' a ma mb h
  | swap w w' d i m h => exact swap_goal config pool pool' w w' d i m h
  | claim w w' h => exact claim_goal pool pool' w w' h
