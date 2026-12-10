import TokenSwap
section Helpers
private theorem TokenSwap.mul_sq_le_of_mul_le (eA eB s eA' eB' s' : Nat)
    (hA : s' * eA ≤ eA' * s) (hB : s' * eB ≤ eB' * s) :
    eA * eB * s' ^ 2 ≤ eA' * eB' * s ^ 2 := by
  have hmul : (s' * eA) * (s' * eB) ≤ (eA' * s) * (eB' * s) := Nat.mul_le_mul hA hB
  have h1 : eA * eB * s' ^ 2 = (s' * eA) * (s' * eB) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have h2 : eA' * eB' * s ^ 2 = (eA' * s) * (eB' * s) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  rw [h1, h2]; exact hmul
private theorem TokenSwap.deposit_step_ineq (eA eB S uA uB L : Nat) (heA : 0 < eA) (heB : 0 < eB)
    (hL : L ≤ min (uA * S / eA) (uB * S / eB)) :
    eA * eB * (S + L) ^ 2 ≤ (eA + uA) * (eB + uB) * S ^ 2 := by
  have h1 : L * eA ≤ uA * S := (Nat.le_div_iff_mul_le heA).1 (Nat.le_trans hL (Nat.min_le_left _ _))
  have h2 : L * eB ≤ uB * S := (Nat.le_div_iff_mul_le heB).1 (Nat.le_trans hL (Nat.min_le_right _ _))
  have hA : (S + L) * eA ≤ (eA + uA) * S := by
    rw [Nat.add_mul, Nat.add_mul]; have hc : S * eA = eA * S := Nat.mul_comm S eA; omega
  have hB : (S + L) * eB ≤ (eB + uB) * S := by
    rw [Nat.add_mul, Nat.add_mul]; have hc : S * eB = eB * S := Nat.mul_comm S eB; omega
  exact TokenSwap.mul_sq_le_of_mul_le eA eB S (eA + uA) (eB + uB) (S + L) hA hB
private theorem TokenSwap.sub_mul_le (e amt out S : Nat)
    (h1 : out * S ≤ amt * e) (h2 : out ≤ e) (h3 : amt ≤ S) :
    (S - amt) * e ≤ (e - out) * S := by
  have ha : e * (S - amt) = S * e - amt * e := by
    rw [Nat.mul_sub, Nat.mul_comm e S, Nat.mul_comm e amt]
  have hb : S * (e - out) = S * e - S * out := by rw [Nat.mul_sub]
  have hm1 : amt * e ≤ S * e := Nat.mul_le_mul_right e h3
  have hm2 : S * out ≤ S * e := Nat.mul_le_mul_left S h2
  have hc : out * S = S * out := Nat.mul_comm out S
  rw [Nat.mul_comm (S - amt) e, Nat.mul_comm (e - out) S, ha, hb]
  omega
private theorem TokenSwap.withdraw_step_ineq (eA eB lpSupply amt : Nat) (hAmt : amt ≤ lpSupply)
    (heA : 0 < eA) (heB : 0 < eB) :
    let S := lpSupply + MINIMUM_LIQUIDITY
    let outA := amt * eA / S; let outB := amt * eB / S
    eA * eB * (lpSupply - amt + MINIMUM_LIQUIDITY) ^ 2 ≤ (eA - outA) * (eB - outB) * S ^ 2 := by
  intro S outA outB
  have hS_eq : lpSupply - amt + MINIMUM_LIQUIDITY = S - amt := by dsimp [S]; omega
  have hle : amt ≤ S := by dsimp [S]; omega
  rw [hS_eq]
  exact TokenSwap.mul_sq_le_of_mul_le eA eB S (eA - outA) (eB - outB) (S - amt)
    (TokenSwap.sub_mul_le eA amt outA S (Nat.div_mul_le_self _ _) (Nat.le_of_lt (withdrawShare_lt _ _ _ heA hAmt)) hle)
    (TokenSwap.sub_mul_le eB amt outB S (Nat.div_mul_le_self _ _) (Nat.le_of_lt (withdrawShare_lt _ _ _ heB hAmt)) hle)
end Helpers
theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  have oA := hp.owedA_le; have oB := hp.owedB_le
  have eA := hp.effectiveA_pos; have eB := hp.effectiveB_pos
  cases hs with
  | deposit w w' amountA amountB minimumLpOut h =>
    simp only [Pool.effectiveA, Pool.effectiveB] at eA eB ⊢
    unfold depositLiquidity depositAndMint at h; ok_facts h
    all_goals
      try subst pool'
      dsimp only
      rw [Nat.sub_add_comm oA, Nat.sub_add_comm oB, Nat.add_right_comm pool.lpSupply _ MINIMUM_LIQUIDITY]
      exact TokenSwap.deposit_step_ineq _ _ _ _ _ _ eA eB (Nat.le_refl _)
  | withdraw w w' amount minimumAOut minimumBOut h =>
    simp only [Pool.effectiveA, Pool.effectiveB] at eA eB ⊢
    unfold withdrawLiquidity at h; ok_facts h
    try subst pool'; dsimp only
    rw [Nat.sub_right_comm pool.vaultA _ pool.owedA, Nat.sub_right_comm pool.vaultB _ pool.owedB]
    exact TokenSwap.withdraw_step_ineq _ _ pool.lpSupply amount (by omega) eA eB
  | swap w w' inputIsA input minimumOutput h =>
    unfold swapTokens feeSplit swapOutput at h
    cases inputIsA <;>
      simp only [Bool.false_eq_true, false_and, true_and, not_false_eq_true, not_true_eq_false, ↓reduceIte] at h <;>
      ok_facts h <;> dsimp only <;> simp only [Pool.effectiveA, Pool.effectiveB] at * <;>
      exact Nat.mul_le_mul_right _ (by omega)
  | claim w w' h =>
    unfold claimAdminFees at h; simp only [debit, credit] at h
    repeat' (first | (split at h) | (split at *))
    all_goals simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
    all_goals
      obtain ⟨rfl, -⟩ := h
      simp only [Pool.effectiveA, Pool.effectiveB, Nat.sub_zero]
      first
      | exact Nat.le_refl _
      | (have h0 : pool.owedA = 0 := by omega
         rw [h0, Nat.sub_zero]
         try (have h1 : pool.owedB = 0 := by omega
              rw [h1, Nat.sub_zero])
         exact Nat.le_refl _)
      | (have h1 : pool.owedB = 0 := by omega
         rw [h1, Nat.sub_zero]
         exact Nat.le_refl _)
