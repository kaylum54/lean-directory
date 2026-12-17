import TokenSwap

open TokenSwap

namespace ShareBound

-- Multiply two per-reserve comparisons, keeping both supply factors exact.
theorem combine {a b a' b' s t : Nat} (ha : a * t ≤ a' * s) (hb : b * t ≤ b' * s) :
    a * b * t ^ 2 ≤ a' * b' * s ^ 2 := by
  rw [Nat.pow_two, Nat.pow_two, Nat.mul_mul_mul_comm a b t t, Nat.mul_mul_mul_comm a' b' s s]
  exact Nat.mul_le_mul ha hb

-- The handler mints the smaller of the two floor quotients.
theorem mint {v o x l m : Nat} (ho : o ≤ v)
    (hm : m ≤ x * (l + MINIMUM_LIQUIDITY) / (v - o)) :
    (v - o) * (l + m + MINIMUM_LIQUIDITY) ≤ (v + x - o) * (l + MINIMUM_LIQUIDITY) := by
  rw [Nat.add_right_comm l m, Nat.sub_add_comm ho, Nat.mul_add, Nat.add_mul, Nat.mul_comm (v - o) m]
  apply Nat.add_le_add_left
  exact Nat.le_trans (Nat.mul_le_mul_right (v - o) hm) (Nat.div_mul_le_self _ _)

-- A floor-rounded payout removes at most the burned fraction of a reserve.
theorem burn (v o l n : Nat) (hn : n ≤ l) :
    (v - o) * (l - n + MINIMUM_LIQUIDITY) ≤
      (v - n * (v - o) / (l + MINIMUM_LIQUIDITY) - o) * (l + MINIMUM_LIQUIDITY) := by
  rw [Nat.sub_right_comm v _ o, ← Nat.sub_add_comm hn, Nat.mul_sub,
    Nat.sub_mul (v - o) _ _, Nat.mul_comm (v - o) n]
  exact Nat.sub_le_sub_left (Nat.div_mul_le_self _ _) _

end ShareBound

theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  cases hs with
  | deposit w w' a b minLp h =>
    unfold depositLiquidity depositAndMint at h
    ok_facts h
    all_goals
      try subst pool'
      apply ShareBound.combine
      · exact ShareBound.mint hp.owedA_le (Nat.min_le_left _ _)
      · exact ShareBound.mint hp.owedB_le (Nat.min_le_right _ _)
  | withdraw w w' n minA minB h =>
    unfold withdrawLiquidity at h
    ok_facts h
    try subst pool'
    apply ShareBound.combine
    · exact ShareBound.burn pool.vaultA pool.owedA pool.lpSupply n (by assumption)
    · exact ShareBound.burn pool.vaultB pool.owedB pool.lpSupply n (by assumption)
  | swap w w' dir input minOut h =>
    -- Success entails the final product guard, even without Config.Valid.
    unfold swapTokens feeSplit swapOutput at h
    cases dir <;> simp only [Bool.false_eq_true, false_and, true_and, not_false_eq_true,
      not_true_eq_false, ↓reduceIte] at h <;> ok_facts h
    all_goals
      try subst pool'
      apply Nat.mul_le_mul_right
      assumption
  | claim w w' h =>
    unfold claimAdminFees at h
    ok_facts h
    all_goals
      try subst pool'
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul <;> simp only [Pool.effectiveA, Pool.effectiveB] <;> omega
