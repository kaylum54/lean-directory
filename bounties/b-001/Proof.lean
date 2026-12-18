import TokenSwap

theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  have key : ∀ A B A' B' T T' : Nat, A * T' ≤ A' * T → B * T' ≤ B' * T →
      A * B * T' ^ 2 ≤ A' * B' * T ^ 2 := by
    intro A B A' B' T T' hA hB
    have h := Nat.mul_le_mul hA hB
    have e1 : A * B * T' ^ 2 = (A * T') * (B * T') := by grind
    have e2 : A' * B' * T ^ 2 = (A' * T) * (B' * T) := by grind
    omega
  have oA := hp.owedA_le; have oB := hp.owedB_le
  have eA := hp.effectiveA_pos; have eB := hp.effectiveB_pos
  simp only [Pool.effectiveA, Pool.effectiveB] at eA eB ⊢
  cases hs with
  | deposit w w' amountA amountB minimumLpOut h =>
    have dep_key : ∀ uA uB L : Nat,
        L * (pool.vaultA - pool.owedA) ≤ uA * (pool.lpSupply + MINIMUM_LIQUIDITY) →
        L * (pool.vaultB - pool.owedB) ≤ uB * (pool.lpSupply + MINIMUM_LIQUIDITY) →
        (pool.vaultA - pool.owedA) * (pool.vaultB - pool.owedB) *
            (pool.lpSupply + L + MINIMUM_LIQUIDITY) ^ 2 ≤
          (pool.vaultA + uA - pool.owedA) * (pool.vaultB + uB - pool.owedB) *
            (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
      intro uA uB L hA hB
      apply key
      · have e1 : (pool.vaultA - pool.owedA) * (pool.lpSupply + L + MINIMUM_LIQUIDITY)
            = (pool.vaultA - pool.owedA) * (pool.lpSupply + MINIMUM_LIQUIDITY)
              + L * (pool.vaultA - pool.owedA) := by grind
        have e2 : (pool.vaultA + uA - pool.owedA) * (pool.lpSupply + MINIMUM_LIQUIDITY)
            = (pool.vaultA - pool.owedA) * (pool.lpSupply + MINIMUM_LIQUIDITY)
              + uA * (pool.lpSupply + MINIMUM_LIQUIDITY) := by
          have hrw : pool.vaultA + uA - pool.owedA = (pool.vaultA - pool.owedA) + uA := by omega
          rw [hrw]; grind
        omega
      · have e1 : (pool.vaultB - pool.owedB) * (pool.lpSupply + L + MINIMUM_LIQUIDITY)
            = (pool.vaultB - pool.owedB) * (pool.lpSupply + MINIMUM_LIQUIDITY)
              + L * (pool.vaultB - pool.owedB) := by grind
        have e2 : (pool.vaultB + uB - pool.owedB) * (pool.lpSupply + MINIMUM_LIQUIDITY)
            = (pool.vaultB - pool.owedB) * (pool.lpSupply + MINIMUM_LIQUIDITY)
              + uB * (pool.lpSupply + MINIMUM_LIQUIDITY) := by
          have hrw : pool.vaultB + uB - pool.owedB = (pool.vaultB - pool.owedB) + uB := by omega
          rw [hrw]; grind
        omega
    unfold depositLiquidity depositAndMint at h
    ok_facts h
    all_goals
      try subst pool'
      dsimp only
      apply dep_key
      · exact (Nat.le_div_iff_mul_le eA).1 (Nat.min_le_left _ _)
      · exact (Nat.le_div_iff_mul_le eB).1 (Nat.min_le_right _ _)
  | withdraw w w' amount minimumAOut minimumBOut h =>
    have with_key : ∀ m x y : Nat, m ≤ pool.lpSupply →
        x * (pool.lpSupply + MINIMUM_LIQUIDITY) ≤ m * (pool.vaultA - pool.owedA) →
        y * (pool.lpSupply + MINIMUM_LIQUIDITY) ≤ m * (pool.vaultB - pool.owedB) →
        x ≤ pool.vaultA - pool.owedA → y ≤ pool.vaultB - pool.owedB →
        (pool.vaultA - pool.owedA) * (pool.vaultB - pool.owedB) *
            (pool.lpSupply - m + MINIMUM_LIQUIDITY) ^ 2 ≤
          (pool.vaultA - x - pool.owedA) * (pool.vaultB - y - pool.owedB) *
            (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
      intro m x y hm hx hy hxA hyB
      apply key
      · have hrw : pool.vaultA - x - pool.owedA = (pool.vaultA - pool.owedA) - x := by omega
        rw [hrw]
        have e1 : (pool.vaultA - pool.owedA) * (pool.lpSupply - m + MINIMUM_LIQUIDITY)
            + m * (pool.vaultA - pool.owedA)
            = (pool.vaultA - pool.owedA) * (pool.lpSupply + MINIMUM_LIQUIDITY) := by
          have hs : pool.lpSupply - m + MINIMUM_LIQUIDITY + m
              = pool.lpSupply + MINIMUM_LIQUIDITY := by omega
          grind
        have e2 : ((pool.vaultA - pool.owedA) - x) * (pool.lpSupply + MINIMUM_LIQUIDITY)
            + x * (pool.lpSupply + MINIMUM_LIQUIDITY)
            = (pool.vaultA - pool.owedA) * (pool.lpSupply + MINIMUM_LIQUIDITY) := by
          have hs : (pool.vaultA - pool.owedA) - x + x = pool.vaultA - pool.owedA := by omega
          grind
        omega
      · have hrw : pool.vaultB - y - pool.owedB = (pool.vaultB - pool.owedB) - y := by omega
        rw [hrw]
        have e1 : (pool.vaultB - pool.owedB) * (pool.lpSupply - m + MINIMUM_LIQUIDITY)
            + m * (pool.vaultB - pool.owedB)
            = (pool.vaultB - pool.owedB) * (pool.lpSupply + MINIMUM_LIQUIDITY) := by
          have hs : pool.lpSupply - m + MINIMUM_LIQUIDITY + m
              = pool.lpSupply + MINIMUM_LIQUIDITY := by omega
          grind
        have e2 : ((pool.vaultB - pool.owedB) - y) * (pool.lpSupply + MINIMUM_LIQUIDITY)
            + y * (pool.lpSupply + MINIMUM_LIQUIDITY)
            = (pool.vaultB - pool.owedB) * (pool.lpSupply + MINIMUM_LIQUIDITY) := by
          have hs : (pool.vaultB - pool.owedB) - y + y = pool.vaultB - pool.owedB := by omega
          grind
        omega
    unfold withdrawLiquidity at h
    ok_facts h
    all_goals
      try subst pool'
      dsimp only
      apply with_key
      · omega
      · exact Nat.div_mul_le_self _ _
      · exact Nat.div_mul_le_self _ _
      · exact Nat.le_of_lt (withdrawShare_lt amount _ pool.lpSupply eA (by omega))
      · exact Nat.le_of_lt (withdrawShare_lt amount _ pool.lpSupply eB (by omega))
  | swap w w' inputIsA input minimumOutput h =>
    unfold swapTokens feeSplit swapOutput at h
    cases inputIsA <;>
      simp only [Bool.false_eq_true, false_and, true_and, not_false_eq_true,
        not_true_eq_false, ↓reduceIte] at h ⊢ <;> ok_facts h
    all_goals
      try subst pool'
      dsimp only
      apply Nat.mul_le_mul_right
      assumption
  | claim w w' h =>
    unfold claimAdminFees at h
    simp only [debit, credit] at h
    repeat' (first | (split at h) | (split at *))
    all_goals simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
    all_goals
      obtain ⟨rfl, -⟩ := h
      dsimp only
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul <;> omega
