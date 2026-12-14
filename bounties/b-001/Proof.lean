import TokenSwap

open TokenSwap

private theorem cross_mul {a b a' b' s s' : Nat}
    (h1 : a * s' ≤ a' * s) (h2 : b * s' ≤ b' * s) :
    a * b * s' ^ 2 ≤ a' * b' * s ^ 2 := by
  calc a * b * s' ^ 2 = (a * s') * (b * s') := by simp only [Nat.pow_succ, Nat.pow_zero]; ac_rfl
    _ ≤ (a' * s) * (b' * s) := Nat.mul_le_mul h1 h2
    _ = a' * b' * s ^ 2 := by simp only [Nat.pow_succ, Nat.pow_zero]; ac_rfl

private theorem deposit_cross {A B S uA uB L : Nat} (hA : 0 < A) (hB : 0 < B)
    (hL1 : L ≤ uA * S / A) (hL2 : L ≤ uB * S / B) :
    A * B * (S + L) ^ 2 ≤ (A + uA) * (B + uB) * S ^ 2 := by
  have h1 : L * A ≤ uA * S := (Nat.le_div_iff_mul_le hA).1 hL1
  have h2 : L * B ≤ uB * S := (Nat.le_div_iff_mul_le hB).1 hL2
  apply cross_mul
  · rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm A L ]
    omega
  · rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm B L ]
    omega

private theorem withdraw_cross {A B S x outA outB : Nat}
    (h1 : outA * S ≤ x * A) (h2 : outB * S ≤ x * B)
    (hA : outA ≤ A) (hB : outB ≤ B) (hx : x ≤ S) :
    A * B * (S - x) ^ 2 ≤ (A - outA) * (B - outB) * S ^ 2 := by
  apply cross_mul
  · rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm A x]
    have hAS : outA * S ≤ A * S := Nat.mul_le_mul_right S hA
    have hxA : A * x ≤ A * S := Nat.mul_le_mul_left A hx
    omega
  · rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm B x]
    have hBS : outB * S ≤ B * S := Nat.mul_le_mul_right S hB
    have hxB : B * x ≤ B * S := Nat.mul_le_mul_left B hx
    omega


theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  have oA := hp.owedA_le; have oB := hp.owedB_le
  have eA := hp.effectiveA_pos; have eB := hp.effectiveB_pos
  simp only [Pool.effectiveA, Pool.effectiveB] at *
  cases hs with
  | deposit w w' amountA amountB minimumLpOut h =>
    unfold depositLiquidity depositAndMint at h
    ok_facts h
    case inl =>
      try subst pool'
      dsimp only
      generalize amountA * (pool.vaultB - pool.owedB) / (pool.vaultA - pool.owedA) = q at *
      generalize hL : min (amountA * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
          (q * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)) = L at *
      have hL1 : L ≤ amountA * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA) := by
        rw [← hL]; exact Nat.min_le_left _ _
      have hL2 : L ≤ q * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB) := by
        rw [← hL]; exact Nat.min_le_right _ _
      have key := deposit_cross (A := pool.vaultA - pool.owedA) (B := pool.vaultB - pool.owedB)
        (S := pool.lpSupply + MINIMUM_LIQUIDITY) (uA := amountA) (uB := q) (L := L) eA eB hL1 hL2
      rw [show pool.vaultA + amountA - pool.owedA = (pool.vaultA - pool.owedA) + amountA by omega,
        show pool.vaultB + q - pool.owedB = (pool.vaultB - pool.owedB) + q by omega,
        show pool.lpSupply + L + MINIMUM_LIQUIDITY =
          (pool.lpSupply + MINIMUM_LIQUIDITY) + L by omega]
      exact key
    case inr =>
      try subst pool'
      dsimp only
      generalize amountB * (pool.vaultA - pool.owedA) / (pool.vaultB - pool.owedB) = q at *
      generalize hL : min (q * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
          (amountB * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)) = L at *
      have hL1 : L ≤ q * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA) := by
        rw [← hL]; exact Nat.min_le_left _ _
      have hL2 : L ≤ amountB * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB) := by
        rw [← hL]; exact Nat.min_le_right _ _
      have key := deposit_cross (A := pool.vaultA - pool.owedA) (B := pool.vaultB - pool.owedB)
        (S := pool.lpSupply + MINIMUM_LIQUIDITY) (uA := q) (uB := amountB) (L := L) eA eB hL1 hL2
      rw [show pool.vaultA + q - pool.owedA = (pool.vaultA - pool.owedA) + q by omega,
        show pool.vaultB + amountB - pool.owedB = (pool.vaultB - pool.owedB) + amountB by omega,
        show pool.lpSupply + L + MINIMUM_LIQUIDITY =
          (pool.lpSupply + MINIMUM_LIQUIDITY) + L by omega]
      exact key
  | withdraw w w' amount minimumAOut minimumBOut h =>
    unfold withdrawLiquidity at h
    ok_facts h
    try subst pool'
    dsimp only
    generalize hOutA : amount * (pool.vaultA - pool.owedA) /
        (pool.lpSupply + MINIMUM_LIQUIDITY) = outA at *
    generalize hOutB : amount * (pool.vaultB - pool.owedB) /
        (pool.lpSupply + MINIMUM_LIQUIDITY) = outB at *
    have h1 : outA * (pool.lpSupply + MINIMUM_LIQUIDITY) ≤
        amount * (pool.vaultA - pool.owedA) := by
      rw [← hOutA]; exact Nat.div_mul_le_self _ _
    have h2 : outB * (pool.lpSupply + MINIMUM_LIQUIDITY) ≤
        amount * (pool.vaultB - pool.owedB) := by
      rw [← hOutB]; exact Nat.div_mul_le_self _ _
    have hAlt : outA < pool.vaultA - pool.owedA := by
      rw [← hOutA]
      exact withdrawShare_lt amount (pool.vaultA - pool.owedA) pool.lpSupply eA (by omega)
    have hBlt : outB < pool.vaultB - pool.owedB := by
      rw [← hOutB]
      exact withdrawShare_lt amount (pool.vaultB - pool.owedB) pool.lpSupply eB (by omega)
    have key := withdraw_cross (A := pool.vaultA - pool.owedA) (B := pool.vaultB - pool.owedB)
      (S := pool.lpSupply + MINIMUM_LIQUIDITY) (x := amount) (outA := outA) (outB := outB)
      h1 h2 (Nat.le_of_lt hAlt) (Nat.le_of_lt hBlt) (by omega)
    rw [show pool.vaultA - outA - pool.owedA = (pool.vaultA - pool.owedA) - outA by omega,
      show pool.vaultB - outB - pool.owedB = (pool.vaultB - pool.owedB) - outB by omega,
      show pool.lpSupply - amount + MINIMUM_LIQUIDITY =
        (pool.lpSupply + MINIMUM_LIQUIDITY) - amount by omega]
    exact key
  | swap w w' inputIsA input minimumOutput h =>
    unfold swapTokens feeSplit swapOutput at h
    cases inputIsA <;> ok_facts h <;> try subst pool' <;> dsimp only
    all_goals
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
