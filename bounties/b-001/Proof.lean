import TokenSwap

namespace TokenSwap.B001

/-- Cross-multiplication: two per-reserve bounds give the bound on the product. -/
theorem cross_mul (x y X Y s t : Nat) (h1 : x * s ≤ X * t) (h2 : y * s ≤ Y * t) :
    x * y * s ^ 2 ≤ X * Y * t ^ 2 := by
  calc x * y * s ^ 2 = (x * s) * (y * s) := by rw [Nat.pow_two]; ac_rfl
    _ ≤ (X * t) * (Y * t) := Nat.mul_le_mul h1 h2
    _ = X * Y * t ^ 2 := by rw [Nat.pow_two]; ac_rfl

/-- Deposit side: minting `liq ≤ u·T/e` keeps `e·(T+liq) ≤ (e+u)·T`. -/
theorem deposit_side (e u T liq : Nat) (he : 0 < e) (hl : liq ≤ u * T / e) :
    e * (T + liq) ≤ (e + u) * T := by
  have h := (Nat.le_div_iff_mul_le he).1 hl
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm e liq]
  omega

/-- Withdraw side: paying out `o = a·e/T` keeps `e·(T-a) ≤ (e-o)·T`. -/
theorem withdraw_side (e a T o : Nat) (ho : o = a * e / T) :
    e * (T - a) ≤ (e - o) * T := by
  have h : o * T ≤ a * e := ho ▸ Nat.div_mul_le_self _ _
  rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm e a]
  omega

theorem deposit_shape (pool pool' : Pool) (w w' : Wallet) (amountA amountB m : Nat)
    (h : depositLiquidity pool w amountA amountB m = .ok (pool', w')) :
    ∃ uA uB liq, pool'.vaultA = pool.vaultA + uA ∧ pool'.vaultB = pool.vaultB + uB ∧
      pool'.owedA = pool.owedA ∧ pool'.owedB = pool.owedB ∧
      pool'.lpSupply = pool.lpSupply + liq ∧
      liq ≤ uA * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA) ∧
      liq ≤ uB * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB) := by
  unfold depositLiquidity depositAndMint at h
  ok_facts h
  all_goals
    repeat (cases ‹_ ∧ _›)
    subst_vars
    exact ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, Nat.min_le_left _ _, Nat.min_le_right _ _⟩

theorem withdraw_shape (pool pool' : Pool) (w w' : Wallet) (amount mA mB : Nat)
    (h : withdrawLiquidity pool w amount mA mB = .ok (pool', w')) :
    ∃ a oA oB, a ≤ pool.lpSupply ∧
      oA = a * (pool.vaultA - pool.owedA) / (pool.lpSupply + MINIMUM_LIQUIDITY) ∧
      oB = a * (pool.vaultB - pool.owedB) / (pool.lpSupply + MINIMUM_LIQUIDITY) ∧
      pool'.vaultA = pool.vaultA - oA ∧ pool'.vaultB = pool.vaultB - oB ∧
      pool'.owedA = pool.owedA ∧ pool'.owedB = pool.owedB ∧
      pool'.lpSupply = pool.lpSupply - a := by
  unfold withdrawLiquidity at h
  ok_facts h
  all_goals exact ⟨_, _, _, by assumption, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem swap_shape (config : Config) (pool pool' : Pool) (w w' : Wallet) (inputIsA : Bool)
    (input m : Nat) (h : swapTokens config pool w inputIsA input m = .ok (pool', w')) :
    pool'.lpSupply = pool.lpSupply ∧
      pool.effectiveA * pool.effectiveB ≤ pool'.effectiveA * pool'.effectiveB := by
  unfold swapTokens feeSplit swapOutput at h
  cases inputIsA <;> simp only [Bool.false_eq_true, false_and, true_and, not_false_eq_true,
      not_true_eq_false, ↓reduceIte] at h <;> ok_facts h <;>
    exact ⟨rfl, by simp only [Pool.effectiveA, Pool.effectiveB]; omega⟩

theorem claim_shape (pool pool' : Pool) (w w' : Wallet) (hp : pool.Inv)
    (h : claimAdminFees pool w = .ok (pool', w')) :
    pool'.lpSupply = pool.lpSupply ∧ pool'.effectiveA = pool.effectiveA ∧
      pool'.effectiveB = pool.effectiveB := by
  have := hp.owedA_le; have := hp.owedB_le
  unfold claimAdminFees at h
  simp only [debit, credit] at h
  repeat' (first | (split at h) | (split at *))
  all_goals simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
  all_goals
    obtain ⟨rfl, -⟩ := h
    refine ⟨rfl, ?_, ?_⟩ <;> simp only [Pool.effectiveA, Pool.effectiveB] <;> omega

end TokenSwap.B001

theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  have oA := hp.owedA_le; have oB := hp.owedB_le
  have eA := hp.effectiveA_pos; have eB := hp.effectiveB_pos
  simp only [Pool.effectiveA, Pool.effectiveB] at eA eB
  cases hs with
  | deposit w w' a b m h =>
    obtain ⟨uA, uB, liq, hvA, hvB, hoA, hoB, hL, hlA, hlB⟩ := TokenSwap.B001.deposit_shape pool pool' w w' a b m h
    have hA' : pool'.effectiveA = pool.effectiveA + uA := by
      simp only [Pool.effectiveA, hvA, hoA]; omega
    have hB' : pool'.effectiveB = pool.effectiveB + uB := by
      simp only [Pool.effectiveB, hvB, hoB]; omega
    have hT : pool'.lpSupply + MINIMUM_LIQUIDITY = (pool.lpSupply + MINIMUM_LIQUIDITY) + liq := by
      rw [hL]; omega
    rw [hA', hB', hT]
    exact TokenSwap.B001.cross_mul _ _ _ _ _ _ (TokenSwap.B001.deposit_side _ _ _ _ eA hlA) (TokenSwap.B001.deposit_side _ _ _ _ eB hlB)
  | withdraw w w' amount mA mB h =>
    obtain ⟨a, oA', oB', ha, hoA', hoB', hvA, hvB, hoA, hoB, hL⟩ :=
      TokenSwap.B001.withdraw_shape pool pool' w w' amount mA mB h
    have hA' : pool'.effectiveA = pool.effectiveA - oA' := by
      simp only [Pool.effectiveA, hvA, hoA]; omega
    have hB' : pool'.effectiveB = pool.effectiveB - oB' := by
      simp only [Pool.effectiveB, hvB, hoB]; omega
    have hT : pool'.lpSupply + MINIMUM_LIQUIDITY = (pool.lpSupply + MINIMUM_LIQUIDITY) - a := by
      rw [hL]; omega
    rw [hA', hB', hT]
    exact TokenSwap.B001.cross_mul _ _ _ _ _ _ (TokenSwap.B001.withdraw_side _ _ _ _ hoA') (TokenSwap.B001.withdraw_side _ _ _ _ hoB')
  | swap w w' inputIsA input m h =>
    obtain ⟨hL, hK⟩ := TokenSwap.B001.swap_shape config pool pool' w w' inputIsA input m h
    rw [hL]
    exact Nat.mul_le_mul_right _ hK
  | claim w w' h =>
    obtain ⟨hL, hA', hB'⟩ := TokenSwap.B001.claim_shape pool pool' w w' hp h
    rw [hL, hA', hB']
    exact Nat.le_refl _

