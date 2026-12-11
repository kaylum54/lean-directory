import TokenSwap

/-!
# b-001: a successful step never lowers the effective reserve product per squared LP supply

The LP share value `effectiveA * effectiveB / (lpSupply + MINIMUM_LIQUIDITY)^2` is compared
before and after one successful instruction. The proof goes case by case over `Step`:

* `deposit` mints `L ≤ useA * S / effectiveA` and `L ≤ useB * S / effectiveB` (both floor
  divisions), so the reserves grow at least as fast as `S + L` grows relative to `S`;
* `withdraw` pays out floor shares of the effective reserves and burns `amount ≤ lpSupply`
  LP tokens, so the remaining reserves keep at least their share per remaining supply;
* `swap` keeps `effectiveA * effectiveB` (the handler's own `InvariantViolated` check) and
  never touches `lpSupply`;
* `claim` moves the owed fees out of both the vaults and the claims, which does not change
  the effective reserves or the LP supply.
-/

set_option linter.unusedVariables false

namespace TokenSwap

/-! ## Arithmetic helpers -/

/-- Deposit arithmetic: if a deposit mints `L` LP tokens against supply `S` and reserves
`eA, eB`, and `L` is at most both floor shares `uA * S / eA` and `uB * S / eB`, then the
reserve product per squared supply does not decrease. -/
private theorem deposit_arith (eA eB uA uB S L : Nat) (hA : 0 < eA) (hB : 0 < eB)
    (h1 : L * eA ≤ uA * S) (h2 : L * eB ≤ uB * S) :
    eA * eB * (S + L) ^ 2 ≤ (eA + uA) * (eB + uB) * S ^ 2 := by
  have k1 : eA * (S + L) ≤ (eA + uA) * S := by
    have e1 : eA * (S + L) = eA * S + eA * L := Nat.mul_add eA S L
    have e2 : (eA + uA) * S = eA * S + uA * S := Nat.add_mul eA uA S
    have e3 : eA * L = L * eA := Nat.mul_comm eA L
    omega
  have k2 : eB * (S + L) ≤ (eB + uB) * S := by
    have e1 : eB * (S + L) = eB * S + eB * L := Nat.mul_add eB S L
    have e2 : (eB + uB) * S = eB * S + uB * S := Nat.add_mul eB uB S
    have e3 : eB * L = L * eB := Nat.mul_comm eB L
    omega
  have hm := Nat.mul_le_mul k1 k2
  have g : eA * eB * (S + L) ^ 2 = (eA * (S + L)) * (eB * (S + L)) := by
    rw [Nat.pow_two]; ac_rfl
  have g2 : (eA + uA) * (eB + uB) * S ^ 2 = ((eA + uA) * S) * ((eB + uB) * S) := by
    rw [Nat.pow_two]; ac_rfl
  rw [g, g2]
  exact hm

/-- The deposit case, stated on the fields of the pool: the minted amount `M` is bounded by
both floor shares of the pre-deposit pool. -/
private theorem deposit_bound (vA vB oA oB uA uB lp M : Nat)
    (hoA : oA ≤ vA) (hoB : oB ≤ vB) (hA : 0 < vA - oA) (hB : 0 < vB - oB)
    (hL : M ≤ min (uA * (lp + MINIMUM_LIQUIDITY) / (vA - oA))
                   (uB * (lp + MINIMUM_LIQUIDITY) / (vB - oB))) :
    (vA - oA) * (vB - oB) * ((lp + M) + MINIMUM_LIQUIDITY) ^ 2 ≤
      (vA + uA - oA) * (vB + uB - oB) * (lp + MINIMUM_LIQUIDITY) ^ 2 := by
  have hA' : vA + uA - oA = (vA - oA) + uA := by omega
  have hB' : vB + uB - oB = (vB - oB) + uB := by omega
  have hs : (lp + M) + MINIMUM_LIQUIDITY = (lp + MINIMUM_LIQUIDITY) + M := by omega
  rw [hA', hB', hs]
  exact deposit_arith _ _ _ _ _ _ hA hB
    ((Nat.le_div_iff_mul_le hA).1 (Nat.le_trans hL (Nat.min_le_left _ _)))
    ((Nat.le_div_iff_mul_le hB).1 (Nat.le_trans hL (Nat.min_le_right _ _)))

/-- Withdrawal arithmetic: burning `amount` of a supply `S` while paying out `rA, rB`, which
are at most `amount * eA / S` and `amount * eB / S`, does not lower the value. -/
private theorem withdraw_arith (eA eB S amount rA rB : Nat)
    (hrA : rA * S ≤ eA * amount) (hrB : rB * S ≤ eB * amount) (ha : amount ≤ S) :
    eA * eB * (S - amount) ^ 2 ≤ (eA - rA) * (eB - rB) * S ^ 2 := by
  have k1 : eA * (S - amount) ≤ (eA - rA) * S := by
    have e1 : eA * (S - amount) = eA * S - eA * amount := Nat.mul_sub eA S amount
    have e2 : (eA - rA) * S = eA * S - rA * S := Nat.sub_mul eA rA S
    omega
  have k2 : eB * (S - amount) ≤ (eB - rB) * S := by
    have e1 : eB * (S - amount) = eB * S - eB * amount := Nat.mul_sub eB S amount
    have e2 : (eB - rB) * S = eB * S - rB * S := Nat.sub_mul eB rB S
    omega
  have hm := Nat.mul_le_mul k1 k2
  have g : eA * eB * (S - amount) ^ 2 = (eA * (S - amount)) * (eB * (S - amount)) := by
    rw [Nat.pow_two]; ac_rfl
  have g2 : (eA - rA) * (eB - rB) * S ^ 2 = ((eA - rA) * S) * ((eB - rB) * S) := by
    rw [Nat.pow_two]; ac_rfl
  rw [g, g2]
  exact hm

/-- The withdrawal case, stated on the fields of the pool. -/
private theorem withdraw_bound (vA vB oA oB lp amount outA outB : Nat)
    (hoA : oA ≤ vA) (hoB : oB ≤ vB) (ha : amount ≤ lp)
    (houtA : outA = amount * (vA - oA) / (lp + MINIMUM_LIQUIDITY))
    (houtB : outB = amount * (vB - oB) / (lp + MINIMUM_LIQUIDITY)) :
    (vA - oA) * (vB - oB) * ((lp - amount) + MINIMUM_LIQUIDITY) ^ 2 ≤
      (vA - outA - oA) * (vB - outB - oB) * (lp + MINIMUM_LIQUIDITY) ^ 2 := by
  have hsub : (lp - amount) + MINIMUM_LIQUIDITY = (lp + MINIMUM_LIQUIDITY) - amount := by omega
  have hoA' : vA - outA - oA = (vA - oA) - outA := by omega
  have hoB' : vB - outB - oB = (vB - oB) - outB := by omega
  rw [hsub, hoA', hoB']
  have hrA : outA * (lp + MINIMUM_LIQUIDITY) ≤ (vA - oA) * amount := by
    rw [houtA, Nat.mul_comm (vA - oA)]
    exact Nat.div_mul_le_self _ _
  have hrB : outB * (lp + MINIMUM_LIQUIDITY) ≤ (vB - oB) * amount := by
    rw [houtB, Nat.mul_comm (vB - oB)]
    exact Nat.div_mul_le_self _ _
  exact withdraw_arith _ _ _ _ _ _ hrA hrB (by omega)

end TokenSwap

/-- **A successful model step never decreases the effective reserve product per squared
total LP supply.** -/
theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  cases hs with
  | deposit w w' amountA amountB minimumLpOut h =>
    unfold depositLiquidity depositAndMint at h
    ok_facts h
    all_goals
      try subst_vars
      try dsimp only
      simp only [Pool.effectiveA, Pool.effectiveB] at *
      refine deposit_bound _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (Nat.le_refl _)
  | withdraw w w' amount minimumAOut minimumBOut h =>
    unfold withdrawLiquidity at h
    ok_facts h
    all_goals
      try subst_vars
      try dsimp only
      simp only [Pool.effectiveA, Pool.effectiveB] at *
      refine withdraw_bound _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) ?_ ?_
      · omega
      · omega
  | swap w w' inputIsA input minimumOutput h =>
    unfold swapTokens feeSplit swapOutput at h
    cases inputIsA <;> simp only [Bool.false_eq_true, false_and, true_and, not_false_eq_true,
      not_true_eq_false, ↓reduceIte] at h <;> ok_facts h
    all_goals
      try cases pool'
      try subst_vars
      try dsimp only
      simp only [Pool.effectiveA, Pool.effectiveB] at *
      refine Nat.mul_le_mul_right _ ?_
      omega
  | claim w w' h =>
    unfold claimAdminFees at h
    simp only [debit, credit] at h
    repeat' (first | (split at h) | (split at *))
    all_goals simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at *
    all_goals obtain ⟨rfl, -⟩ := h
    all_goals
      simp only [Pool.effectiveA, Pool.effectiveB] at *
      try dsimp only
      try (have h0 : pool.owedA = 0 := Nat.le_zero.mp (Nat.le_of_not_lt (by assumption)); rw [h0])
      try (have h0 : pool.owedB = 0 := Nat.le_zero.mp (Nat.le_of_not_lt (by assumption)); rw [h0])
      simp only [Nat.sub_zero]
      omega
