import TokenSwap

/-!
# Successful steps never decrease the effective reserve product per squared LP supply

Write `A = effectiveA`, `B = effectiveB`, `S = lpSupply + MINIMUM_LIQUIDITY`, and primes for the
state after a step. The claim is that `A * B / S ^ 2` never decreases, in the cross-multiplied
form `A * B * S' ^ 2 ≤ A' * B' * S ^ 2`.

Three of the four handlers move the LP supply and both reserves together; for them the bound
splits into two one-sided bounds, `A * S' ≤ A' * S` and `B * S' ≤ B' * S`, which multiply into
the squared bound (`lp_share_key`). A swap leaves `lpSupply` alone, so there the bound is
exactly the handler's own on-chain `k` check.
-/

namespace TokenSwap

/-! ## The arithmetic core -/

/-- Two one-sided bounds multiply into the squared bound. -/
theorem lp_share_key (A B S A' B' S' : Nat) (ha : A * S' ≤ A' * S) (hb : B * S' ≤ B' * S) :
    A * B * S' ^ 2 ≤ A' * B' * S ^ 2 := by
  calc A * B * S' ^ 2 = (A * S') * (B * S') := by
        simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ (A' * S) * (B' * S) := Nat.mul_le_mul ha hb
    _ = A' * B' * S ^ 2 := by
        simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm]

/-- A deposit of `use` units into a reserve of size `A` that mints `L` LP tokens, where
`L * A ≤ use * S`, dilutes the reserve no faster than it dilutes the supply. -/
theorem lp_share_deposit_side (A S L use : Nat) (h : L * A ≤ use * S) :
    A * (S + L) ≤ (A + use) * S := by
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm A L]
  exact Nat.add_le_add_left h _

/-- A withdrawal that burns `amount` LP tokens and pays `out` units out of a reserve of size
`A`, where `out * S ≤ amount * A`, shrinks the reserve no faster than it shrinks the supply. -/
theorem lp_share_withdraw_side (A S amount out : Nat) (h : out * S ≤ amount * A) :
    A * (S - amount) ≤ (A - out) * S := by
  rw [Nat.mul_sub, Nat.sub_mul]
  exact Nat.sub_le_sub_left (by rw [Nat.mul_comm A amount]; exact h) _

/-- The minted amount is a `min` of two floor divisions; each side bounds it. -/
theorem min_div_mul_le_left (x y d : Nat) : min (x / d) y * d ≤ x :=
  Nat.le_trans (Nat.mul_le_mul_right d (Nat.min_le_left _ _)) (Nat.div_mul_le_self x d)

theorem min_div_mul_le_right (x y d : Nat) : min y (x / d) * d ≤ x :=
  Nat.le_trans (Nat.mul_le_mul_right d (Nat.min_le_right _ _)) (Nat.div_mul_le_self x d)

/-- The deposit case, as pure arithmetic on the vault fields. `useA` and `useB` are the clamped
amounts actually taken and `min … …` is the `liquidity` minted. -/
theorem lp_share_deposit_arith (vA vB oA oB sup useA useB : Nat) (hoA : oA ≤ vA) (hoB : oB ≤ vB) :
    (vA - oA) * (vB - oB) *
        (sup + min (useA * (sup + MINIMUM_LIQUIDITY) / (vA - oA))
          (useB * (sup + MINIMUM_LIQUIDITY) / (vB - oB)) + MINIMUM_LIQUIDITY) ^ 2 ≤
      (vA + useA - oA) * (vB + useB - oB) * (sup + MINIMUM_LIQUIDITY) ^ 2 := by
  have e1 : sup + min (useA * (sup + MINIMUM_LIQUIDITY) / (vA - oA))
        (useB * (sup + MINIMUM_LIQUIDITY) / (vB - oB)) + MINIMUM_LIQUIDITY
      = sup + MINIMUM_LIQUIDITY + min (useA * (sup + MINIMUM_LIQUIDITY) / (vA - oA))
        (useB * (sup + MINIMUM_LIQUIDITY) / (vB - oB)) := by
    omega
  have e2 : vA + useA - oA = vA - oA + useA := by omega
  have e3 : vB + useB - oB = vB - oB + useB := by omega
  rw [e1, e2, e3]
  exact lp_share_key _ _ _ _ _ _
    (lp_share_deposit_side _ _ _ _ (min_div_mul_le_left _ _ _))
    (lp_share_deposit_side _ _ _ _ (min_div_mul_le_right _ _ _))

/-- The withdrawal case, as pure arithmetic on the vault fields. -/
theorem lp_share_withdraw_arith (vA vB oA oB sup amount : Nat) (ha : amount ≤ sup) :
    (vA - oA) * (vB - oB) * (sup - amount + MINIMUM_LIQUIDITY) ^ 2 ≤
      (vA - amount * (vA - oA) / (sup + MINIMUM_LIQUIDITY) - oA) *
          (vB - amount * (vB - oB) / (sup + MINIMUM_LIQUIDITY) - oB) *
        (sup + MINIMUM_LIQUIDITY) ^ 2 := by
  have hS : sup - amount + MINIMUM_LIQUIDITY = sup + MINIMUM_LIQUIDITY - amount := by omega
  rw [hS, Nat.sub_right_comm vA _ oA, Nat.sub_right_comm vB _ oB]
  exact lp_share_key _ _ _ _ _ _
    (lp_share_withdraw_side _ _ _ _ (Nat.div_mul_le_self _ _))
    (lp_share_withdraw_side _ _ _ _ (Nat.div_mul_le_self _ _))

/-! ## One lemma per handler -/

theorem depositLiquidity_share (pool pool' : Pool) (w w' : Wallet)
    (amountA amountB minimumLpOut : Nat) (hp : pool.Inv)
    (h : depositLiquidity pool w amountA amountB minimumLpOut = .ok (pool', w')) :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  have hoA := hp.owedA_le; have hoB := hp.owedB_le
  unfold depositLiquidity depositAndMint at h
  ok_facts h
  all_goals
    try subst pool'
    simp only [Pool.effectiveA, Pool.effectiveB]
    exact lp_share_deposit_arith _ _ _ _ _ _ _ hoA hoB

theorem withdrawLiquidity_share (pool pool' : Pool) (w w' : Wallet)
    (amount minimumAOut minimumBOut : Nat) (_hp : pool.Inv)
    (h : withdrawLiquidity pool w amount minimumAOut minimumBOut = .ok (pool', w')) :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  unfold withdrawLiquidity at h
  ok_facts h
  all_goals
    try subst pool'
    simp only [Pool.effectiveA, Pool.effectiveB]
    exact lp_share_withdraw_arith _ _ _ _ _ _ (by assumption)

theorem swapTokens_share (config : Config) (pool pool' : Pool) (w w' : Wallet) (inputIsA : Bool)
    (input minimumOutput : Nat) (_hp : pool.Inv)
    (h : swapTokens config pool w inputIsA input minimumOutput = .ok (pool', w')) :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  unfold swapTokens feeSplit swapOutput at h
  cases inputIsA <;>
    simp only [Bool.false_eq_true, false_and, true_and, not_false_eq_true,
      not_true_eq_false, ↓reduceIte] at h <;> ok_facts h
  all_goals
    try subst pool'
    simp only [Pool.effectiveA, Pool.effectiveB]
    exact Nat.mul_le_mul_right _ (by assumption)

theorem claimAdminFees_share (pool pool' : Pool) (w w' : Wallet) (_hp : pool.Inv)
    (h : claimAdminFees pool w = .ok (pool', w')) :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  unfold claimAdminFees at h
  ok_facts h
  all_goals
    try subst pool'
    simp only [Pool.effectiveA, Pool.effectiveB, Nat.sub_zero]
    try rw [show pool.vaultA - pool.owedA = pool.vaultA from by omega]
    try rw [show pool.vaultB - pool.owedB = pool.vaultB from by omega]
    exact Nat.le_refl _

end TokenSwap

theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  cases hs with
  | deposit w w' a b m h => exact depositLiquidity_share pool pool' w w' a b m hp h
  | withdraw w w' a ma mb h => exact withdrawLiquidity_share pool pool' w w' a ma mb hp h
  | swap w w' d i m h => exact swapTokens_share config pool pool' w w' d i m hp h
  | claim w w' h => exact claimAdminFees_share pool pool' w w' hp h
