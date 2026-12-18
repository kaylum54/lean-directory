import Poc.Amm

open Poc.Amm

theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
(hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
(removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
(removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hs : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hs
    simp only [addLiq, if_pos hs, removeLiq, hr0, hr1, Nat.zero_add, Nat.min_self]
    constructor <;> apply Nat.div_le_of_le_mul <;> exact Nat.le_refl _
  · simp only [addLiq, if_neg hs, removeLiq, Nat.min_eq_left (Nat.le_add_left _ _)]
    constructor
    · apply Nat.div_le_of_le_mul
      have hmul : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r0 ≤ a0 * p.shares :=
        calc min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r0
            ≤ (a0 * p.shares / p.r0) * p.r0 := Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
          _ ≤ a0 * p.shares := Nat.div_mul_le_self _ _
      calc min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * (p.r0 + a0)
          = min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r0
            + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * a0 := Nat.mul_add _ _ _
        _ ≤ a0 * p.shares + a0 * min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) :=
            Nat.add_le_add hmul (Nat.le_of_eq (Nat.mul_comm _ _))
        _ = a0 * (p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) :=
            (Nat.mul_add _ _ _).symm
        _ = (p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) * a0 :=
            Nat.mul_comm _ _
    · apply Nat.div_le_of_le_mul
      have hmul : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r1 ≤ a1 * p.shares :=
        calc min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r1
            ≤ (a1 * p.shares / p.r1) * p.r1 := Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
          _ ≤ a1 * p.shares := Nat.div_mul_le_self _ _
      calc min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * (p.r1 + a1)
          = min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r1
            + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * a1 := Nat.mul_add _ _ _
        _ ≤ a1 * p.shares + a1 * min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) :=
            Nat.add_le_add hmul (Nat.le_of_eq (Nat.mul_comm _ _))
        _ = a1 * (p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) :=
            (Nat.mul_add _ _ _).symm
        _ = (p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) * a1 :=
            Nat.mul_comm _ _
