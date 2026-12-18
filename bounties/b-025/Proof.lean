import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hs : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hs
    simp only [addLiq, removeLiq, hs, hr0, hr1, ↓reduceIte, Nat.zero_add,
      Nat.min_self]
    constructor
    · apply Nat.div_le_of_le_mul
      exact Nat.le_refl _
    · apply Nat.div_le_of_le_mul
      exact Nat.le_refl _
  · have hm0 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r0
        ≤ p.shares * a0 := by
      rw [Nat.mul_comm p.shares a0]
      exact Nat.le_trans
        (Nat.mul_le_mul_right p.r0 (Nat.min_le_left _ _))
        (Nat.div_mul_le_self _ _)
    have hm1 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r1
        ≤ p.shares * a1 := by
      rw [Nat.mul_comm p.shares a1]
      exact Nat.le_trans
        (Nat.mul_le_mul_right p.r1 (Nat.min_le_right _ _))
        (Nat.div_mul_le_self _ _)
    simp only [addLiq, removeLiq, hs, ↓reduceIte]
    rw [Nat.min_eq_left (Nat.le_add_left _ _)]
    constructor
    · apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul]
      exact Nat.add_le_add_right hm0 _
    · apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul]
      exact Nat.add_le_add_right hm1 _
