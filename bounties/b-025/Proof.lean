import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hs : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hs
    simp only [addLiq, removeLiq, hs, hr0, hr1, ↓reduceIte, Nat.zero_add, Nat.min_self]
    constructor <;> exact Nat.div_le_of_le_mul (Nat.le_refl _)
  · simp only [addLiq, removeLiq, hs, ↓reduceIte]
    generalize hm : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    have hmin : min m (p.shares + m) = m := Nat.min_eq_left (by omega)
    rw [hmin]
    have hm0 : m ≤ a0 * p.shares / p.r0 := by
      rw [← hm]; exact Nat.min_le_left _ _
    have hm1 : m ≤ a1 * p.shares / p.r1 := by
      rw [← hm]; exact Nat.min_le_right _ _
    have h0 : m * p.r0 ≤ a0 * p.shares :=
      Nat.le_trans (Nat.mul_le_mul_right p.r0 hm0) (Nat.div_mul_le_self _ _)
    have h1 : m * p.r1 ≤ a1 * p.shares :=
      Nat.le_trans (Nat.mul_le_mul_right p.r1 hm1) (Nat.div_mul_le_self _ _)
    constructor
    · apply Nat.div_le_of_le_mul
      have e1 : m * (p.r0 + a0) = m * p.r0 + m * a0 := by grind
      have e2 : (p.shares + m) * a0 = a0 * p.shares + m * a0 := by grind
      omega
    · apply Nat.div_le_of_le_mul
      have e1 : m * (p.r1 + a1) = m * p.r1 + m * a1 := by grind
      have e2 : (p.shares + m) * a1 = a1 * p.shares + m * a1 := by grind
      omega
