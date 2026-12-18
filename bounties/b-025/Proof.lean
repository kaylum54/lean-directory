import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hs : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hs
    simp only [addLiq, hs, ↓reduceIte, hr0, hr1, Nat.zero_add]
    constructor
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * a0 / Nat.sqrt (a0 * a1) ≤ a0
      rw [Nat.min_self]
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm]
      exact Nat.le_refl _
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * a1 / Nat.sqrt (a0 * a1) ≤ a1
      rw [Nat.min_self]
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm]
      exact Nat.le_refl _
  · -- Non-empty pool: m = min (a0 * S / r0) (a1 * S / r1), S = p.shares.
    generalize hm : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    have hm0 : m * p.r0 ≤ a0 * p.shares := by
      calc m * p.r0 ≤ (a0 * p.shares / p.r0) * p.r0 := by
            rw [← hm]; exact Nat.mul_le_mul_right p.r0 (Nat.min_le_left _ _)
        _ ≤ a0 * p.shares := Nat.div_mul_le_self _ _
    have hm1 : m * p.r1 ≤ a1 * p.shares := by
      calc m * p.r1 ≤ (a1 * p.shares / p.r1) * p.r1 := by
            rw [← hm]; exact Nat.mul_le_mul_right p.r1 (Nat.min_le_right _ _)
        _ ≤ a1 * p.shares := Nat.div_mul_le_self _ _
    simp only [addLiq, hs, ↓reduceIte]
    rw [hm]
    constructor
    · show min m (p.shares + m) * (p.r0 + a0) / (p.shares + m) ≤ a0
      rw [Nat.min_eq_left (Nat.le_add_left m p.shares)]
      apply Nat.div_le_of_le_mul
      have e1 : m * (p.r0 + a0) = m * p.r0 + m * a0 := Nat.mul_add m p.r0 a0
      have e2 : (p.shares + m) * a0 = a0 * p.shares + m * a0 := by
        rw [Nat.add_mul, Nat.mul_comm p.shares a0]
      rw [e1, e2]
      exact Nat.add_le_add_right hm0 _
    · show min m (p.shares + m) * (p.r1 + a1) / (p.shares + m) ≤ a1
      rw [Nat.min_eq_left (Nat.le_add_left m p.shares)]
      apply Nat.div_le_of_le_mul
      have e1 : m * (p.r1 + a1) = m * p.r1 + m * a1 := Nat.mul_add m p.r1 a1
      have e2 : (p.shares + m) * a1 = a1 * p.shares + m * a1 := by
        rw [Nat.add_mul, Nat.mul_comm p.shares a1]
      rw [e1, e2]
      exact Nat.add_le_add_right hm1 _
