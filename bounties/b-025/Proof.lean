import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases h : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty h
    simp only [addLiq, removeLiq, h, hr0, hr1, ↓reduceIte, Nat.zero_add,
      Nat.min_self]
    constructor
    · apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm]
      exact Nat.le_refl _
    · apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm]
      exact Nat.le_refl _

  · -- Non-empty pool: minted m ≤ a_i * shares / r_i, so m * r_i ≤ a_i * shares.
    generalize hm : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    have hm0 : m * p.r0 ≤ a0 * p.shares := by
      by_cases hr : p.r0 = 0
      · simp [hr]
      · have hle : m ≤ a0 * p.shares / p.r0 := by rw [← hm]; exact Nat.min_le_left _ _
        exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hr)).mp hle
    have hm1 : m * p.r1 ≤ a1 * p.shares := by
      by_cases hr : p.r1 = 0
      · simp [hr]
      · have hle : m ≤ a1 * p.shares / p.r1 := by rw [← hm]; exact Nat.min_le_right _ _
        exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hr)).mp hle
    have hmin : min m (p.shares + m) = m :=
      Nat.min_eq_left (Nat.le_add_left m p.shares)
    simp only [addLiq, removeLiq, h, ↓reduceIte]
    rw [hm, hmin]
    constructor
    · apply Nat.div_le_of_le_mul
      -- m * (p.r0 + a0) ≤ a0 * (p.shares + m)
      have : m * (p.r0 + a0) = m * p.r0 + m * a0 := Nat.mul_add m p.r0 a0
      rw [this, Nat.add_mul]
      have hcomm : m * a0 = a0 * m := Nat.mul_comm m a0
      have hcomm2 : p.shares * a0 = a0 * p.shares := Nat.mul_comm p.shares a0
      omega
    · apply Nat.div_le_of_le_mul
      have : m * (p.r1 + a1) = m * p.r1 + m * a1 := Nat.mul_add m p.r1 a1
      rw [this, Nat.add_mul]
      have hcomm : m * a1 = a1 * m := Nat.mul_comm m a1
      have hcomm2 : p.shares * a1 = a1 * p.shares := Nat.mul_comm p.shares a1
      omega
