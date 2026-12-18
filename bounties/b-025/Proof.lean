import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hsh : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hsh
    simp only [addLiq, removeLiq, hsh, ite_true, hr0, hr1, Nat.zero_add, Nat.min_self]
    exact ⟨Nat.div_le_of_le_mul (Nat.le_refl _), Nat.div_le_of_le_mul (Nat.le_refl _)⟩
  · simp only [addLiq, removeLiq, hsh, ite_false]
    let m := min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)
    change min m (p.shares + m) * (p.r0 + a0) / (p.shares + m) ≤ a0 ∧
      min m (p.shares + m) * (p.r1 + a1) / (p.shares + m) ≤ a1
    have hmin : min m (p.shares + m) = m := Nat.min_eq_left (Nat.le_add_left m p.shares)
    rw [hmin]
    constructor
    · apply Nat.div_le_of_le_mul
      have hm0 : m * p.r0 ≤ a0 * p.shares :=
        Nat.le_trans (Nat.mul_le_mul_right p.r0 (Nat.min_le_left _ _))
          (Nat.div_mul_le_self (a0 * p.shares) p.r0)
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm p.shares a0]
      exact Nat.add_le_add_right hm0 (m * a0)
    · apply Nat.div_le_of_le_mul
      have hm1 : m * p.r1 ≤ a1 * p.shares :=
        Nat.le_trans (Nat.mul_le_mul_right p.r1 (Nat.min_le_right _ _))
          (Nat.div_mul_le_self (a1 * p.shares) p.r1)
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm p.shares a1]
      exact Nat.add_le_add_right hm1 (m * a1)
