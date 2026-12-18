import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hS : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hS
    -- First deposit into a truly empty pool: m = sqrt (a0 * a1) shares,
    -- reserves become exactly (a0, a1), burning all m pays back at most a0/a1.
    simp only [addLiq, hS, ite_true, hr0, hr1, Nat.zero_add]
    constructor
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * a0 / Nat.sqrt (a0 * a1) ≤ a0
      rw [Nat.min_self]
      apply Nat.div_le_of_le_mul
      exact Nat.le_refl _
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * a1 / Nat.sqrt (a0 * a1) ≤ a1
      rw [Nat.min_self]
      apply Nat.div_le_of_le_mul
      exact Nat.le_refl _
  · -- Min-proportional branch: m ≤ a0 * S / r0 gives m * r0 ≤ a0 * S
    -- (also when r0 = 0, where the division is 0 and forces m = 0),
    -- hence m * (r0 + a0) ≤ a0 * (S + m), so the payout is at most a0.
    simp only [addLiq, hS, ite_false]
    generalize hm : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    have key : ∀ (a r : Nat), m ≤ a * p.shares / r → m * r ≤ a * p.shares := by
      intro a r hle
      by_cases hr : r = 0
      · simp [hr] at hle ⊢
      · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hr)).mp hle
    have h0 : m * p.r0 ≤ a0 * p.shares := key a0 p.r0 (by rw [← hm]; exact Nat.min_le_left _ _)
    have h1 : m * p.r1 ≤ a1 * p.shares := key a1 p.r1 (by rw [← hm]; exact Nat.min_le_right _ _)
    constructor
    · show min m (p.shares + m) * (p.r0 + a0) / (p.shares + m) ≤ a0
      rw [Nat.min_eq_left (Nat.le_add_left m p.shares)]
      apply Nat.div_le_of_le_mul
      have hexp : m * (p.r0 + a0) = m * p.r0 + a0 * m := by rw [Nat.mul_add, Nat.mul_comm m a0]
      have hexp2 : a0 * (p.shares + m) = a0 * p.shares + a0 * m := Nat.mul_add _ _ _
      have hcomm : (p.shares + m) * a0 = a0 * (p.shares + m) := Nat.mul_comm _ _
      omega
    · show min m (p.shares + m) * (p.r1 + a1) / (p.shares + m) ≤ a1
      rw [Nat.min_eq_left (Nat.le_add_left m p.shares)]
      apply Nat.div_le_of_le_mul
      have hexp : m * (p.r1 + a1) = m * p.r1 + a1 * m := by rw [Nat.mul_add, Nat.mul_comm m a1]
      have hexp2 : a1 * (p.shares + m) = a1 * p.shares + a1 * m := Nat.mul_add _ _ _
      have hcomm : (p.shares + m) * a1 = a1 * (p.shares + m) := Nat.mul_comm _ _
      omega
