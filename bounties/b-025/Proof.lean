import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hS : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hS
    have hadd : addLiq p a0 a1 =
        ({ p with r0 := p.r0 + a0, r1 := p.r1 + a1, shares := Nat.sqrt (a0 * a1) },
          Nat.sqrt (a0 * a1)) := by
      simp [addLiq, hS]
    rw [hadd]
    constructor
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * (p.r0 + a0)
          / Nat.sqrt (a0 * a1) ≤ a0
      rw [hr0, Nat.zero_add, Nat.min_self]
      apply Nat.div_le_of_le_mul
      exact Nat.le_refl _
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * (p.r1 + a1)
          / Nat.sqrt (a0 * a1) ≤ a1
      rw [hr1, Nat.zero_add, Nat.min_self]
      apply Nat.div_le_of_le_mul
      exact Nat.le_refl _
  · have hadd : addLiq p a0 a1 =
        ({ p with r0 := p.r0 + a0, r1 := p.r1 + a1, shares := p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) },
          min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) := by
      simp [addLiq, hS]
    rw [hadd]
    have key0 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r0
        ≤ a0 * p.shares := by
      have h := Nat.le_trans
        (Nat.mul_le_mul (Nat.min_le_left (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) (Nat.le_refl p.r0))
        (Nat.div_mul_le_self (a0 * p.shares) p.r0)
      exact h
    have key1 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r1
        ≤ a1 * p.shares := by
      have h := Nat.le_trans
        (Nat.mul_le_mul (Nat.min_le_right (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) (Nat.le_refl p.r1))
        (Nat.div_mul_le_self (a1 * p.shares) p.r1)
      exact h
    have hburn : min (min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1))
        (p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1))
        = min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) := by omega
    constructor
    · show min (min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1))
          (p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) * (p.r0 + a0)
          / (p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) ≤ a0
      rw [hburn]
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm p.shares a0]
      omega
    · show min (min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1))
          (p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) * (p.r1 + a1)
          / (p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) ≤ a1
      rw [hburn]
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm p.shares a1]
      omega
