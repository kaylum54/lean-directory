import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hsh : p.shares = 0
  · have hp0 := (hempty hsh).1
    have hp1 := (hempty hsh).2
    simp [addLiq, removeLiq, hsh, hp0, hp1]
    constructor
    · exact Nat.div_le_of_le_mul (Nat.le_refl _)
    · exact Nat.div_le_of_le_mul (Nat.le_refl _)
  · simp [addLiq, removeLiq, hsh]
    generalize hm : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    constructor
    · apply Nat.div_le_of_le_mul
      have hdiv : m ≤ a0 * p.shares / p.r0 := by
        rw [← hm]
        exact Nat.min_le_left _ _
      by_cases hr0 : p.r0 = 0
      · have hm0 : m = 0 := by
          rw [← hm, hr0]
          simp
        simp [hm0]
      · have hpos : 0 < p.r0 := Nat.pos_of_ne_zero hr0
        have hmul : m * p.r0 ≤ a0 * p.shares :=
          (Nat.le_div_iff_mul_le hpos).mp hdiv
        calc
          m * (p.r0 + a0) = m * p.r0 + m * a0 := Nat.mul_add _ _ _
          _ ≤ a0 * p.shares + a0 * m := by
            exact Nat.add_le_add hmul (Nat.le_of_eq (Nat.mul_comm m a0))
          _ = a0 * (p.shares + m) := by rw [Nat.mul_add]
          _ = (p.shares + m) * a0 := Nat.mul_comm _ _
    · apply Nat.div_le_of_le_mul
      have hdiv : m ≤ a1 * p.shares / p.r1 := by
        rw [← hm]
        exact Nat.min_le_right _ _
      by_cases hr1 : p.r1 = 0
      · have hm0 : m = 0 := by
          rw [← hm, hr1]
          simp
        simp [hm0]
      · have hpos : 0 < p.r1 := Nat.pos_of_ne_zero hr1
        have hmul : m * p.r1 ≤ a1 * p.shares :=
          (Nat.le_div_iff_mul_le hpos).mp hdiv
        calc
          m * (p.r1 + a1) = m * p.r1 + m * a1 := Nat.mul_add _ _ _
          _ ≤ a1 * p.shares + a1 * m := by
            exact Nat.add_le_add hmul (Nat.le_of_eq (Nat.mul_comm m a1))
          _ = a1 * (p.shares + m) := by rw [Nat.mul_add]
          _ = (p.shares + m) * a1 := Nat.mul_comm _ _
