import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hs : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hs
    have hadd : addLiq p a0 a1 =
        ({ p with r0 := a0, r1 := a1, shares := Nat.sqrt (a0 * a1) },
          Nat.sqrt (a0 * a1)) := by
      simp [addLiq, hs, hr0, hr1]
    rw [hadd]
    constructor
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * a0 /
          Nat.sqrt (a0 * a1) ≤ a0
      rw [Nat.min_self]
      apply Nat.div_le_of_le_mul
      exact Nat.le_refl _
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * a1 /
          Nat.sqrt (a0 * a1) ≤ a1
      rw [Nat.min_self]
      apply Nat.div_le_of_le_mul
      exact Nat.le_refl _
  · generalize hm : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    have hadd : addLiq p a0 a1 =
        ({ p with r0 := p.r0 + a0, r1 := p.r1 + a1, shares := p.shares + m }, m) := by
      simp [addLiq, hs, hm]
    rw [hadd]
    have hmin : min m (p.shares + m) = m :=
      Nat.min_eq_left (Nat.le_add_left m p.shares)
    have hm0 : m * p.r0 ≤ a0 * p.shares := by
      by_cases hr0 : p.r0 = 0
      · have hmz : m = 0 := by rw [← hm]; simp [hr0]
        simp [hmz]
      · calc m * p.r0 ≤ (a0 * p.shares / p.r0) * p.r0 :=
            Nat.mul_le_mul_right p.r0 (hm ▸ Nat.min_le_left _ _)
          _ ≤ a0 * p.shares := Nat.div_mul_le_self _ _
    have hm1 : m * p.r1 ≤ a1 * p.shares := by
      by_cases hr1 : p.r1 = 0
      · have hmz : m = 0 := by rw [← hm]; simp [hr1]
        simp [hmz]
      · calc m * p.r1 ≤ (a1 * p.shares / p.r1) * p.r1 :=
            Nat.mul_le_mul_right p.r1 (hm ▸ Nat.min_le_right _ _)
          _ ≤ a1 * p.shares := Nat.div_mul_le_self _ _
    constructor
    · show min m (p.shares + m) * (p.r0 + a0) / (p.shares + m) ≤ a0
      rw [hmin]
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul]
      rw [Nat.mul_comm a0 p.shares] at hm0
      omega
    · show min m (p.shares + m) * (p.r1 + a1) / (p.shares + m) ≤ a1
      rw [hmin]
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul]
      rw [Nat.mul_comm a1 p.shares] at hm1
      omega
