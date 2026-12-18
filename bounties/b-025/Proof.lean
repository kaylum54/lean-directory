import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hshares : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hshares
    simp only [addLiq, removeLiq, hshares, ite_true]
    have hmin : min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) = Nat.sqrt (a0 * a1) :=
      Nat.min_self _
    constructor
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * (p.r0 + a0) /
          Nat.sqrt (a0 * a1) ≤ a0
      rw [hmin, hr0]
      simp only [Nat.zero_add]
      rcases Nat.eq_zero_or_pos (Nat.sqrt (a0 * a1)) with hm | hm
      · rw [hm]; simp
      · rw [Nat.mul_div_cancel_left a0 hm]
        exact Nat.le_refl _
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * (p.r1 + a1) /
          Nat.sqrt (a0 * a1) ≤ a1
      rw [hmin, hr1]
      simp only [Nat.zero_add]
      rcases Nat.eq_zero_or_pos (Nat.sqrt (a0 * a1)) with hm | hm
      · rw [hm]; simp
      · rw [Nat.mul_div_cancel_left a1 hm]
        exact Nat.le_refl _
  · simp only [addLiq, removeLiq, hshares, ite_false]
    obtain ⟨m, hm_def⟩ : ∃ m, m = min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) := ⟨_, rfl⟩
    rw [← hm_def]
    have hm_eq : m = min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) := hm_def
    have hm0 : m ≤ a0 * p.shares / p.r0 := hm_eq ▸ Nat.min_le_left _ _
    have hm1 : m ≤ a1 * p.shares / p.r1 := hm_eq ▸ Nat.min_le_right _ _
    have key0 : m * p.r0 ≤ a0 * p.shares := by
      rcases Nat.eq_zero_or_pos p.r0 with hr | hr
      · rw [hr]; simp
      · exact (Nat.le_div_iff_mul_le hr).mp hm0
    have key1 : m * p.r1 ≤ a1 * p.shares := by
      rcases Nat.eq_zero_or_pos p.r1 with hr | hr
      · rw [hr]; simp
      · exact (Nat.le_div_iff_mul_le hr).mp hm1
    have hmin : min m (p.shares + m) = m :=
      Nat.min_eq_left (Nat.le_add_left m p.shares)
    constructor
    · show min m (p.shares + m) * (p.r0 + a0) / (p.shares + m) ≤ a0
      rw [hmin]
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm p.shares a0]
      omega
    · show min m (p.shares + m) * (p.r1 + a1) / (p.shares + m) ≤ a1
      rw [hmin]
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm p.shares a1]
      omega
