import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  have removeLiq_fst_le : ∀ (q : Pool) (m target : Nat), m ≤ q.shares →
      m * q.r0 ≤ q.shares * target → (removeLiq q m).2.1 ≤ target := by
    intro q m target hm h
    show min m q.shares * q.r0 / q.shares ≤ target
    rw [Nat.min_eq_left hm]
    exact Nat.div_le_of_le_mul h
  have removeLiq_snd_le : ∀ (q : Pool) (m target : Nat), m ≤ q.shares →
      m * q.r1 ≤ q.shares * target → (removeLiq q m).2.2 ≤ target := by
    intro q m target hm h
    show min m q.shares * q.r1 / q.shares ≤ target
    rw [Nat.min_eq_left hm]
    exact Nat.div_le_of_le_mul h
  by_cases hs : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hs
    refine ⟨removeLiq_fst_le _ _ _ ?_ ?_, removeLiq_snd_le _ _ _ ?_ ?_⟩
    · simp only [addLiq, hs, ite_true]
      exact Nat.le_refl _
    · simp only [addLiq, hs, ite_true, hr0, Nat.zero_add]
      exact Nat.le_of_eq rfl
    · simp only [addLiq, hs, ite_true]
      exact Nat.le_refl _
    · simp only [addLiq, hs, ite_true, hr1, Nat.zero_add]
      exact Nat.le_of_eq rfl
  · refine ⟨removeLiq_fst_le _ _ _ ?_ ?_, removeLiq_snd_le _ _ _ ?_ ?_⟩
    · simp only [addLiq, hs, ite_false]
      exact Nat.le_add_left _ _
    · simp only [addLiq, hs, ite_false]
      have hm0 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) ≤ a0 * p.shares / p.r0 :=
        Nat.min_le_left _ _
      have h0 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r0 ≤ p.shares * a0 := by
        calc min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r0
            ≤ (a0 * p.shares / p.r0) * p.r0 := Nat.mul_le_mul_right p.r0 hm0
          _ ≤ a0 * p.shares := Nat.div_mul_le_self _ _
          _ = p.shares * a0 := Nat.mul_comm _ _
      rw [Nat.mul_add, Nat.add_mul]
      omega
    · simp only [addLiq, hs, ite_false]
      exact Nat.le_add_left _ _
    · simp only [addLiq, hs, ite_false]
      have hm1 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) ≤ a1 * p.shares / p.r1 :=
        Nat.min_le_right _ _
      have h1 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r1 ≤ p.shares * a1 := by
        calc min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r1
            ≤ (a1 * p.shares / p.r1) * p.r1 := Nat.mul_le_mul_right p.r1 hm1
          _ ≤ a1 * p.shares := Nat.div_mul_le_self _ _
          _ = p.shares * a1 := Nat.mul_comm _ _
      rw [Nat.mul_add, Nat.add_mul]
      omega
