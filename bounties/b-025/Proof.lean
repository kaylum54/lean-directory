import Poc.Amm

open Poc.Amm in

theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hs : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hs
    have key : ∀ m x : Nat, m * x / m ≤ x :=
      fun m x => Nat.div_le_of_le_mul (Nat.le_refl _)
    have hgoal :
        (removeLiq
          { r0 := p.r0 + a0, r1 := p.r1 + a1,
            shares := Nat.sqrt (a0 * a1), feeBps := p.feeBps }
          (Nat.sqrt (a0 * a1))).2.1 ≤ a0 ∧
        (removeLiq
          { r0 := p.r0 + a0, r1 := p.r1 + a1,
            shares := Nat.sqrt (a0 * a1), feeBps := p.feeBps }
          (Nat.sqrt (a0 * a1))).2.2 ≤ a1 := by
      constructor
      · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * (p.r0 + a0) /
            Nat.sqrt (a0 * a1) ≤ a0
        have hmin : min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) =
            Nat.sqrt (a0 * a1) := by omega
        rw [hmin, hr0, Nat.zero_add]
        exact key _ _
      · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * (p.r1 + a1) /
            Nat.sqrt (a0 * a1) ≤ a1
        have hmin : min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) =
            Nat.sqrt (a0 * a1) := by omega
        rw [hmin, hr1, Nat.zero_add]
        exact key _ _
    unfold addLiq
    rw [if_pos hs]
    exact hgoal
  · obtain ⟨m, hm⟩ : ∃ m, m = min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) :=
      ⟨_, rfl⟩
    have hm0 : m ≤ a0 * p.shares / p.r0 := by
      rw [hm]
      exact Nat.min_le_left _ _
    have hm1 : m ≤ a1 * p.shares / p.r1 := by
      rw [hm]
      exact Nat.min_le_right _ _
    have h0 : m * p.r0 ≤ a0 * p.shares :=
      Nat.le_trans (Nat.mul_le_mul_right p.r0 hm0) (Nat.div_mul_le_self _ _)
    have h1 : m * p.r1 ≤ a1 * p.shares :=
      Nat.le_trans (Nat.mul_le_mul_right p.r1 hm1) (Nat.div_mul_le_self _ _)
    have key0 : m * (p.r0 + a0) / (p.shares + m) ≤ a0 := by
      apply Nat.div_le_of_le_mul
      calc m * (p.r0 + a0) = m * p.r0 + m * a0 := Nat.left_distrib m p.r0 a0
        _ ≤ a0 * p.shares + m * a0 := Nat.add_le_add_right h0 _
        _ = (p.shares + m) * a0 := by
            rw [Nat.right_distrib, Nat.mul_comm a0 p.shares]
    have key1 : m * (p.r1 + a1) / (p.shares + m) ≤ a1 := by
      apply Nat.div_le_of_le_mul
      calc m * (p.r1 + a1) = m * p.r1 + m * a1 := Nat.left_distrib m p.r1 a1
        _ ≤ a1 * p.shares + m * a1 := Nat.add_le_add_right h1 _
        _ = (p.shares + m) * a1 := by
            rw [Nat.right_distrib, Nat.mul_comm a1 p.shares]
    have hmin : min m (p.shares + m) = m := by omega
    have hgoal :
        (removeLiq
          { r0 := p.r0 + a0, r1 := p.r1 + a1,
            shares := p.shares + m, feeBps := p.feeBps } m).2.1 ≤ a0 ∧
        (removeLiq
          { r0 := p.r0 + a0, r1 := p.r1 + a1,
            shares := p.shares + m, feeBps := p.feeBps } m).2.2 ≤ a1 := by
      constructor
      · show min m (p.shares + m) * (p.r0 + a0) / (p.shares + m) ≤ a0
        rw [hmin]
        exact key0
      · show min m (p.shares + m) * (p.r1 + a1) / (p.shares + m) ≤ a1
        rw [hmin]
        exact key1
    unfold addLiq
    rw [if_neg hs, ← hm]
    exact hgoal
