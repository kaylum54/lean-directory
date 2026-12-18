import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hs : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hs
    -- First deposit: reserves become exactly (a0, a1), shares = sqrt (a0*a1),
    -- and burning all minted shares pays back at most the deposit.
    have hadd : addLiq p a0 a1 =
        ({ p with r0 := a0, r1 := a1, shares := Nat.sqrt (a0 * a1) },
          Nat.sqrt (a0 * a1)) := by
      simp [addLiq, hs, hr0, hr1]
    rw [hadd]
    constructor
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * a0 /
          Nat.sqrt (a0 * a1) ≤ a0
      rw [Nat.min_self]
      exact Nat.div_le_of_le_mul (Nat.mul_le_mul_left _ (Nat.le_refl _))
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * a1 /
          Nat.sqrt (a0 * a1) ≤ a1
      rw [Nat.min_self]
      exact Nat.div_le_of_le_mul (Nat.mul_le_mul_left _ (Nat.le_refl _))
  · -- Later deposit: m = min (a0 * p.shares / r0) (a1 * p.shares / r1), so m * r0 ≤ a0 * p.shares
    -- and m * r1 ≤ a1 * p.shares; burning m of p.shares + m shares then pays ≤ (a0, a1).
    generalize hm : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    have hadd : addLiq p a0 a1 =
        ({ p with r0 := p.r0 + a0, r1 := p.r1 + a1, shares := p.shares + m }, m) := by
      simp [addLiq, hs, hm]
    have hmin : min m (p.shares + m) = m := Nat.min_eq_left (Nat.le_add_left m p.shares)
    have key0 : m * p.r0 ≤ a0 * p.shares := by
      rcases Nat.eq_zero_or_pos p.r0 with hr0 | hr0
      · rw [hr0, Nat.mul_zero]; exact Nat.zero_le _
      · calc m * p.r0 ≤ (a0 * p.shares / p.r0) * p.r0 :=
              Nat.mul_le_mul_right p.r0 (hm ▸ Nat.min_le_left _ _)
          _ ≤ a0 * p.shares := Nat.div_mul_le_self _ _
    have key1 : m * p.r1 ≤ a1 * p.shares := by
      rcases Nat.eq_zero_or_pos p.r1 with hr1 | hr1
      · rw [hr1, Nat.mul_zero]; exact Nat.zero_le _
      · calc m * p.r1 ≤ (a1 * p.shares / p.r1) * p.r1 :=
              Nat.mul_le_mul_right p.r1 (hm ▸ Nat.min_le_right _ _)
          _ ≤ a1 * p.shares := Nat.div_mul_le_self _ _
    rw [hadd]
    constructor
    · show min m (p.shares + m) * (p.r0 + a0) / (p.shares + m) ≤ a0
      rw [hmin]
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm p.shares a0]
      exact Nat.add_le_add_right key0 _
    · show min m (p.shares + m) * (p.r1 + a1) / (p.shares + m) ≤ a1
      rw [hmin]
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm p.shares a1]
      exact Nat.add_le_add_right key1 _
