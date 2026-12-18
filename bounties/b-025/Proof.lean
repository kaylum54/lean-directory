import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hS : p.shares = 0
  · -- First deposit: hempty gives r0 = r1 = 0, so the new pool holds exactly
    -- a0 / a1 with m = Nat.sqrt (a0 * a1) shares; removing all m shares pays
    -- m * a0 / m ≤ a0 by Nat.div_le_of_le_mul (also correct when m = 0).
    obtain ⟨hr0, hr1⟩ := hempty hS
    have hadd : addLiq p a0 a1 =
        ({ p with r0 := a0, r1 := a1, shares := Nat.sqrt (a0 * a1) },
          Nat.sqrt (a0 * a1)) := by
      simp [addLiq, hS, hr0, hr1]
    rw [hadd]
    constructor
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * a0 /
          Nat.sqrt (a0 * a1) ≤ a0
      apply Nat.div_le_of_le_mul
      simp [Nat.mul_comm]
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * a1 /
          Nat.sqrt (a0 * a1) ≤ a1
      apply Nat.div_le_of_le_mul
      simp [Nat.mul_comm]
  · -- Later deposit: m = min (a0 * S / r0) (a1 * S / r1), new shares S + m.
    -- Key step: m ≤ a0 * S / r0 gives m * r0 ≤ a0 * S (Nat.div_mul_le_self),
    -- hence m * (r0 + a0) ≤ a0 * (S + m), i.e. the payout
    -- m * (r0 + a0) / (S + m) ≤ a0. Same for token1.
    generalize hm : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    have hadd : addLiq p a0 a1 =
        ({ p with r0 := p.r0 + a0, r1 := p.r1 + a1, shares := p.shares + m }, m) := by
      simp [addLiq, hS, ← hm]
    rw [hadd]
    have hmin : min m (p.shares + m) = m := Nat.min_eq_left (by omega)
    have hle0 : m ≤ a0 * p.shares / p.r0 := by
      rw [← hm]; exact Nat.min_le_left _ _
    have hle1 : m ≤ a1 * p.shares / p.r1 := by
      rw [← hm]; exact Nat.min_le_right _ _
    have key0 : m * p.r0 ≤ a0 * p.shares :=
      Nat.le_trans (Nat.mul_le_mul hle0 (Nat.le_refl p.r0))
        (Nat.div_mul_le_self _ _)
    have key1 : m * p.r1 ≤ a1 * p.shares :=
      Nat.le_trans (Nat.mul_le_mul hle1 (Nat.le_refl p.r1))
        (Nat.div_mul_le_self _ _)
    constructor
    · show min m (p.shares + m) * (p.r0 + a0) / (p.shares + m) ≤ a0
      rw [hmin]
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.mul_comm (p.shares + m) a0, Nat.mul_add]
      have hcomm : m * a0 = a0 * m := Nat.mul_comm _ _
      omega
    · show min m (p.shares + m) * (p.r1 + a1) / (p.shares + m) ≤ a1
      rw [hmin]
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.mul_comm (p.shares + m) a1, Nat.mul_add]
      have hcomm : m * a1 = a1 * m := Nat.mul_comm _ _
      omega
