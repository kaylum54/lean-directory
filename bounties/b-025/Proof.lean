import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hs : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hs
    have gen : ∀ (m a : Nat), min m m * a / m ≤ a := by
      intro m a
      apply Nat.div_le_of_le_mul
      exact Nat.mul_le_mul (Nat.min_le_left m m) (Nat.le_refl a)
    simp only [addLiq, removeLiq, hs, hr0, hr1, ↓reduceIte, Nat.zero_add]
    exact ⟨gen _ a0, gen _ a1⟩
  · generalize hm : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    have hm0 : m ≤ a0 * p.shares / p.r0 := hm ▸ Nat.min_le_left _ _
    have hm1 : m ≤ a1 * p.shares / p.r1 := hm ▸ Nat.min_le_right _ _
    have key0 : m * p.r0 ≤ p.shares * a0 := by
      calc m * p.r0 ≤ (a0 * p.shares / p.r0) * p.r0 :=
            Nat.mul_le_mul_right p.r0 hm0
        _ ≤ a0 * p.shares := Nat.div_mul_le_self _ _
        _ = p.shares * a0 := Nat.mul_comm _ _
    have key1 : m * p.r1 ≤ p.shares * a1 := by
      calc m * p.r1 ≤ (a1 * p.shares / p.r1) * p.r1 :=
            Nat.mul_le_mul_right p.r1 hm1
        _ ≤ a1 * p.shares := Nat.div_mul_le_self _ _
        _ = p.shares * a1 := Nat.mul_comm _ _
    have gen : ∀ (R a : Nat), m * R ≤ (p.shares + m) * a →
        min m (p.shares + m) * R / (p.shares + m) ≤ a := by
      intro R a h
      apply Nat.div_le_of_le_mul
      exact Nat.le_trans (Nat.mul_le_mul (Nat.min_le_left m (p.shares + m))
        (Nat.le_refl R)) h
    simp only [addLiq, removeLiq, hs, ↓reduceIte, hm]
    constructor
    · apply gen
      have e1 : m * (p.r0 + a0) = m * p.r0 + m * a0 := Nat.mul_add m p.r0 a0
      have e2 : (p.shares + m) * a0 = p.shares * a0 + m * a0 :=
        Nat.add_mul p.shares m a0
      omega
    · apply gen
      have e1 : m * (p.r1 + a1) = m * p.r1 + m * a1 := Nat.mul_add m p.r1 a1
      have e2 : (p.shares + m) * a1 = p.shares * a1 + m * a1 :=
        Nat.add_mul p.shares m a1
      omega
