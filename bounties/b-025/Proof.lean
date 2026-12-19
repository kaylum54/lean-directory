import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases h : p.shares = 0
  · -- Empty pool: reserves are zero, minted shares are Nat.sqrt (a0 * a1),
    -- and burning them pays back at most the deposit.
    obtain ⟨hr0, hr1⟩ := hempty h
    simp only [addLiq, removeLiq, h, hr0, hr1, ↓reduceIte, Nat.zero_add,
      Nat.min_self]
    constructor
    · apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm]
      exact Nat.le_refl _
    · apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm]
      exact Nat.le_refl _
  · -- Non-empty pool: minted shares are min-proportional, so for each token
    -- m * reserve ≤ deposit * shares, which bounds the roundtrip payout.
    have hm0 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)
        ≤ a0 * p.shares / p.r0 := Nat.min_le_left _ _
    have hm1 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)
        ≤ a1 * p.shares / p.r1 := Nat.min_le_right _ _
    have key0 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r0
        ≤ a0 * p.shares := by
      calc min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r0
          ≤ (a0 * p.shares / p.r0) * p.r0 := Nat.mul_le_mul_right p.r0 hm0
        _ ≤ a0 * p.shares := Nat.div_mul_le_self _ _
    have key1 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r1
        ≤ a1 * p.shares := by
      calc min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r1
          ≤ (a1 * p.shares / p.r1) * p.r1 := Nat.mul_le_mul_right p.r1 hm1
        _ ≤ a1 * p.shares := Nat.div_mul_le_self _ _
    simp only [addLiq, removeLiq, h, ↓reduceIte,
      Nat.min_eq_left (Nat.le_add_left _ p.shares)]
    constructor
    · apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm p.shares a0]
      omega
    · apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm p.shares a1]
      omega
