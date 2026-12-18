import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hs : p.shares = 0
  · have hr := hempty hs
    have hr0 := hr.1
    have hr1 := hr.2
    have key : ∀ m a : Nat, min m m * a / m ≤ a := by
      intro m a
      rw [Nat.min_self]
      by_cases hm : m = 0
      · simp [hm]
      · rw [Nat.mul_div_cancel_left a (Nat.pos_of_ne_zero hm)]
        exact Nat.le_refl a
    simp only [addLiq, removeLiq, hs, hr0, hr1, ↓reduceIte, Nat.zero_add]
    exact ⟨key _ _, key _ _⟩
  · have key : ∀ m a r : Nat, m ≤ a * p.shares / r → m * r ≤ a * p.shares := by
      intro m a r hle
      by_cases hr : r = 0
      · subst hr
        simp at hle
        simp [hle]
      · calc m * r ≤ (a * p.shares / r) * r := Nat.mul_le_mul_right r hle
          _ ≤ a * p.shares := Nat.div_mul_le_self _ _
    have key0 := key (min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) a0 p.r0 (Nat.min_le_left _ _)
    have key1 := key (min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) a1 p.r1 (Nat.min_le_right _ _)
    simp only [addLiq, removeLiq, hs, ↓reduceIte]
    rw [Nat.min_eq_left (Nat.le_add_left _ p.shares)]
    constructor
    · apply Nat.div_le_of_le_mul
      have e1 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * (p.r0 + a0)
          = min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r0
            + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * a0 := Nat.left_distrib _ _ _
      have e2 : a0 * (p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1))
          = a0 * p.shares
            + a0 * min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) := Nat.left_distrib _ _ _
      have eg : (p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) * a0 = a0 * (p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) := Nat.mul_comm _ _
      have ec : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * a0 = a0 * min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) := Nat.mul_comm _ _
      omega
    · apply Nat.div_le_of_le_mul
      have e1 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * (p.r1 + a1)
          = min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r1
            + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * a1 := Nat.left_distrib _ _ _
      have e2 : a1 * (p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1))
          = a1 * p.shares
            + a1 * min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) := Nat.left_distrib _ _ _
      have eg : (p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) * a1 = a1 * (p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) := Nat.mul_comm _ _
      have ec : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * a1 = a1 * min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) := Nat.mul_comm _ _
      omega
