import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases h0 : p.shares = 0
  · have ⟨hr0, hr1⟩ := hempty h0
    simp only [addLiq, removeLiq, h0, ↓reduceIte]
    rw [hr0, hr1, Nat.zero_add, Nat.zero_add]
    exact ⟨Nat.div_le_of_le_mul (Nat.mul_le_mul_right a0 (Nat.min_le_left _ _)),
      Nat.div_le_of_le_mul (Nat.mul_le_mul_right a1 (Nat.min_le_left _ _))⟩
  · simp only [addLiq, removeLiq, h0, ↓reduceIte]
    have hbound : ∀ (m x r : Nat), m ≤ x * p.shares / r →
        min m (p.shares + m) * (r + x) / (p.shares + m) ≤ x := by
      intro m x r hm
      refine Nat.div_le_of_le_mul ?_
      have hs : min m (p.shares + m) ≤ m := Nat.min_le_left m (p.shares + m)
      have h1 : m * r ≤ x * p.shares := by
        calc
          m * r = r * m := Nat.mul_comm m r
          _ ≤ r * (x * p.shares / r) := Nat.mul_le_mul_left r hm
          _ ≤ x * p.shares := Nat.mul_div_le (x * p.shares) r
      calc
        min m (p.shares + m) * (r + x)
          ≤ m * (r + x) := Nat.mul_le_mul_right (r + x) hs
        _ = m * r + m * x := Nat.mul_add m r x
        _ ≤ x * p.shares + m * x := Nat.add_le_add_right h1 (m * x)
        _ = x * p.shares + x * m := by rw [Nat.mul_comm m x]
        _ = x * (p.shares + m) := (Nat.mul_add x p.shares m).symm
        _ = (p.shares + m) * x := Nat.mul_comm x (p.shares + m)
    let m := min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)
    exact ⟨hbound m a0 p.r0 (Nat.min_le_left (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)),
      hbound m a1 p.r1 (Nat.min_le_right (a0 * p.shares / p.r0) (a1 * p.shares / p.r1))⟩
