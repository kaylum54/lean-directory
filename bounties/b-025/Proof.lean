import Poc.Amm

private theorem roundTripSide (a r s m : Nat) (mintBound : m ≤ a * s / r) :
    m * (r + a) / (s + m) ≤ a := by
  have fromOldReserve : m * r ≤ a * s :=
    Nat.le_trans (Nat.mul_le_mul_right r mintBound) (Nat.div_mul_le_self _ _)
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm s a]
  exact Nat.add_le_add_right fromOldReserve _

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases empty : p.shares = 0
  · obtain ⟨r0, r1⟩ := hempty empty
    have hmint : (addLiq p a0 a1).2 ≤ (addLiq p a0 a1).1.shares := by
      simp [addLiq, empty]
    simpa [addLiq, empty, r0, r1] using
      (removeLiq_le_reserves (addLiq p a0 a1).1 (addLiq p a0 a1).2 hmint)
  · let m := min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)
    have hclamp : min m (p.shares + m) = m :=
      Nat.min_eq_left (Nat.le_add_left _ _)
    have h0 : m ≤ a0 * p.shares / p.r0 := Nat.min_le_left _ _
    have h1 : m ≤ a1 * p.shares / p.r1 := Nat.min_le_right _ _
    simp only [addLiq, empty, ite_false, removeLiq]
    change min m (p.shares + m) * (p.r0 + a0) / (p.shares + m) ≤ a0 ∧
      min m (p.shares + m) * (p.r1 + a1) / (p.shares + m) ≤ a1
    rw [hclamp]
    exact ⟨roundTripSide a0 p.r0 p.shares m h0, roundTripSide a1 p.r1 p.shares m h1⟩
