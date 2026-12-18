import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  have payout_le (m r s a : Nat) (h : m * r ≤ a * s) :
      m * (r + a) / (s + m) ≤ a := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm s a]
    exact Nat.add_le_add_right h (m * a)
  by_cases hp : p.shares = 0
  · obtain ⟨h0, h1⟩ := hempty hp
    simp only [addLiq, hp, ite_true, removeLiq, Nat.min_self, h0, h1, Nat.zero_add]
    exact ⟨Nat.div_le_of_le_mul (Nat.le_refl _),
      Nat.div_le_of_le_mul (Nat.le_refl _)⟩
  · let m := min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)
    have hcap : min m (p.shares + m) = m :=
      Nat.min_eq_left (Nat.le_add_left m p.shares)
    have h0 : m * p.r0 ≤ a0 * p.shares :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _))
        (Nat.div_mul_le_self _ _)
    have h1 : m * p.r1 ≤ a1 * p.shares :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right _ _))
        (Nat.div_mul_le_self _ _)
    simp only [addLiq, hp, ite_false, removeLiq]
    change min m (p.shares + m) * (p.r0 + a0) / (p.shares + m) ≤ a0 ∧
      min m (p.shares + m) * (p.r1 + a1) / (p.shares + m) ≤ a1
    rw [hcap]
    exact ⟨payout_le m p.r0 p.shares a0 h0, payout_le m p.r1 p.shares a1 h1⟩
