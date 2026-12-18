import Poc.Amm

private theorem div_add_le_of_le_div (r a sh m : Nat) (hm : m ≤ a * sh / r) :
    m * (r + a) / (sh + m) ≤ a := by
  apply Nat.div_le_of_le_mul
  have h1 : m * r ≤ a * sh :=
    Nat.le_trans (Nat.mul_le_mul_right r hm) (Nat.div_mul_le_self (a * sh) r)
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm sh a]
  exact Nat.add_le_add_right h1 (m * a)

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases h0 : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty h0
    simp only [addLiq, h0, ite_true]
    have h := removeLiq_le_reserves
      { p with r0 := p.r0 + a0, r1 := p.r1 + a1, shares := Nat.sqrt (a0 * a1) }
      (Nat.sqrt (a0 * a1)) (Nat.le_refl _)
    simpa [hr0, hr1] using h
  · simp only [addLiq, h0, ite_false, removeLiq]
    let m := min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)
    have hmin : min m (p.shares + m) = m := Nat.min_eq_left (Nat.le_add_left m p.shares)
    change min m (p.shares + m) * (p.r0 + a0) / (p.shares + m) ≤ a0 ∧
      min m (p.shares + m) * (p.r1 + a1) / (p.shares + m) ≤ a1
    rw [hmin]
    exact ⟨div_add_le_of_le_div p.r0 a0 p.shares m (Nat.min_le_left _ _),
           div_add_le_of_le_div p.r1 a1 p.shares m (Nat.min_le_right _ _)⟩
