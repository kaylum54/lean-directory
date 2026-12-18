import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  -- Key bound: minted shares priced against a reserve never exceed the
  -- proportional claim, m * r ≤ a * S whenever m ≤ a * S / r.
  have key : ∀ m a S r : Nat, m ≤ a * S / r → m * r ≤ a * S := by
    intro m a S r hm
    cases r with
    | zero => simp
    | succ r =>
      calc m * (r + 1) ≤ (a * S / (r + 1)) * (r + 1) :=
            Nat.mul_le_mul_right _ hm
        _ ≤ a * S := Nat.div_mul_le_self _ _
  by_cases hp : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hp
    have hadd : addLiq p a0 a1 =
        ({ p with r0 := a0, r1 := a1, shares := Nat.sqrt (a0 * a1) },
          Nat.sqrt (a0 * a1)) := by
      simp [addLiq, hp, hr0, hr1]
    rw [hadd]
    constructor
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * a0 /
          Nat.sqrt (a0 * a1) ≤ a0
      rw [Nat.min_self]
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm]
      exact Nat.le_refl _
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * a1 /
          Nat.sqrt (a0 * a1) ≤ a1
      rw [Nat.min_self]
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm]
      exact Nat.le_refl _
  · generalize hm : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    have hadd : addLiq p a0 a1 =
        ({ p with r0 := p.r0 + a0, r1 := p.r1 + a1, shares := p.shares + m }, m) := by
      simp [addLiq, hp, hm]
    have h0 : m * p.r0 ≤ a0 * p.shares :=
      key m a0 p.shares p.r0 (by rw [← hm]; exact Nat.min_le_left _ _)
    have h1 : m * p.r1 ≤ a1 * p.shares :=
      key m a1 p.shares p.r1 (by rw [← hm]; exact Nat.min_le_right _ _)
    rw [hadd]
    have hmin : min m (p.shares + m) = m := by omega
    constructor
    · show min m (p.shares + m) * (p.r0 + a0) / (p.shares + m) ≤ a0
      rw [hmin]
      apply Nat.div_le_of_le_mul
      have hcomm : m * a0 = a0 * m := Nat.mul_comm _ _
      have hcomm2 : p.shares * a0 = a0 * p.shares := Nat.mul_comm _ _
      rw [Nat.mul_add, Nat.add_mul]
      omega
    · show min m (p.shares + m) * (p.r1 + a1) / (p.shares + m) ≤ a1
      rw [hmin]
      apply Nat.div_le_of_le_mul
      have hcomm : m * a1 = a1 * m := Nat.mul_comm _ _
      have hcomm2 : p.shares * a1 = a1 * p.shares := Nat.mul_comm _ _
      rw [Nat.mul_add, Nat.add_mul]
      omega
