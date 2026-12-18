import Poc.Amm

namespace Poc.Amm

/-- Division is a lower bound for its dividend in the weak form needed below:
if `m ≤ x / r`, then `m * r ≤ x` (including the `r = 0` case). -/
private theorem mul_le_of_le_div {m x r : Nat} (h : m ≤ x / r) : m * r ≤ x := by
  by_cases hr : r = 0
  · subst r
    simp at h
    subst m
    simp
  · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hr)).mp h

/-- Dividing `m * x` by `m` never exceeds `x`, including when `m = 0`. -/
private theorem self_mul_div_le (m x : Nat) : m * x / m ≤ x := by
  apply Nat.div_le_of_le_mul
  exact Nat.le_refl (m * x)

end Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hS : p.shares = 0
  · have hz := hempty hS
    rcases hz with ⟨hr0, hr1⟩
    constructor <;> simp [addLiq, removeLiq, hS, hr0, hr1, self_mul_div_le]
  · unfold addLiq removeLiq
    rw [ite_eq_right hS]
    dsimp only
    let m := min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)
    change min m (p.shares + m) * (p.r0 + a0) / (p.shares + m) ≤ a0 ∧
      min m (p.shares + m) * (p.r1 + a1) / (p.shares + m) ≤ a1
    have hm0 : m ≤ a0 * p.shares / p.r0 := Nat.min_le_left _ _
    have hm1 : m ≤ a1 * p.shares / p.r1 := Nat.min_le_right _ _
    have hmr0 : m * p.r0 ≤ a0 * p.shares := mul_le_of_le_div hm0
    have hmr1 : m * p.r1 ≤ a1 * p.shares := mul_le_of_le_div hm1
    have h0 : m * (p.r0 + a0) ≤ (p.shares + m) * a0 := by
      calc
        m * (p.r0 + a0) = m * p.r0 + m * a0 := Nat.mul_add _ _ _
        _ ≤ a0 * p.shares + m * a0 := Nat.add_le_add_right hmr0 _
        _ = a0 * p.shares + a0 * m := by rw [Nat.mul_comm m a0]
        _ = a0 * (p.shares + m) := (Nat.mul_add _ _ _).symm
        _ = (p.shares + m) * a0 := Nat.mul_comm a0 (p.shares + m)
    have h1 : m * (p.r1 + a1) ≤ (p.shares + m) * a1 := by
      calc
        m * (p.r1 + a1) = m * p.r1 + m * a1 := Nat.mul_add _ _ _
        _ ≤ a1 * p.shares + m * a1 := Nat.add_le_add_right hmr1 _
        _ = a1 * p.shares + a1 * m := by rw [Nat.mul_comm m a1]
        _ = a1 * (p.shares + m) := (Nat.mul_add _ _ _).symm
        _ = (p.shares + m) * a1 := Nat.mul_comm a1 (p.shares + m)
    rw [Nat.min_eq_left (Nat.le_add_left m p.shares)]
    constructor
    · exact Nat.div_le_of_le_mul h0
    · exact Nat.div_le_of_le_mul h1
