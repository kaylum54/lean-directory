import Poc.Amm

open Poc.Amm

private theorem amm_roundtrip_payout_le (s r a m : Nat)
    (hm : m * r ≤ a * s) :
    m * (r + a) / (s + m) ≤ a := by
  apply Nat.div_le_of_le_mul
  calc
    m * (r + a) = m * r + m * a := Nat.mul_add _ _ _
    _ ≤ a * s + a * m := Nat.add_le_add_right hm _
    _ = (s + m) * a := by
      rw [Nat.add_mul, Nat.mul_comm a s, Nat.mul_comm a m]

theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hs : p.shares = 0
  · have hzero := hempty hs
    let q : Pool :=
      { p with
        r0 := p.r0 + a0
        r1 := p.r1 + a1
        shares := Nat.sqrt (a0 * a1) }
    have h := removeLiq_le_reserves q (Nat.sqrt (a0 * a1)) (Nat.le_refl _)
    simpa [q, addLiq, hs, hzero.1, hzero.2] using h
  · have hspos : 0 < p.shares := Nat.pos_of_ne_zero hs
    let m := min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)
    have hm0 : m ≤ a0 * p.shares / p.r0 := by
      exact Nat.min_le_left _ _
    have hm1 : m ≤ a1 * p.shares / p.r1 := by
      exact Nat.min_le_right _ _
    have hprod0 : m * p.r0 ≤ a0 * p.shares := by
      by_cases hr : p.r0 = 0
      · simp [hr]
      · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hr)).mp hm0
    have hprod1 : m * p.r1 ≤ a1 * p.shares := by
      by_cases hr : p.r1 = 0
      · simp [hr]
      · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hr)).mp hm1
    have h0 := amm_roundtrip_payout_le p.shares p.r0 a0 m hprod0
    have h1 := amm_roundtrip_payout_le p.shares p.r1 a1 m hprod1
    have hmin : min m (p.shares + m) = m := by
      exact Nat.min_eq_left (by omega)
    simpa [addLiq, hs, m, removeLiq, hmin] using And.intro h0 h1
