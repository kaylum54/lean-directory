import AmmMath.TickMath

namespace AmmMath.TickMath

-- The state after i low bits has a lower bound lo and a minimum downward
-- gap d when the residue modulo 2^i increases. Each factor splits this
-- ordering into two blocks. The next gap must cover both and their seam.
private def gapBound (i lo d : Nat) : List (Nat × Nat) → Nat
  | [] => if i = 19 then d else 0
  | (j,c) :: rest =>
    if j = i ∧ c ≤ lo then
      gapBound (i+1) (mulShift lo c) (min d (min (mulShift d c) (lo-c))) rest
    else 0

private theorem residue (x i : Nat) :
    x % 2^(i+1) = x % 2^i + (if x.testBit i then 2^i else 0) := by
  rw [Nat.pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : x / 2^i % 2 = 1
  · simp [h]
  · have hz : x / 2^i % 2 = 0 := by omega
    simp [hz]

private theorem scaled_gap {r s d : Nat} (c : Nat) (h : s + d ≤ r) :
    mulShift s c + mulShift d c ≤ mulShift r c := by
  unfold mulShift
  apply (Nat.le_div_iff_mul_le (by decide : 0 < Q64)).2
  rw [Nat.add_mul]
  have hh := Nat.mul_le_mul_right c h
  rw [Nat.add_mul] at hh
  exact Nat.le_trans (Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)) hh

private theorem advance (a b i lo d r s : Nat) (fs : List (Nat × Nat))
    (ha : lo ≤ r) (ha' : r ≤ Q64) (hb : lo ≤ s) (hb' : s ≤ Q64)
    (hgap : a % 2^i < b % 2^i → s + d ≤ r)
    (hord : a % 2^19 < b % 2^19)
    (hpos : 0 < gapBound i lo d fs) :
    applyBits b fs s < applyBits a fs r := by
  induction fs generalizing i lo d r s with
  | nil =>
    simp only [gapBound] at hpos
    split at hpos
    · subst i
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hpos) (hgap hord)
    · omega
  | cons p rest ih =>
    obtain ⟨j,c⟩ := p
    simp only [gapBound] at hpos
    split at hpos
    · rename_i hc
      obtain ⟨rfl,hcl⟩ := hc
      have hcq := Nat.le_trans hcl (Nat.le_trans ha ha')
      have bounds : ∀ x, lo ≤ x → x ≤ Q64 →
          mulShift lo c ≤ mulShift x c ∧ mulShift x c ≤ c := by
        intro x hx hx'
        constructor
        · exact Nat.div_le_div_right (Nat.mul_le_mul_right c hx)
        · unfold mulShift
          exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right c hx')
      have hll := Nat.le_trans (bounds lo (Nat.le_refl _) (by omega)).2 hcl
      obtain ⟨hr,hr'⟩ := bounds r ha ha'
      obtain ⟨hs,hs'⟩ := bounds s hb hb'
      simp only [applyBits]
      refine ih (j+1) _ _ _ _ ?_ ?_ ?_ ?_ ?_ hpos
      · split <;> omega
      · split <;> omega
      · split <;> omega
      · split <;> omega
      · rw [residue a, residue b]
        have hbmod := Nat.mod_lt b (Nat.pow_pos (n:=j) (by decide : 0 < 2))
        cases hA : a.testBit j <;> cases hB : b.testBit j <;>
          simp only [Bool.false_eq_true, ite_false, ite_true] <;> intro h
        · have := hgap (by omega)
          omega
        · omega
        · omega
        · have := scaled_gap c (hgap (by omega))
          omega
    · omega

private theorem ratio_drop (a b : Nat) (hab : a < b) (hmax : b < 2^19) :
    ratioAtAbsTick b < ratioAtAbsTick a := by
  have cert : 0 < gapBound 1 BIT0_FACTOR (Q64 - BIT0_FACTOR) FACTORS := by decide +kernel
  have hf : BIT0_FACTOR ≤ Q64 := by decide
  have hord : a % 2^19 < b % 2^19 := by
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hab hmax), Nat.mod_eq_of_lt hmax]
    exact hab
  unfold ratioAtAbsTick
  refine advance a b 1 _ _ _ _ FACTORS ?_ ?_ ?_ ?_ ?_ hord cert
  · split <;> omega
  · split <;> omega
  · split <;> omega
  · split <;> omega
  · simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one,
      decide_eq_true_eq, Nat.pow_one]
    split <;> split <;> omega

-- For denominators at most Q64 the quotient is at least Q64 - 1.
-- This covers the smaller denominator, so inversion gains at least one.
private theorem invert_gap {x y : Nat} (hx : 0 < x) (h : x < y) (hy : y ≤ Q64) :
    U128_MAX / y < U128_MAX / x := by
  have hq : Q64 - 1 ≤ U128_MAX / y := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < y)).2
    exact Nat.le_trans (Nat.mul_le_mul_left _ hy) (by decide)
  apply (Nat.le_div_iff_mul_le hx).2
  have hmul := Nat.mul_le_mul_left (U128_MAX / y) (show x + 1 ≤ y from h)
  rw [Nat.mul_add, Nat.mul_one] at hmul
  rw [Nat.succ_mul]
  have := Nat.div_mul_le_self U128_MAX y
  omega

end AmmMath.TickMath

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  unfold MIN_TICK at hlo
  unfold MAX_TICK at hhi
  have h1 := sqrt_price_at_tick_well_defined t
  have h2 := sqrt_price_at_tick_well_defined t'
  unfold sqrtPriceAtTick
  split
  · rename_i ht
    rw [ite_eq_left (show 0 < t' by omega)]
    exact invert_gap h2.1 (ratio_drop t.natAbs t'.natAbs (by omega) (by omega)) h1.2.1
  · rename_i ht
    split
    · rename_i ht'
      have hsmall := ratio_drop 0 t'.natAbs (by omega) (by omega)
      have hz : ratioAtAbsTick 0 = Q64 := rfl
      rw [hz] at hsmall
      have hu : Q64 < U128_MAX / ratioAtAbsTick t'.natAbs := by
        apply (Nat.le_div_iff_mul_le h2.1).2
        exact Nat.le_trans (Nat.mul_le_mul_left (Q64 + 1)
          (show ratioAtAbsTick t'.natAbs ≤ Q64 - 1 by omega)) (by decide)
      exact Nat.lt_of_le_of_lt h1.2.1 hu
    · exact ratio_drop t'.natAbs t.natAbs (by omega) (by omega)
