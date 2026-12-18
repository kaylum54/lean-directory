import AmmMath.TickMath

namespace TickSeparation
open AmmMath.TickMath

-- A lower envelope and a minimum spacing after processing the low k bits.
def Good (k low gap : Nat) (f : Nat → Nat) : Prop :=
  (∀ a, low ≤ f a ∧ f a ≤ Q64) ∧
  ∀ a b, a % 2^k < b % 2^k → f b + gap ≤ f a

def bit (k c : Nat) (f : Nat → Nat) (a : Nat) : Nat :=
  if a.testBit k then mulShift (f a) c else f a

theorem residue (a k : Nat) : a % 2^(k+1) =
    a % 2^k + (if a.testBit k then 2^k else 0) := by
  rw [Nat.pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (a / 2^k) with h|h <;> simp [h]

theorem shrink {x y c gap : Nat} (h : x + gap ≤ y) :
    mulShift x c + mulShift gap c ≤ mulShift y c := by
  unfold mulShift
  apply (Nat.le_div_iff_mul_le (by decide : 0 < Q64)).2
  rw [Nat.mul_comm, Nat.mul_add]
  exact Nat.le_trans (Nat.add_le_add (Nat.mul_div_le _ _) (Nat.mul_div_le _ _))
    (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ h)

theorem advance {k low gap : Nat} {f : Nat → Nat} (g : Good k low gap f)
    (c l d : Nat) (hc : c ≤ Q64) (hl : l ≤ mulShift low c)
    (hd : d ≤ mulShift gap c) (sep : c + d ≤ low) :
    Good (k+1) l d (bit k c f) := by
  have dec (x : Nat) : mulShift x c ≤ x :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm Q64]; exact Nat.mul_le_mul_left _ hc)
  have top (a : Nat) : mulShift (f a) c ≤ c :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (g.1 a).2)
  constructor
  · intro a
    have lo : l ≤ mulShift (f a) c :=
      Nat.le_trans hl (Nat.div_le_div_right (Nat.mul_le_mul_right _ (g.1 a).1))
    unfold bit
    split
    · exact ⟨lo, Nat.le_trans (top a) hc⟩
    · exact ⟨Nat.le_trans lo (dec _), (g.1 a).2⟩
  · intro a b h
    rw [residue, residue] at h
    have ma := Nat.mod_lt a (Nat.two_pow_pos k)
    have mb := Nat.mod_lt b (Nat.two_pow_pos k)
    unfold bit
    cases ha : a.testBit k <;> cases hb : b.testBit k <;>
      simp only [ha,hb,Bool.false_eq_true,ite_false,ite_true] at h ⊢
    · exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hd (dec gap)) _) (g.2 a b (by omega))
    · exact Nat.le_trans (Nat.add_le_add_right (top b) _) (Nat.le_trans sep (g.1 a).1)
    · omega
    · exact Nat.le_trans (Nat.add_le_add_left hd _) (shrink (g.2 a b (by omega)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem separated (a b : Nat) (lt : a < b) (bound : b ≤ 443636) :
    ratioAtAbsTick b < ratioAtAbsTick a := by
  have h0 : Good 0 Q64 Q64 (fun _ => Q64) := by
    exact ⟨fun _ => ⟨Nat.le_refl _,Nat.le_refl _⟩,fun x y h => by simp [Nat.mod_one] at h⟩
  have h1 := advance h0 0xfffcb933bd6fb800 18445821805675395072 922268034156544 (by decide) (by decide) (by decide) (by decide)
  have h2 := advance h1 0xfff97272373d4000 18443977407934601305 922175816574886 (by decide) (by decide) (by decide) (by decide)
  have h3 := advance h2 0xfff2e50f5f657000 18440289165698571674 921991409073157 (by decide) (by decide) (by decide) (by decide)
  have h4 := advance h3 0xffe5caca7e10f000 18432914893692470403 921622704690232 (by decide) (by decide) (by decide) (by decide)
  have h5 := advance h4 0xffcb9843d60f7000 18418175195415540256 920885738200089 (by decide) (by decide) (by decide) (by decide)
  have h6 := advance h5 0xff973b41fa98e800 18388731148799056322 919413572672487 (by decide) (by decide) (by decide) (by decide)
  have h7 := advance h6 0xff2ea16466c9b000 18329984191681429728 916476298246639 (by decide) (by decide) (by decide) (by decide)
  have h8 := advance h7 0xfe5dee046a9a3800 18213052719148865012 910629870777061 (by decide) (by decide) (by decide) (by decide)
  have h9 := advance h8 0xfcbe86c7900bb000 17981422819357952666 899048665310448 (by decide) (by decide) (by decide) (by decide)
  have h10 := advance h9 0xf987a7253ac65800 17526963021261866635 876326243452057 (by decide) (by decide) (by decide) (by decide)
  have h11 := advance h10 0xf3392b0822bb6000 16652210978343902665 832589734691674 (by decide) (by decide) (by decide) (by decide)
  have h12 := advance h11 0xe7159475a2caf000 15031501797420854576 751556301430952 (by decide) (by decide) (by decide) (by decide)
  have h13 := advance h12 0xd097f3bdfd2f2000 12247947330324981103 612382057345698 (by decide) (by decide) (by decide) (by decide)
  have h14 := advance h13 0xa9f746462d9f8000 8131771826986601598 406578427141530 (by decide) (by decide) (by decide) (by decide)
  have h15 := advance h14 0x70d869a156f31c00 3584502866427774895 179220662916285 (by decide) (by decide) (by decide) (by decide)
  have h16 := advance h15 0x31be135f97ed3200 696492473860388424 34823753120850 (by decide) (by decide) (by decide) (by decide)
  have h17 := advance h16 0x9aa508b5b85a500 26296104664138151 1314772364715 (by decide) (by decide) (by decide) (by decide)
  have h18 := advance h17 0x5d6af8dedc582c 37483609361155 1874133615 (by decide) (by decide) (by decide) (by decide)
  have h19 := advance h18 0x2216e584f5fa 76162531 3808 (by decide) (by decide) (by decide) (by decide)
  have ha : a < 2^19 := by omega
  have hb : b < 2^19 := by omega
  have m := h19.2 a b (by rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; exact lt)
  have step : 1 ≤ 3808 := by decide
  have lhs := Nat.le_trans (Nat.add_le_add_left step _) m
  simp only [bit] at lhs
  simp only [ratioAtAbsTick, FACTORS, applyBits, BIT0_FACTOR]
  exact lhs

-- Division by consecutive denominators below Q64 cannot collapse the gap.
theorem inv {x y : Nat} (pos : 0 < x) (xy : x < y) (hy : y ≤ Q64) :
    U128_MAX / y < U128_MAX / x := by
  have low : x ≤ U128_MAX / y := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < y)).2
    have u : x ≤ Q64 - 1 := by omega
    exact Nat.le_trans (Nat.mul_le_mul u hy) (by decide)
  apply (Nat.le_div_iff_mul_le pos).2
  rw [Nat.succ_mul]
  calc
    _ ≤ U128_MAX / y * x + U128_MAX / y := Nat.add_le_add_left low _
    _ = U128_MAX / y * (x+1) := (Nat.mul_succ _ _).symm
    _ ≤ U128_MAX / y * y := Nat.mul_le_mul_left _ xy
    _ ≤ U128_MAX := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _

end TickSeparation

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  unfold MIN_TICK at hlo
  unfold MAX_TICK at hhi
  have a := sqrt_price_at_tick_well_defined t
  have b := sqrt_price_at_tick_well_defined t'
  unfold sqrtPriceAtTick
  split <;> split
  · exact TickSeparation.inv b.1 (TickSeparation.separated _ _ (by omega) (by omega)) a.2.1
  · omega
  · have h : ratioAtAbsTick t'.natAbs < Q64 :=
      TickSeparation.separated 0 t'.natAbs (by omega) (by omega)
    apply Nat.lt_of_le_of_lt a.2.1
    apply (Nat.le_div_iff_mul_le b.1).2
    exact Nat.le_trans (Nat.mul_le_mul_left _ (show ratioAtAbsTick t'.natAbs ≤ Q64-1 by omega))
      (by decide)
  · exact TickSeparation.separated _ _ (by omega) (by omega)
