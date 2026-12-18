import AmmMath.TickMath

namespace TickMonotoneCertificate

open AmmMath.TickMath

-- Least-significant bit first, consuming one bit at each factor.
private def scan : List Nat → Nat → Nat → Nat
  | [], _, r => r
  | c :: cs, n, r => scan cs (n / 2) (if n % 2 = 1 then mulShift r c else r)

private def scanAll : List Nat → Nat → Nat
  | [], r => r
  | c :: cs, r => scanAll cs (mulShift r c)

private def positions : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | i, c :: cs => (i, c) :: positions (i + 1) cs

private theorem scanBridge (cs : List Nat) (i a r : Nat) :
    applyBits a (positions i cs) r = scan cs (a / 2 ^ i) r := by
  induction cs generalizing i r with
  | nil => rfl
  | cons c cs ih =>
    simp only [positions, applyBits, scan, Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_true_eq]
    rw [ih, Nat.pow_succ, ← Nat.div_div_eq_div_mul]

private theorem mulShift_full (c : Nat) : mulShift Q64 c = c := by
  unfold mulShift
  rw [Nat.mul_comm]
  exact Nat.mul_div_cancel _ (by decide)

private def factors := BIT0_FACTOR :: FACTORS.map Prod.snd

private theorem ratioScan (n : Nat) : ratioAtAbsTick n = scan factors n Q64 := by
  have hb := scanBridge factors 0 n Q64
  change applyBits n ((0, BIT0_FACTOR) :: FACTORS) Q64 = scan factors (n / 1) Q64 at hb
  rw [Nat.div_one] at hb
  simpa only [applyBits, ratioAtAbsTick, mulShift_full] using hb

private theorem gapMono (r d s c : Nat) (h : r + d ≤ s) :
    mulShift r c + mulShift d c ≤ mulShift s c := by
  unfold mulShift
  apply Nat.le_trans Nat.div_add_div_le_add_div
  rw [← Nat.add_mul]
  exact Nat.div_le_div_right (Nat.mul_le_mul_right c h)

private theorem shrinkBound (d c : Nat) (h : c ≤ Q64) : mulShift d c ≤ d := by
  unfold mulShift
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm Q64 d]
  exact Nat.mul_le_mul_left d h

-- Rounding may shrink the gap, but applying every remaining factor to the
-- gap itself gives a lower bound, regardless of which suffix bits are set.
private theorem suffixGap (cs : List Nat) (n r d s : Nat)
    (hb : ∀ c ∈ cs, c ≤ Q64) (h : r + d ≤ s) :
    scan cs n r + scanAll cs d ≤ scan cs n s := by
  induction cs generalizing n r d s with
  | nil => exact h
  | cons c cs ih =>
    have hc := hb c (List.mem_cons_self ..)
    have hcs : ∀ e ∈ cs, e ≤ Q64 := fun e he => hb e (List.mem_cons_of_mem _ he)
    simp only [scan, scanAll]
    by_cases hbit : n % 2 = 1
    · simp only [hbit, ite_true]
      exact ih _ _ _ _ hcs (gapMono r d s c h)
    · simp only [hbit, ite_false]
      exact ih _ _ _ _ hcs
        (Nat.le_trans (Nat.add_le_add_left (shrinkBound d c hc) r) h)

-- For each carry boundary, r is the result of all lower bits being on.
-- The higher-bit case starts with the new factor c. Check that the gap
-- remains positive even if all later factors shrink it.
private def carryCert : List Nat → Nat → Bool
  | [], _ => true
  | c :: cs, r =>
    decide (c ≤ r) && (decide (0 < scanAll cs (r - c)) && carryCert cs (mulShift r c))

private theorem carryStep (cs : List Nat) (n r : Nat)
    (hcert : carryCert cs r = true) (hb : ∀ c ∈ cs, c ≤ Q64)
    (hbound : n + 1 < 2 ^ cs.length) :
    scan cs (n + 1) Q64 < scan cs n r := by
  induction cs generalizing n r with
  | nil =>
    simp only [List.length_nil, Nat.pow_zero] at hbound
    omega
  | cons c cs ih =>
    simp only [carryCert, Bool.and_eq_true, decide_eq_true_eq] at hcert
    obtain ⟨hcr, hgap, htail⟩ := hcert
    have hcs : ∀ e ∈ cs, e ≤ Q64 := fun e he => hb e (List.mem_cons_of_mem _ he)
    by_cases hbit : n % 2 = 1
    · have hnew : (n + 1) % 2 ≠ 1 := by omega
      have hcarry : (n + 1) / 2 = n / 2 + 1 := by omega
      simp only [List.length_cons, Nat.pow_succ] at hbound
      have hhalf : n / 2 + 1 < 2 ^ cs.length := by omega
      simp only [scan, hbit, hnew, ite_false, ite_true, hcarry]
      exact ih (n / 2) (mulShift r c) htail hcs hhalf
    · have hnew : (n + 1) % 2 = 1 := by omega
      have hquit : (n + 1) / 2 = n / 2 := by omega
      have hsum : c + (r - c) ≤ r := by omega
      have hsurvive := suffixGap cs (n / 2) c (r - c) r hcs hsum
      simp only [scan, hbit, hnew, ite_true, ite_false, hquit, mulShift_full]
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hgap) hsurvive

private theorem ratioStep (n : Nat) (h : n + 1 < 524288) :
    ratioAtAbsTick (n + 1) < ratioAtAbsTick n := by
  have hc : carryCert factors Q64 = true := rfl
  have ha : factors.all (fun c => decide (c ≤ Q64)) = true := rfl
  have hb : ∀ c ∈ factors, c ≤ Q64 := by
    intro c hm
    exact of_decide_eq_true (List.all_eq_true.mp ha c hm)
  rw [ratioScan, ratioScan]
  exact carryStep factors n Q64 hc hb h

-- The size of the reciprocal numerator means a single integral step in
-- its denominator is enough to survive the final rounding.
private theorem inverseStrict (x y : Nat) (hx : 0 < x) (hxy : x < y) (hy : y ≤ Q64) :
    U128_MAX / y < U128_MAX / x := by
  let k := U128_MAX / y
  have hy0 : 0 < y := by omega
  have hxy' : x + 1 ≤ y := by omega
  have hk : Q64 - 1 ≤ k := by
    apply (Nat.le_div_iff_mul_le hy0).2
    exact Nat.le_trans (Nat.mul_le_mul_left _ hy)
      (show (Q64 - 1) * Q64 ≤ U128_MAX from by decide)
  have hxk : x ≤ k := by omega
  have hp : (k + 1) * x ≤ U128_MAX := calc
    (k + 1) * x = k * x + x := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ k * x + k := Nat.add_le_add_left hxk _
    _ = k * (x + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ k * y := Nat.mul_le_mul_left _ hxy'
    _ ≤ U128_MAX := Nat.div_mul_le_self _ _
  exact (Nat.le_div_iff_mul_le hx).2 hp

theorem adjacent (t : Int) (hlo : MIN_TICK ≤ t) (hhi : t + 1 ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick (t + 1) := by
  unfold MIN_TICK at hlo
  unfold MAX_TICK at hhi
  by_cases hneg : t < 0
  · have ht : ¬ 0 < t := by omega
    have ht' : ¬ 0 < t + 1 := by omega
    have habs : t.natAbs = (t + 1).natAbs + 1 := by omega
    have hb : (t + 1).natAbs + 1 < 524288 := by omega
    simp only [sqrtPriceAtTick, ht, ht', ite_false, habs]
    exact ratioStep _ hb
  · by_cases hzero : t = 0
    · subst t
      decide
    · have ht : 0 < t := by omega
      have ht' : 0 < t + 1 := by omega
      have habs : (t + 1).natAbs = t.natAbs + 1 := by omega
      have hb : t.natAbs + 1 < 524288 := by omega
      have hxy : ratioAtAbsTick (t + 1).natAbs < ratioAtAbsTick t.natAbs := by
        rw [habs]; exact ratioStep _ hb
      simp only [sqrtPriceAtTick, ht, ht', ite_true]
      exact inverseStrict _ _ (sqrt_price_at_tick_well_defined (t + 1)).1 hxy
        (sqrt_price_at_tick_well_defined t).2.1

end TickMonotoneCertificate

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  have walk (n : Nat) (hn : 0 < n) (hup : t + (n : Int) ≤ MAX_TICK) :
      sqrtPriceAtTick t < sqrtPriceAtTick (t + (n : Int)) := by
    induction n with
    | zero => omega
    | succ n ih =>
      have hin : MIN_TICK ≤ t + (n : Int) := by omega
      have hb : t + (n : Int) + 1 ≤ MAX_TICK := by omega
      have hstep := TickMonotoneCertificate.adjacent (t + (n : Int)) hin hb
      have he : t + (↑(n + 1) : Int) = t + (n : Int) + 1 := by omega
      rw [he]
      by_cases hz : n = 0
      · subst n
        simpa using hstep
      · have hp := ih (by omega) (by omega)
        exact Nat.lt_trans hp hstep
  let n := (t' - t).toNat
  have hn : 0 < n := by dsimp [n]; omega
  have he : t + (n : Int) = t' := by dsimp [n]; omega
  rw [← he]
  exact walk n hn (by omega)
