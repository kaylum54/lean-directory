import AmmMath.TickMath

namespace AmmMath.TickMath.StrictMonoProof

open AmmMath.TickMath

private theorem factors_le : ∀ p ∈ FACTORS, p.2 ≤ Q64 := by
  intro p hp
  simp only [FACTORS, List.mem_cons, List.not_mem_nil, or_false] at hp
  unfold Q64
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (subst h; simp only; omega)

private theorem mulShift_le_self (r c : Nat) (hc : c ≤ Q64) : mulShift r c ≤ r :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm Q64 r]; exact Nat.mul_le_mul_left r hc)

private theorem mulShift_mono (r r' c : Nat) (h : r ≤ r') : mulShift r c ≤ mulShift r' c :=
  Nat.div_le_div_right (Nat.mul_le_mul_right c h)

private theorem mulShift_add_le (a b c : Nat) :
    mulShift a c + mulShift b c ≤ mulShift (a + b) c := by
  unfold mulShift
  have hq : 0 < Q64 := by unfold Q64; omega
  rw [Nat.le_div_iff_mul_le hq]
  have h1 := Nat.div_mul_le_self (a * c) Q64
  have h2 := Nat.div_mul_le_self (b * c) Q64
  rw [Nat.add_mul, Nat.add_mul]
  omega

private theorem applyBits_gap (a : Nat) (l : List (Nat × Nat)) (hl : ∀ p ∈ l, p.2 ≤ Q64)
    (r' d r : Nat) (h : r' + d ≤ r) :
    applyBits a l r' + applyAll l d ≤ applyBits a l r := by
  induction l generalizing r' d r with
  | nil => exact h
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyAll, applyBits]
    apply ih hrest
    split
    · exact Nat.le_trans (mulShift_add_le r' d c) (mulShift_mono _ _ c h)
    · have hd := mulShift_le_self d c hc
      omega

private theorem applyBits_append (a : Nat) (l1 l2 : List (Nat × Nat)) (r : Nat) :
    applyBits a (l1 ++ l2) r = applyBits a l2 (applyBits a l1 r) := by
  induction l1 generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [List.cons_append, applyBits]
    exact ih _

private theorem applyBits_congr (a b : Nat) (l : List (Nat × Nat)) (r : Nat)
    (h : ∀ p ∈ l, a.testBit p.1 = b.testBit p.1) :
    applyBits a l r = applyBits b l r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hi : a.testBit i = b.testBit i := h (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = b.testBit q.1 :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, hi]
    exact ih _ hrest

private theorem applyBits_all_true (a : Nat) (l : List (Nat × Nat)) (r : Nat)
    (h : ∀ p ∈ l, a.testBit p.1 = true) :
    applyBits a l r = applyAll l r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hi : a.testBit i = true := h (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = true :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, applyAll, hi, ↓reduceIte]
    exact ih _ hrest

private theorem applyBits_all_false (a : Nat) (l : List (Nat × Nat)) (r : Nat)
    (h : ∀ p ∈ l, a.testBit p.1 = false) :
    applyBits a l r = r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hi : a.testBit i = false := h (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = false :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, hi, Bool.false_eq_true, ↓reduceIte]
    exact ih _ hrest

private theorem exists_carry (n a : Nat) (ha : a < 2 ^ n - 1) :
    ∃ k < n, ∃ q, a = q * 2 ^ (k + 1) + (2 ^ k - 1) := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    by_cases h0 : a % 2 = 0
    · exact ⟨0, Nat.zero_lt_succ n, a / 2, by omega⟩
    · have h1 : a / 2 < 2 ^ n - 1 := by
        have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      obtain ⟨k, hk, q, hq⟩ := ih (a / 2) h1
      refine ⟨k + 1, Nat.succ_lt_succ hk, q, ?_⟩
      have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpow2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hq2 : q * 2 ^ (k + 1 + 1) = 2 * (q * 2 ^ (k + 1)) := by rw [hpow2, Nat.mul_left_comm]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega

private theorem testBit_eq_mod2 (x i : Nat) : x.testBit i = ((x / 2 ^ i) % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  cases h : (x / 2 ^ i) % 2 with
  | zero => rfl
  | succ m =>
    have hlt : (x / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hm : m = 0 := by omega
    subst hm
    rfl

private theorem testBit_carry_lt (q k i : Nat) (hi : i < k) :
    (q * 2 ^ (k + 1) + (2 ^ k - 1)).testBit i = true ∧
    (q * 2 ^ (k + 1) + 2 ^ k).testBit i = false := by
  rw [testBit_eq_mod2, testBit_eq_mod2]
  have hpow_pos : 0 < 2 ^ i := Nat.two_pow_pos i
  have h1 : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hi)]
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ (k - i) * 2 ^ i := by
    rw [Nat.pow_succ, Nat.mul_comm, h1, Nat.mul_assoc]
  have heven : 2 ∣ 2 ^ (k - i) := by
    have : k - i = (k - i - 1) + 1 := by omega
    rw [this, Nat.pow_succ]
    exact Nat.dvd_mul_left 2 _
  obtain ⟨m, hm⟩ := heven
  have hm_pos : 1 ≤ m := by
    have : 0 < 2 ^ (k - i) := Nat.two_pow_pos _
    omega
  have hqmul : q * 2 ^ (k + 1) = (q * (2 * (2 * m))) * 2 ^ i := by
    rw [h2, hm, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have hdiv1 : (q * 2 ^ (k + 1) + (2 ^ k - 1)) / 2 ^ i = q * (2 * (2 * m)) + (2 * m - 1) := by
    have hsub : 2 ^ k - 1 = (2 * m - 1) * 2 ^ i + (2 ^ i - 1) := by
      rw [h1, hm]
      have : (2 * m - 1) * 2 ^ i + 2 ^ i = 2 * m * 2 ^ i := by
        rw [← Nat.succ_mul]
        congr 1
        omega
      omega
    have hrew : q * 2 ^ (k + 1) + (2 ^ k - 1) =
        (2 ^ i - 1) + (q * (2 * (2 * m)) + (2 * m - 1)) * 2 ^ i := by
      rw [hqmul, hsub, Nat.add_mul]
      omega
    rw [hrew, Nat.add_mul_div_right _ _ hpow_pos]
    have hlt : (2 ^ i - 1) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
    omega
  have hdiv2 : (q * 2 ^ (k + 1) + 2 ^ k) / 2 ^ i = q * (2 * (2 * m)) + 2 * m := by
    have hrew : q * 2 ^ (k + 1) + 2 ^ k = (q * (2 * (2 * m)) + 2 * m) * 2 ^ i := by
      rw [hqmul, h1, hm, Nat.add_mul]
    rw [hrew, Nat.mul_div_cancel _ hpow_pos]
  rw [hdiv1, hdiv2]
  have hev : q * (2 * (2 * m)) = 2 * (q * (2 * m)) := by rw [Nat.mul_left_comm]
  rw [hev]
  constructor
  · have : (2 * (q * (2 * m)) + (2 * m - 1)) % 2 = 1 := by omega
    simp [this]
  · have : (2 * (q * (2 * m)) + 2 * m) % 2 = 0 := by omega
    simp [this]

private theorem testBit_carry_eq (q k : Nat) :
    (q * 2 ^ (k + 1) + (2 ^ k - 1)).testBit k = false ∧
    (q * 2 ^ (k + 1) + 2 ^ k).testBit k = true := by
  rw [testBit_eq_mod2, testBit_eq_mod2]
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hdiv1 : (q * 2 ^ (k + 1) + (2 ^ k - 1)) / 2 ^ k = q * 2 := by
    rw [h2, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ hpow_pos]
    have hlt : (2 ^ k - 1) / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
    omega
  have hdiv2 : (q * 2 ^ (k + 1) + 2 ^ k) / 2 ^ k = q * 2 + 1 := by
    have hrew : q * 2 ^ (k + 1) + 2 ^ k = (q * 2 + 1) * 2 ^ k := by
      rw [h2, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    rw [hrew, Nat.mul_div_cancel _ hpow_pos]
  rw [hdiv1, hdiv2]
  constructor
  · have : (q * 2) % 2 = 0 := by omega
    simp [this]
  · have : (q * 2 + 1) % 2 = 1 := by omega
    simp [this]

private theorem testBit_carry_gt (q k i : Nat) (hi : k < i) :
    (q * 2 ^ (k + 1) + (2 ^ k - 1)).testBit i = (q * 2 ^ (k + 1) + 2 ^ k).testBit i := by
  rw [testBit_eq_mod2, testBit_eq_mod2]
  have hpow_pos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
  have hsplit : 2 ^ i = 2 ^ (k + 1) * 2 ^ (i - (k + 1)) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  have hlt1 : 2 ^ k - 1 < 2 ^ (k + 1) := by
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  have hlt2 : 2 ^ k < 2 ^ (k + 1) := by
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  have hd1 : (q * 2 ^ (k + 1) + (2 ^ k - 1)) / 2 ^ (k + 1) = q := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hlt1, Nat.zero_add]
  have hd2 : (q * 2 ^ (k + 1) + 2 ^ k) / 2 ^ (k + 1) = q := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hlt2, Nat.zero_add]
  rw [hsplit, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hd1, hd2]

private def gapCheck (k : Nat) : Bool :=
  match FACTORS.drop (k - 1) with
  | [] => false
  | (idx, c) :: rest =>
    let pre := FACTORS.take (k - 1)
    let rLo := applyAll pre BIT0_FACTOR
    let rHi := mulShift Q64 c
    idx == k &&
    pre.all (fun p => p.1 < k) &&
    rest.all (fun p => k < p.1) &&
    rHi < rLo &&
    0 < applyAll rest (rLo - rHi)

private theorem gapCheck_all :
    (List.range 18).all (fun j => gapCheck (j + 1)) = true := by
  decide

private theorem gapCheck_true (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 19) :
    gapCheck k = true := by
  have hmem : k - 1 ∈ List.range 18 := List.mem_range.2 (by omega)
  have hall := List.all_eq_true.1 gapCheck_all (k - 1) hmem
  have hrew : k - 1 + 1 = k := by omega
  rwa [hrew] at hall

private theorem ratioAtAbsTick_succ_lt (a : Nat) (ha : a < 2 ^ 19 - 1) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  obtain ⟨k, hk, q, hq⟩ := exists_carry 19 a ha
  have hpos_k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hsucc : a + 1 = q * 2 ^ (k + 1) + 2 ^ k := by omega
  cases k with
  | zero =>
    have h0 := testBit_carry_eq q 0
    have ha0 : a.testBit 0 = false := by rw [hq]; exact h0.1
    have hs0 : (a + 1).testBit 0 = true := by rw [hsucc]; exact h0.2
    have hgt : ∀ p ∈ FACTORS, (a + 1).testBit p.1 = a.testBit p.1 := by
      intro p hp
      have hp1 : 0 < p.1 := by
        simp only [FACTORS, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          (subst h; simp only; omega)
      rw [hsucc, hq]
      exact (testBit_carry_gt q 0 p.1 hp1).symm
    unfold ratioAtAbsTick
    rw [ha0, hs0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyBits_congr (a + 1) a FACTORS BIT0_FACTOR hgt]
    have hgap := applyBits_gap a FACTORS factors_le BIT0_FACTOR (Q64 - BIT0_FACTOR) Q64 (by
      unfold BIT0_FACTOR Q64; omega)
    have hval : applyAll FACTORS (Q64 - BIT0_FACTOR) = 3808 := rfl
    omega
  | succ k' =>
    have hgc := gapCheck_true (k' + 1) (by omega) hk
    unfold gapCheck at hgc
    simp only [Nat.add_sub_cancel] at hgc
    cases hdrop : FACTORS.drop k' with
    | nil => rw [hdrop] at hgc; simp at hgc
    | cons hd rest =>
      obtain ⟨idx, c⟩ := hd
      rw [hdrop] at hgc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hgc
      obtain ⟨⟨⟨⟨hidx, hpre_lt⟩, hrest_gt⟩, hrlt⟩, hgap_pos⟩ := hgc
      subst hidx
      have hfactors : FACTORS = FACTORS.take k' ++ ((k' + 1, c) :: rest) := by
        rw [← hdrop, List.take_append_drop]
      have hrest_le : ∀ p ∈ rest, p.2 ≤ Q64 := by
        intro p hp
        apply factors_le
        rw [hfactors]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)
      have h0 := testBit_carry_lt q (k' + 1) 0 (by omega)
      have ha0 : a.testBit 0 = true := by rw [hq]; exact h0.1
      have hs0 : (a + 1).testBit 0 = false := by rw [hsucc]; exact h0.2
      have ha_pre : ∀ p ∈ FACTORS.take k', a.testBit p.1 = true := by
        intro p hp
        have hlt : p.1 < k' + 1 := of_decide_eq_true (List.all_eq_true.1 hpre_lt p hp)
        rw [hq]
        exact (testBit_carry_lt q (k' + 1) p.1 hlt).1
      have hs_pre : ∀ p ∈ FACTORS.take k', (a + 1).testBit p.1 = false := by
        intro p hp
        have hlt : p.1 < k' + 1 := of_decide_eq_true (List.all_eq_true.1 hpre_lt p hp)
        rw [hsucc]
        exact (testBit_carry_lt q (k' + 1) p.1 hlt).2
      have ha_mid : a.testBit (k' + 1) = false := by
        rw [hq]
        exact (testBit_carry_eq q (k' + 1)).1
      have hs_mid : (a + 1).testBit (k' + 1) = true := by
        rw [hsucc]
        exact (testBit_carry_eq q (k' + 1)).2
      have hgt : ∀ p ∈ rest, (a + 1).testBit p.1 = a.testBit p.1 := by
        intro p hp
        have hlt : k' + 1 < p.1 := of_decide_eq_true (List.all_eq_true.1 hrest_gt p hp)
        rw [hsucc, hq]
        exact (testBit_carry_gt q (k' + 1) p.1 hlt).symm
      unfold ratioAtAbsTick
      rw [ha0, hs0, hfactors]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [applyBits_append, applyBits_append]
      rw [applyBits_all_true a _ BIT0_FACTOR ha_pre]
      rw [applyBits_all_false (a + 1) _ Q64 hs_pre]
      simp only [applyBits, ha_mid, hs_mid, Bool.false_eq_true, ↓reduceIte]
      rw [applyBits_congr (a + 1) a rest (mulShift Q64 c) hgt]
      have hgap := applyBits_gap a rest hrest_le (mulShift Q64 c)
        (applyAll (FACTORS.take k') BIT0_FACTOR - mulShift Q64 c)
        (applyAll (FACTORS.take k') BIT0_FACTOR) (by omega)
      omega

private theorem ratioAtAbsTick_strictAnti (a b : Nat) (hab : a < b) (hb : b ≤ 443636) :
    ratioAtAbsTick b < ratioAtAbsTick a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hstep : ratioAtAbsTick (b + 1) < ratioAtAbsTick b :=
      ratioAtAbsTick_succ_lt b (by omega)
    by_cases heq : a = b
    · subst heq; exact hstep
    · exact Nat.lt_trans hstep (ih (by omega) (by omega))

private theorem div_strictAnti (r' r : Nat) (hpos : 0 < r') (hlt : r' < r) (hr : r < Q64) :
    U128_MAX / r < U128_MAX / r' := by
  have hqr : (U128_MAX / r) * r ≤ U128_MAX := Nat.div_mul_le_self U128_MAX r
  have hq_ge : Q64 ≤ U128_MAX / r := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hmul : Q64 * r ≤ Q64 * (Q64 - 1) := Nat.mul_le_mul_left Q64 (by omega)
    have hbound : Q64 * (Q64 - 1) ≤ U128_MAX := by unfold Q64 U128_MAX; omega
    exact Nat.le_trans hmul hbound
  have hstep : (U128_MAX / r + 1) * r' ≤ U128_MAX := by
    have h1 : (U128_MAX / r + 1) * (r' + 1) ≤ (U128_MAX / r + 1) * r :=
      Nat.mul_le_mul_left (U128_MAX / r + 1) (by omega)
    have h2 : (U128_MAX / r + 1) * (r' + 1) = (U128_MAX / r + 1) * r' + (U128_MAX / r + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    have h3 : (U128_MAX / r + 1) * r = (U128_MAX / r) * r + r := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  exact (Nat.le_div_iff_mul_le hpos).2 hstep

end AmmMath.TickMath.StrictMonoProof

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  have hlo' : -443636 ≤ t := hlo
  have hhi' : t' ≤ 443636 := hhi
  by_cases ht : 0 < t
  · have ht' : 0 < t' := by omega
    unfold sqrtPriceAtTick
    rw [ite_eq_left ht, ite_eq_left ht']
    have habs : t.natAbs < t'.natAbs := by omega
    have hb : t'.natAbs ≤ 443636 := by omega
    have hanti := StrictMonoProof.ratioAtAbsTick_strictAnti t.natAbs t'.natAbs habs hb
    have hpos := (sqrt_price_at_tick_well_defined t').1
    have hr1 : ratioAtAbsTick 1 = BIT0_FACTOR := rfl
    have hle1 : ratioAtAbsTick t.natAbs ≤ BIT0_FACTOR := by
      by_cases h1 : t.natAbs = 1
      · rw [h1, hr1]; exact Nat.le_refl _
      · have hlt1 := StrictMonoProof.ratioAtAbsTick_strictAnti 1 t.natAbs (by omega) (by omega)
        rw [hr1] at hlt1
        exact Nat.le_of_lt hlt1
    have hrlt : ratioAtAbsTick t.natAbs < Q64 := by
      have : BIT0_FACTOR < Q64 := by unfold BIT0_FACTOR Q64; omega
      omega
    exact StrictMonoProof.div_strictAnti _ _ hpos hanti hrlt
  · by_cases ht' : 0 < t'
    · have hle_t : sqrtPriceAtTick t ≤ Q64 := (sqrt_price_at_tick_well_defined t).2.2.2.1 (by omega)
      unfold sqrtPriceAtTick
      rw [ite_eq_left ht']
      have hpos' := (sqrt_price_at_tick_well_defined t').1
      have hr1 : ratioAtAbsTick 1 = BIT0_FACTOR := rfl
      have hle1 : ratioAtAbsTick t'.natAbs ≤ BIT0_FACTOR := by
        by_cases h1 : t'.natAbs = 1
        · rw [h1, hr1]; exact Nat.le_refl _
        · have hlt1 := StrictMonoProof.ratioAtAbsTick_strictAnti 1 t'.natAbs (by omega) (by omega)
          rw [hr1] at hlt1
          exact Nat.le_of_lt hlt1
      have hdiv_ge : U128_MAX / BIT0_FACTOR ≤ U128_MAX / ratioAtAbsTick t'.natAbs :=
        Nat.div_le_div_left hle1 hpos'
      have hstrict : Q64 < U128_MAX / BIT0_FACTOR := by
        unfold Q64 U128_MAX BIT0_FACTOR; omega
      have hlt_final : sqrtPriceAtTick t < U128_MAX / ratioAtAbsTick t'.natAbs := by omega
      unfold sqrtPriceAtTick at hlt_final
      exact hlt_final
    · unfold sqrtPriceAtTick
      rw [ite_eq_right ht, ite_eq_right ht']
      have habs : t'.natAbs < t.natAbs := by omega
      have hb : t.natAbs ≤ 443636 := by omega
      exact StrictMonoProof.ratioAtAbsTick_strictAnti t'.natAbs t.natAbs habs hb
