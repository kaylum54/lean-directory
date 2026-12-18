import AmmMath.TickMath

namespace AmmMath.TickMath

/-! ### Basic facts about the bit-fold -/

private theorem factors_le (p : Nat × Nat) (hp : p ∈ FACTORS) : p.2 ≤ Q64 := by
  have h : FACTORS.all (fun q => decide (q.2 ≤ Q64)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.1 h p hp)

private theorem mulShift_le_self (r c : Nat) (hc : c ≤ Q64) : mulShift r c ≤ r :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm Q64 r]; exact Nat.mul_le_mul_left r hc)

private theorem mulShift_mono (r r' c : Nat) (h : r ≤ r') : mulShift r c ≤ mulShift r' c :=
  Nat.div_le_div_right (Nat.mul_le_mul_right c h)

private theorem mulShift_add_le (a b c : Nat) :
    mulShift a c + mulShift b c ≤ mulShift (a + b) c := by
  unfold mulShift
  rw [Nat.add_mul]
  have hq : 0 < Q64 := by unfold Q64; omega
  rw [Nat.le_div_iff_mul_le hq]
  have h1 := Nat.div_mul_le_self (a * c) Q64
  have h2 := Nat.div_mul_le_self (b * c) Q64
  rw [Nat.add_mul]
  omega

private theorem applyBits_gap (a : Nat) (l : List (Nat × Nat))
    (hl : ∀ p ∈ l, p.2 ≤ Q64) (r' d r : Nat) (h : r' + d ≤ r) :
    applyBits a l r' + applyAll l d ≤ applyBits a l r := by
  induction l generalizing r' d r with
  | nil => exact h
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (by simp)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := by
      intro q hq
      exact hl q (by simp [hq])
    simp only [applyBits, applyAll]
    apply ih hrest
    split
    · exact Nat.le_trans (mulShift_add_le r' d c) (mulShift_mono _ _ c h)
    · have hd := mulShift_le_self d c hc
      omega

private theorem applyBits_append (a : Nat) (l₁ l₂ : List (Nat × Nat)) (r : Nat) :
    applyBits a (l₁ ++ l₂) r = applyBits a l₂ (applyBits a l₁ r) := by
  induction l₁ generalizing r with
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
    have hp : a.testBit i = b.testBit i := h (i, c) (by simp)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = b.testBit q.1 := by
      intro q hq
      exact h q (by simp [hq])
    simp only [applyBits, hp]
    exact ih _ hrest

private theorem applyBits_of_true (a : Nat) (l : List (Nat × Nat)) (r : Nat)
    (h : ∀ p ∈ l, a.testBit p.1 = true) :
    applyBits a l r = applyAll l r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hp : a.testBit i = true := h (i, c) (by simp)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = true := by
      intro q hq
      exact h q (by simp [hq])
    simp only [applyBits, applyAll, hp, ↓reduceIte]
    exact ih _ hrest

private theorem applyBits_of_false (a : Nat) (l : List (Nat × Nat)) (r : Nat)
    (h : ∀ p ∈ l, a.testBit p.1 = false) :
    applyBits a l r = r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hp : a.testBit i = false := h (i, c) (by simp)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = false := by
      intro q hq
      exact h q (by simp [hq])
    simp only [applyBits, hp, Bool.false_eq_true, ↓reduceIte]
    exact ih _ hrest

/-! ### Parity facts -/

private theorem pow_even_mod_two {m : Nat} (hm : 1 ≤ m) : 2 ^ m % 2 = 0 := by
  obtain ⟨e, rfl⟩ : ∃ e, m = e + 1 := ⟨m - 1, by omega⟩
  rw [Nat.pow_succ]
  exact Nat.mul_mod_left _ 2

private theorem pow_sub_one_mod_two {m : Nat} (hm : 1 ≤ m) : (2 ^ m - 1) % 2 = 1 := by
  obtain ⟨e, rfl⟩ : ∃ e, m = e + 1 := ⟨m - 1, by omega⟩
  have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have h : 2 ^ (e + 1) - 1 = 2 * (2 ^ e - 1) + 1 := by
    rw [Nat.pow_succ, Nat.mul_comm]
    omega
  rw [h, Nat.add_comm, Nat.add_mul_mod_self_left]

private theorem pow_sub_div {k i : Nat} (h : i ≤ k) :
    (2 ^ k - 1) / 2 ^ i = 2 ^ (k - i) - 1 := by
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
  have hp : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
    rw [← Nat.pow_add]; congr 1; omega
  have hdec : 2 ^ k - 1 = (2 ^ (k - i) - 1) * 2 ^ i + (2 ^ i - 1) := by
    rw [hp, Nat.sub_mul, Nat.one_mul]
    have h1 : 1 ≤ 2 ^ (k - i) := Nat.one_le_two_pow
    have hge : 2 ^ i ≤ 2 ^ (k - i) * 2 ^ i := by
      simpa using Nat.mul_le_mul_right (2 ^ i) h1
    have h2 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    omega
  rw [hdec, Nat.add_comm, Nat.add_mul_div_right _ _ hpos,
    Nat.div_eq_of_lt (a := 2 ^ i - 1) (by omega), Nat.zero_add]

/-! ### Carry arithmetic -/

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
      have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hp2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hq1 : q * 2 ^ (k + 1 + 1) = 2 * (q * 2 ^ (k + 1)) := by rw [hp2, Nat.mul_left_comm]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega

private theorem testBit_carry_lt (q k i : Nat) (hi : i < k) :
    (q * 2 ^ (k + 1) + (2 ^ k - 1)).testBit i = true ∧
    (q * 2 ^ (k + 1) + 2 ^ k).testBit i = false := by
  have hik : i ≤ k := by omega
  have hki : 1 ≤ k - i := by omega
  have hpow : (2 : Nat) ^ (k + 1) = 2 ^ (k + 1 - i) * 2 ^ i := by
    rw [← Nat.pow_add]; congr 1; omega
  have hdiv1 : (q * 2 ^ (k + 1) + (2 ^ k - 1)) / 2 ^ i
      = q * 2 ^ (k + 1 - i) + (2 ^ (k - i) - 1) := by
    rw [hpow, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i),
      pow_sub_div hik]
    rw [Nat.add_comm]
  have hdiv2 : (q * 2 ^ (k + 1) + 2 ^ k) / 2 ^ i
      = q * 2 ^ (k + 1 - i) + 2 ^ (k - i) := by
    rw [hpow, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    have hpk : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpk, Nat.mul_comm (2 ^ (k - i)) (2 ^ i), Nat.mul_div_right _ (Nat.two_pow_pos i),
      Nat.add_comm]
  have hA : 2 ^ (k + 1 - i) % 2 = 0 := pow_even_mod_two (by omega)
  have hB : (2 ^ (k - i) - 1) % 2 = 1 := pow_sub_one_mod_two hki
  have hC : 2 ^ (k - i) % 2 = 0 := pow_even_mod_two hki
  constructor
  · rw [Nat.testBit_eq_decide_div_mod_eq, hdiv1]
    have hm : (q * 2 ^ (k + 1 - i) + (2 ^ (k - i) - 1)) % 2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod, hA, Nat.mul_zero, Nat.zero_mod, Nat.zero_add, hB]
    simp [hm]
  · rw [Nat.testBit_eq_decide_div_mod_eq, hdiv2]
    have hm : (q * 2 ^ (k + 1 - i) + 2 ^ (k - i)) % 2 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, hA, Nat.mul_zero, Nat.zero_mod, Nat.zero_add, hC]
    simp [hm]

private theorem testBit_carry_eq (q k : Nat) :
    (q * 2 ^ (k + 1) + (2 ^ k - 1)).testBit k = false ∧
    (q * 2 ^ (k + 1) + 2 ^ k).testBit k = true := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hdiv1 : (q * 2 ^ (k + 1) + (2 ^ k - 1)) / 2 ^ k = 2 * q := by
    rw [hpow, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ hpos,
      Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.mul_comm]
  have hdiv2 : (q * 2 ^ (k + 1) + 2 ^ k) / 2 ^ k = 2 * q + 1 := by
    rw [hpow, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_self hpos,
      Nat.add_comm]
    omega
  constructor
  · rw [Nat.testBit_eq_decide_div_mod_eq, hdiv1, Nat.mul_mod_right]
    simp
  · rw [Nat.testBit_eq_decide_div_mod_eq, hdiv2]
    have : (2 * q + 1) % 2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod_right]
    simp [this]

private theorem testBit_carry_gt (q k i : Nat) (hi : k < i) :
    (q * 2 ^ (k + 1) + (2 ^ k - 1)).testBit i =
      (q * 2 ^ (k + 1) + 2 ^ k).testBit i := by
  have hle : k + 1 ≤ i := by omega
  have hsmall1 : 2 ^ k - 1 < 2 ^ (k + 1) := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    omega
  have hsmall2 : 2 ^ k < 2 ^ (k + 1) := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    omega
  have hpi : 2 ^ i = 2 ^ (k + 1) * 2 ^ (i - (k + 1)) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hdiv : ∀ r : Nat, r < 2 ^ (k + 1) →
      (q * 2 ^ (k + 1) + r) / 2 ^ i = q / 2 ^ (i - (k + 1)) := by
    intro r hr
    rw [hpi, ← Nat.div_div_eq_div_mul]
    have hQ : (q * 2 ^ (k + 1) + r) / 2 ^ (k + 1) = q := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos (k + 1)),
        Nat.div_eq_of_lt hr, Nat.zero_add]
    rw [hQ]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    hdiv _ hsmall1, hdiv _ hsmall2]


/-- Numeric gap check: for each bit position k, the factor for bit k is smaller
than the product of all lower-bit factors, and the margin survives the remaining
(high-bit) factors. -/
private def gapOk (k : Nat) : Bool :=
  match FACTORS.drop (k - 1) with
  | [] => false
  | (idx, c) :: rest =>
    (idx == k) &&
    ((FACTORS.take (k - 1)).all (fun p => decide (p.1 < k))) &&
    (rest.all (fun p => decide (k < p.1))) &&
    (decide (c < applyAll (FACTORS.take (k - 1)) BIT0_FACTOR)) &&
    (decide (0 < applyAll rest (applyAll (FACTORS.take (k - 1)) BIT0_FACTOR - c)))

private theorem gapOk_all : (List.range 18).all (fun j => gapOk (j + 1)) = true := by decide

private theorem gapOk_true (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 19) : gapOk k = true := by
  have hmem : k - 1 ∈ List.range 18 := List.mem_range.2 (by omega)
  have hall := List.all_eq_true.1 gapOk_all (k - 1) hmem
  have hrew : k - 1 + 1 = k := by omega
  rwa [hrew] at hall

private theorem ratioAtAbsTick_succ_lt (a : Nat) (ha : a < 2 ^ 19 - 1) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  obtain ⟨k, hk, q, hq⟩ := exists_carry 19 a ha
  have hsucc : a + 1 = q * 2 ^ (k + 1) + 2 ^ k := by
    have hpk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  cases k with
  | zero =>
    have ha0 : a.testBit 0 = false := by rw [hq]; exact (testBit_carry_eq q 0).1
    have hs0 : (a + 1).testBit 0 = true := by rw [hsucc]; exact (testBit_carry_eq q 0).2
    have hgt : ∀ p ∈ FACTORS, (a + 1).testBit p.1 = a.testBit p.1 := by
      intro p hp
      have hp1 : 0 < p.1 := by
        have hall : FACTORS.all (fun r => decide (0 < r.1)) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.1 hall p hp)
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
    have hgc := gapOk_true (k' + 1) (by omega) hk
    unfold gapOk at hgc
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
      have ha0 : a.testBit 0 = true := by
        rw [hq]; exact (testBit_carry_lt q (k' + 1) 0 (by omega)).1
      have hs0 : (a + 1).testBit 0 = false := by
        rw [hsucc]; exact (testBit_carry_lt q (k' + 1) 0 (by omega)).2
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
        rw [hq]; exact (testBit_carry_eq q (k' + 1)).1
      have hs_mid : (a + 1).testBit (k' + 1) = true := by
        rw [hsucc]; exact (testBit_carry_eq q (k' + 1)).2
      have hgt : ∀ p ∈ rest, (a + 1).testBit p.1 = a.testBit p.1 := by
        intro p hp
        have hlt : k' + 1 < p.1 := of_decide_eq_true (List.all_eq_true.1 hrest_gt p hp)
        rw [hsucc, hq]
        exact (testBit_carry_gt q (k' + 1) p.1 hlt).symm
      have hmul : mulShift Q64 c = c := by
        unfold mulShift
        rw [Nat.mul_div_right c (by unfold Q64; omega)]
      unfold ratioAtAbsTick
      rw [ha0, hs0, hfactors]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [applyBits_append, applyBits_append]
      rw [applyBits_of_true a _ BIT0_FACTOR ha_pre]
      rw [applyBits_of_false (a + 1) _ Q64 hs_pre]
      simp only [applyBits, ha_mid, hs_mid, Bool.false_eq_true, ↓reduceIte, hmul]
      rw [applyBits_congr (a + 1) a rest c hgt]
      have hgap := applyBits_gap a rest hrest_le c
        (applyAll (FACTORS.take k') BIT0_FACTOR - c) (applyAll (FACTORS.take k') BIT0_FACTOR)
        (by omega)
      omega


private theorem applyBits_le (a : Nat) (l : List (Nat × Nat))
    (hl : ∀ p ∈ l, p.2 ≤ Q64) (r : Nat) : applyBits a l r ≤ r := by
  induction l generalizing r with
  | nil => exact Nat.le_refl _
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (by simp)
    simp only [applyBits]
    refine Nat.le_trans (ih (fun q hq => hl q (by simp [hq])) _) ?_
    split
    · exact mulShift_le_self _ _ hc
    · exact Nat.le_refl _

private theorem ratioAtAbsTick_le_Q64 (a : Nat) : ratioAtAbsTick a ≤ Q64 := by
  have hinit : (if a.testBit 0 then BIT0_FACTOR else Q64) ≤ Q64 := by
    split
    · unfold BIT0_FACTOR Q64; omega
    · exact Nat.le_refl _
  unfold ratioAtAbsTick
  exact Nat.le_trans (applyBits_le a FACTORS factors_le _) hinit

private theorem ratioAtAbsTick_anti (a b : Nat) (hab : a < b) (hb : b ≤ 443636) :
    ratioAtAbsTick b < ratioAtAbsTick a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hstep : ratioAtAbsTick (b + 1) < ratioAtAbsTick b :=
      ratioAtAbsTick_succ_lt b (by omega)
    by_cases heq : a = b
    · subst heq; exact hstep
    · exact Nat.lt_trans hstep (ih (by omega) (by omega))

private theorem ratioAtAbsTick_le_BIT0 (a : Nat) (ha : 1 ≤ a) (hb : a ≤ 443636) :
    ratioAtAbsTick a ≤ BIT0_FACTOR := by
  have hr1 : ratioAtAbsTick 1 = BIT0_FACTOR := rfl
  by_cases h1 : a = 1
  · rw [h1, hr1]; exact Nat.le_refl _
  · have hlt1 := ratioAtAbsTick_anti 1 a (by omega) (by omega)
    rw [hr1] at hlt1
    exact Nat.le_of_lt hlt1

private theorem div_strictAnti (a b : Nat) (ha : 0 < a) (hab : a < b) (hb : b ≤ BIT0_FACTOR) :
    U128_MAX / b < U128_MAX / a := by
  have hqpos : 0 < a := ha
  have hbig : BIT0_FACTOR < U128_MAX / BIT0_FACTOR := by decide
  have hc : U128_MAX / BIT0_FACTOR ≤ U128_MAX / b := Nat.div_le_div_left hb (by omega)
  rw [Nat.lt_div_iff_mul_lt hqpos]
  have hPa : (U128_MAX / b) * a ≤ U128_MAX - (U128_MAX / BIT0_FACTOR) := by
    have h1 : (U128_MAX / b) * a ≤ (U128_MAX / b) * (b - 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (U128_MAX / b) * (b - 1) = (U128_MAX / b) * b - U128_MAX / b := by
      rw [Nat.mul_sub, Nat.mul_one]
    have h3 : (U128_MAX / b) * b ≤ U128_MAX := Nat.div_mul_le_self U128_MAX b
    omega
  have heM : U128_MAX / BIT0_FACTOR ≤ U128_MAX := Nat.div_le_self _ _
  have hclose : U128_MAX - U128_MAX / BIT0_FACTOR < U128_MAX - (a - 1) := by omega
  exact Nat.lt_of_le_of_lt hPa hclose

end AmmMath.TickMath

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
    have hanti := ratioAtAbsTick_anti t.natAbs t'.natAbs habs hb
    have hpos := (sqrt_price_at_tick_well_defined t').1
    have hle1 : ratioAtAbsTick t.natAbs ≤ BIT0_FACTOR :=
      ratioAtAbsTick_le_BIT0 t.natAbs (by omega) (by omega)
    exact div_strictAnti _ _ hpos hanti hle1
  · by_cases ht' : 0 < t'
    · unfold sqrtPriceAtTick
      rw [ite_eq_right ht, ite_eq_left ht']
      have hpos' := (sqrt_price_at_tick_well_defined t').1
      have hbit : ratioAtAbsTick t'.natAbs ≤ BIT0_FACTOR :=
        ratioAtAbsTick_le_BIT0 t'.natAbs (by omega) (by omega)
      have hdiv_ge : U128_MAX / BIT0_FACTOR ≤ U128_MAX / ratioAtAbsTick t'.natAbs :=
        Nat.div_le_div_left hbit hpos'
      have hstrict : Q64 < U128_MAX / BIT0_FACTOR := by decide
      have hle : ratioAtAbsTick t.natAbs ≤ Q64 := ratioAtAbsTick_le_Q64 _
      omega
    · unfold sqrtPriceAtTick
      rw [ite_eq_right ht, ite_eq_right ht']
      have habs : t'.natAbs < t.natAbs := by omega
      have hb : t.natAbs ≤ 443636 := by omega
      exact ratioAtAbsTick_anti t'.natAbs t.natAbs habs hb
