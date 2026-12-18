import AmmMath.TickMath

namespace AmmMath.TickMath.StrictMonoProof

private theorem factors_le_q64 : ∀ p ∈ FACTORS, p.2 ≤ Q64 := by
  intro p hp
  simp only [FACTORS, List.mem_cons, List.not_mem_nil, or_false] at hp
  unfold Q64
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (subst h; simp only; omega)

private theorem mulShift_le_self' (r c : Nat) (hc : c ≤ Q64) : mulShift r c ≤ r :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm Q64 r]; exact Nat.mul_le_mul_left r hc)

private theorem mulShift_gap (r1 r2 d c : Nat) (h : r1 + d ≤ r2) :
    mulShift r1 c + mulShift d c ≤ mulShift r2 c := by
  unfold mulShift
  have hq : 0 < Q64 := by unfold Q64; decide
  apply (Nat.le_div_iff_mul_le hq).mpr
  rw [Nat.add_mul]
  have h1 : r1 * c / Q64 * Q64 ≤ r1 * c := Nat.div_mul_le_self _ _
  have h2 : d * c / Q64 * Q64 ≤ d * c := Nat.div_mul_le_self _ _
  have h3 : (r1 + d) * c ≤ r2 * c := Nat.mul_le_mul_right c h
  rw [Nat.add_mul] at h3
  omega

private theorem applyBits_congr (a b : Nat) (l : List (Nat × Nat)) (r : Nat)
    (h : ∀ p ∈ l, a.testBit p.1 = b.testBit p.1) :
    applyBits a l r = applyBits b l r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hi : a.testBit i = b.testBit i := h (i, c) (List.mem_cons_self ..)
    simp only [applyBits, hi]
    exact ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem applyBits_append (a : Nat) (l1 l2 : List (Nat × Nat)) (r : Nat) :
    applyBits a (l1 ++ l2) r = applyBits a l2 (applyBits a l1 r) := by
  induction l1 generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [List.cons_append, applyBits]
    exact ih _

private theorem applyBits_all_true (a : Nat) (l : List (Nat × Nat)) (r : Nat)
    (h : ∀ p ∈ l, a.testBit p.1 = true) :
    applyBits a l r = applyAll l r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hi : a.testBit i = true := h (i, c) (List.mem_cons_self ..)
    simp only [applyBits, applyAll, hi, ↓reduceIte]
    exact ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem applyBits_all_false (a : Nat) (l : List (Nat × Nat)) (r : Nat)
    (h : ∀ p ∈ l, a.testBit p.1 = false) :
    applyBits a l r = r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hi : a.testBit i = false := h (i, c) (List.mem_cons_self ..)
    simp only [applyBits, hi, Bool.false_eq_true, ↓reduceIte]
    exact ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem applyBits_gap (a : Nat) (l : List (Nat × Nat)) (hl : ∀ p ∈ l, p.2 ≤ Q64)
    (r1 r2 d : Nat) (h : r1 + d ≤ r2) :
    applyBits a l r1 + applyAll l d ≤ applyBits a l r2 := by
  induction l generalizing r1 r2 d with
  | nil => exact h
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, applyAll]
    cases a.testBit i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hrest r1 r2 (mulShift d c) (Nat.le_trans (Nat.add_le_add_left (mulShift_le_self' d c hc) r1) h)
    · simp only [↓reduceIte]
      exact ih hrest (mulShift r1 c) (mulShift r2 c) (mulShift d c) (mulShift_gap r1 r2 d c h)

private theorem carry_decomp (n : Nat) :
    ∀ a, a < 2 ^ n - 1 → ∃ k < n, ∃ q, a = q * 2 ^ (k + 1) + (2 ^ k - 1) := by
  induction n with
  | zero => intro a ha; omega
  | succ n ih =>
    intro a ha
    by_cases he : a % 2 = 0
    · refine ⟨0, Nat.zero_lt_succ n, a / 2, ?_⟩
      simp only [Nat.zero_add, Nat.pow_one, Nat.pow_zero, Nat.sub_self, Nat.add_zero]
      omega
    · have hhalf : a / 2 < 2 ^ n - 1 := by
        have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      obtain ⟨k, hk, q, hq⟩ := ih (a / 2) hhalf
      refine ⟨k + 1, Nat.succ_lt_succ hk, q, ?_⟩
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hp2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hmul : q * 2 ^ (k + 1 + 1) = 2 * (q * 2 ^ (k + 1)) := by
        rw [hp2, ← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
      have ha_eq : a = 2 * (a / 2) + 1 := by omega
      rw [ha_eq, hq, Nat.mul_add, ← hmul, hp1]
      omega

private theorem testBit_eq_div_mod (x j : Nat) : x.testBit j = ((x / 2 ^ j) % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  cases h : (x / 2 ^ j) % 2 with
  | zero => rfl
  | succ m =>
    have : (x / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
    have : m = 0 := by omega
    subst this; rfl

private theorem carry_bits (k q : Nat) :
    let a := q * 2 ^ (k + 1) + (2 ^ k - 1)
    (∀ j < k, a.testBit j = true ∧ (a + 1).testBit j = false) ∧
    (a.testBit k = false ∧ (a + 1).testBit k = true) ∧
    (∀ j, k < j → a.testBit j = (a + 1).testBit j) := by
  intro a
  have h1k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have ha1 : a + 1 = q * 2 ^ (k + 1) + 2 ^ k := by dsimp [a]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hj)]
    have hpow1 : 2 ^ (k + 1) = 2 ^ j * 2 ^ (k + 1 - j) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
    have h1j : 1 ≤ 2 ^ j := hpos
    have h2 : 2 ∣ 2 ^ (k - j) := by
      have : k - j = (k - j - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    have h2' : 2 ∣ 2 ^ (k + 1 - j) := by
      have : k + 1 - j = (k - j) + 1 := by omega
      rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    obtain ⟨u, hu⟩ := h2
    obtain ⟨v, hv⟩ := h2'
    have hdiv_a : a / 2 ^ j = q * 2 ^ (k + 1 - j) + (2 ^ (k - j) - 1) := by
      have hdecomp : a = 2 ^ j * (q * 2 ^ (k + 1 - j) + (2 ^ (k - j) - 1)) + (2 ^ j - 1) := by
        dsimp [a]
        have hu1 : 1 ≤ 2 ^ (k - j) := Nat.one_le_two_pow
        rw [Nat.mul_comm (2 ^ j), Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ (k + 1 - j)) (2 ^ j), ← hpow1]
        have hsub : (2 ^ (k - j) - 1) * 2 ^ j + 2 ^ j = 2 ^ k := by
          rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm (2 ^ (k - j)) (2 ^ j), ← hpow]
          exact Nat.sub_add_cancel (by rw [hpow]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
        omega
      rw [hdecomp, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega : 2 ^ j - 1 < 2 ^ j), Nat.add_zero]
    have hdiv_a1 : (a + 1) / 2 ^ j = q * 2 ^ (k + 1 - j) + 2 ^ (k - j) := by
      have hdecomp : a + 1 = (q * 2 ^ (k + 1 - j) + 2 ^ (k - j)) * 2 ^ j := by
        rw [ha1, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ (k + 1 - j)) (2 ^ j), ← hpow1,
          Nat.mul_comm (2 ^ (k - j)) (2 ^ j), ← hpow]
      rw [hdecomp, Nat.mul_div_cancel _ hpos]
    have hqv : q * (2 * v) = 2 * (q * v) := by rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
    constructor
    · rw [testBit_eq_div_mod, hdiv_a, hu, hv, hqv]
      have hu0 : 1 ≤ u := by
        have := Nat.two_pow_pos (k - j); omega
      have hmod : (2 * (q * v) + (2 * u - 1)) % 2 = 1 := by omega
      simp [hmod]
    · rw [testBit_eq_div_mod, hdiv_a1, hu, hv, hqv]
      have hmod : (2 * (q * v) + 2 * u) % 2 = 0 := by omega
      simp [hmod]
  · have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv_a : a / 2 ^ k = 2 * q := by
      have : a = 2 ^ k * (2 * q) + (2 ^ k - 1) := by
        dsimp [a]; rw [hp1, Nat.mul_comm (2 ^ k), ← Nat.mul_assoc, Nat.mul_comm q 2]
      rw [this, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hdiv_a1 : (a + 1) / 2 ^ k = 2 * q + 1 := by
      have : a + 1 = (2 * q + 1) * 2 ^ k := by
        rw [ha1, hp1, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm q 2]
      rw [this, Nat.mul_div_cancel _ hpos]
    constructor
    · rw [testBit_eq_div_mod, hdiv_a]; simp
    · rw [testBit_eq_div_mod, hdiv_a1]; simp
  · intro j hj
    rw [testBit_eq_div_mod, testBit_eq_div_mod]
    have hpow : 2 ^ j = 2 ^ (k + 1) * 2 ^ (j - (k + 1)) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
    have hlt1 : 2 ^ k - 1 < 2 ^ (k + 1) := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hlt2 : 2 ^ k < 2 ^ (k + 1) := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hda : a / 2 ^ (k + 1) = q := by
      dsimp [a]
      rw [Nat.mul_comm q (2 ^ (k + 1)), Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt1, Nat.add_zero]
    have hda1 : (a + 1) / 2 ^ (k + 1) = q := by
      rw [ha1, Nat.mul_comm q (2 ^ (k + 1)), Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt2, Nat.add_zero]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hda, hda1]

private theorem factors_len : FACTORS.length = 18 := rfl

private theorem factors_index (m : Fin 18) :
    (∀ p ∈ FACTORS.take m.val, p.1 < m.val + 1) ∧
    (FACTORS[m.val]'(by rw [factors_len]; exact m.isLt)).1 = m.val + 1 ∧
    (∀ p ∈ FACTORS.drop (m.val + 1), m.val + 1 < p.1) := by
  revert m
  decide

private theorem factors_gap_check :
    (BIT0_FACTOR < Q64 ∧ 0 < applyAll FACTORS (Q64 - BIT0_FACTOR)) ∧
    ∀ m : Fin 18,
      let hi := applyAll (FACTORS.take m.val) BIT0_FACTOR
      let lo := mulShift Q64 (FACTORS[m.val]'(by rw [factors_len]; exact m.isLt)).2
      lo < hi ∧ 0 < applyAll (FACTORS.drop (m.val + 1)) (hi - lo) := by
  decide

private theorem ratioAtAbsTick_step (a : Nat) (ha : a < 443636) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  have ha19 : a < 2 ^ 19 - 1 := by omega
  obtain ⟨k, hk, q, rfl⟩ := carry_decomp 19 a ha19
  obtain ⟨hlo, ⟨hk0, hk1⟩, hhi⟩ := carry_bits k q
  cases k with
  | zero =>
    unfold ratioAtAbsTick
    simp only [hk0, hk1, Bool.false_eq_true, ↓reduceIte]
    have hcongr : applyBits (q * 2 ^ (0 + 1) + (2 ^ 0 - 1) + 1) FACTORS BIT0_FACTOR =
        applyBits (q * 2 ^ (0 + 1) + (2 ^ 0 - 1)) FACTORS BIT0_FACTOR := by
      apply applyBits_congr
      intro p hp
      have hp0 : 0 < p.1 := by
        simp only [FACTORS, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          (subst h; decide)
      exact (hhi p.1 hp0).symm
    rw [hcongr]
    have hgap := applyBits_gap (q * 2 ^ (0 + 1) + (2 ^ 0 - 1)) FACTORS factors_le_q64
      BIT0_FACTOR Q64 (Q64 - BIT0_FACTOR) (by have := factors_gap_check.1.1; omega)
    have hpos := factors_gap_check.1.2
    omega
  | succ m =>
    have hm : m < 18 := by omega
    have hmlen : m < FACTORS.length := by rw [factors_len]; exact hm
    obtain ⟨hpreIdx, hmidIdx, hsufIdx⟩ := factors_index ⟨m, hm⟩
    obtain ⟨hcmp, hpos⟩ := factors_gap_check.2 ⟨m, hm⟩
    dsimp only at hpreIdx hmidIdx hsufIdx hcmp hpos
    have h0 := hlo 0 (Nat.zero_lt_succ m)
    unfold ratioAtAbsTick
    simp only [h0.1, h0.2, Bool.false_eq_true, ↓reduceIte]
    have hsplit : FACTORS = FACTORS.take m ++ [FACTORS[m]'hmlen] ++ FACTORS.drop (m + 1) := by
      have h1 : FACTORS.take m ++ FACTORS.drop m = FACTORS := List.take_append_drop m FACTORS
      rw [List.drop_eq_getElem_cons hmlen] at h1
      exact h1.symm.trans (by simp)
    let x := q * 2 ^ (m + 1 + 1) + (2 ^ (m + 1) - 1)
    change applyBits (x + 1) FACTORS Q64 < applyBits x FACTORS BIT0_FACTOR
    rw [hsplit, applyBits_append, applyBits_append, applyBits_append, applyBits_append]
    have hxa : applyBits x (FACTORS.take m) BIT0_FACTOR = applyAll (FACTORS.take m) BIT0_FACTOR :=
      applyBits_all_true x (FACTORS.take m) BIT0_FACTOR (fun p hp => (hlo p.1 (hpreIdx p hp)).1)
    have hxb : applyBits (x + 1) (FACTORS.take m) Q64 = Q64 :=
      applyBits_all_false (x + 1) (FACTORS.take m) Q64 (fun p hp => (hlo p.1 (hpreIdx p hp)).2)
    rw [hxa, hxb]
    have hmid_x : applyBits x [FACTORS[m]'hmlen] (applyAll (FACTORS.take m) BIT0_FACTOR) =
        applyAll (FACTORS.take m) BIT0_FACTOR := by
      show (if x.testBit (FACTORS[m]'hmlen).1 then mulShift (applyAll (FACTORS.take m) BIT0_FACTOR) (FACTORS[m]'hmlen).2 else applyAll (FACTORS.take m) BIT0_FACTOR) = _
      rw [hmidIdx]
      change (if (q * 2 ^ (m + 1 + 1) + (2 ^ (m + 1) - 1)).testBit (m + 1) then _ else _) = _
      rw [hk0]; rfl
    have hmid_x1 : applyBits (x + 1) [FACTORS[m]'hmlen] Q64 =
        mulShift Q64 (FACTORS[m]'hmlen).2 := by
      show (if (x + 1).testBit (FACTORS[m]'hmlen).1 then mulShift Q64 (FACTORS[m]'hmlen).2 else Q64) = _
      rw [hmidIdx]
      change (if (q * 2 ^ (m + 1 + 1) + (2 ^ (m + 1) - 1) + 1).testBit (m + 1) then _ else _) = _
      rw [hk1]; rfl
    rw [hmid_x, hmid_x1]
    have hcongr : applyBits (x + 1) (FACTORS.drop (m + 1)) (mulShift Q64 (FACTORS[m]'hmlen).2) =
        applyBits x (FACTORS.drop (m + 1)) (mulShift Q64 (FACTORS[m]'hmlen).2) := by
      apply applyBits_congr
      intro p hp
      exact (hhi p.1 (hsufIdx p hp)).symm
    rw [hcongr]
    have hsuf_le : ∀ p ∈ FACTORS.drop (m + 1), p.2 ≤ Q64 :=
      fun p hp => factors_le_q64 p (List.mem_of_mem_drop hp)
    have hgap := applyBits_gap x (FACTORS.drop (m + 1)) hsuf_le
      (mulShift Q64 (FACTORS[m]'hmlen).2)
      (applyAll (FACTORS.take m) BIT0_FACTOR)
      (applyAll (FACTORS.take m) BIT0_FACTOR - mulShift Q64 (FACTORS[m]'hmlen).2)
      (by omega)
    omega

private theorem ratioAtAbsTick_strictAnti (a b : Nat) (hlt : a < b) (hb : b ≤ 443636) :
    ratioAtAbsTick b < ratioAtAbsTick a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hstep := ratioAtAbsTick_step b (by omega)
    by_cases heq : a = b
    · subst heq; exact hstep
    · exact Nat.lt_trans hstep (ih (by omega) (by omega))

private theorem u128_div_strictAnti (r1 r2 : Nat) (h1 : 0 < r1) (hlt : r1 < r2) (h2 : r2 ≤ Q64) :
    U128_MAX / r2 < U128_MAX / r1 := by
  let q := U128_MAX / r2
  have hq_ge : Q64 - 1 ≤ q := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have hm : (Q64 - 1) * r2 ≤ (Q64 - 1) * Q64 := Nat.mul_le_mul_left _ h2
    unfold Q64 at hm ⊢; unfold U128_MAX; omega
  have hr1_le_q : r1 ≤ q := by omega
  have hqm : q * r2 ≤ U128_MAX := Nat.div_mul_le_self U128_MAX r2
  have hmul : (q + 1) * r1 ≤ U128_MAX := by
    rw [Nat.add_mul, Nat.one_mul]
    have hq1 : q * r1 + q = q * (r1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
    have hq2 : q * (r1 + 1) ≤ q * r2 := Nat.mul_le_mul_left q hlt
    omega
  have hle : q + 1 ≤ U128_MAX / r1 := (Nat.le_div_iff_mul_le h1).mpr hmul
  omega

private theorem price_zero_lt_one : sqrtPriceAtTick 0 < sqrtPriceAtTick 1 := by
  decide

end AmmMath.TickMath.StrictMonoProof

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  unfold MIN_TICK at hlo
  unfold MAX_TICK at hhi
  by_cases ht' : t' ≤ 0
  · have ht : t ≤ 0 := by omega
    unfold sqrtPriceAtTick
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact AmmMath.TickMath.StrictMonoProof.ratioAtAbsTick_strictAnti t'.natAbs t.natAbs (by omega) (by omega)
  · by_cases ht : t ≤ 0
    · have hp0 : sqrtPriceAtTick t ≤ sqrtPriceAtTick 0 := by
        by_cases h0 : t = 0
        · subst h0; exact Nat.le_refl _
        · unfold sqrtPriceAtTick
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          exact Nat.le_of_lt (AmmMath.TickMath.StrictMonoProof.ratioAtAbsTick_strictAnti 0 t.natAbs (by omega) (by omega))
      have hp1 : sqrtPriceAtTick 1 ≤ sqrtPriceAtTick t' := by
        by_cases h1 : t' = 1
        · subst h1; exact Nat.le_refl _
        · unfold sqrtPriceAtTick
          rw [ite_eq_left (by omega), ite_eq_left (by omega)]
          have hw := sqrt_price_at_tick_well_defined t'
          have hw1 := sqrt_price_at_tick_well_defined 1
          have hanti := AmmMath.TickMath.StrictMonoProof.ratioAtAbsTick_strictAnti 1 t'.natAbs (by omega) (by omega)
          exact Nat.le_of_lt (AmmMath.TickMath.StrictMonoProof.u128_div_strictAnti _ _ hw.1 hanti hw1.2.1)
      exact Nat.lt_of_le_of_lt hp0 (Nat.lt_of_lt_of_le AmmMath.TickMath.StrictMonoProof.price_zero_lt_one hp1)
    · unfold sqrtPriceAtTick
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      have hw := sqrt_price_at_tick_well_defined t
      have hw' := sqrt_price_at_tick_well_defined t'
      have hanti := AmmMath.TickMath.StrictMonoProof.ratioAtAbsTick_strictAnti t.natAbs t'.natAbs (by omega) (by omega)
      exact AmmMath.TickMath.StrictMonoProof.u128_div_strictAnti _ _ hw'.1 hanti hw.2.1
