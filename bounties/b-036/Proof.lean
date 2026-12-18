import AmmMath.TickMath

open AmmMath.TickMath

/- Auxiliary lemmas for `sqrtPriceAtTick_strictMono`.

Idea: `ratioAtAbsTick (a+1) < ratioAtAbsTick a` for `a < 443636`.
Let `k` be the least zero bit of `a` (the carry position).  Below `k`,
`a` has all ones and `a+1` all zeros; at `k` they swap; above `k` they
agree.  So after processing bits `≤ k`, the two runs hold concrete
values `x > y` with a relative gap `21001 * y ≤ 21000 * x`
(the gap is about `1/20000`, since one tick multiplies the ratio by
about `0.99995`).  The remaining (identical) factor steps preserve
this gap up to a loss of `21000` per step from the floor in `mulShift`,
while the final value is far larger than `21000 * 18`, so the strict
inequality survives. -/

private theorem aux_mulShift_mono (r r' c : Nat) (h : r ≤ r') :
    mulShift r c ≤ mulShift r' c :=
  Nat.div_le_div_right (Nat.mul_le_mul_right c h)

private theorem aux_mulShift_le_self (r c : Nat) (hc : c ≤ Q64) :
    mulShift r c ≤ r :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm Q64 r]; exact Nat.mul_le_mul_left r hc)

/-- One factor step preserves the relative gap, losing at most `21000`. -/
private theorem aux_gap_step (x y c m : Nat) (hc : c ≤ Q64) (hyx : y ≤ x)
    (h : 21001 * y ≤ 21000 * x + 21000 * m) :
    21001 * mulShift y c ≤ 21000 * mulShift x c + 21000 * (m + 1) ∧
    mulShift y c ≤ mulShift x c := by
  have hQ : 0 < Q64 := by unfold Q64; omega
  have hY : mulShift y c * Q64 ≤ y * c := Nat.div_mul_le_self _ _
  have hX : x * c < (mulShift x c + 1) * Q64 := by
    have hmod := Nat.mod_lt (x * c) hQ
    have hdiv := Nat.mod_add_div (x * c) Q64
    have e : (mulShift x c + 1) * Q64 = Q64 * mulShift x c + Q64 := by grind
    rw [e]; unfold mulShift at hdiv ⊢; omega
  have hcm : c * (21001 * y) ≤ c * (21000 * x + 21000 * m) :=
    Nat.mul_le_mul_left c h
  have e1 : c * (21001 * y) = 21001 * (y * c) := by grind
  have e2 : c * (21000 * x + 21000 * m) = 21000 * (x * c) + 21000 * (c * m) := by grind
  have hcm2 : c * m ≤ Q64 * m := Nat.mul_le_mul_right m hc
  have hmono : mulShift y c ≤ mulShift x c := aux_mulShift_mono y x c hyx
  refine ⟨?_, hmono⟩
  refine Nat.le_of_mul_le_mul_left ?_ hQ
  have e3 : Q64 * (21001 * mulShift y c) = 21001 * (mulShift y c * Q64) := by grind
  have e4 : Q64 * (21000 * mulShift x c + 21000 * (m + 1))
      = 21000 * (mulShift x c * Q64) + 21000 * (Q64 * m) + 21000 * Q64 := by grind
  have e5 : (mulShift x c + 1) * Q64 = mulShift x c * Q64 + Q64 := by grind
  rw [e3, e4]; omega

/-- Identical factor steps preserve the relative gap, losing `21000` per step. -/
private theorem aux_gap_applyBits (l : List (Nat × Nat)) (a x y m : Nat)
    (hl : ∀ p ∈ l, p.2 ≤ Q64) (hyx : y ≤ x)
    (h : 21001 * y ≤ 21000 * x + 21000 * m) :
    21001 * applyBits a l y ≤ 21000 * applyBits a l x + 21000 * (m + l.length) ∧
    applyBits a l y ≤ applyBits a l x := by
  induction l generalizing x y m with
  | nil => simp [applyBits]; omega
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 :=
      fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, List.length_cons]
    split
    · obtain ⟨h1, h2⟩ := aux_gap_step x y c m hc hyx h
      obtain ⟨g1, g2⟩ := ih _ _ (m + 1) hrest h2 h1
      constructor <;> omega
    · obtain ⟨g1, g2⟩ := ih _ _ m hrest hyx h
      constructor <;> omega

private theorem aux_applyAll_le_applyBits (a : Nat) (l : List (Nat × Nat))
    (hl : ∀ p ∈ l, p.2 ≤ Q64) (r r' : Nat) (h : r' ≤ r) :
    applyAll l r' ≤ applyBits a l r := by
  induction l generalizing r r' with
  | nil => exact h
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 :=
      fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyAll, applyBits]
    apply ih hrest
    split
    · exact aux_mulShift_mono _ _ _ h
    · exact Nat.le_trans (aux_mulShift_le_self _ _ hc) h

/-- If the starting gap holds and the final value is large compared with
the number of steps, the strict inequality survives all steps. -/
private theorem aux_gap_lt (l : List (Nat × Nat)) (a x y : Nat)
    (hl : ∀ p ∈ l, p.2 ≤ Q64) (hyx : y ≤ x)
    (hgap : 21001 * y ≤ 21000 * x)
    (hlow : 21000 * l.length < applyAll l y) :
    applyBits a l y < applyBits a l x := by
  obtain ⟨g1, g2⟩ := aux_gap_applyBits l a x y 0 hl hyx (by simpa using hgap)
  have hlow' : applyAll l y ≤ applyBits a l y :=
    aux_applyAll_le_applyBits a l hl y y (Nat.le_refl _)
  simp only [Nat.zero_add] at g1
  omega

private theorem aux_applyBits_append (a : Nat) (l₁ l₂ : List (Nat × Nat)) (r : Nat) :
    applyBits a (l₁ ++ l₂) r = applyBits a l₂ (applyBits a l₁ r) := by
  induction l₁ generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [List.cons_append, applyBits]
    exact ih _

private theorem aux_applyBits_all_true (a : Nat) (l : List (Nat × Nat)) (r : Nat)
    (h : ∀ p ∈ l, a.testBit p.1 = true) :
    applyBits a l r = applyAll l r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hi : a.testBit i = true := h (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = true :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, applyAll, hi, ite_true]
    exact ih _ hrest

private theorem aux_applyBits_all_false (a : Nat) (l : List (Nat × Nat)) (r : Nat)
    (h : ∀ p ∈ l, a.testBit p.1 = false) :
    applyBits a l r = r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hi : a.testBit i = false := h (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = false :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, hi]
    exact ih _ hrest

private theorem aux_applyBits_congr (a b : Nat) (l : List (Nat × Nat)) (r : Nat)
    (h : ∀ p ∈ l, b.testBit p.1 = a.testBit p.1) :
    applyBits b l r = applyBits a l r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hi : b.testBit i = a.testBit i := h (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, b.testBit q.1 = a.testBit q.1 :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, hi]
    exact ih _ hrest

/-- The carry position of `a + 1`: the least zero bit of `a`. -/
private theorem aux_exists_carry (a : Nat) :
    ∃ k, (∀ i < k, a.testBit i = true) ∧ a.testBit k = false ∧
      (∀ i < k, (a + 1).testBit i = false) ∧ (a + 1).testBit k = true ∧
      (∀ i > k, (a + 1).testBit i = a.testBit i) := by
  induction a using Nat.strongRecOn with
  | _ a ih =>
    by_cases h0 : a.testBit 0 = false
    · have hmod : a % 2 = 0 := by
        simp [Nat.testBit_zero] at h0; omega
      obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m := ⟨a / 2, by omega⟩
      refine ⟨0, by omega, h0, by omega, ?_, ?_⟩
      · simp [Nat.testBit_zero]
      · intro i hi
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have e1 : (2 * m + 1) / 2 = m := by omega
        have e2 : (2 * m) / 2 = m := by omega
        rw [show 2 * m + 1 = 2 * m + 1 from rfl, Nat.testBit_add_one,
          Nat.testBit_add_one, e1, e2]
    · have h0' : a.testBit 0 = true := by
        cases hb : a.testBit 0 with
        | false => exact absurd hb h0
        | true => rfl
      have hmod : a % 2 = 1 := by
        simp [Nat.testBit_zero] at h0'; omega
      obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m + 1 := ⟨a / 2, by omega⟩
      obtain ⟨k, hlt, hk, hlt1, hk1, hgt⟩ := ih m (by omega)
      have e1 : (2 * m + 1) / 2 = m := by omega
      have e2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      refine ⟨k + 1, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact h0'
        | succ j => rw [Nat.testBit_add_one, e1]; exact hlt j (by omega)
      · rw [Nat.testBit_add_one, e1]; exact hk
      · intro i hi
        cases i with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j => rw [Nat.testBit_add_one, e2]; exact hlt1 j (by omega)
      · rw [Nat.testBit_add_one, e2]; exact hk1
      · intro i hi
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [Nat.testBit_add_one, Nat.testBit_add_one, e2, e1]
        exact hgt j (by omega)

/-- One tick step, given the carry position `k ≥ 1` and the split of
`FACTORS` at `k`.  The three `decide`-able hypotheses are the concrete
gap and size checks for this `k`. -/
private theorem aux_ratio_step_split {a k c : Nat}
    {pre suf : List (Nat × Nat)}
    (hfact : FACTORS = pre ++ (k, c) :: suf)
    (hpre : ∀ p ∈ pre, a.testBit p.1 = true)
    (hpre1 : ∀ p ∈ pre, (a + 1).testBit p.1 = false)
    (hk_a : a.testBit k = false) (hk_a1 : (a + 1).testBit k = true)
    (hbit0_a : a.testBit 0 = true) (hbit0_a1 : (a + 1).testBit 0 = false)
    (hsuf : ∀ p ∈ suf, (a + 1).testBit p.1 = a.testBit p.1)
    (hsuf_le : ∀ p ∈ suf, p.2 ≤ Q64)
    (hgap : 21001 * c ≤ 21000 * applyAll pre BIT0_FACTOR)
    (hlow : 21000 * suf.length < applyAll suf c) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  have hQ : 0 < Q64 := by unfold Q64; omega
  have hra : ratioAtAbsTick a
      = applyBits a suf (applyAll pre BIT0_FACTOR) := by
    unfold ratioAtAbsTick
    rw [hfact, aux_applyBits_append, hbit0_a]
    simp only [ite_true]
    rw [aux_applyBits_all_true a pre BIT0_FACTOR hpre]
    simp only [applyBits, hk_a, Bool.false_eq_true, ite_false]
  have hra1 : ratioAtAbsTick (a + 1) = applyBits a suf c := by
    unfold ratioAtAbsTick
    rw [hfact, aux_applyBits_append, hbit0_a1]
    simp only [Bool.false_eq_true, ite_false]
    rw [aux_applyBits_all_false (a + 1) pre Q64 hpre1]
    simp only [applyBits, hk_a1, ite_true]
    have hmul : mulShift Q64 c = c := by
      unfold mulShift; exact Nat.mul_div_cancel_left c hQ
    rw [hmul, aux_applyBits_congr a (a + 1) suf c hsuf]
  rw [hra, hra1]
  exact aux_gap_lt suf a (applyAll pre BIT0_FACTOR) c hsuf_le
    (by omega) hgap hlow

private theorem aux_ratio_step (a : Nat) (ha : a < 443636) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  obtain ⟨k, hlt, hk_a, hlt1, hk_a1, hgt⟩ := aux_exists_carry a
  have hk_le : k ≤ 18 := by
    by_cases hcon : k ≤ 18
    · exact hcon
    exfalso
    have hle : 524287 ≤ a := by
      apply Nat.le_of_testBit
      intro i hi
      have hi2 : (2 ^ 19 - 1).testBit i = true := hi
      rw [Nat.testBit_two_pow_sub_one] at hi2
      simp at hi2
      exact hlt i (by omega)
    omega
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
      k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨
      k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- k = 0: seeds differ, all factor bits agree
    have hra : ratioAtAbsTick a = applyBits a FACTORS Q64 := by
      unfold ratioAtAbsTick; rw [hk_a]; simp
    have hra1 : ratioAtAbsTick (a + 1) = applyBits a FACTORS BIT0_FACTOR := by
      unfold ratioAtAbsTick; rw [hk_a1]
      simp only [ite_true]
      exact aux_applyBits_congr a (a + 1) FACTORS BIT0_FACTOR
        (fun p hp => hgt p.1 ((by decide : ∀ q ∈ FACTORS, 0 < q.1) p hp))
    rw [hra, hra1]
    exact aux_gap_lt FACTORS a Q64 BIT0_FACTOR (by decide) (by decide)
      (by decide) (by decide)
  · exact aux_ratio_step_split (a := a) (k := 1) (c := 0xfff97272373d4000)
      (pre := []) (suf := [(2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) rfl
      (by intro p hp; exact hlt p.1 ((by decide : ∀ q ∈ [], q.1 < 1) p hp))
      (by intro p hp; exact hlt1 p.1 ((by decide : ∀ q ∈ [], q.1 < 1) p hp))
      hk_a hk_a1 (hlt 0 (by omega)) (hlt1 0 (by omega))
      (by intro p hp; exact hgt p.1 ((by decide : ∀ q ∈ [(2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 1 < q.1) p hp))
      (by decide) (by decide) (by decide)
  · exact aux_ratio_step_split (a := a) (k := 2) (c := 0xfff2e50f5f657000)
      (pre := [(1, 0xfff97272373d4000)]) (suf := [(3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) rfl
      (by intro p hp; exact hlt p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000)], q.1 < 2) p hp))
      (by intro p hp; exact hlt1 p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000)], q.1 < 2) p hp))
      hk_a hk_a1 (hlt 0 (by omega)) (hlt1 0 (by omega))
      (by intro p hp; exact hgt p.1 ((by decide : ∀ q ∈ [(3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 2 < q.1) p hp))
      (by decide) (by decide) (by decide)
  · exact aux_ratio_step_split (a := a) (k := 3) (c := 0xffe5caca7e10f000)
      (pre := [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000)]) (suf := [(4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) rfl
      (by intro p hp; exact hlt p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000)], q.1 < 3) p hp))
      (by intro p hp; exact hlt1 p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000)], q.1 < 3) p hp))
      hk_a hk_a1 (hlt 0 (by omega)) (hlt1 0 (by omega))
      (by intro p hp; exact hgt p.1 ((by decide : ∀ q ∈ [(4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 3 < q.1) p hp))
      (by decide) (by decide) (by decide)
  · exact aux_ratio_step_split (a := a) (k := 4) (c := 0xffcb9843d60f7000)
      (pre := [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000)]) (suf := [(5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) rfl
      (by intro p hp; exact hlt p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000)], q.1 < 4) p hp))
      (by intro p hp; exact hlt1 p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000)], q.1 < 4) p hp))
      hk_a hk_a1 (hlt 0 (by omega)) (hlt1 0 (by omega))
      (by intro p hp; exact hgt p.1 ((by decide : ∀ q ∈ [(5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 4 < q.1) p hp))
      (by decide) (by decide) (by decide)
  · exact aux_ratio_step_split (a := a) (k := 5) (c := 0xff973b41fa98e800)
      (pre := [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000)]) (suf := [(6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) rfl
      (by intro p hp; exact hlt p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000)], q.1 < 5) p hp))
      (by intro p hp; exact hlt1 p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000)], q.1 < 5) p hp))
      hk_a hk_a1 (hlt 0 (by omega)) (hlt1 0 (by omega))
      (by intro p hp; exact hgt p.1 ((by decide : ∀ q ∈ [(6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 5 < q.1) p hp))
      (by decide) (by decide) (by decide)
  · exact aux_ratio_step_split (a := a) (k := 6) (c := 0xff2ea16466c9b000)
      (pre := [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800)]) (suf := [(7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) rfl
      (by intro p hp; exact hlt p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800)], q.1 < 6) p hp))
      (by intro p hp; exact hlt1 p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800)], q.1 < 6) p hp))
      hk_a hk_a1 (hlt 0 (by omega)) (hlt1 0 (by omega))
      (by intro p hp; exact hgt p.1 ((by decide : ∀ q ∈ [(7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 6 < q.1) p hp))
      (by decide) (by decide) (by decide)
  · exact aux_ratio_step_split (a := a) (k := 7) (c := 0xfe5dee046a9a3800)
      (pre := [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000)]) (suf := [(8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) rfl
      (by intro p hp; exact hlt p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000)], q.1 < 7) p hp))
      (by intro p hp; exact hlt1 p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000)], q.1 < 7) p hp))
      hk_a hk_a1 (hlt 0 (by omega)) (hlt1 0 (by omega))
      (by intro p hp; exact hgt p.1 ((by decide : ∀ q ∈ [(8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 7 < q.1) p hp))
      (by decide) (by decide) (by decide)
  · exact aux_ratio_step_split (a := a) (k := 8) (c := 0xfcbe86c7900bb000)
      (pre := [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800)]) (suf := [(9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) rfl
      (by intro p hp; exact hlt p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800)], q.1 < 8) p hp))
      (by intro p hp; exact hlt1 p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800)], q.1 < 8) p hp))
      hk_a hk_a1 (hlt 0 (by omega)) (hlt1 0 (by omega))
      (by intro p hp; exact hgt p.1 ((by decide : ∀ q ∈ [(9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 8 < q.1) p hp))
      (by decide) (by decide) (by decide)
  · exact aux_ratio_step_split (a := a) (k := 9) (c := 0xf987a7253ac65800)
      (pre := [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000)]) (suf := [(10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) rfl
      (by intro p hp; exact hlt p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000)], q.1 < 9) p hp))
      (by intro p hp; exact hlt1 p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000)], q.1 < 9) p hp))
      hk_a hk_a1 (hlt 0 (by omega)) (hlt1 0 (by omega))
      (by intro p hp; exact hgt p.1 ((by decide : ∀ q ∈ [(10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 9 < q.1) p hp))
      (by decide) (by decide) (by decide)
  · exact aux_ratio_step_split (a := a) (k := 10) (c := 0xf3392b0822bb6000)
      (pre := [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800)]) (suf := [(11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) rfl
      (by intro p hp; exact hlt p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800)], q.1 < 10) p hp))
      (by intro p hp; exact hlt1 p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800)], q.1 < 10) p hp))
      hk_a hk_a1 (hlt 0 (by omega)) (hlt1 0 (by omega))
      (by intro p hp; exact hgt p.1 ((by decide : ∀ q ∈ [(11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 10 < q.1) p hp))
      (by decide) (by decide) (by decide)
  · exact aux_ratio_step_split (a := a) (k := 11) (c := 0xe7159475a2caf000)
      (pre := [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000)]) (suf := [(12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) rfl
      (by intro p hp; exact hlt p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000)], q.1 < 11) p hp))
      (by intro p hp; exact hlt1 p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000)], q.1 < 11) p hp))
      hk_a hk_a1 (hlt 0 (by omega)) (hlt1 0 (by omega))
      (by intro p hp; exact hgt p.1 ((by decide : ∀ q ∈ [(12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 11 < q.1) p hp))
      (by decide) (by decide) (by decide)
  · exact aux_ratio_step_split (a := a) (k := 12) (c := 0xd097f3bdfd2f2000)
      (pre := [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000)]) (suf := [(13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) rfl
      (by intro p hp; exact hlt p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000)], q.1 < 12) p hp))
      (by intro p hp; exact hlt1 p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000)], q.1 < 12) p hp))
      hk_a hk_a1 (hlt 0 (by omega)) (hlt1 0 (by omega))
      (by intro p hp; exact hgt p.1 ((by decide : ∀ q ∈ [(13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 12 < q.1) p hp))
      (by decide) (by decide) (by decide)
  · exact aux_ratio_step_split (a := a) (k := 13) (c := 0xa9f746462d9f8000)
      (pre := [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000)]) (suf := [(14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) rfl
      (by intro p hp; exact hlt p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000)], q.1 < 13) p hp))
      (by intro p hp; exact hlt1 p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000)], q.1 < 13) p hp))
      hk_a hk_a1 (hlt 0 (by omega)) (hlt1 0 (by omega))
      (by intro p hp; exact hgt p.1 ((by decide : ∀ q ∈ [(14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 13 < q.1) p hp))
      (by decide) (by decide) (by decide)
  · exact aux_ratio_step_split (a := a) (k := 14) (c := 0x70d869a156f31c00)
      (pre := [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000)]) (suf := [(15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) rfl
      (by intro p hp; exact hlt p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000)], q.1 < 14) p hp))
      (by intro p hp; exact hlt1 p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000)], q.1 < 14) p hp))
      hk_a hk_a1 (hlt 0 (by omega)) (hlt1 0 (by omega))
      (by intro p hp; exact hgt p.1 ((by decide : ∀ q ∈ [(15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 14 < q.1) p hp))
      (by decide) (by decide) (by decide)
  · exact aux_ratio_step_split (a := a) (k := 15) (c := 0x31be135f97ed3200)
      (pre := [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00)]) (suf := [(16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) rfl
      (by intro p hp; exact hlt p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00)], q.1 < 15) p hp))
      (by intro p hp; exact hlt1 p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00)], q.1 < 15) p hp))
      hk_a hk_a1 (hlt 0 (by omega)) (hlt1 0 (by omega))
      (by intro p hp; exact hgt p.1 ((by decide : ∀ q ∈ [(16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 15 < q.1) p hp))
      (by decide) (by decide) (by decide)
  · exact aux_ratio_step_split (a := a) (k := 16) (c := 0x9aa508b5b85a500)
      (pre := [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200)]) (suf := [(17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) rfl
      (by intro p hp; exact hlt p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200)], q.1 < 16) p hp))
      (by intro p hp; exact hlt1 p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200)], q.1 < 16) p hp))
      hk_a hk_a1 (hlt 0 (by omega)) (hlt1 0 (by omega))
      (by intro p hp; exact hgt p.1 ((by decide : ∀ q ∈ [(17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 16 < q.1) p hp))
      (by decide) (by decide) (by decide)
  · exact aux_ratio_step_split (a := a) (k := 17) (c := 0x5d6af8dedc582c)
      (pre := [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500)]) (suf := [(18, 0x2216e584f5fa)]) rfl
      (by intro p hp; exact hlt p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500)], q.1 < 17) p hp))
      (by intro p hp; exact hlt1 p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500)], q.1 < 17) p hp))
      hk_a hk_a1 (hlt 0 (by omega)) (hlt1 0 (by omega))
      (by intro p hp; exact hgt p.1 ((by decide : ∀ q ∈ [(18, 0x2216e584f5fa)], 17 < q.1) p hp))
      (by decide) (by decide) (by decide)
  · exact aux_ratio_step_split (a := a) (k := 18) (c := 0x2216e584f5fa)
      (pre := [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c)]) (suf := []) rfl
      (by intro p hp; exact hlt p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c)], q.1 < 18) p hp))
      (by intro p hp; exact hlt1 p.1 ((by decide : ∀ q ∈ [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c)], q.1 < 18) p hp))
      hk_a hk_a1 (hlt 0 (by omega)) (hlt1 0 (by omega))
      (by intro p hp; exact hgt p.1 ((by decide : ∀ q ∈ [], 18 < q.1) p hp))
      (by decide) (by decide) (by decide)

private theorem aux_ratio_lt_of_lt {a b : Nat} (hab : a < b) (hb : b ≤ 443636) :
    ratioAtAbsTick b < ratioAtAbsTick a := by
  have key : ∀ d a, a + d ≤ 443636 → 0 < d →
      ratioAtAbsTick (a + d) < ratioAtAbsTick a := by
    intro d
    induction d with
    | zero => intro a _ hd; omega
    | succ d ih =>
      intro a ha _
      cases d with
      | zero =>
        simpa using aux_ratio_step a (by omega)
      | succ d =>
        have h1 := ih a (by omega) (by omega)
        have h2 := aux_ratio_step (a + (d + 1)) (by omega)
        have e : a + (d + 1 + 1) = (a + (d + 1)) + 1 := by omega
        rw [e]; omega
  have h := key (b - a) a (by omega) (by omega)
  rwa [show a + (b - a) = b by omega] at h

private theorem aux_ratio_pos_le (a : Nat) :
    0 < ratioAtAbsTick a ∧ ratioAtAbsTick a ≤ Q64 := by
  have h := sqrt_price_at_tick_well_defined (a : Int)
  simpa using ⟨h.1, h.2.1⟩

/-- `U128_MAX / r` is strictly antitone in `r` on `(0, Q64]`. -/
private theorem aux_u128_div_strict {ra rb : Nat} (hrb : 0 < rb)
    (h : rb < ra) (hra : ra ≤ Q64) :
    U128_MAX / ra < U128_MAX / rb := by
  have hra_pos : 0 < ra := by omega
  have hq : Q64 - 1 ≤ U128_MAX / ra := by
    rw [Nat.le_div_iff_mul_le hra_pos]
    calc (Q64 - 1) * ra ≤ (Q64 - 1) * Q64 :=
          Nat.mul_le_mul_left _ hra
      _ ≤ U128_MAX := by decide
  suffices hs : U128_MAX / ra + 1 ≤ U128_MAX / rb by omega
  rw [Nat.le_div_iff_mul_le hrb]
  have hmul : (U128_MAX / ra + 1) * rb ≤ (U128_MAX / ra + 1) * (ra - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hexp : (U128_MAX / ra + 1) * (ra - 1)
      = (U128_MAX / ra) * ra + ra - (U128_MAX / ra + 1) := by
    cases ra with
    | zero => simp
    | succ n => simp [Nat.add_mul, Nat.mul_add]; omega
  have hdiv : (U128_MAX / ra) * ra ≤ U128_MAX := Nat.div_mul_le_self _ _
  omega

private theorem aux_u128_div_gt_q64 {rb : Nat} (hrb : 0 < rb) (h : rb < Q64) :
    Q64 + 1 ≤ U128_MAX / rb := by
  rw [Nat.le_div_iff_mul_le hrb]
  calc (Q64 + 1) * rb ≤ (Q64 + 1) * (Q64 - 1) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = U128_MAX := by decide

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  unfold MIN_TICK at hlo
  unfold MAX_TICK at hhi
  by_cases ht' : t' ≤ 0
  · have hnat : t'.natAbs < t.natAbs := by omega
    have hle : t.natAbs ≤ 443636 := by omega
    unfold sqrtPriceAtTick
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact aux_ratio_lt_of_lt hnat hle
  · by_cases ht : 0 < t
    · have hnat : t.natAbs < t'.natAbs := by omega
      have hle : t'.natAbs ≤ 443636 := by omega
      unfold sqrtPriceAtTick
      rw [ite_eq_left ht, ite_eq_left (by omega)]
      exact aux_u128_div_strict (aux_ratio_pos_le _).1
        (aux_ratio_lt_of_lt hnat hle) (aux_ratio_pos_le _).2
    · have hle : t'.natAbs ≤ 443636 := by omega
      have hpos : 0 < t'.natAbs := by omega
      have hleft : sqrtPriceAtTick t ≤ Q64 := by
        unfold sqrtPriceAtTick
        rw [ite_eq_right (by omega)]
        exact (aux_ratio_pos_le _).2
      have hright : Q64 + 1 ≤ sqrtPriceAtTick t' := by
        unfold sqrtPriceAtTick
        rw [ite_eq_left (by omega)]
        apply aux_u128_div_gt_q64 (aux_ratio_pos_le _).1
        have h := aux_ratio_lt_of_lt hpos hle
        have h0 : ratioAtAbsTick 0 = Q64 := rfl
        omega
      omega
