import AmmMath.TickMath

open AmmMath.TickMath

private def lowList : List (Nat × Nat) :=
  [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000),
   (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000),
   (7, 0xfe5dee046a9a3800)]

private def highList : List (Nat × Nat) :=
  [(8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000),
   (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000),
   (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500),
   (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]

private def lowRatio (a : Nat) : Nat :=
  applyBits a lowList (if a.testBit 0 then BIT0_FACTOR else Q64)

private def prodSel (a : Nat) : List (Nat × Nat) → Nat
  | [] => 1
  | (i, c) :: rest => if a.testBit i then c * prodSel a rest else prodSel a rest

private def prodUnsel (a : Nat) : List (Nat × Nat) → Nat
  | [] => 1
  | (i, c) :: rest => if a.testBit i then prodUnsel a rest else c * prodUnsel a rest

private def cntSel (a : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, _) :: rest => if a.testBit i then cntSel a rest + 1 else cntSel a rest

private def cntUnsel (a : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, _) :: rest => if a.testBit i then cntUnsel a rest else cntUnsel a rest + 1

private def prodAll : List (Nat × Nat) → Nat
  | [] => 1
  | (_, c) :: rest => c * prodAll rest

private theorem q64_pos : 0 < Q64 := by decide

private theorem highList_facts :
    ∀ p ∈ highList, 8 ≤ p.1 ∧ p.2 ≤ Q64 := by decide

private theorem lowList_facts :
    ∀ p ∈ lowList, p.1 < 8 := by decide

private theorem applyBits_append (a : Nat) (l₁ l₂ : List (Nat × Nat)) (r : Nat) :
    applyBits a (l₁ ++ l₂) r = applyBits a l₂ (applyBits a l₁ r) := by
  induction l₁ generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [List.cons_append, applyBits]
    exact ih _

private theorem ratio_eq (a : Nat) :
    ratioAtAbsTick a = applyBits a highList (lowRatio a) := by
  unfold ratioAtAbsTick lowRatio
  have h : FACTORS = lowList ++ highList := rfl
  rw [h, applyBits_append]

private theorem testBit_low (a i : Nat) (hi : i < 8) :
    a.testBit i = (a % 256).testBit i := by
  have h := Nat.testBit_mod_two_pow a 8 i
  simp [hi] at h
  exact h.symm

private theorem testBit_high (h l j : Nat) (hl : l < 256) :
    (256 * h + l).testBit (8 + j) = h.testBit j := by
  unfold Nat.testBit
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have h1 : (2 : Nat) ^ (8 + j) = 256 * 2 ^ j := by rw [Nat.pow_add]
  rw [h1, ← Nat.div_div_eq_div_mul]
  have h2 : (256 * h + l) / 256 = h := by omega
  rw [h2]

private theorem applyBits_congr {a b : Nat} {l : List (Nat × Nat)}
    (h : ∀ p ∈ l, a.testBit p.1 = b.testBit p.1) (r : Nat) :
    applyBits a l r = applyBits b l r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hi : a.testBit i = b.testBit i := h (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = b.testBit q.1 :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [applyBits]
    rw [hi]
    exact ih hrest _

private theorem prodSel_congr {a b : Nat} {l : List (Nat × Nat)}
    (h : ∀ p ∈ l, a.testBit p.1 = b.testBit p.1) :
    prodSel a l = prodSel b l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hi : a.testBit i = b.testBit i := h (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = b.testBit q.1 :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [prodSel]
    rw [hi, ih hrest]

private theorem cntSel_congr {a b : Nat} {l : List (Nat × Nat)}
    (h : ∀ p ∈ l, a.testBit p.1 = b.testBit p.1) :
    cntSel a l = cntSel b l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hi : a.testBit i = b.testBit i := h (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = b.testBit q.1 :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [cntSel]
    rw [hi, ih hrest]

private theorem lowRatio_mod (a : Nat) : lowRatio a = lowRatio (a % 256) := by
  unfold lowRatio
  rw [testBit_low a 0 (by omega)]
  apply applyBits_congr
  intro p hp
  exact testBit_low a p.1 (lowList_facts p hp)

private theorem mulShift_mul_le (x c : Nat) : mulShift x c * Q64 ≤ x * c := by
  unfold mulShift
  exact Nat.div_mul_le_self _ _

private theorem mulShift_lower (x c : Nat) : x * c ≤ mulShift x c * Q64 + Q64 := by
  unfold mulShift
  have h1 : x * c = Q64 * (x * c / Q64) + (x * c) % Q64 := (Nat.div_add_mod _ _).symm
  have h2 : (x * c) % Q64 < Q64 := Nat.mod_lt _ q64_pos
  have e : Q64 * (x * c / Q64) = (x * c / Q64) * Q64 := Nat.mul_comm _ _
  omega

private theorem prodSel_le_pow (a : Nat) (l : List (Nat × Nat))
    (hl : ∀ p ∈ l, p.2 ≤ Q64) : prodSel a l ≤ Q64 ^ cntSel a l := by
  induction l with
  | nil => simp [prodSel, cntSel]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [prodSel, cntSel]
    split
    · rw [Nat.pow_succ']
      exact Nat.mul_le_mul hc (ih hrest)
    · exact ih hrest

private theorem applyBits_upper (a : Nat) (l : List (Nat × Nat)) (x : Nat) :
    applyBits a l x * Q64 ^ cntSel a l ≤ x * prodSel a l := by
  induction l generalizing x with
  | nil => simp [applyBits, cntSel, prodSel]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [applyBits, cntSel, prodSel]
    split
    · have h1 := ih (mulShift x c)
      have h2 : mulShift x c * Q64 ≤ x * c := mulShift_mul_le x c
      rw [Nat.pow_succ]
      calc applyBits a rest (mulShift x c) * (Q64 ^ cntSel a rest * Q64)
          = (applyBits a rest (mulShift x c) * Q64 ^ cntSel a rest) * Q64 := by grind
        _ ≤ (mulShift x c * prodSel a rest) * Q64 := Nat.mul_le_mul_right Q64 h1
        _ = (mulShift x c * Q64) * prodSel a rest := by grind
        _ ≤ (x * c) * prodSel a rest := Nat.mul_le_mul_right _ h2
        _ = x * (c * prodSel a rest) := by grind
    · exact ih x

private theorem applyBits_lower (a : Nat) (l : List (Nat × Nat))
    (hl : ∀ p ∈ l, p.2 ≤ Q64) (x : Nat) :
    x * prodSel a l ≤
      applyBits a l x * Q64 ^ cntSel a l + cntSel a l * Q64 ^ cntSel a l := by
  induction l generalizing x with
  | nil => simp [applyBits, cntSel, prodSel]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, cntSel, prodSel]
    split
    · have h1 := ih hrest (mulShift x c)
      have h2 : x * c ≤ mulShift x c * Q64 + Q64 := mulShift_lower x c
      have h3 : prodSel a rest ≤ Q64 ^ cntSel a rest := prodSel_le_pow a rest hrest
      rw [Nat.pow_succ]
      have step1 : x * (c * prodSel a rest)
          ≤ (mulShift x c * Q64 + Q64) * prodSel a rest := by
        have : x * (c * prodSel a rest) = (x * c) * prodSel a rest := by grind
        rw [this]
        exact Nat.mul_le_mul_right _ h2
      have step2 : (mulShift x c * Q64 + Q64) * prodSel a rest
          ≤ applyBits a rest (mulShift x c) * (Q64 ^ cntSel a rest * Q64)
            + (cntSel a rest + 1) * (Q64 ^ cntSel a rest * Q64) := by
        have e1 : (mulShift x c * Q64 + Q64) * prodSel a rest
            = (mulShift x c * prodSel a rest) * Q64 + Q64 * prodSel a rest := by grind
        have e2 : applyBits a rest (mulShift x c) * (Q64 ^ cntSel a rest * Q64)
            + (cntSel a rest + 1) * (Q64 ^ cntSel a rest * Q64)
            = (applyBits a rest (mulShift x c) * Q64 ^ cntSel a rest
              + cntSel a rest * Q64 ^ cntSel a rest) * Q64
              + Q64 ^ cntSel a rest * Q64 := by grind
        rw [e1, e2]
        have g1 : (mulShift x c * prodSel a rest) * Q64
            ≤ (applyBits a rest (mulShift x c) * Q64 ^ cntSel a rest
              + cntSel a rest * Q64 ^ cntSel a rest) * Q64 :=
          Nat.mul_le_mul_right Q64 h1
        have g2 : Q64 * prodSel a rest ≤ Q64 ^ cntSel a rest * Q64 := by
          rw [Nat.mul_comm (Q64 ^ cntSel a rest) Q64]
          exact Nat.mul_le_mul_left Q64 h3
        omega
      exact Nat.le_trans step1 step2
    · exact ih hrest x

private theorem prodSel_mul_prodUnsel (a : Nat) (l : List (Nat × Nat)) :
    prodSel a l * prodUnsel a l = prodAll l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [prodSel, prodUnsel, prodAll]
    split
    · calc (c * prodSel a rest) * prodUnsel a rest
          = c * (prodSel a rest * prodUnsel a rest) := by grind
        _ = c * prodAll rest := by rw [ih]
    · calc prodSel a rest * (c * prodUnsel a rest)
          = c * (prodSel a rest * prodUnsel a rest) := by grind
        _ = c * prodAll rest := by rw [ih]

private theorem prodUnsel_le_pow (a : Nat) (l : List (Nat × Nat))
    (hl : ∀ p ∈ l, p.2 ≤ Q64) : prodUnsel a l ≤ Q64 ^ cntUnsel a l := by
  induction l with
  | nil => simp [prodUnsel, cntUnsel]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [prodUnsel, cntUnsel]
    split
    · exact ih hrest
    · rw [Nat.pow_succ']
      exact Nat.mul_le_mul hc (ih hrest)

private theorem cntSel_add_cntUnsel (a : Nat) (l : List (Nat × Nat)) :
    cntSel a l + cntUnsel a l = l.length := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [cntSel, cntUnsel, List.length_cons]
    split <;> omega

private def checkSeg (P : Nat → Bool) : Nat → Nat → Bool := fun fuel =>
  Nat.rec (motive := fun _ => Nat → Bool) P
    (fun fuel ih lo => ih lo && ih (lo + 2 ^ fuel)) fuel

private theorem checkSeg_apply {P : Nat → Bool} :
    ∀ (fuel lo k : Nat), checkSeg P fuel lo = true → k < 2 ^ fuel →
      P (lo + k) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo k h hk
    simp at hk
    subst hk
    have e : checkSeg P 0 lo = P lo := rfl
    rw [e] at h
    simpa using h
  | succ fuel ih =>
    intro lo k h hk
    have hsplit : checkSeg P fuel lo = true ∧ checkSeg P fuel (lo + 2 ^ fuel) = true := by
      have : checkSeg P (fuel + 1) lo
          = (checkSeg P fuel lo && checkSeg P fuel (lo + 2 ^ fuel)) := rfl
      rw [this] at h
      exact Bool.and_eq_true_iff.mp h
    have hpow : (2 : Nat) ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by
      rw [Nat.pow_succ]; omega
    by_cases hk1 : k < 2 ^ fuel
    · exact ih lo k hsplit.1 hk1
    · have hk2 : k - 2 ^ fuel < 2 ^ fuel := by omega
      have := ih (lo + 2 ^ fuel) (k - 2 ^ fuel) hsplit.2 hk2
      have e : lo + 2 ^ fuel + (k - 2 ^ fuel) = lo + k := by omega
      rw [e] at this
      exact this

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lowCheck :
    checkSeg (fun l => if l < 255 then
      Nat.ble (lowRatio (l + 1) + 2 ^ 49) (lowRatio l) else true) 8 0 = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem bndCheck :
    checkSeg (fun h => if h < 1733 then
      Nat.blt (ratioAtAbsTick ((h + 1) * 256)) (ratioAtAbsTick (h * 256 + 255))
      else true) 11 0 = true := by
  decide

private theorem low_gap (l : Nat) (hl : l < 255) :
    lowRatio (l + 1) + 2 ^ 49 ≤ lowRatio l := by
  have h := checkSeg_apply 8 0 l lowCheck (by omega)
  simp only [Nat.zero_add] at h
  rw [ite_eq_left hl] at h
  exact Nat.le_of_ble_eq_true h

private theorem boundary_step (h : Nat) (hh : h < 1733) :
    ratioAtAbsTick ((h + 1) * 256) < ratioAtAbsTick (h * 256 + 255) := by
  have h1 := checkSeg_apply 11 0 h bndCheck (by omega)
  simp only [Nat.zero_add] at h1
  rw [ite_eq_left hh] at h1
  exact Nat.le_of_ble_eq_true h1

private theorem numeric_key :
    11 * Q64 ^ 11 < 2 ^ 49 * prodAll highList := by decide

private theorem step_within (a : Nat) (hl : a % 256 < 255) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  -- high bits of a and a+1 agree
  have hbits : ∀ p ∈ highList, a.testBit p.1 = (a + 1).testBit p.1 := by
    intro p hp
    have hi : 8 ≤ p.1 := (highList_facts p hp).1
    have e1 : a = 256 * (a / 256) + a % 256 := (Nat.div_add_mod a 256).symm.trans (by grind)
    have e2 : a + 1 = 256 * (a / 256) + (a % 256 + 1) := by omega
    have ei : p.1 = 8 + (p.1 - 8) := by omega
    have step1 : a.testBit p.1
        = (256 * (a / 256) + a % 256).testBit (8 + (p.1 - 8)) := by
      rw [← e1, ← ei]
    have step2 : (a + 1).testBit p.1
        = (256 * (a / 256) + (a % 256 + 1)).testBit (8 + (p.1 - 8)) := by
      rw [← e2, ← ei]
    rw [testBit_high _ _ _ (Nat.mod_lt a (by omega))] at step1
    rw [testBit_high _ _ _ (by omega : a % 256 + 1 < 256)] at step2
    rw [step1, step2]
  generalize hC : prodSel a highList = C
  generalize hm : cntSel a highList = m
  have hC' : prodSel (a + 1) highList = C := by rw [← hC]; exact (prodSel_congr hbits).symm
  have hm' : cntSel (a + 1) highList = m := by rw [← hm]; exact (cntSel_congr hbits).symm
  have hlen : highList.length = 11 := rfl
  have hm_le : m ≤ 11 := by
    have hcnt := cntSel_add_cntUnsel a highList
    rw [hm] at hcnt
    omega
  have hfact : ∀ p ∈ highList, p.2 ≤ Q64 := fun p hp => (highList_facts p hp).2
  -- key: m * Q64^m < 2^49 * C
  have hkey : m * Q64 ^ m < 2 ^ 49 * C := by
    have hprod : prodAll highList ≤ C * Q64 ^ (11 - m) := by
      have e1 : prodSel a highList * prodUnsel a highList = prodAll highList :=
        prodSel_mul_prodUnsel a highList
      have e2 : prodUnsel a highList ≤ Q64 ^ cntUnsel a highList :=
        prodUnsel_le_pow a highList hfact
      have e3 : cntUnsel a highList = 11 - m := by
        have hcnt := cntSel_add_cntUnsel a highList
        rw [hm] at hcnt
        omega
      calc prodAll highList = C * prodUnsel a highList := by
            rw [← hC]; exact e1.symm
        _ ≤ C * Q64 ^ (11 - m) := Nat.mul_le_mul_left C (e3 ▸ e2)
    by_cases hcon : m * Q64 ^ m < 2 ^ 49 * C
    · exact hcon
    exfalso
    have hcon : 2 ^ 49 * C ≤ m * Q64 ^ m := Nat.le_of_not_lt hcon
    have g1 : (2 ^ 49 * C) * Q64 ^ (11 - m) ≤ (m * Q64 ^ m) * Q64 ^ (11 - m) :=
      Nat.mul_le_mul_right _ hcon
    have g2 : 11 * Q64 ^ 11 < 2 ^ 49 * prodAll highList := numeric_key
    have g3 : 2 ^ 49 * prodAll highList ≤ (2 ^ 49 * C) * Q64 ^ (11 - m) := by
      calc 2 ^ 49 * prodAll highList ≤ 2 ^ 49 * (C * Q64 ^ (11 - m)) :=
            Nat.mul_le_mul_left _ hprod
        _ = (2 ^ 49 * C) * Q64 ^ (11 - m) := by grind
    have g4 : (m * Q64 ^ m) * Q64 ^ (11 - m) = m * Q64 ^ 11 := by
      have e : Q64 ^ m * Q64 ^ (11 - m) = Q64 ^ 11 := by
        rw [← Nat.pow_add, show m + (11 - m) = 11 by omega]
      calc (m * Q64 ^ m) * Q64 ^ (11 - m) = m * (Q64 ^ m * Q64 ^ (11 - m)) := by grind
        _ = m * Q64 ^ 11 := by rw [e]
    have g5 : m * Q64 ^ 11 ≤ 11 * Q64 ^ 11 := Nat.mul_le_mul_right _ hm_le
    omega
  -- bounds
  have hlow_a : lowRatio a = lowRatio (a % 256) := lowRatio_mod a
  have hlow_a1 : lowRatio (a + 1) = lowRatio (a % 256 + 1) := by
    rw [lowRatio_mod (a + 1)]
    have : (a + 1) % 256 = a % 256 + 1 := by omega
    rw [this]
  have hgap : lowRatio (a % 256 + 1) + 2 ^ 49 ≤ lowRatio (a % 256) :=
    low_gap (a % 256) hl
  rw [ratio_eq (a + 1), ratio_eq a, hlow_a, hlow_a1]
  generalize hx : lowRatio (a % 256) = x
  generalize hy : lowRatio (a % 256 + 1) = y
  rw [hx, hy] at hgap
  have hupper : applyBits (a + 1) highList y * Q64 ^ m ≤ y * C := by
    have := applyBits_upper (a + 1) highList y
    rw [hC', hm'] at this
    exact this
  have hlower : x * C ≤ applyBits a highList x * Q64 ^ m + m * Q64 ^ m := by
    have hlow := applyBits_lower a highList hfact x
    rw [hC, hm] at hlow
    exact hlow
  by_cases hcon : applyBits (a + 1) highList y < applyBits a highList x
  · exact hcon
  exfalso
  have hcon : applyBits a highList x ≤ applyBits (a + 1) highList y :=
    Nat.le_of_not_lt hcon
  have hmul : applyBits a highList x * Q64 ^ m
      ≤ applyBits (a + 1) highList y * Q64 ^ m :=
    Nat.mul_le_mul_right _ hcon
  have hgapC : (y + 2 ^ 49) * C ≤ x * C := Nat.mul_le_mul_right C hgap
  have e : (y + 2 ^ 49) * C = y * C + 2 ^ 49 * C := by grind
  omega

private theorem ratio_step (a : Nat) (ha : a < 443636) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  by_cases hl : a % 256 = 255
  · have hh : a / 256 < 1733 := by omega
    have e1 : a = (a / 256) * 256 + 255 := by omega
    have e2 : a + 1 = ((a / 256) + 1) * 256 := by omega
    have hstep := boundary_step (a / 256) hh
    rwa [← e2, ← e1] at hstep
  · exact step_within a (by omega)

private theorem ratio_antitone (a b : Nat) (hab : a < b) (hb : b ≤ 443636) :
    ratioAtAbsTick b < ratioAtAbsTick a := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d + 1 := ⟨b - a - 1, by omega⟩
  revert hb
  induction d generalizing a with
  | zero =>
    intro hb
    simp only [Nat.add_zero]
    exact ratio_step a (by omega)
  | succ d ih =>
    intro hb
    have h1 : ratioAtAbsTick (a + (d + 1) + 1) < ratioAtAbsTick (a + (d + 1)) :=
      ratio_step _ (by omega)
    have h2 : ratioAtAbsTick (a + (d + 1)) ≤ ratioAtAbsTick a := by
      by_cases hd : d = 0
      · subst hd
        have hstep := ratio_step a (by omega)
        have e : a + (0 + 1) = a + 1 := by omega
        rw [e]
        omega
      · have hstep := ih a (by omega)
        have e : a + (d + 1) = a + d + 1 := by omega
        rw [e]
        omega
    omega

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  have hwell := sqrt_price_at_tick_well_defined
  by_cases hpos : 0 < t
  · -- both positive: invert
    have hpos' : 0 < t' := by omega
    have hA : (t.natAbs : Int) = t := Int.natAbs_of_nonneg (by omega)
    have hB : (t'.natAbs : Int) = t' := Int.natAbs_of_nonneg (by omega)
    have hab : t.natAbs < t'.natAbs := by omega
    have hb : t'.natAbs ≤ 443636 := by
      unfold MAX_TICK at hhi
      omega
    have hratio : ratioAtAbsTick t'.natAbs < ratioAtAbsTick t.natAbs :=
      ratio_antitone _ _ hab hb
    have hrA_le : ratioAtAbsTick t.natAbs ≤ Q64 := (hwell t).2.1
    have hrB_pos : 0 < ratioAtAbsTick t'.natAbs := (hwell t').1
    unfold sqrtPriceAtTick
    rw [ite_eq_left hpos, ite_eq_left hpos']
    -- show U / rA + 1 ≤ U / rB
    have hge : ratioAtAbsTick t.natAbs - 1
        ≤ U128_MAX / ratioAtAbsTick t.natAbs := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < ratioAtAbsTick t.natAbs)]
      have g1 : (ratioAtAbsTick t.natAbs - 1) * ratioAtAbsTick t.natAbs
          ≤ (Q64 - 1) * Q64 :=
        Nat.mul_le_mul (by omega) hrA_le
      have g2 : (Q64 - 1) * Q64 ≤ U128_MAX := by decide
      omega
    have hle : U128_MAX / ratioAtAbsTick t.natAbs + 1
        ≤ U128_MAX / ratioAtAbsTick t'.natAbs := by
      rw [Nat.le_div_iff_mul_le hrB_pos]
      have g1 : (U128_MAX / ratioAtAbsTick t.natAbs)
          * ratioAtAbsTick t.natAbs ≤ U128_MAX :=
        Nat.div_mul_le_self _ _
      have e1 : (U128_MAX / ratioAtAbsTick t.natAbs + 1)
            * (ratioAtAbsTick t'.natAbs + 1)
          = (U128_MAX / ratioAtAbsTick t.natAbs + 1)
            * ratioAtAbsTick t'.natAbs
            + (U128_MAX / ratioAtAbsTick t.natAbs + 1) := by grind
      have e2 : (U128_MAX / ratioAtAbsTick t.natAbs + 1)
            * ratioAtAbsTick t.natAbs
          = (U128_MAX / ratioAtAbsTick t.natAbs)
            * ratioAtAbsTick t.natAbs
            + ratioAtAbsTick t.natAbs := by grind
      have g2 : (U128_MAX / ratioAtAbsTick t.natAbs + 1)
            * (ratioAtAbsTick t'.natAbs + 1)
          ≤ (U128_MAX / ratioAtAbsTick t.natAbs + 1)
            * ratioAtAbsTick t.natAbs :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    omega
  · by_cases hneg : t' ≤ 0
    · -- both non-positive
      have hA : (t.natAbs : Int) = -t := Int.ofNat_natAbs_of_nonpos (by omega)
      have hB : (t'.natAbs : Int) = -t' := Int.ofNat_natAbs_of_nonpos hneg
      have hab : t'.natAbs < t.natAbs := by omega
      have hb : t.natAbs ≤ 443636 := by
        unfold MIN_TICK at hlo
        omega
      have hratio : ratioAtAbsTick t.natAbs < ratioAtAbsTick t'.natAbs :=
        ratio_antitone _ _ hab hb
      unfold sqrtPriceAtTick
      rw [ite_eq_right hpos, ite_eq_right (by omega : ¬ 0 < t')]
      exact hratio
    · -- cross zero
      have ht : t ≤ 0 := by omega
      have ht' : 0 < t' := by omega
      have hle_t : sqrtPriceAtTick t ≤ Q64 := (hwell t).2.2.2.1 ht
      have hB : (t'.natAbs : Int) = t' := Int.natAbs_of_nonneg (by omega)
      have hb : t'.natAbs ≤ 443636 := by
        unfold MAX_TICK at hhi
        omega
      have hBpos : 0 < t'.natAbs := by omega
      have hratio : ratioAtAbsTick t'.natAbs < ratioAtAbsTick 0 :=
        ratio_antitone 0 _ hBpos hb
      have hr0 : ratioAtAbsTick 0 = Q64 := rfl
      have hrB_le : ratioAtAbsTick t'.natAbs ≤ Q64 - 1 := by omega
      have hrB_pos : 0 < ratioAtAbsTick t'.natAbs := (hwell t').1
      have hge : Q64 + 1 ≤ sqrtPriceAtTick t' := by
        unfold sqrtPriceAtTick
        rw [ite_eq_left ht']
        rw [Nat.le_div_iff_mul_le hrB_pos]
        have g1 : (Q64 + 1) * ratioAtAbsTick t'.natAbs
            ≤ (Q64 + 1) * (Q64 - 1) :=
          Nat.mul_le_mul_left _ hrB_le
        have g2 : (Q64 + 1) * (Q64 - 1) = U128_MAX := by decide
        omega
      omega
