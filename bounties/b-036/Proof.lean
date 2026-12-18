import AmmMath.TickMath

open AmmMath.TickMath

/-- Product of the factors for the set bits of `a` among `l`. -/
private def prodBits (a : Nat) : List (Nat × Nat) → Nat
  | [] => 1
  | (i, c) :: rest => (if a.testBit i then c else 1) * prodBits a rest

/-- Number of set bits of `a` among `l`. -/
private def cntBits (a : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, _) :: rest => (if a.testBit i then 1 else 0) + cntBits a rest

private def seed (a : Nat) : Nat := if a.testBit 0 then BIT0_FACTOR else Q64

/-- Exact numerator of the ratio: `ratioAtAbsTick a ≈ pval a / Q64 ^ mval a`. -/
private def pval (a : Nat) : Nat := seed a * prodBits a FACTORS

private def mval (a : Nat) : Nat := cntBits a FACTORS

private theorem factors_le : ∀ p ∈ FACTORS, p.2 ≤ Q64 := by decide

private theorem q64_pos : 0 < Q64 := by decide

private theorem prod_le_pow : ∀ (l : List (Nat × Nat)), (∀ p ∈ l, p.2 ≤ Q64) →
    ∀ a, prodBits a l ≤ Q64 ^ cntBits a l := by
  intro l
  induction l with
  | nil => intro _ a; simp [prodBits, cntBits]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    intro hl a
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    by_cases hb : a.testBit i = true
    · simp only [prodBits, cntBits, hb, ite_true]
      calc c * prodBits a rest ≤ Q64 * Q64 ^ cntBits a rest :=
            Nat.mul_le_mul hc (ih hrest a)
        _ = Q64 ^ (1 + cntBits a rest) := by rw [Nat.pow_add]; simp
    · have hb' : a.testBit i = false := by cases h : a.testBit i <;> simp_all
      simp [prodBits, cntBits, hb']
      exact ih hrest a

/-- The floored factor steps lose less than one unit of the final ratio each:
`r * prod / Q64 ^ cnt - cnt ≤ applyBits a l r ≤ r * prod / Q64 ^ cnt`. -/
private theorem applyBits_bounds : ∀ (l : List (Nat × Nat)), (∀ p ∈ l, p.2 ≤ Q64) →
    ∀ a r, applyBits a l r * Q64 ^ cntBits a l ≤ r * prodBits a l ∧
      r * prodBits a l ≤ (applyBits a l r + cntBits a l) * Q64 ^ cntBits a l := by
  intro l
  induction l with
  | nil => intro _ a r; simp [applyBits, prodBits, cntBits]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    intro hl a r
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    by_cases hb : a.testBit i = true
    · obtain ⟨ih1, ih2⟩ := ih hrest a (mulShift r c)
      have hdiv_le : mulShift r c * Q64 ≤ r * c := Nat.div_mul_le_self _ _
      have hdiv_lt : r * c ≤ (mulShift r c + 1) * Q64 := by
        unfold mulShift
        exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul q64_pos).mp (Nat.lt_succ_self _))
      simp only [applyBits, prodBits, cntBits, hb, ite_true]
      constructor
      · calc applyBits a rest (mulShift r c) * Q64 ^ (1 + cntBits a rest)
            = (applyBits a rest (mulShift r c) * Q64 ^ cntBits a rest) * Q64 := by
              rw [Nat.pow_add]; simp; ac_rfl
          _ ≤ (mulShift r c * prodBits a rest) * Q64 := Nat.mul_le_mul_right _ ih1
          _ = prodBits a rest * (mulShift r c * Q64) := by ac_rfl
          _ ≤ prodBits a rest * (r * c) := Nat.mul_le_mul_left _ hdiv_le
          _ = r * (c * prodBits a rest) := by ac_rfl
      · calc r * (c * prodBits a rest) = prodBits a rest * (r * c) := by ac_rfl
          _ ≤ prodBits a rest * ((mulShift r c + 1) * Q64) :=
              Nat.mul_le_mul_left _ hdiv_lt
          _ = Q64 * (mulShift r c * prodBits a rest + prodBits a rest) := by grind
          _ ≤ Q64 * ((applyBits a rest (mulShift r c) + cntBits a rest)
                * Q64 ^ cntBits a rest + Q64 ^ cntBits a rest) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add ih2 (prod_le_pow rest hrest a))
          _ = (applyBits a rest (mulShift r c) + (1 + cntBits a rest))
                * Q64 ^ (1 + cntBits a rest) := by
              rw [Nat.pow_add]; grind
    · have hb' : a.testBit i = false := by cases h : a.testBit i <;> simp_all
      simp [applyBits, prodBits, cntBits, hb']
      exact ih hrest a r

private theorem ratio_bounds (a : Nat) :
    ratioAtAbsTick a * Q64 ^ mval a ≤ pval a ∧
      pval a ≤ (ratioAtAbsTick a + mval a) * Q64 ^ mval a :=
  applyBits_bounds FACTORS factors_le a (seed a)

private theorem cnt_le_length : ∀ (l : List (Nat × Nat)) (a : Nat),
    cntBits a l ≤ l.length := by
  intro l
  induction l with
  | nil => intro a; simp [cntBits]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    intro a
    have hih := ih a
    simp only [cntBits, List.length_cons]
    split <;> omega

private theorem mval_le (a : Nat) : mval a ≤ 18 := cnt_le_length FACTORS a

private theorem mulShift_le_self' (r c : Nat) (hc : c ≤ Q64) : mulShift r c ≤ r :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm Q64 r]; exact Nat.mul_le_mul_left r hc)

private theorem mulShift_mono' (r r' c : Nat) (h : r ≤ r') :
    mulShift r c ≤ mulShift r' c :=
  Nat.div_le_div_right (Nat.mul_le_mul_right c h)

private theorem applyBits_ge : ∀ (l : List (Nat × Nat)), (∀ p ∈ l, p.2 ≤ Q64) →
    ∀ a r r', r' ≤ r → applyAll l r' ≤ applyBits a l r := by
  intro l
  induction l with
  | nil => intro _ a r r' h; exact h
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    intro hl a r r' h
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyAll, applyBits]
    apply ih hrest
    split
    · exact mulShift_mono' _ _ _ h
    · exact Nat.le_trans (mulShift_le_self' _ _ hc) h

private theorem ratio_ge (a : Nat) : 76162531 ≤ ratioAtAbsTick a := by
  have hseed : BIT0_FACTOR ≤ seed a := by
    unfold seed; split
    · exact Nat.le_refl _
    · decide
  have hall : applyAll FACTORS BIT0_FACTOR = 76162531 := rfl
  have h := applyBits_ge FACTORS factors_le a (seed a) BIT0_FACTOR hseed
  rw [hall] at h
  exact h

private theorem first_false (a : Nat) : ∀ n,
    (∃ k, k < n ∧ a.testBit k = false ∧ ∀ i < k, a.testBit i = true) ∨
      ∀ i < n, a.testBit i = true := by
  intro n
  induction n with
  | zero => exact Or.inr (fun i hi => by omega)
  | succ n ih =>
    rcases ih with ⟨k, hk, hfalse, hbelow⟩ | hall
    · exact Or.inl ⟨k, by omega, hfalse, hbelow⟩
    · by_cases hb : a.testBit n = true
      · refine Or.inr (fun i hi => ?_)
        rcases Nat.lt_or_ge i n with h | h
        · exact hall i h
        · have : i = n := by omega
          subst this; exact hb
      · have hb' : a.testBit n = false := by cases h : a.testBit n <;> simp_all
        exact Or.inl ⟨n, by omega, hb', hall⟩

private theorem bits_succ (a k : Nat) (hbelow : ∀ i < k, a.testBit i = true)
    (hk : a.testBit k = false) :
    (∀ i < k, (a + 1).testBit i = false) ∧ (a + 1).testBit k = true ∧
      ∀ i, k < i → (a + 1).testBit i = a.testBit i := by
  have hmod : a % 2 ^ (k + 1) = 2 ^ k - 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < k
    · simp [hi, hbelow i hi, show i < k + 1 by omega]
    · by_cases hik : i = k
      · subst hik; simp [hk]
      · simp [hi, show ¬ i < k + 1 by omega]
  have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
  have ha : a = 2 ^ (k + 1) * (a / 2 ^ (k + 1)) + (2 ^ k - 1) := by
    have h := Nat.div_add_mod a (2 ^ (k + 1))
    rw [hmod] at h
    exact h.symm
  have ha1 : a + 1 = 2 ^ (k + 1) * (a / 2 ^ (k + 1)) + 2 ^ k := by omega
  have hb1 : 2 ^ k - 1 < 2 ^ (k + 1) := by
    have hle : 2 ^ k ≤ 2 ^ (k + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
    omega
  have hb2 : 2 ^ k < 2 ^ (k + 1) := by
    have h : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ']
    omega
  refine ⟨fun i hi => ?_, ?_, fun i hi => ?_⟩
  · rw [ha1, Nat.testBit_two_pow_mul_add _ hb2 i]
    simp [show i < k + 1 by omega, show ¬ k = i by omega]
  · rw [ha1, Nat.testBit_two_pow_mul_add _ hb2 k]
    simp
  · have e1 : (a + 1).testBit i = (a / 2 ^ (k + 1)).testBit (i - (k + 1)) := by
      rw [ha1, Nat.testBit_two_pow_mul_add _ hb2 i]
      simp [show ¬ i < k + 1 by omega]
    have e2 : a.testBit i = (a / 2 ^ (k + 1)).testBit (i - (k + 1)) := by
      have hcong : a.testBit i
          = (2 ^ (k + 1) * (a / 2 ^ (k + 1)) + (2 ^ k - 1)).testBit i := by
        congr 1
      rw [hcong, Nat.testBit_two_pow_mul_add _ hb1 i]
      simp [show ¬ i < k + 1 by omega]
    rw [e1, e2]

private theorem prodBits_congr {a b : Nat} : ∀ (l : List (Nat × Nat)),
    (∀ p ∈ l, a.testBit p.1 = b.testBit p.1) → prodBits a l = prodBits b l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    intro h
    have hi : a.testBit i = b.testBit i := h (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = b.testBit q.1 :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [prodBits, hi, ih hrest]

private theorem cntBits_congr {a b : Nat} : ∀ (l : List (Nat × Nat)),
    (∀ p ∈ l, a.testBit p.1 = b.testBit p.1) → cntBits a l = cntBits b l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    intro h
    have hi : a.testBit i = b.testBit i := h (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = b.testBit q.1 :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [cntBits, hi, ih hrest]

private theorem prodBits_filter_split (a : Nat) (p : Nat × Nat → Prop) [DecidablePred p] :
    ∀ l : List (Nat × Nat),
      prodBits a l = prodBits a (l.filter p) * prodBits a (l.filter (fun x => ¬ p x)) := by
  intro l
  induction l with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨i, c⟩ := x
    by_cases hp : p (i, c)
    · simp [hp, prodBits, ih]
      ac_rfl
    · simp [hp, prodBits, ih]
      ac_rfl

private theorem cntBits_filter_split (a : Nat) (p : Nat × Nat → Prop) [DecidablePred p] :
    ∀ l : List (Nat × Nat),
      cntBits a l = cntBits a (l.filter p) + cntBits a (l.filter (fun x => ¬ p x)) := by
  intro l
  induction l with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨i, c⟩ := x
    by_cases hp : p (i, c)
    · simp [hp, cntBits, ih]
      ac_rfl
    · simp [hp, cntBits, ih]
      ac_rfl

/-- One tick up multiplies the exact ratio by less than `99996 / 100000`:
the flipped low bits are checked concretely for each trailing-ones count. -/
private theorem key_ineq (a : Nat) (ha : a < 443636) :
    100000 * pval (a + 1) * Q64 ^ mval a ≤ 99996 * pval a * Q64 ^ mval (a + 1) := by
  rcases first_false a 19 with ⟨k, hk19, hkfalse, hbelow⟩ | hall
  · obtain ⟨hsucc_below, hsucc_k, hsucc_above⟩ := bits_succ a k hbelow hkfalse
    -- Low bits (≤ k) of `a` agree with `2^k - 1`, those of `a + 1` with `2^k`.
    have hlow : 100000 * (seed (a + 1)
          * prodBits (a + 1) (FACTORS.filter (fun p => p.1 ≤ k)))
          * Q64 ^ cntBits a (FACTORS.filter (fun p => p.1 ≤ k))
        ≤ 99996 * (seed a * prodBits a (FACTORS.filter (fun p => p.1 ≤ k)))
          * Q64 ^ cntBits (a + 1) (FACTORS.filter (fun p => p.1 ≤ k)) := by
      have hbit_a : ∀ p ∈ FACTORS.filter (fun p => p.1 ≤ k),
          a.testBit p.1 = (2 ^ k - 1).testBit p.1 := by
        intro p hp
        have hple : p.1 ≤ k := of_decide_eq_true (List.mem_filter.mp hp).2
        rw [Nat.testBit_two_pow_sub_one]
        by_cases h : p.1 < k
        · simp [h, hbelow p.1 h]
        · have hpk : p.1 = k := by omega
          rw [hpk]; simp [hkfalse]
      have hbit_succ : ∀ p ∈ FACTORS.filter (fun p => p.1 ≤ k),
          (a + 1).testBit p.1 = (2 ^ k).testBit p.1 := by
        intro p hp
        have hple : p.1 ≤ k := of_decide_eq_true (List.mem_filter.mp hp).2
        rw [Nat.testBit_two_pow]
        by_cases h : p.1 < k
        · simp [hsucc_below p.1 h, show ¬ k = p.1 by omega]
        · have hpk : p.1 = k := by omega
          rw [hpk]; simp [hsucc_k]
      have hseed_a : seed a = seed (2 ^ k - 1) := by
        unfold seed
        have hbit : a.testBit 0 = (2 ^ k - 1).testBit 0 := by
          rw [Nat.testBit_two_pow_sub_one]
          by_cases hk0 : k = 0
          · subst hk0; simp [hkfalse]
          · simp [hbelow 0 (by omega), show 0 < k by omega]
        rw [hbit]
      have hseed_succ : seed (a + 1) = seed (2 ^ k) := by
        unfold seed
        have hbit : (a + 1).testBit 0 = (2 ^ k).testBit 0 := by
          rw [Nat.testBit_two_pow]
          by_cases hk0 : k = 0
          · subst hk0; simp [hsucc_k]
          · simp [hsucc_below 0 (by omega), hk0]
        rw [hbit]
      rw [hseed_a, hseed_succ, prodBits_congr _ hbit_a, prodBits_congr _ hbit_succ,
        cntBits_congr _ hbit_a, cntBits_congr _ hbit_succ]
      have hkcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
          k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨
          k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 := by omega
      rcases hkcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    -- High bits (> k) are unchanged; multiply the low inequality by them.
    have hhigh_prod : prodBits (a + 1) (FACTORS.filter (fun p => ¬ p.1 ≤ k))
        = prodBits a (FACTORS.filter (fun p => ¬ p.1 ≤ k)) := by
      apply prodBits_congr
      intro p hp
      have hpgt : k < p.1 := by
        have h := of_decide_eq_true (List.mem_filter.mp hp).2; omega
      exact hsucc_above p.1 hpgt
    have hhigh_cnt : cntBits (a + 1) (FACTORS.filter (fun p => ¬ p.1 ≤ k))
        = cntBits a (FACTORS.filter (fun p => ¬ p.1 ≤ k)) := by
      apply cntBits_congr
      intro p hp
      have hpgt : k < p.1 := by
        have h := of_decide_eq_true (List.mem_filter.mp hp).2; omega
      exact hsucc_above p.1 hpgt
    have hmul := Nat.mul_le_mul_right
      (prodBits a (FACTORS.filter (fun p => ¬ p.1 ≤ k))
        * Q64 ^ cntBits a (FACTORS.filter (fun p => ¬ p.1 ≤ k))) hlow
    have e1 : (100000 * (seed (a + 1)
          * prodBits (a + 1) (FACTORS.filter (fun p => p.1 ≤ k)))
          * Q64 ^ cntBits a (FACTORS.filter (fun p => p.1 ≤ k)))
        * (prodBits a (FACTORS.filter (fun p => ¬ p.1 ≤ k))
          * Q64 ^ cntBits a (FACTORS.filter (fun p => ¬ p.1 ≤ k)))
        = 100000 * pval (a + 1) * Q64 ^ mval a := by
      unfold pval mval
      rw [prodBits_filter_split (a + 1) (fun p => p.1 ≤ k) FACTORS,
        cntBits_filter_split a (fun p => p.1 ≤ k) FACTORS, hhigh_prod, Nat.pow_add]
      ac_rfl
    have e2 : (99996 * (seed a * prodBits a (FACTORS.filter (fun p => p.1 ≤ k)))
          * Q64 ^ cntBits (a + 1) (FACTORS.filter (fun p => p.1 ≤ k)))
        * (prodBits a (FACTORS.filter (fun p => ¬ p.1 ≤ k))
          * Q64 ^ cntBits a (FACTORS.filter (fun p => ¬ p.1 ≤ k)))
        = 99996 * pval a * Q64 ^ mval (a + 1) := by
      unfold pval mval
      rw [prodBits_filter_split a (fun p => p.1 ≤ k) FACTORS,
        cntBits_filter_split (a + 1) (fun p => p.1 ≤ k) FACTORS, hhigh_cnt, Nat.pow_add]
      ac_rfl
    rw [e1, e2] at hmul
    exact hmul
  · exfalso
    have hle : 2 ^ 19 - 1 ≤ a := by
      apply Nat.le_of_testBit
      intro i hi
      rw [Nat.testBit_two_pow_sub_one] at hi
      simp only [decide_eq_true_eq] at hi
      exact hall i hi
    have h19 : 2 ^ 19 = 524288 := by decide
    omega

private theorem ratio_step (a : Nat) (ha : a < 443636) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  obtain ⟨hub1, -⟩ := ratio_bounds (a + 1)
  obtain ⟨-, hlb⟩ := ratio_bounds a
  have hkey := key_ineq a ha
  have hge := ratio_ge a
  have hm := mval_le a
  have hQpos : 0 < Q64 ^ mval a * Q64 ^ mval (a + 1) :=
    Nat.mul_pos (Nat.pow_pos_iff.mpr (Or.inl q64_pos))
      (Nat.pow_pos_iff.mpr (Or.inl q64_pos))
  have step1 : 100000 * ratioAtAbsTick (a + 1) * (Q64 ^ mval a * Q64 ^ mval (a + 1))
      ≤ 99996 * (ratioAtAbsTick a + 18) * (Q64 ^ mval a * Q64 ^ mval (a + 1)) := by
    have gen : ∀ R R' P P' X Y m : Nat, R' * Y ≤ P' → P ≤ (R + m) * X →
        100000 * P' * X ≤ 99996 * P * Y → m ≤ 18 →
        100000 * R' * (X * Y) ≤ 99996 * (R + 18) * (X * Y) := by
      intro R R' P P' X Y m hub1 hlb hkey hm
      calc 100000 * R' * (X * Y) = (R' * Y) * (100000 * X) := by ac_rfl
        _ ≤ P' * (100000 * X) := Nat.mul_le_mul_right _ hub1
        _ = 100000 * P' * X := by ac_rfl
        _ ≤ 99996 * P * Y := hkey
        _ ≤ 99996 * ((R + m) * X) * Y :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlb)
        _ ≤ 99996 * ((R + 18) * X) * Y :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
              (Nat.mul_le_mul_right _ (by omega)))
        _ = 99996 * (R + 18) * (X * Y) := by ac_rfl
    exact gen _ _ _ _ _ _ _ hub1 hlb hkey hm
  have step2 := Nat.le_of_mul_le_mul_right step1 hQpos
  omega

private theorem ratio_strict {a b : Nat} (hab : a < b) (hb : b ≤ 443636) :
    ratioAtAbsTick b < ratioAtAbsTick a := by
  have aux : ∀ d a, a + d ≤ 443636 → ratioAtAbsTick (a + d) ≤ ratioAtAbsTick a ∧
      (0 < d → ratioAtAbsTick (a + d) < ratioAtAbsTick a) := by
    intro d
    induction d with
    | zero => intro a _; simp
    | succ d ih =>
      intro a ha
      obtain ⟨ihle, -⟩ := ih a (by omega)
      have hstep : ratioAtAbsTick (a + (d + 1)) < ratioAtAbsTick (a + d) := by
        have h : a + (d + 1) = (a + d) + 1 := by omega
        rw [h]
        exact ratio_step (a + d) (by omega)
      exact ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le hstep ihle),
        fun _ => Nat.lt_of_lt_of_le hstep ihle⟩
  have h := (aux (b - a) a (by omega)).2 (by omega)
  rwa [Nat.add_sub_cancel' (Nat.le_of_lt hab)] at h

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  unfold MIN_TICK at hlo
  unfold MAX_TICK at hhi
  by_cases h1 : t' ≤ 0
  · -- Both non-positive: larger |t| gives a smaller ratio.
    have habs : t'.natAbs < t.natAbs := by omega
    have hb : t.natAbs ≤ 443636 := by omega
    unfold sqrtPriceAtTick
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ratio_strict habs hb
  · by_cases h2 : 0 < t
    · -- Both positive: invert the ratio inequality.
      have habs : t.natAbs < t'.natAbs := by omega
      have hb : t'.natAbs ≤ 443636 := by omega
      have hratio : ratioAtAbsTick t'.natAbs < ratioAtAbsTick t.natAbs :=
        ratio_strict habs hb
      obtain ⟨hrpos, hrle, -, -, -⟩ := sqrt_price_at_tick_well_defined t
      obtain ⟨hr'pos, -, -, -, -⟩ := sqrt_price_at_tick_well_defined t'
      unfold sqrtPriceAtTick
      rw [ite_eq_left h2, ite_eq_left (by omega)]
      -- It suffices that `(U128_MAX / ratio t + 1) * ratio t' ≤ U128_MAX`.
      apply Nat.lt_of_succ_le
      rw [Nat.le_div_iff_mul_le hr'pos, Nat.succ_eq_add_one]
      have hqr : (U128_MAX / ratioAtAbsTick t.natAbs) * ratioAtAbsTick t.natAbs
          ≤ U128_MAX := Nat.div_mul_le_self _ _
      have hq : ratioAtAbsTick t.natAbs
          ≤ U128_MAX / ratioAtAbsTick t.natAbs + 1 := by
        have h1 : ratioAtAbsTick t.natAbs - 1
            ≤ U128_MAX / ratioAtAbsTick t.natAbs := by
          rw [Nat.le_div_iff_mul_le hrpos]
          calc (ratioAtAbsTick t.natAbs - 1) * ratioAtAbsTick t.natAbs
              ≤ (Q64 - 1) * Q64 := Nat.mul_le_mul (by omega) hrle
            _ ≤ U128_MAX := by decide
        omega
      have h1 : (U128_MAX / ratioAtAbsTick t.natAbs) * ratioAtAbsTick t'.natAbs
            + U128_MAX / ratioAtAbsTick t.natAbs
          ≤ (U128_MAX / ratioAtAbsTick t.natAbs) * ratioAtAbsTick t.natAbs := by
        have h : (U128_MAX / ratioAtAbsTick t.natAbs)
              * (ratioAtAbsTick t'.natAbs + 1)
            ≤ (U128_MAX / ratioAtAbsTick t.natAbs) * ratioAtAbsTick t.natAbs :=
          Nat.mul_le_mul_left _ (by omega)
        have hexp : (U128_MAX / ratioAtAbsTick t.natAbs)
              * (ratioAtAbsTick t'.natAbs + 1)
            = (U128_MAX / ratioAtAbsTick t.natAbs) * ratioAtAbsTick t'.natAbs
              + U128_MAX / ratioAtAbsTick t.natAbs := by grind
        omega
      have h2 : (U128_MAX / ratioAtAbsTick t.natAbs + 1)
            * ratioAtAbsTick t'.natAbs
          = (U128_MAX / ratioAtAbsTick t.natAbs) * ratioAtAbsTick t'.natAbs
            + ratioAtAbsTick t'.natAbs := by grind
      omega
    · -- `t ≤ 0 < t'`: price at most `Q64` versus more than `Q64`.
      have ht : t ≤ 0 := by omega
      have ht' : 0 < t' := by omega
      obtain ⟨-, -, -, hle, -⟩ := sqrt_price_at_tick_well_defined t
      obtain ⟨hr'pos, -, -, -, -⟩ := sqrt_price_at_tick_well_defined t'
      have hratio : ratioAtAbsTick t'.natAbs ≤ BIT0_FACTOR := by
        have h1 : ratioAtAbsTick 1 = BIT0_FACTOR := by decide
        rcases Nat.lt_or_ge t'.natAbs 2 with h | h
        · have : t'.natAbs = 1 := by omega
          rw [this, h1]
          exact Nat.le_refl _
        · have hb : t'.natAbs ≤ 443636 := by omega
          have hlt' := ratio_strict (a := 1) (b := t'.natAbs) (by omega) hb
          rw [h1] at hlt'
          exact Nat.le_of_lt hlt'
      have hgt : Q64 < sqrtPriceAtTick t' := by
        unfold sqrtPriceAtTick
        rw [ite_eq_left ht']
        apply Nat.lt_of_succ_le
        rw [Nat.le_div_iff_mul_le hr'pos, Nat.succ_eq_add_one]
        calc (Q64 + 1) * ratioAtAbsTick t'.natAbs
            ≤ (Q64 + 1) * BIT0_FACTOR := Nat.mul_le_mul_left _ hratio
          _ ≤ U128_MAX := by decide
      exact Nat.lt_of_le_of_lt (hle ht) hgt
