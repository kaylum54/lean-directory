import AmmMath.TickMath

open AmmMath.TickMath

namespace B036Proof

/-- Factors for bits `1 .. 18`, in order (the `snd`s of `FACTORS`). -/
private def FACT' : List Nat :=
  [0xfff97272373d4000, 0xfff2e50f5f657000, 0xffe5caca7e10f000,
   0xffcb9843d60f7000, 0xff973b41fa98e800, 0xff2ea16466c9b000,
   0xfe5dee046a9a3800, 0xfcbe86c7900bb000, 0xf987a7253ac65800,
   0xf3392b0822bb6000, 0xe7159475a2caf000, 0xd097f3bdfd2f2000,
   0xa9f746462d9f8000, 0x70d869a156f31c00, 0x31be135f97ed3200,
   0x9aa508b5b85a500, 0x5d6af8dedc582c, 0x2216e584f5fa]

/-- Factors for bits `0 .. 18`. -/
private def ALLF : List Nat := BIT0_FACTOR :: FACT'

/-- `applyBits` re-indexed so the head factor reads bit 0 of `a`. -/
private def applyAux : List Nat → Nat → Nat → Nat
  | [], _, r => r
  | c :: rest, a, r => applyAux rest (a / 2) (if a % 2 = 1 then mulShift r c else r)

/-- Product over the list of `c` for a set bit, `Q64` for a clear bit. -/
private def prodAux : List Nat → Nat → Nat
  | [], _ => 1
  | c :: rest, a => (if a % 2 = 1 then c else Q64) * prodAux rest (a / 2)

/-- Product over the list of `c` for a set bit, `1` for a clear bit. -/
private def prodSet : List Nat → Nat → Nat
  | [], _ => 1
  | c :: rest, a => (if a % 2 = 1 then c else 1) * prodSet rest (a / 2)

/-- Number of set bits read by the list. -/
private def cntAux : List Nat → Nat → Nat
  | [], _ => 0
  | _ :: rest, a => cntAux rest (a / 2) + (if a % 2 = 1 then 1 else 0)

/-- Every factor applied, regardless of bits. -/
private def applyAllAux : List Nat → Nat → Nat
  | [], r => r
  | c :: rest, r => applyAllAux rest (mulShift r c)

/-- Maximum of two fractions `p.1/p.2`, `q.1/q.2` (as numerator/denominator). -/
private def maxFrac (p q : Nat × Nat) : Nat × Nat :=
  if p.1 * q.2 ≤ q.1 * p.2 then q else p

/-- Bound on `prodAux l (a+1) / prodAux l a` (for `a + 1 < 2 ^ l.length`),
built by the carry recursion: either the head bit flips `0 → 1`
(ratio `c / Q64`), or it flips `1 → 0` and the carry propagates
(ratio `(Q64 / c) * bound rest`). -/
private def bound : List Nat → Nat × Nat
  | [] => (0, 1)
  | c :: rest => maxFrac (c, Q64) (Q64 * (bound rest).1, c * (bound rest).2)

private theorem mul_rotate (a b c : Nat) : (a * b) * c = (a * c) * b := by
  rw [Nat.mul_assoc, Nat.mul_comm b c, ← Nat.mul_assoc]

private theorem maxFrac_ge_left (p q : Nat × Nat) :
    p.1 * (maxFrac p q).2 ≤ (maxFrac p q).1 * p.2 := by
  unfold maxFrac
  split <;> omega

private theorem maxFrac_ge_right (p q : Nat × Nat) :
    q.1 * (maxFrac p q).2 ≤ (maxFrac p q).1 * q.2 := by
  unfold maxFrac
  split <;> omega

private theorem bound_den_pos : ∀ l : List Nat, (∀ c ∈ l, 0 < c) → 0 < (bound l).2
  | [], _ => by decide
  | c :: rest, hl => by
    have hc : 0 < c := hl c (List.mem_cons_self)
    have hrest : ∀ d ∈ rest, 0 < d := fun d hd => hl d (List.mem_cons_of_mem c hd)
    have ih := bound_den_pos rest hrest
    have hQ : 0 < Q64 := by decide
    simp only [bound, maxFrac]
    split
    · show 0 < c * (bound rest).2
      exact Nat.mul_pos hc ih
    · show 0 < Q64
      decide

/-- The carry bound: incrementing `a` (without overflowing the list)
multiplies `prodAux` by at most `bound l`. -/
private theorem bound_spec : ∀ (l : List Nat) (a : Nat),
    (∀ c ∈ l, 0 < c) → a + 1 < 2 ^ l.length →
    prodAux l (a + 1) * (bound l).2 ≤ (bound l).1 * prodAux l a
  | [], a, _, h => by simp at h
  | c :: rest, a, hl, h => by
    have hc : 0 < c := hl c (List.mem_cons_self)
    have hrest : ∀ d ∈ rest, 0 < d := fun d hd => hl d (List.mem_cons_of_mem c hd)
    have hlen : (c :: rest).length = rest.length + 1 := rfl
    rw [hlen, Nat.pow_succ] at h
    by_cases hpar : a % 2 = 1
    · -- head bit flips 1 → 0, carry propagates into `rest`
      have h1 : (a + 1) % 2 = 0 := by omega
      have h2 : (a + 1) / 2 = a / 2 + 1 := by omega
      have hlt : a / 2 + 1 < 2 ^ rest.length := by omega
      have ih := bound_spec rest (a / 2) hrest hlt
      have hge := maxFrac_ge_right (c, Q64) (Q64 * (bound rest).1, c * (bound rest).2)
      simp only [] at hge
      have hb2 : 0 < (bound rest).2 := bound_den_pos rest hrest
      apply Nat.le_of_mul_le_mul_right (c := (bound rest).2) _ hb2
      have e1 : prodAux (c :: rest) (a + 1) = Q64 * prodAux rest (a / 2 + 1) := by
        simp only [prodAux, h2, ite_eq_right (by omega : ¬ (a + 1) % 2 = 1)]
      have e2 : prodAux (c :: rest) a = c * prodAux rest (a / 2) := by
        simp only [prodAux, ite_eq_left hpar]
      rw [e1, e2]
      show (Q64 * prodAux rest (a / 2 + 1)) * (bound (c :: rest)).2 * (bound rest).2
          ≤ (bound (c :: rest)).1 * (c * prodAux rest (a / 2)) * (bound rest).2
      calc (Q64 * prodAux rest (a / 2 + 1)) * (bound (c :: rest)).2 * (bound rest).2
          = (Q64 * (bound (c :: rest)).2) * (prodAux rest (a / 2 + 1) * (bound rest).2) := by
            ac_rfl
        _ ≤ (Q64 * (bound (c :: rest)).2) * ((bound rest).1 * prodAux rest (a / 2)) :=
            Nat.mul_le_mul_left _ ih
        _ = ((Q64 * (bound rest).1) * (bound (c :: rest)).2) * prodAux rest (a / 2) := by
            ac_rfl
        _ ≤ ((bound (c :: rest)).1 * (c * (bound rest).2)) * prodAux rest (a / 2) :=
            Nat.mul_le_mul_right _ hge
        _ = (bound (c :: rest)).1 * (c * prodAux rest (a / 2)) * (bound rest).2 := by
            ac_rfl
    · -- head bit flips 0 → 1, higher bits unchanged
      have h0 : a % 2 = 0 := by omega
      have h1 : (a + 1) % 2 = 1 := by omega
      have h2 : (a + 1) / 2 = a / 2 := by omega
      have hge := maxFrac_ge_left (c, Q64) (Q64 * (bound rest).1, c * (bound rest).2)
      simp only [] at hge
      have e1 : prodAux (c :: rest) (a + 1) = c * prodAux rest (a / 2) := by
        simp only [prodAux, h2, ite_eq_left h1]
      have e2 : prodAux (c :: rest) a = Q64 * prodAux rest (a / 2) := by
        simp only [prodAux, ite_eq_right hpar]
      rw [e1, e2]
      calc (c * prodAux rest (a / 2)) * (bound (c :: rest)).2
          = (c * (bound (c :: rest)).2) * prodAux rest (a / 2) := by ac_rfl
        _ ≤ ((bound (c :: rest)).1 * Q64) * prodAux rest (a / 2) :=
            Nat.mul_le_mul_right _ hge
        _ = (bound (c :: rest)).1 * (Q64 * prodAux rest (a / 2)) := by ac_rfl

private theorem cntAux_le : ∀ (l : List Nat) (a : Nat), cntAux l a ≤ l.length
  | [], _ => Nat.zero_le _
  | _ :: rest, a => by
    have ih := cntAux_le rest (a / 2)
    simp only [cntAux, List.length_cons]
    split <;> omega

private theorem prodAux_eq : ∀ (l : List Nat) (a : Nat),
    prodAux l a = prodSet l a * Q64 ^ (l.length - cntAux l a)
  | [], _ => by simp [prodAux, prodSet, cntAux]
  | c :: rest, a => by
    have ih := prodAux_eq rest (a / 2)
    have hcnt := cntAux_le rest (a / 2)
    by_cases hpar : a % 2 = 1
    · have e : (c :: rest).length - cntAux (c :: rest) a
          = rest.length - cntAux rest (a / 2) := by
        simp only [cntAux, ite_eq_left hpar, List.length_cons]; omega
      simp only [prodAux, prodSet, ite_eq_left hpar, e, ih]
      ac_rfl
    · have e : (c :: rest).length - cntAux (c :: rest) a
          = (rest.length - cntAux rest (a / 2)) + 1 := by
        simp only [cntAux, ite_eq_right hpar, List.length_cons]; omega
      simp only [prodAux, prodSet, ite_eq_right hpar, e, ih, Nat.pow_succ]
      ac_rfl

private theorem prodSet_le_pow : ∀ (l : List Nat) (a : Nat),
    (∀ c ∈ l, c ≤ Q64) → prodSet l a ≤ Q64 ^ cntAux l a
  | [], _ , _ => by simp [prodSet, cntAux]
  | c :: rest, a, hl => by
    have hc : c ≤ Q64 := hl c (List.mem_cons_self)
    have hrest : ∀ d ∈ rest, d ≤ Q64 := fun d hd => hl d (List.mem_cons_of_mem c hd)
    have ih := prodSet_le_pow rest (a / 2) hrest
    by_cases hpar : a % 2 = 1
    · simp only [prodSet, cntAux, ite_eq_left hpar, Nat.pow_succ]
      calc c * prodSet rest (a / 2) ≤ Q64 * Q64 ^ cntAux rest (a / 2) :=
            Nat.mul_le_mul hc ih
        _ = Q64 ^ cntAux rest (a / 2) * Q64 := by ac_rfl
    · simp only [prodSet, cntAux, ite_eq_right hpar, Nat.add_zero, Nat.one_mul]
      exact ih

private theorem prodAux_le_pow : ∀ (l : List Nat) (a : Nat),
    (∀ c ∈ l, c ≤ Q64) → prodAux l a ≤ Q64 ^ l.length
  | [], _, _ => by simp [prodAux]
  | c :: rest, a, hl => by
    have hc : c ≤ Q64 := hl c (List.mem_cons_self)
    have hrest : ∀ d ∈ rest, d ≤ Q64 := fun d hd => hl d (List.mem_cons_of_mem c hd)
    have ih := prodAux_le_pow rest (a / 2) hrest
    simp only [prodAux, List.length_cons, Nat.pow_succ]
    by_cases hpar : a % 2 = 1
    · rw [ite_eq_left hpar]
      calc c * prodAux rest (a / 2) ≤ Q64 * Q64 ^ rest.length := Nat.mul_le_mul hc ih
        _ = Q64 ^ rest.length * Q64 := by ac_rfl
    · rw [ite_eq_right hpar]
      calc Q64 * prodAux rest (a / 2) ≤ Q64 * Q64 ^ rest.length :=
            Nat.mul_le_mul_left _ ih
        _ = Q64 ^ rest.length * Q64 := by ac_rfl

/-- Upper bound: each `mulShift` step only rounds down. -/
private theorem applyAux_upper : ∀ (l : List Nat) (a r : Nat),
    applyAux l a r * Q64 ^ cntAux l a ≤ r * prodSet l a
  | [], _, _ => by simp [applyAux, cntAux, prodSet]
  | c :: rest, a, r => by
    by_cases hpar : a % 2 = 1
    · have ih := applyAux_upper rest (a / 2) (mulShift r c)
      have hmul : mulShift r c * Q64 ≤ r * c := Nat.div_mul_le_self _ _
      simp only [applyAux, cntAux, prodSet, ite_eq_left hpar, Nat.pow_succ]
      calc applyAux rest (a / 2) (mulShift r c) * (Q64 ^ cntAux rest (a / 2) * Q64)
          = (applyAux rest (a / 2) (mulShift r c) * Q64 ^ cntAux rest (a / 2)) * Q64 := by
            ac_rfl
        _ ≤ (mulShift r c * prodSet rest (a / 2)) * Q64 := Nat.mul_le_mul_right _ ih
        _ = (mulShift r c * Q64) * prodSet rest (a / 2) := by ac_rfl
        _ ≤ (r * c) * prodSet rest (a / 2) := Nat.mul_le_mul_right _ hmul
        _ = r * (c * prodSet rest (a / 2)) := by ac_rfl
    · have ih := applyAux_upper rest (a / 2) r
      simp only [applyAux, cntAux, prodSet, ite_eq_right hpar, Nat.add_zero, Nat.one_mul]
      exact ih

/-- Lower bound: each `mulShift` step loses less than `1` before scaling,
and there are `l.length` steps. -/
private theorem applyAux_lower : ∀ (l : List Nat) (a r : Nat),
    (∀ c ∈ l, c ≤ Q64) →
    r * prodSet l a ≤ (applyAux l a r + l.length) * Q64 ^ cntAux l a
  | [], _, _, _ => by simp [applyAux, cntAux, prodSet]
  | c :: rest, a, r, hl => by
    have hc : c ≤ Q64 := hl c (List.mem_cons_self)
    have hrest : ∀ d ∈ rest, d ≤ Q64 := fun d hd => hl d (List.mem_cons_of_mem c hd)
    by_cases hpar : a % 2 = 1
    · have ih := applyAux_lower rest (a / 2) (mulShift r c) hrest
      have hprod := prodSet_le_pow rest (a / 2) hrest
      have hQ : 0 < Q64 := by decide
      have hmul : r * c ≤ (mulShift r c + 1) * Q64 := by
        have h := Nat.lt_div_mul_add (a := r * c) (b := Q64) hQ
        show r * c ≤ (r * c / Q64 + 1) * Q64
        rw [Nat.add_mul, Nat.one_mul]
        omega
      simp only [applyAux, cntAux, prodSet, ite_eq_left hpar, List.length_cons, Nat.pow_succ]
      calc r * (c * prodSet rest (a / 2))
          = (r * c) * prodSet rest (a / 2) := by ac_rfl
        _ ≤ ((mulShift r c + 1) * Q64) * prodSet rest (a / 2) :=
            Nat.mul_le_mul_right _ hmul
        _ = (mulShift r c * prodSet rest (a / 2)) * Q64 + Q64 * prodSet rest (a / 2) := by
            simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; ac_rfl
        _ ≤ ((applyAux rest (a / 2) (mulShift r c) + rest.length)
              * Q64 ^ cntAux rest (a / 2)) * Q64 + Q64 * Q64 ^ cntAux rest (a / 2) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.mul_le_mul_left _ hprod)
        _ = (applyAux rest (a / 2) (mulShift r c) + (rest.length + 1))
              * (Q64 ^ cntAux rest (a / 2) * Q64) := by
            simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_comm Q64 (Q64 ^ cntAux rest (a / 2))]; ac_rfl
    · have ih := applyAux_lower rest (a / 2) r hrest
      simp only [applyAux, cntAux, prodSet, ite_eq_right hpar, Nat.add_zero, Nat.one_mul,
        List.length_cons]
      calc r * prodSet rest (a / 2)
          ≤ (applyAux rest (a / 2) r + rest.length) * Q64 ^ cntAux rest (a / 2) := ih
        _ ≤ (applyAux rest (a / 2) r + (rest.length + 1)) * Q64 ^ cntAux rest (a / 2) :=
            Nat.mul_le_mul_right _ (by omega)

private theorem mulShift_mono (r r' c : Nat) (h : r ≤ r') :
    mulShift r c ≤ mulShift r' c :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.le_refl c))

private theorem mulShift_le_self (r c : Nat) (hc : c ≤ Q64) : mulShift r c ≤ r :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm Q64 r]; exact Nat.mul_le_mul_left r hc)

private theorem applyAux_ge : ∀ (l : List Nat) (a r r' : Nat),
    (∀ c ∈ l, c ≤ Q64) → r' ≤ r → applyAllAux l r' ≤ applyAux l a r
  | [], _, _, _, _, h => h
  | c :: rest, a, r, r', hl, h => by
    have hc : c ≤ Q64 := hl c (List.mem_cons_self)
    have hrest : ∀ d ∈ rest, d ≤ Q64 := fun d hd => hl d (List.mem_cons_of_mem c hd)
    simp only [applyAllAux, applyAux]
    by_cases hpar : a % 2 = 1
    · rw [ite_eq_left hpar]
      exact applyAux_ge rest (a / 2) _ _ hrest (mulShift_mono r' r c h)
    · rw [ite_eq_right hpar]
      exact applyAux_ge rest (a / 2) _ _ hrest
        (Nat.le_trans (mulShift_le_self r' c hc) h)

/-- If some bit read by `l` is set, `prodAux` has a factor `≤ BIT0_FACTOR`
in place of a `Q64`. -/
private theorem prodAux_le_bit0 : ∀ (l : List Nat) (a : Nat),
    (∀ c ∈ l, c ≤ BIT0_FACTOR) → (∀ c ∈ l, c ≤ Q64) →
    0 < a → a < 2 ^ l.length → prodAux l a ≤ BIT0_FACTOR * Q64 ^ (l.length - 1)
  | [], a, _, _, ha, h => by simp at h; omega
  | [c], a, h1, _, ha, h => by
    have hc : c ≤ BIT0_FACTOR := h1 c (by simp)
    simp only [List.length_cons, List.length_nil] at h ⊢
    have : a = 1 := by omega
    subst this
    simp [prodAux, hc]
  | c :: d :: rest, a, h1, h2, ha, h => by
    have hc : c ≤ BIT0_FACTOR := h1 c (List.mem_cons_self)
    have h1' : ∀ e ∈ d :: rest, e ≤ BIT0_FACTOR :=
      fun e he => h1 e (List.mem_cons_of_mem c he)
    have h2' : ∀ e ∈ d :: rest, e ≤ Q64 :=
      fun e he => h2 e (List.mem_cons_of_mem c he)
    have hlen : (c :: d :: rest).length - 1 = (d :: rest).length := rfl
    rw [hlen]
    by_cases hpar : a % 2 = 1
    · have ih := prodAux_le_pow (d :: rest) (a / 2) h2'
      simp only [prodAux, ite_eq_left hpar]
      exact Nat.mul_le_mul hc ih
    · have h0 : a % 2 = 0 := by omega
      have ha2 : 0 < a / 2 := by omega
      have hlt : a / 2 < 2 ^ (d :: rest).length := by
        have e : (c :: d :: rest).length = (d :: rest).length + 1 := rfl
        rw [e, Nat.pow_succ] at h
        omega
      have ih := prodAux_le_bit0 (d :: rest) (a / 2) h1' h2' ha2 hlt
      have hm : (d :: rest).length = rest.length + 1 := rfl
      rw [hm, Nat.add_sub_cancel] at ih
      rw [hm]
      simp only [prodAux, ite_eq_right hpar]
      calc Q64 * prodAux (d :: rest) (a / 2)
          ≤ Q64 * (BIT0_FACTOR * Q64 ^ rest.length) :=
            Nat.mul_le_mul_left _ ih
        _ = BIT0_FACTOR * Q64 ^ (rest.length + 1) := by
            rw [Nat.pow_succ]; ac_rfl

private theorem fact'_le_Q64 : ∀ c ∈ FACT', c ≤ Q64 := by
  intro c hc
  simp only [FACT', List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem fact'_pos : ∀ c ∈ FACT', 0 < c := by
  intro c hc
  simp only [FACT', List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem fact'_le_bit0 : ∀ c ∈ FACT', c ≤ BIT0_FACTOR := by
  intro c hc
  simp only [FACT', List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem allf_le_Q64 : ∀ c ∈ ALLF, c ≤ Q64 := by
  intro c hc
  simp only [ALLF, List.mem_cons] at hc
  rcases hc with rfl | hc
  · decide
  · exact fact'_le_Q64 c hc

private theorem allf_pos : ∀ c ∈ ALLF, 0 < c := by
  intro c hc
  simp only [ALLF, List.mem_cons] at hc
  rcases hc with rfl | hc
  · decide
  · exact fact'_pos c hc

private theorem allf_le_bit0 : ∀ c ∈ ALLF, c ≤ BIT0_FACTOR := by
  intro c hc
  simp only [ALLF, List.mem_cons] at hc
  rcases hc with rfl | hc
  · exact Nat.le_refl _
  · exact fact'_le_bit0 c hc

/-- `ratioAtAbsTick` in the re-indexed form. -/
private theorem ratio_eq (a : Nat) :
    ratioAtAbsTick a
      = applyAux FACT' (a / 2) (if a % 2 = 1 then BIT0_FACTOR else Q64) := by
  simp only [ratioAtAbsTick, FACTORS, applyBits, FACT', applyAux,
    Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Nat.div_div_eq_div_mul,
    Nat.div_one,
    show (2 : Nat) ^ 0 = 1 from rfl, show (2 : Nat) ^ 1 = 2 from rfl,
    show (2 : Nat) ^ 2 = 4 from rfl, show (2 : Nat) ^ 3 = 8 from rfl,
    show (2 : Nat) ^ 4 = 16 from rfl, show (2 : Nat) ^ 5 = 32 from rfl,
    show (2 : Nat) ^ 6 = 64 from rfl, show (2 : Nat) ^ 7 = 128 from rfl,
    show (2 : Nat) ^ 8 = 256 from rfl, show (2 : Nat) ^ 9 = 512 from rfl,
    show (2 : Nat) ^ 10 = 1024 from rfl, show (2 : Nat) ^ 11 = 2048 from rfl,
    show (2 : Nat) ^ 12 = 4096 from rfl, show (2 : Nat) ^ 13 = 8192 from rfl,
    show (2 : Nat) ^ 14 = 16384 from rfl, show (2 : Nat) ^ 15 = 32768 from rfl,
    show (2 : Nat) ^ 16 = 65536 from rfl, show (2 : Nat) ^ 17 = 131072 from rfl,
    show (2 : Nat) ^ 18 = 262144 from rfl]

private theorem seed_ge (a : Nat) : BIT0_FACTOR ≤ (if a % 2 = 1 then BIT0_FACTOR else Q64) := by
  split
  · exact Nat.le_refl _
  · decide

/-- The ratio is never below the all-factors-applied value. -/
private theorem ratio_ge (a : Nat) : 76162531 ≤ ratioAtAbsTick a := by
  rw [ratio_eq]
  have h := applyAux_ge FACT' (a / 2) _ BIT0_FACTOR fact'_le_Q64 (seed_ge a)
  have e : applyAllAux FACT' BIT0_FACTOR = 76162531 := rfl
  omega

/-- `ratioAtAbsTick a * Q64^18 ≤ prodAux ALLF a`. -/
private theorem ratio_mul_le_prodAux (a : Nat) :
    ratioAtAbsTick a * Q64 ^ 18 ≤ prodAux ALLF a := by
  have hup := applyAux_upper FACT' (a / 2) (if a % 2 = 1 then BIT0_FACTOR else Q64)
  have hcnt : cntAux FACT' (a / 2) ≤ 18 := cntAux_le FACT' (a / 2)
  have h := Nat.mul_le_mul_right (Q64 ^ (18 - cntAux FACT' (a / 2))) hup
  have epow : Q64 ^ cntAux FACT' (a / 2) * Q64 ^ (18 - cntAux FACT' (a / 2)) = Q64 ^ 18 := by
    rw [← Nat.pow_add]; congr 1; omega
  have eprod : prodAux ALLF a
      = (if a % 2 = 1 then BIT0_FACTOR else Q64)
        * (prodSet FACT' (a / 2) * Q64 ^ (18 - cntAux FACT' (a / 2))) := by
    have e1 : prodAux ALLF a
        = (if a % 2 = 1 then BIT0_FACTOR else Q64) * prodAux FACT' (a / 2) := rfl
    have hlenF : FACT'.length = 18 := rfl
    rw [e1, prodAux_eq FACT' (a / 2), hlenF]
  rw [eprod, ratio_eq]
  calc applyAux FACT' (a / 2) (if a % 2 = 1 then BIT0_FACTOR else Q64) * Q64 ^ 18
      = (applyAux FACT' (a / 2) (if a % 2 = 1 then BIT0_FACTOR else Q64)
          * Q64 ^ cntAux FACT' (a / 2)) * Q64 ^ (18 - cntAux FACT' (a / 2)) := by
        rw [← epow, Nat.mul_assoc]
    _ ≤ ((if a % 2 = 1 then BIT0_FACTOR else Q64) * prodSet FACT' (a / 2))
          * Q64 ^ (18 - cntAux FACT' (a / 2)) := h
    _ = (if a % 2 = 1 then BIT0_FACTOR else Q64)
          * (prodSet FACT' (a / 2) * Q64 ^ (18 - cntAux FACT' (a / 2))) := Nat.mul_assoc _ _ _

/-- `prodAux ALLF a ≤ (ratioAtAbsTick a + 18) * Q64^18`. -/
private theorem prodAux_le_ratio_mul (a : Nat) :
    prodAux ALLF a ≤ (ratioAtAbsTick a + 18) * Q64 ^ 18 := by
  have hlo := applyAux_lower FACT' (a / 2) (if a % 2 = 1 then BIT0_FACTOR else Q64)
    fact'_le_Q64
  have hcnt : cntAux FACT' (a / 2) ≤ 18 := cntAux_le FACT' (a / 2)
  have h := Nat.mul_le_mul_right (Q64 ^ (18 - cntAux FACT' (a / 2))) hlo
  have epow : Q64 ^ cntAux FACT' (a / 2) * Q64 ^ (18 - cntAux FACT' (a / 2)) = Q64 ^ 18 := by
    rw [← Nat.pow_add]; congr 1; omega
  have eprod : prodAux ALLF a
      = (if a % 2 = 1 then BIT0_FACTOR else Q64)
        * (prodSet FACT' (a / 2) * Q64 ^ (18 - cntAux FACT' (a / 2))) := by
    have e1 : prodAux ALLF a
        = (if a % 2 = 1 then BIT0_FACTOR else Q64) * prodAux FACT' (a / 2) := rfl
    have hlenF : FACT'.length = 18 := rfl
    rw [e1, prodAux_eq FACT' (a / 2), hlenF]
  rw [eprod, ratio_eq]
  calc (if a % 2 = 1 then BIT0_FACTOR else Q64)
        * (prodSet FACT' (a / 2) * Q64 ^ (18 - cntAux FACT' (a / 2)))
      = ((if a % 2 = 1 then BIT0_FACTOR else Q64) * prodSet FACT' (a / 2))
          * Q64 ^ (18 - cntAux FACT' (a / 2)) := (Nat.mul_assoc _ _ _).symm
    _ ≤ ((applyAux FACT' (a / 2) (if a % 2 = 1 then BIT0_FACTOR else Q64) + 18)
          * Q64 ^ cntAux FACT' (a / 2)) * Q64 ^ (18 - cntAux FACT' (a / 2)) := h
    _ = (applyAux FACT' (a / 2) (if a % 2 = 1 then BIT0_FACTOR else Q64) + 18)
          * Q64 ^ 18 := by
        rw [← epow, Nat.mul_assoc]

/-- Adjacent step: the ratio strictly drops. -/
private theorem ratio_succ_lt {a : Nat} (ha : a < 443636) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  have hlen : ALLF.length = 19 := rfl
  have hspec := bound_spec ALLF a allf_pos (by rw [hlen]; omega)
  have hbnum : (bound ALLF).1 * 100000 ≤ 99996 * (bound ALLF).2 := by decide
  have hb2 : 0 < (bound ALLF).2 := bound_den_pos ALLF allf_pos
  -- `100000 * prodAux ALLF (a+1) ≤ 99996 * prodAux ALLF a`
  have hprod : 100000 * prodAux ALLF (a + 1) ≤ 99996 * prodAux ALLF a := by
    apply Nat.le_of_mul_le_mul_right (c := (bound ALLF).2) _ hb2
    calc (100000 * prodAux ALLF (a + 1)) * (bound ALLF).2
        = 100000 * (prodAux ALLF (a + 1) * (bound ALLF).2) := Nat.mul_assoc _ _ _
      _ ≤ 100000 * ((bound ALLF).1 * prodAux ALLF a) :=
          Nat.mul_le_mul_left _ hspec
      _ = ((bound ALLF).1 * 100000) * prodAux ALLF a := by
            rw [← Nat.mul_assoc, Nat.mul_comm 100000 (bound ALLF).1]
      _ ≤ (99996 * (bound ALLF).2) * prodAux ALLF a :=
          Nat.mul_le_mul_right _ hbnum
      _ = (99996 * prodAux ALLF a) * (bound ALLF).2 := mul_rotate _ _ _
  have hQ : 0 < Q64 ^ 18 := Nat.pow_pos (by decide)
  have key : 100000 * ratioAtAbsTick (a + 1) ≤ 99996 * (ratioAtAbsTick a + 18) := by
    apply Nat.le_of_mul_le_mul_right (c := Q64 ^ 18) _ hQ
    calc (100000 * ratioAtAbsTick (a + 1)) * Q64 ^ 18
        = 100000 * (ratioAtAbsTick (a + 1) * Q64 ^ 18) := Nat.mul_assoc _ _ _
      _ ≤ 100000 * prodAux ALLF (a + 1) :=
          Nat.mul_le_mul_left _ (ratio_mul_le_prodAux (a + 1))
      _ ≤ 99996 * prodAux ALLF a := hprod
      _ ≤ 99996 * ((ratioAtAbsTick a + 18) * Q64 ^ 18) :=
          Nat.mul_le_mul_left _ (prodAux_le_ratio_mul a)
      _ = (99996 * (ratioAtAbsTick a + 18)) * Q64 ^ 18 := (Nat.mul_assoc _ _ _).symm
  have hge := ratio_ge a
  omega

/-- The ratio is strictly antitone on `[0, 443636]`. -/
private theorem ratio_strictAnti {a b : Nat} (hab : a < b) (hb : b ≤ 443636) :
    ratioAtAbsTick b < ratioAtAbsTick a := by
  have aux : ∀ d a : Nat, 0 < d → a + d ≤ 443636 →
      ratioAtAbsTick (a + d) < ratioAtAbsTick a := by
    intro d
    induction d with
    | zero => intro a hd; omega
    | succ d ih =>
      intro a hd hle
      by_cases hd0 : d = 0
      · subst hd0
        simp only [Nat.zero_add] at *
        exact ratio_succ_lt (by omega)
      · have h1 : ratioAtAbsTick (a + (d + 1)) < ratioAtAbsTick (a + d) := by
          have e : a + (d + 1) = (a + d) + 1 := by omega
          rw [e]
          exact ratio_succ_lt (by omega)
        have h2 := ih a (by omega) (by omega)
        omega
  have h := aux (b - a) a (by omega) (by omega)
  have e : a + (b - a) = b := by omega
  rw [e] at h
  exact h

/-- For a nonzero valid tick the ratio is at most `BIT0_FACTOR`. -/
private theorem ratio_le_bit0 {a : Nat} (ha : 1 ≤ a) (ha2 : a ≤ 443636) :
    ratioAtAbsTick a ≤ BIT0_FACTOR := by
  have hlen : ALLF.length = 19 := rfl
  have h := prodAux_le_bit0 ALLF a allf_le_bit0 allf_le_Q64 (by omega)
    (by rw [hlen]; omega)
  rw [hlen] at h
  have hQ : 0 < Q64 ^ 18 := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_right (c := Q64 ^ 18) _ hQ
  calc ratioAtAbsTick a * Q64 ^ 18 ≤ prodAux ALLF a := ratio_mul_le_prodAux a
    _ ≤ BIT0_FACTOR * Q64 ^ (19 - 1) := h
    _ = BIT0_FACTOR * Q64 ^ 18 := rfl

end B036Proof

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  unfold MIN_TICK at hlo
  unfold MAX_TICK at hhi
  by_cases ht' : t' ≤ 0
  · -- both non-positive: price is the ratio of `|tick|`, larger tick, smaller `|tick|`
    have ht : t ≤ 0 := by omega
    unfold sqrtPriceAtTick
    rw [ite_eq_right (by omega : ¬ 0 < t), ite_eq_right (by omega : ¬ 0 < t')]
    exact B036Proof.ratio_strictAnti (by omega) (by omega)
  · by_cases ht : 0 < t
    · -- both positive: price is `U128_MAX / ratio`, ratio drops, quotient rises
      have h1 : 1 ≤ t.natAbs := by omega
      have h2 : t.natAbs < t'.natAbs := by omega
      have h3 : t'.natAbs ≤ 443636 := by omega
      have hR : ratioAtAbsTick t'.natAbs < ratioAtAbsTick t.natAbs :=
        B036Proof.ratio_strictAnti h2 h3
      have hRle : ratioAtAbsTick t.natAbs ≤ BIT0_FACTOR :=
        B036Proof.ratio_le_bit0 h1 (by omega)
      have hR'le : ratioAtAbsTick t'.natAbs ≤ BIT0_FACTOR :=
        B036Proof.ratio_le_bit0 (by omega) h3
      have hRpos : 0 < ratioAtAbsTick t.natAbs := by
        have := B036Proof.ratio_ge t.natAbs; omega
      have hR'pos : 0 < ratioAtAbsTick t'.natAbs := by
        have := B036Proof.ratio_ge t'.natAbs; omega
      unfold sqrtPriceAtTick
      rw [ite_eq_left ht, ite_eq_left (by omega : 0 < t')]
      -- `U128_MAX / ratio t + 1 ≤ U128_MAX / ratio t'`
      have hq : ratioAtAbsTick t'.natAbs < U128_MAX / ratioAtAbsTick t.natAbs := by
        refine Classical.byContradiction fun hcon => ?_
        have hcon : U128_MAX / ratioAtAbsTick t.natAbs ≤ ratioAtAbsTick t'.natAbs :=
          Nat.le_of_not_lt hcon
        have hlt2 := Nat.lt_div_mul_add (a := U128_MAX) (b := ratioAtAbsTick t.natAbs) hRpos
        have hmul : (U128_MAX / ratioAtAbsTick t.natAbs) * ratioAtAbsTick t.natAbs
            ≤ BIT0_FACTOR * BIT0_FACTOR :=
          Nat.mul_le_mul (Nat.le_trans hcon hR'le) hRle
        have hdec : BIT0_FACTOR * BIT0_FACTOR + BIT0_FACTOR ≤ U128_MAX := by decide
        omega
      have hle : U128_MAX / ratioAtAbsTick t.natAbs + 1
          ≤ U128_MAX / ratioAtAbsTick t'.natAbs := by
        rw [Nat.le_div_iff_mul_le hR'pos]
        refine Nat.le_of_lt ?_
        have hqR : (U128_MAX / ratioAtAbsTick t.natAbs) * ratioAtAbsTick t.natAbs
            ≤ U128_MAX := Nat.div_mul_le_self _ _
        calc (U128_MAX / ratioAtAbsTick t.natAbs + 1) * ratioAtAbsTick t'.natAbs
            = (U128_MAX / ratioAtAbsTick t.natAbs) * ratioAtAbsTick t'.natAbs
              + ratioAtAbsTick t'.natAbs := by
              rw [Nat.add_mul, Nat.one_mul]
          _ < (U128_MAX / ratioAtAbsTick t.natAbs) * ratioAtAbsTick t'.natAbs
              + U128_MAX / ratioAtAbsTick t.natAbs :=
              Nat.add_lt_add_left hq _
          _ = (U128_MAX / ratioAtAbsTick t.natAbs)
              * (ratioAtAbsTick t'.natAbs + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
          _ ≤ (U128_MAX / ratioAtAbsTick t.natAbs) * ratioAtAbsTick t.natAbs :=
              Nat.mul_le_mul_left _ (by omega)
          _ ≤ U128_MAX := hqR
      omega
    · -- `t ≤ 0 < t'`: price at `t` is at most `Q64`, price at `t'` exceeds `Q64`
      have ht0 : t ≤ 0 := by omega
      have hle : sqrtPriceAtTick t ≤ Q64 :=
        (sqrt_price_at_tick_well_defined t).2.2.2.1 ht0
      have hR'le : ratioAtAbsTick t'.natAbs ≤ BIT0_FACTOR :=
        B036Proof.ratio_le_bit0 (by omega) (by omega)
      have hR'pos : 0 < ratioAtAbsTick t'.natAbs := by
        have := B036Proof.ratio_ge t'.natAbs; omega
      have hgt : Q64 < sqrtPriceAtTick t' := by
        unfold sqrtPriceAtTick
        rw [ite_eq_left (by omega : 0 < t')]
        refine Classical.byContradiction fun hcon => ?_
        have hcon : U128_MAX / ratioAtAbsTick t'.natAbs ≤ Q64 := Nat.le_of_not_lt hcon
        have hlt2 := Nat.lt_div_mul_add (a := U128_MAX) (b := ratioAtAbsTick t'.natAbs)
          hR'pos
        have hmul : (U128_MAX / ratioAtAbsTick t'.natAbs) * ratioAtAbsTick t'.natAbs
            ≤ Q64 * BIT0_FACTOR := Nat.mul_le_mul hcon hR'le
        have hdec : Q64 * BIT0_FACTOR + BIT0_FACTOR ≤ U128_MAX := by decide
        omega
      omega
