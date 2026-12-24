import OrcaWhirlpoolMath

/-! A plain-`Nat` model of one step of Orca's `div_loop` (Knuth algorithm D, base 2^64), written to
mirror the Rust line by line, `none` wherever the Rust panics. -/

namespace B030

def B : Nat := 2 ^ 64
def M : Nat := 2 ^ 128

/-- Overwrite position `i`. -/
def upd (f : Nat → Nat) (i x : Nat) : Nat → Nat := fun k => if k = i then x else f k

/-- `u128::wrapping_sub` for `a b < 2^128`. -/
def wsub (a b : Nat) : Nat := (a + M - b) % M

/-- The `while qhat.hi() != 0 || cmp2 > cmp1` correction loop. Returns the final `qhat`. -/
def refine (d1 d1_2 : Nat) (qhat rhat cmp1 cmp2 : Nat) : Option Nat :=
  if qhat / B % B ≠ 0 ∨ cmp2 > cmp1 then
    if qhat = 0 then none else
    if M ≤ rhat + d1 then none else
    if (rhat + d1) / B % B ≠ 0 then some (qhat - 1) else
    if cmp2 < d1_2 then none else
    refine d1 d1_2 (qhat - 1) (rhat + d1) ((rhat + d1) % B * B + cmp1 % B) (cmp2 - d1_2)
  else some qhat
termination_by qhat

/-- The multiply-and-subtract loop `for i in 0..n`, from position `i`. Returns the dividend and `k`. -/
def mulsub (idx n : Nat) (v : Nat → Nat) (qhat : Nat) (i : Nat) (u : Nat → Nat) (k : Nat) :
    Option ((Nat → Nat) × Nat) :=
  if i < n then
    let p := qhat * v i
    if M ≤ p then none else
    if 4 ≤ idx + i then none else
    let t := wsub (wsub (u (idx + i)) k) (p % B)
    mulsub idx n v qhat (i + 1) (upd u (idx + i) (t % B)) ((p / B % B + B - t / B % B) % B)
  else some (u, k)
termination_by n - i

/-- The add-back loop `for i in 0..n`, from position `i`. Returns the dividend and the carry `k`. -/
def addback (idx n : Nat) (v : Nat → Nat) (i : Nat) (u : Nat → Nat) (k : Nat) :
    Option ((Nat → Nat) × Nat) :=
  if i < n then
    if 4 ≤ idx + i then none else
    let t := (u (idx + i) + v i + k) % M
    addback idx n v (i + 1) (upd u (idx + i) (t % B)) (t / B)
  else some (u, k)
termination_by n - i

/-- One call of `div_loop index n dividend carry divisor quotient`, on digit functions.
Returns the new dividend digits, the new carry, and the quotient digit written at `index`. -/
def step (j n : Nat) (u : Nat → Nat) (c : Nat) (v : Nat → Nat) : Option ((Nat → Nat) × Nat × Nat) :=
  let i := j + n
  let useCarry := i = 4
  if 4 < i then none else
  let divHi := if useCarry then c else u i
  let d0 := divHi * B + u (i - 1)
  let d1 := v (n - 1)
  if d1 = 0 then none else
  let qhat := d0 / d1
  let rhat := d0 - d1 * qhat
  let d0_2 := u (i - 2)
  let d1_2 := v (n - 2)
  let cmp1 := rhat % B * B + d0_2
  let cmp2 := qhat * d1_2 % M
  match refine d1 d1_2 qhat rhat cmp1 cmp2 with
  | none => none
  | some qhat1 =>
  match mulsub j n v qhat1 0 u 0 with
  | none => none
  | some (u1, k) =>
  let dHead := if useCarry then c else u1 i
  let t := wsub dHead k
  let u2 := if useCarry then u1 else upd u1 i (t % B)
  let c1 := if useCarry then t % B else c
  if k > dHead then
    if qhat1 = 0 then none else
    match addback j n v 0 u2 0 with
    | none => none
    | some (u3, k1) =>
    if useCarry then none else  -- the Rust reads word `index + n = 4` here and panics
    some (upd u3 i ((u3 i + k1) % M % B), c1, (qhat1 - 1) % B)
  else some (u2, c1, qhat1 % B)

/-- The value of `n` digits of `u` from position `j`. -/
def val (u : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => val u j n + u (j + n) * B ^ n

/-- The window one step works on: `n` digits from `j`, plus the top digit (the carry when `j + n = 4`). -/
def window (j n : Nat) (u : Nat → Nat) (c : Nat) : Nat :=
  val u j n + (if j + n = 4 then c else u (j + n)) * B ^ n


theorem B_eq : B = 18446744073709551616 := rfl
theorem M_eq : M = 340282366920938463463374607431768211456 := rfl

theorem refine_spec (d1 d1_2 d0 d0_2 Q : Nat) (hd1B : d1 < B) (hd12 : d1_2 < B)
    (hd02 : d0_2 < B) (hd0 : d0 < (d1 + 1) * B) (hQ : Q < B)
    (hQV : Q * (d1 * B + d1_2) ≤ d0 * B + d0_2) :
    ∀ qhat rhat r, qhat * d1 + rhat = d0 → rhat < B → qhat ≤ B + 1 → Q ≤ qhat →
      refine d1 d1_2 qhat rhat (rhat * B + d0_2) (qhat * d1_2) = some r →
      Q ≤ r ∧ r < B ∧ r * (d1 * B + d1_2) ≤ d0 * B + d0_2 := by
  intro qhat
  induction qhat with
  | zero =>
    intro rhat r h0 hr hq hQq h
    rw [refine] at h
    simp at h
    obtain ⟨_, rfl⟩ := h
    refine ⟨hQq, ?_, ?_⟩
    · rw [B_eq]; omega
    · simp
  | succ q' ih =>
    intro rhat r h0 hr hq hQq h
    have htest : ((q' + 1) / B % B ≠ 0) ↔ B ≤ q' + 1 := by
      rw [B_eq] at hq ⊢; omega
    -- lower bound when the test fires
    have hlow : (q' + 1) / B % B ≠ 0 ∨ q' * d1_2 + d1_2 > rhat * B + d0_2 → Q ≤ q' := by
      intro ht
      rcases ht with ht | ht
      · rw [htest] at ht; omega
      · by_contra hc
        push Not at hc
        have h1 : (q' + 1) * (d1 * B + d1_2) ≤ Q * (d1 * B + d1_2) :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith
    have hmul : (q' + 1) * d1_2 = q' * d1_2 + d1_2 := by ring
    rw [refine, hmul] at h
    by_cases h1 : (q' + 1) / B % B ≠ 0 ∨ q' * d1_2 + d1_2 > rhat * B + d0_2
    · rw [if_pos h1, if_neg (by omega), if_neg (by rw [B_eq] at hr hd1B; rw [M_eq]; omega)] at h
      have hQ' := hlow h1
      by_cases h4 : (rhat + d1) / B % B ≠ 0
      · rw [if_pos h4] at h
        simp only [Option.some.injEq, Nat.add_sub_cancel] at h
        subst h
        have hge : B ≤ rhat + d1 := by
          rw [B_eq] at h4 hr hd1B ⊢; omega
        refine ⟨hQ', ?_, ?_⟩
        · by_contra hc
          push Not at hc
          have : B * d1 ≤ q' * d1 := Nat.mul_le_mul_right _ hc
          nlinarith
        · have hq'B : q' ≤ B := by omega
          have : q' * d1_2 ≤ B * d1_2 := Nat.mul_le_mul_right _ hq'B
          have : B * d1_2 < B * B := Nat.mul_lt_mul_of_pos_left hd12 (by rw [B_eq]; omega)
          nlinarith
      · rw [if_neg h4, if_neg (by omega)] at h
        have hlt : rhat + d1 < B := by
          rw [B_eq] at h4 hr hd1B ⊢; omega
        have e1 : (rhat + d1) % B = rhat + d1 := Nat.mod_eq_of_lt hlt
        have e2 : (rhat * B + d0_2) % B = d0_2 := by
          rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hd02
        rw [e1, e2, Nat.add_sub_cancel, Nat.add_sub_cancel] at h
        exact ih (rhat + d1) r (by rw [← h0]; ring) hlt (by omega) hQ' h
    · rw [if_neg h1] at h
      simp only [Option.some.injEq] at h
      subst h
      push Not at h1
      obtain ⟨h1a, h1b⟩ := h1
      refine ⟨hQq, ?_, ?_⟩
      · by_contra hc
        exact (htest.2 (by omega)) h1a
      · nlinarith

theorem val_lt (u : Nat → Nat) (hu : ∀ i, u i < B) (j : Nat) : ∀ n, val u j n < B ^ n
  | 0 => by simp [val]
  | n + 1 => by
    have ih := val_lt u hu j n
    have h1 := hu (j + n)
    simp only [val, pow_succ]
    nlinarith

theorem val_congr (u w : Nat → Nat) (j : Nat) : ∀ n, (∀ m, j ≤ m → m < j + n → u m = w m) →
    val u j n = val w j n
  | 0, _ => by simp [val]
  | n + 1, h => by
    simp only [val]
    rw [val_congr u w j n (fun m h1 h2 => h m h1 (by omega)), h (j + n) (by omega) (by omega)]

theorem val_upd_out (u : Nat → Nat) (j n m x : Nat) (hm : m < j ∨ j + n ≤ m) :
    val (upd u m x) j n = val u j n :=
  val_congr _ _ j n (fun k h1 h2 => by simp only [upd]; rw [if_neg (by omega)])

theorem val_upd_in (u : Nat → Nat) (j t x : Nat) : ∀ n, t < n →
    val (upd u (j + t) x) j n + u (j + t) * B ^ t = val u j n + x * B ^ t
  | 0, h => by omega
  | n + 1, h => by
    simp only [val]
    by_cases htn : t < n
    · have ih := val_upd_in u j t x n htn
      have : upd u (j + t) x (j + n) = u (j + n) := by simp only [upd]; rw [if_neg (by omega)]
      rw [this]; omega
    · have htn' : t = n := by omega
      subst htn'
      rw [val_upd_out u j t (j + t) x (Or.inr (le_refl _))]
      simp only [upd, if_pos]
      omega

theorem mulsub_digit (a k qh vi : Nat) (ha : a < B) (hk : k < B) (hq : qh < B) (hvi : vi < B) :
    let p := qh * vi
    let t := wsub (wsub a k) (p % B)
    t % B + k + p = a + ((p / B % B + B - t / B % B) % B) * B ∧
      (p / B % B + B - t / B % B) % B < B := by
  intro p t
  have hp : p ≤ (B - 1) * (B - 1) := Nat.mul_le_mul (by omega) (by omega)
  simp only [t, wsub]
  rw [B_eq] at ha hk hp ⊢
  rw [M_eq]
  omega

theorem addback_digit (a vi k : Nat) (ha : a < B) (hvi : vi < B) (hk : k ≤ 1) :
    (a + vi + k) % M % B + (a + vi + k) % M / B * B = a + vi + k ∧ (a + vi + k) % M / B ≤ 1 := by
  rw [B_eq] at ha hvi ⊢
  rw [M_eq]
  omega

theorem mulsub_spec (idx n : Nat) (v : Nat → Nat) (qh : Nat) (hv : ∀ i, v i < B) (hqh : qh < B) :
    ∀ d i (u : Nat → Nat) k (u' : Nat → Nat) k', n - i = d → i ≤ n → (∀ m, u m < B) → k < B →
      mulsub idx n v qh i u k = some (u', k') →
      (∀ m, u' m < B) ∧ k' < B ∧ (∀ m, (m < idx + i ∨ idx + n ≤ m) → u' m = u m) ∧
      val u' idx n + k * B ^ i + qh * val v 0 n = val u idx n + k' * B ^ n + qh * val v 0 i := by
  intro d
  induction d with
  | zero =>
    intro i u k u' k' hd hi hu hk h
    have hin : i = n := by omega
    subst hin
    rw [mulsub, if_neg (by omega)] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hu, hk, fun _ _ => rfl, rfl⟩
  | succ d ih =>
    intro i u k u' k' hd hi hu hk h
    have hin : i < n := by omega
    rw [mulsub, if_pos hin] at h
    dsimp only at h
    split_ifs at h with h1 h2
    obtain ⟨hdig, hk1⟩ := mulsub_digit (u (idx + i)) k qh (v i) (hu _) hk hqh (hv i)
    set t := wsub (wsub (u (idx + i)) k) (qh * v i % B) with ht
    set k1 := (qh * v i / B % B + B - t / B % B) % B with hk1d
    have hu1 : ∀ m, upd u (idx + i) (t % B) m < B := by
      intro m; simp only [upd]; split_ifs
      · exact Nat.mod_lt _ (by rw [B_eq]; omega)
      · exact hu m
    obtain ⟨r1, r2, r3, r4⟩ := ih (i + 1) _ k1 u' k' (by omega) (by omega) hu1 hk1 h
    refine ⟨r1, r2, ?_, ?_⟩
    · intro m hm
      rw [r3 m (by omega)]
      simp only [upd]; rw [if_neg (by omega)]
    · have e1 := val_upd_in u idx i (t % B) n hin
      have e2 : val v 0 (i + 1) = val v 0 i + v (0 + i) * B ^ i := rfl
      simp only [Nat.zero_add] at e2
      have e3 : (t % B + k + qh * v i) * B ^ i = (u (idx + i) + k1 * B) * B ^ i := by rw [hdig]
      rw [e2, pow_succ] at r4
      nlinarith

theorem addback_spec (idx n : Nat) (v : Nat → Nat) (hv : ∀ i, v i < B) :
    ∀ d i (u : Nat → Nat) k (u' : Nat → Nat) k', n - i = d → i ≤ n → (∀ m, u m < B) → k ≤ 1 →
      addback idx n v i u k = some (u', k') →
      (∀ m, u' m < B) ∧ k' ≤ 1 ∧ (∀ m, (m < idx + i ∨ idx + n ≤ m) → u' m = u m) ∧
      val u' idx n + k' * B ^ n + val v 0 i = val u idx n + k * B ^ i + val v 0 n := by
  intro d
  induction d with
  | zero =>
    intro i u k u' k' hd hi hu hk h
    have hin : i = n := by omega
    subst hin
    rw [addback, if_neg (by omega)] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hu, hk, fun _ _ => rfl, rfl⟩
  | succ d ih =>
    intro i u k u' k' hd hi hu hk h
    have hin : i < n := by omega
    rw [addback, if_pos hin] at h
    dsimp only at h
    split_ifs at h with h2
    obtain ⟨hdig, hk1⟩ := addback_digit (u (idx + i)) (v i) k (hu _) (hv i) hk
    set t := (u (idx + i) + v i + k) % M with ht
    have hu1 : ∀ m, upd u (idx + i) (t % B) m < B := by
      intro m; simp only [upd]; split_ifs
      · exact Nat.mod_lt _ (by rw [B_eq]; omega)
      · exact hu m
    obtain ⟨r1, r2, r3, r4⟩ := ih (i + 1) _ (t / B) u' k' (by omega) (by omega) hu1 hk1 h
    refine ⟨r1, r2, ?_, ?_⟩
    · intro m hm
      rw [r3 m (by omega)]
      simp only [upd]; rw [if_neg (by omega)]
    · have e1 := val_upd_in u idx i (t % B) n hin
      have e2 : val v 0 (i + 1) = val v 0 i + v (0 + i) * B ^ i := rfl
      simp only [Nat.zero_add] at e2
      have e3 : (t % B + t / B * B) * B ^ i = (u (idx + i) + v i + k) * B ^ i := by rw [hdig]
      rw [e2, pow_succ] at r4
      nlinarith

theorem digits_eq (a b s t X : Nat) (ha : a < X) (hb : b < X) (h : a + s * X = b + t * X) :
    a = b ∧ s = t := by
  rcases lt_trichotomy s t with hst | hst | hst
  · have : (s + 1) * X ≤ t * X := Nat.mul_le_mul_right _ hst
    nlinarith
  · subst hst; omega
  · have : (t + 1) * X ≤ s * X := Nat.mul_le_mul_right _ hst
    nlinarith

theorem wsub_le (a b : Nat) (ha : a < B) (hb : b ≤ a) : wsub a b = a - b := by
  unfold wsub; rw [B_eq] at ha; rw [M_eq]; omega

theorem wsub_gt (a b : Nat) (ha : a < B) (hb : b < B) (hab : a < b) : wsub a b % B = B + a - b := by
  unfold wsub; rw [B_eq] at ha hb ⊢; rw [M_eq]; omega

theorem ar_Vpos (d1 d1_2 P vl : Nat) (hd1 : 0 < d1) (hP : 0 < P) :
    0 < vl + (d1 * B + d1_2) * P := by
  have : 0 < d1 * B * P := Nat.mul_pos (Nat.mul_pos hd1 (by rw [B_eq]; omega)) hP
  nlinarith

theorem ar_top (top nx d0_2 d1 d1_2 P vl wl : Nat) (hvl : vl < P) (hd12 : d1_2 < B)
    (hwin : wl + ((top * B + nx) * B + d0_2) * P < (vl + (d1 * B + d1_2) * P) * B) : top ≤ d1 := by
  have hB : 0 < B := by rw [B_eq]; omega
  have h1 : (d1_2 + 1) * P ≤ B * P := Nat.mul_le_mul_right _ (by omega)
  have h2 : vl + (d1 * B + d1_2) * P < (d1 + 1) * B * P := by nlinarith
  have h3 : (vl + (d1 * B + d1_2) * P) * B < (d1 + 1) * B * P * B := Nat.mul_lt_mul_of_pos_right h2 hB
  have h5 : wl + ((top * B + nx) * B + d0_2) * P = top * (B * P * B) + (wl + nx * B * P + d0_2 * P) := by
    ring
  have h6 : (d1 + 1) * B * P * B = (d1 + 1) * (B * P * B) := by ring
  have h4 : top * (B * P * B) < (d1 + 1) * (B * P * B) := by omega
  have := Nat.lt_of_mul_lt_mul_right h4
  omega

theorem ar_d0 (top nx d1 : Nat) (ht : top ≤ d1) (hnx : nx < B) : top * B + nx < (d1 + 1) * B := by
  have : top * B ≤ d1 * B := Nat.mul_le_mul_right _ ht
  nlinarith

theorem ar_q0 (d0 d1 : Nat) (hd0 : d0 < (d1 + 1) * B) (hB2 : B ≤ 2 * d1) (hd1 : 0 < d1) :
    d0 / d1 ≤ B + 1 := by
  have : d0 / d1 < B + 2 := by
    rw [Nat.div_lt_iff_lt_mul hd1]; nlinarith
  omega

theorem ar_QV2 (Q V2 W3 P vl wl : Nat) (hwl : wl < P)
    (h : Q * (vl + V2 * P) ≤ wl + W3 * P) : Q * V2 ≤ W3 := by
  have h1 : Q * V2 * P ≤ Q * (vl + V2 * P) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  have h2 : wl + W3 * P < (W3 + 1) * P := by nlinarith
  have : Q * V2 * P < (W3 + 1) * P := by omega
  have := Nat.lt_of_mul_lt_mul_right this
  omega

theorem ar_Qq0 (Q d0 d1 d1_2 d0_2 : Nat) (hd02 : d0_2 < B) (hd1 : 0 < d1)
    (h : Q * (d1 * B + d1_2) ≤ d0 * B + d0_2) : Q ≤ d0 / d1 := by
  rw [Nat.le_div_iff_mul_le hd1]
  have h1 : Q * d1 * B ≤ Q * (d1 * B + d1_2) := by nlinarith
  have h2 : Q * d1 * B < (d0 + 1) * B := by nlinarith
  have := Nat.lt_of_mul_lt_mul_right h2
  omega

theorem ar_q1 (q1 V2 W3 P vl wl : Nat) (hvl : vl < P) (hq1 : q1 ≤ V2 + 1) (hP : 0 < P)
    (h : q1 * V2 ≤ W3) : q1 ≤ (wl + W3 * P) / (vl + V2 * P) + 1 := by
  rcases Nat.eq_zero_or_pos q1 with h0 | h0
  · subst h0; exact Nat.zero_le _
  obtain ⟨s, rfl⟩ : ∃ s, q1 = s + 1 := ⟨q1 - 1, by omega⟩
  rcases Nat.eq_zero_or_pos (vl + V2 * P) with hV | hV
  · have : V2 * P = 0 := by omega
    rcases Nat.mul_eq_zero.1 this with h1 | h1
    · subst h1
      have : s = 0 := by omega
      subst this; exact Nat.le_add_left _ _
    · omega
  have hs : s * (vl + V2 * P) ≤ wl + W3 * P := by
    have h1 : s * vl ≤ s * P := Nat.mul_le_mul_left _ (le_of_lt hvl)
    have h2 : s * V2 + s ≤ W3 := by nlinarith
    have h3 : (s * V2 + s) * P ≤ W3 * P := Nat.mul_le_mul_right _ h2
    nlinarith
  have : s ≤ (wl + W3 * P) / (vl + V2 * P) := (Nat.le_div_iff_mul_le hV).2 hs
  exact Nat.succ_le_succ this

theorem step_inv (j n : Nat) (u : Nat → Nat) (c : Nat) (v : Nat → Nat) (u' : Nat → Nat) (c' q : Nat)
    (h : step j n u c v = some (u', c', q)) (D0 : Nat)
    (hD0 : D0 = (if j + n = 4 then c else u (j + n)) * B + u (j + n - 1)) :
    j + n ≤ 4 ∧ ∃ qhat1 u1 k,
      refine (v (n - 1)) (v (n - 2)) (D0 / v (n - 1)) (D0 - v (n - 1) * (D0 / v (n - 1)))
        ((D0 - v (n - 1) * (D0 / v (n - 1))) % B * B + u (j + n - 2))
        (D0 / v (n - 1) * v (n - 2) % M) = some qhat1 ∧
      mulsub j n v qhat1 0 u 0 = some (u1, k) ∧
      (¬ k > (if j + n = 4 then c else u1 (j + n)) →
        u' = (if j + n = 4 then u1 else
          upd u1 (j + n) (wsub (if j + n = 4 then c else u1 (j + n)) k % B)) ∧
        c' = (if j + n = 4 then wsub (if j + n = 4 then c else u1 (j + n)) k % B else c) ∧
        q = qhat1 % B) ∧
      (k > (if j + n = 4 then c else u1 (j + n)) →
        ¬ j + n = 4 ∧ ∃ u3 k1, addback j n v 0
          (upd u1 (j + n) (wsub (if j + n = 4 then c else u1 (j + n)) k % B)) 0 = some (u3, k1) ∧
          u' = upd u3 (j + n) ((u3 (j + n) + k1) % M % B) ∧ c' = c ∧ q = (qhat1 - 1) % B) := by
  subst hD0
  unfold step at h
  by_cases h1 : 4 < j + n
  · rw [if_pos h1] at h
    exact absurd h.symm (Option.some_ne_none _)
  rw [if_neg h1] at h
  by_cases h2 : v (n - 1) = 0
  · rw [if_pos h2] at h
    exact absurd h.symm (Option.some_ne_none _)
  rw [if_neg h2] at h
  extract_lets qhat rhat d0_2 d1_2 cmp1 cmp2 at h
  split at h
  · exact absurd h.symm (Option.some_ne_none _)
  rename_i qhat1 hr
  split at h
  · exact absurd h.symm (Option.some_ne_none _)
  rename_i u1 k hms
  extract_lets dHead t u2 c1 at h
  refine ⟨by omega, qhat1, u1, k, hr, hms, ?_, ?_⟩
  · intro hk
    rw [if_neg hk] at h
    have h' := Option.some.inj h
    rw [Prod.mk.injEq, Prod.mk.injEq] at h'
    obtain ⟨e1, e2, e3⟩ := h'
    exact ⟨e1.symm, e2.symm, e3.symm⟩
  · intro hk
    rw [if_pos hk] at h
    by_cases h3 : qhat1 = 0
    · rw [if_pos h3] at h
      exact absurd h.symm (Option.some_ne_none _)
    rw [if_neg h3] at h
    split at h
    · exact absurd h.symm (Option.some_ne_none _)
    rename_i u3 k1 hab
    by_cases h5 : j + n = 4
    · rw [if_pos h5] at h
      exact absurd h.symm (Option.some_ne_none _)
    rw [if_neg h5] at h
    have h' := Option.some.inj h
    rw [Prod.mk.injEq, Prod.mk.injEq] at h'
    obtain ⟨e1, e2, e3⟩ := h'
    have hu2 : u2 = upd u1 (j + n) (wsub (if j + n = 4 then c else u1 (j + n)) k % B) := by
      show (if j + n = 4 then u1 else _) = _
      rw [if_neg h5]
    rw [hu2] at hab
    refine ⟨h5, u3, k1, hab, e1.symm, ?_, e3.symm⟩
    rw [← e2]
    show (if j + n = 4 then _ else c) = c
    rw [if_neg h5]
/-- The goal for the step: whenever it returns, the digit is the window's quotient, the window becomes the
remainder, nothing outside the window changes, and every digit stays below `B`. -/
theorem step_correct (j n : Nat) (u : Nat → Nat) (c : Nat) (v : Nat → Nat)
    (hn : 2 ≤ n) (hjn : j + n ≤ 4)
    (hu : ∀ i, u i < B) (hc : c < B) (hv : ∀ i, v i < B)
    (hnorm : 2 ^ 63 ≤ v (n - 1))
    (hwin : window j n u c < val v 0 n * B)
    (u' : Nat → Nat) (c' q : Nat) (h : step j n u c v = some (u', c', q)) :
    q = window j n u c / val v 0 n ∧
    window j n u' c' = window j n u c % val v 0 n ∧
    (∀ i, (i < j ∨ j + n < i) → u' i = u i) ∧
    (j + n < 4 → c' = c) ∧
    (∀ i, u' i < B) ∧ c' < B := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := rfl
  have e2 : m + 2 - 2 = m := rfl
  have e3 : j + (m + 2) - 1 = j + m + 1 := by omega
  have e4 : j + (m + 2) - 2 = j + m := by omega
  simp only [e1] at hnorm
  obtain ⟨_, qhat1, u1, k, hr, hms, hno, hyes⟩ := step_inv j (m + 2) u c v u' c' q h
    ((if j + (m + 2) = 4 then c else u (j + (m + 2))) * B + u (j + m + 1)) (by rw [e3])
  clear h
  rw [e1, e2, e4] at hr
  have hBpos : 0 < B := by rw [B_eq]; omega
  have hV : val v 0 (m + 2) = val v 0 m + (v (m + 1) * B + v m) * B ^ m := by
    simp only [val, pow_succ, Nat.zero_add]; ring
  have hWl : val u j (m + 2) = val u j m + (u (j + m + 1) * B + u (j + m)) * B ^ m := by
    simp only [val, pow_succ]
    have : j + (m + 1) = j + m + 1 := rfl
    rw [this]; ring
  have hX : B ^ (m + 2) = B ^ m * B * B := by ring
  have hwinform : ∀ (w : Nat → Nat) (cc : Nat), window j (m + 2) w cc =
      val w j (m + 2) + (if j + (m + 2) = 4 then cc else w (j + (m + 2))) * B ^ (m + 2) :=
    fun _ _ => rfl
  have hwin' : window j (m + 2) u c =
      val u j (m + 2) + (if j + (m + 2) = 4 then c else u (j + (m + 2))) * B ^ (m + 2) := rfl
  have hVX : val v 0 (m + 2) < B ^ (m + 2) := val_lt v hv 0 (m + 2)
  have hvl : val v 0 m < B ^ m := val_lt v hv 0 m
  have hwl : val u j m < B ^ m := val_lt u hu j m
  have hPpos : 0 < B ^ m := by positivity
  have htop : (if j + (m + 2) = 4 then c else u (j + (m + 2))) < B := by
    split_ifs
    · exact hc
    · exact hu _
  have hd1B : v (m + 1) < B := hv _
  have hd12B : v m < B := hv _
  have hnxB : u (j + m + 1) < B := hu _
  have hd02B : u (j + m) < B := hu _
  set top := (if j + (m + 2) = 4 then c else u (j + (m + 2))) with htopdef
  set d1 := v (m + 1) with hd1def
  set d1_2 := v m with hd12def
  set nx := u (j + m + 1) with hnxdef
  set d0_2 := u (j + m) with hd02def
  set P := B ^ m with hPdef
  set X := B ^ (m + 2) with hXdef
  set V := val v 0 (m + 2) with hVdef
  set vl := val v 0 m with hvldef
  set wl := val u j m with hwldef
  set Wl := val u j (m + 2) with hWldef
  set W := window j (m + 2) u c with hWdef
  clear_value top d1 d1_2 nx d0_2 P X V vl wl Wl W
  have hd1pos : 0 < d1 := by omega
  have hB2 : B ≤ 2 * d1 := by rw [B_eq]; omega
  obtain ⟨d0, hd0def⟩ : ∃ d0, d0 = top * B + nx := ⟨_, rfl⟩
  rw [← hd0def] at hr
  obtain ⟨W3, hW3def⟩ : ∃ W3, W3 = d0 * B + d0_2 := ⟨_, rfl⟩
  obtain ⟨V2, hV2def⟩ : ∃ V2, V2 = d1 * B + d1_2 := ⟨_, rfl⟩
  have hW : W = wl + W3 * P := by rw [hwin', hWl, hX, hW3def, hd0def]; ring
  have hV' : V = vl + V2 * P := by rw [hV, hV2def]
  have hVpos : 0 < V := by rw [hV]; exact ar_Vpos d1 d1_2 P vl hd1pos hPpos
  have hwin2 : wl + ((top * B + nx) * B + d0_2) * P < (vl + (d1 * B + d1_2) * P) * B := by
    rw [← hV, hW3def, hd0def] at *; rw [← hW]; exact hwin
  have htopd1 : top ≤ d1 := ar_top top nx d0_2 d1 d1_2 P vl wl hvl hd12B hwin2
  have hd0 : d0 < (d1 + 1) * B := by rw [hd0def]; exact ar_d0 top nx d1 htopd1 hnxB
  -- the true quotient
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = W / V := ⟨_, rfl⟩
  have hQB : Q < B := by
    rw [hQdef, Nat.div_lt_iff_lt_mul hVpos]; rw [Nat.mul_comm]; exact hwin
  have hQV : Q * V ≤ W := by rw [hQdef]; exact Nat.div_mul_le_self W V
  have hQV2 : Q * V2 ≤ W3 := by
    rw [hV', hW] at hQV; exact ar_QV2 Q V2 W3 P vl wl hwl hQV
  -- the first estimate
  obtain ⟨qhat0, hqhat0def⟩ : ∃ q0, q0 = d0 / d1 := ⟨_, rfl⟩
  rw [← hqhat0def] at hr
  have hq0 : qhat0 ≤ B + 1 := by rw [hqhat0def]; exact ar_q0 d0 d1 hd0 hB2 hd1pos
  have hQq0 : Q ≤ qhat0 := by
    rw [hqhat0def]; rw [hV2def, hW3def] at hQV2; exact ar_Qq0 Q d0 d1 d1_2 d0_2 hd02B hd1pos hQV2
  have hrhat : d0 - d1 * qhat0 = d0 % d1 := by rw [hqhat0def]; exact (Nat.mod_eq_sub d0 d1).symm
  have hrl : d0 % d1 < B := lt_trans (Nat.mod_lt _ hd1pos) hd1B
  have hcmp2 : qhat0 * d1_2 % M = qhat0 * d1_2 := by
    apply Nat.mod_eq_of_lt
    have : qhat0 * d1_2 ≤ (B + 1) * (B - 1) := Nat.mul_le_mul hq0 (by omega)
    rw [M_eq]; rw [B_eq] at this; omega
  rw [hrhat, Nat.mod_eq_of_lt hrl, hcmp2] at hr
  obtain ⟨hq1a, hq1B, hq1V⟩ := refine_spec d1 d1_2 d0 d0_2 Q hd1B hd12B hd02B hd0 hQB
    (by rw [hV2def, hW3def] at hQV2; exact hQV2)
    qhat0 (d0 % d1) qhat1 (by rw [hqhat0def]; exact Nat.div_add_mod' d0 d1) hrl hq0 hQq0 hr
  have hq1b : qhat1 ≤ Q + 1 := by
    have hV2B : B ≤ V2 := by
      rw [hV2def]; have : 1 * B ≤ d1 * B := Nat.mul_le_mul_right _ hd1pos
      omega
    have := ar_q1 qhat1 V2 W3 P vl wl hvl (by omega) hPpos (by rw [hV2def, hW3def]; exact hq1V)
    rw [hQdef, hV', hW]; exact this
  -- the multiply-and-subtract loop
  obtain ⟨hu1, hkB, hout1, heq1⟩ :=
    mulsub_spec j (m + 2) v qhat1 hv hq1B (m + 2) 0 u 0 u1 k rfl (Nat.zero_le _) hu hBpos hms
  rw [show val v 0 0 = 0 from rfl] at heq1
  rw [Nat.zero_mul, Nat.add_zero, Nat.mul_zero, Nat.add_zero] at heq1
  rw [← hVdef, ← hXdef, ← hWldef] at heq1
  have hu1top : u1 (j + (m + 2)) = u (j + (m + 2)) := hout1 _ (Or.inr (le_refl _))
  have hdh : (if j + (m + 2) = 4 then c else u1 (j + (m + 2))) = top := by
    rw [htopdef, hu1top]
  rw [hdh] at hno hyes
  have hval1 : val u1 j (m + 2) < X := by rw [hXdef]; exact val_lt u1 hu1 j (m + 2)
  have hRdiv : V * Q + W % V = W := by rw [hQdef]; exact Nat.div_add_mod W V
  have hBM : B < M := by
    show (2:Nat) ^ 64 < 2 ^ 128
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  by_cases hkt : k > top
  · -- the add-back branch
    obtain ⟨huc, u3, k1, hab, rfl, rfl, rfl⟩ := hyes hkt
    set u2 := upd u1 (j + (m + 2)) (wsub top k % B) with hu2def
    have hu2 : ∀ i, u2 i < B := by
      intro i; rw [hu2def]; simp only [upd]; split_ifs
      · exact Nat.mod_lt _ hBpos
      · exact hu1 i
    obtain ⟨hu3, hk1, hout3, heq3⟩ :=
      addback_spec j (m + 2) v hv (m + 2) 0 u2 0 u3 k1 rfl (Nat.zero_le _) hu2 (Nat.zero_le _) hab
    rw [show val v 0 0 = 0 from rfl] at heq3
    rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero] at heq3
    rw [← hVdef, ← hXdef] at heq3
    have hv2 : val u2 j (m + 2) = val u1 j (m + 2) :=
      val_upd_out u1 j (m + 2) _ _ (Or.inr (le_refl _))
    -- the quotient is qhat1 - 1
    have hlt : W < qhat1 * V := by
      rw [hwin']
      have h1 : (top + 1) * X ≤ k * X := Nat.mul_le_mul_right _ hkt
      have h2 : (top + 1) * X = top * X + X := by ring
      clear * - heq1 hval1 h1 h2
      omega
    have hQlt : Q < qhat1 := by
      by_contra hc
      have hc' : qhat1 ≤ Q := Nat.le_of_not_lt hc
      have : qhat1 * V ≤ Q * V := Nat.mul_le_mul_right _ hc'
      exact absurd (lt_of_lt_of_le hlt (le_trans this hQV)) (lt_irrefl W)
    have hQe : qhat1 = Q + 1 := by clear * - hQlt hq1b; omega
    have hval3 : val u3 j (m + 2) < X := by rw [hXdef]; exact val_lt u3 hu3 j (m + 2)
    have hRV : W % V < X := lt_trans (Nat.mod_lt _ hVpos) hVX
    have hkey : val u3 j (m + 2) + (k1 + top) * X = W % V + k * X := by
      rw [hQe] at heq1
      rw [hv2] at heq3
      have hR := hRdiv.trans hwin'
      have e1 : (Q + 1) * V = V * Q + V := by ring
      have e2 : (k1 + top) * X = k1 * X + top * X := by ring
      clear * - heq1 heq3 hR e1 e2
      omega
    obtain ⟨hA, hB'⟩ := digits_eq _ _ _ _ _ hval3 hRV hkey
    have hu3top : u3 (j + (m + 2)) = wsub top k % B := by
      rw [hout3 _ (Or.inr (le_refl _)), hu2def]
      show (if j + (m + 2) = j + (m + 2) then _ else _) = _
      exact if_pos rfl
    have hws := wsub_gt top k htop hkB hkt
    have hdig0 : (u3 (j + (m + 2)) + k1) % M % B = 0 := by
      rw [hu3top, hws]
      have hk1B : k1 ≤ B := le_trans hk1 (Nat.succ_le_of_lt (by rw [B_eq]; omega))
      have : B + top - k + k1 = B := by
        rw [← hB', Nat.add_sub_add_right, Nat.sub_add_cancel hk1B]
      rw [this, Nat.mod_eq_of_lt hBM, Nat.mod_self]
    have hdig0' : upd u3 (j + (m + 2)) ((u3 (j + (m + 2)) + k1) % M % B) (j + (m + 2)) = 0 := by
      show (if j + (m + 2) = j + (m + 2) then _ else _) = _
      rw [if_pos rfl]; exact hdig0
    refine ⟨?_, ?_, ?_, ?_, ?_, hc⟩
    · rw [hQe, Nat.add_sub_cancel, Nat.mod_eq_of_lt hQB]; exact hQdef
    · rw [hwinform, if_neg huc, val_upd_out u3 j (m + 2) _ _ (Or.inr (le_refl _)), hdig0',
        Nat.zero_mul, Nat.add_zero, hA]
    · intro i hi
      have hne : i ≠ j + (m + 2) := by clear * - hi; omega
      have hout : i < j + 0 ∨ j + (m + 2) ≤ i := by clear * - hi; omega
      show (if i = j + (m + 2) then _ else _) = _
      rw [if_neg hne, hout3 i hout, hu2def]
      show (if i = j + (m + 2) then _ else _) = _
      rw [if_neg hne, hout1 i hout]
    · intro _; rfl
    · intro i
      show (if i = j + (m + 2) then _ else _) < B
      split_ifs
      · exact Nat.mod_lt _ hBpos
      · exact hu3 i
  · -- no add-back
    obtain ⟨rfl, rfl, rfl⟩ := hno hkt
    have hkt' : k ≤ top := Nat.le_of_not_lt hkt
    have htk : top - k < B := lt_of_le_of_lt (Nat.sub_le _ _) htop
    have hws : wsub top k % B = top - k := by
      rw [wsub_le top k htop hkt']; exact Nat.mod_eq_of_lt htk
    rw [hws]
    have hwin2 : window j (m + 2) (if j + (m + 2) = 4 then u1 else upd u1 (j + (m + 2)) (top - k))
        (if j + (m + 2) = 4 then top - k else c) = val u1 j (m + 2) + (top - k) * X := by
      rw [hwinform]
      by_cases huc : j + (m + 2) = 4
      · simp only [if_pos huc]
      · simp only [if_neg huc]
        rw [val_upd_out u1 j (m + 2) _ _ (Or.inr (le_refl _))]
        show _ + (if j + (m + 2) = j + (m + 2) then _ else _) * X = _
        rw [if_pos rfl]
    have hsum : val u1 j (m + 2) + (top - k) * X + qhat1 * V = W := by
      have : (top - k) * X + k * X = top * X := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hkt']
      rw [hwin']
      clear * - heq1 this
      omega
    have hle : qhat1 ≤ Q := by
      rw [hQdef, Nat.le_div_iff_mul_le hVpos]
      clear * - hsum
      omega
    have hQe : qhat1 = Q := le_antisymm hle hq1a
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.mod_eq_of_lt hq1B, hQe]; exact hQdef
    · rw [hwin2]
      rw [hQe] at hsum
      have : V * Q = Q * V := Nat.mul_comm _ _
      clear * - hsum hRdiv this
      omega
    · intro i hi
      have hout : i < j + 0 ∨ j + (m + 2) ≤ i := by clear * - hi; omega
      by_cases huc : j + (m + 2) = 4
      · rw [if_pos huc]; exact hout1 i hout
      · rw [if_neg huc]
        have hne : i ≠ j + (m + 2) := by clear * - hi; omega
        show (if i = j + (m + 2) then _ else _) = _
        rw [if_neg hne]; exact hout1 i hout
    · intro hlt4
      have huc : ¬ j + (m + 2) = 4 := by clear * - hlt4; omega
      rw [if_neg huc]
    · intro i
      by_cases huc : j + (m + 2) = 4
      · rw [if_pos huc]; exact hu1 i
      · rw [if_neg huc]
        show (if i = j + (m + 2) then _ else _) < B
        split_ifs
        · exact htk
        · exact hu1 i
    · by_cases huc : j + (m + 2) = 4
      · rw [if_pos huc]; exact htk
      · rw [if_neg huc]; exact hc

end B030

open Aeneas Aeneas.Std Result orca_whirlpool_math


namespace B030C

theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : Std.bind x f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret r =>
    have e : Std.bind (ok r) f = f r := bind_ok r f
    exact ⟨r, rfl, e ▸ h⟩
  | vis i k => simp at h
  | div => simp at h

theorem add_ok {ty} {x y z : UScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [h] at this; simp at this; exact this.2.1

theorem sub_ok {ty} {x y z : UScalar ty} (h : x - y = ok z) : x.val = z.val + y.val := by
  have := UScalar.sub_equiv x y
  rw [h] at this; simp at this; exact this.2.1

theorem mul_ok {ty} {x y z : UScalar ty} (h : x * y = ok z) : z.val = x.val * y.val := by
  have := UScalar.mul_equiv x y
  have e : x * y = x.mul y := rfl
  rw [← e, h] at this; simp at this; exact this.2.1

theorem div_ok {ty} {x y z : UScalar ty} (h : x / y = ok z) : z.val = x.val / y.val ∧ y.val ≠ 0 := by
  have hy : y.val ≠ 0 := by
    intro h0
    have hb : y.bv = 0 := by
      apply BitVec.eq_of_toNat_eq; exact h0.trans (by simp)
    have e : x / y = UScalar.div x y := rfl
    rw [e, UScalar.div] at h; simp only [hb, bne_self_eq_false] at h; simp at h
  obtain ⟨z', h1, h2⟩ := UScalar.div_spec x hy
  rw [h1] at h; simp at h; subst h; exact ⟨h2, hy⟩

theorem rem_ok {ty} {x y z : UScalar ty} (h : x % y = ok z) : z.val = x.val % y.val ∧ y.val ≠ 0 := by
  have hy : y.val ≠ 0 := by
    intro h0
    have e : x % y = UScalar.rem x y := rfl
    rw [e, UScalar.rem] at h; simp [h0] at h
  have := UScalar.rem_spec x hy
  rw [h] at this; simp [WP.spec_ok] at this; exact ⟨this, hy⟩

theorem shl_ok {ty tys} {x : UScalar ty} {s : UScalar tys} {z : UScalar ty} (h : x <<< s = ok z) :
    s.val < ty.numBits ∧ z.val = (x.val <<< s.val) % 2 ^ ty.numBits := by
  have hs : s.val < ty.numBits := by
    by_contra hc
    simp [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, hc] at h
  have := UScalar.ShiftLeft_spec x s _ hs rfl
  rw [h] at this; simp [WP.spec_ok, UScalar.size] at this; exact ⟨hs, this.1⟩

theorem shr_ok {ty tys} {x : UScalar ty} {s : UScalar tys} {z : UScalar ty} (h : x >>> s = ok z) :
    s.val < ty.numBits ∧ z.val = x.val >>> s.val := by
  have hs : s.val < ty.numBits := by
    by_contra hc
    simp [HShiftRight.hShiftRight, UScalar.shiftRight_UScalar, UScalar.shiftRight, hc] at h
  have := UScalar.ShiftRight_spec x s hs
  rw [h] at this; simp [WP.spec_ok] at this; exact ⟨hs, this.1⟩

theorem lift_ok {α : Type} {a b : α} (h : lift a = ok b) : b = a := by
  simp [lift] at h; exact h.symm

theorem U64_MAX_eq : math.u256_math.U64_MAX = ok (UScalar.cast .U128 core.num.U64.MAX) := by
  unfold math.u256_math.U64_MAX; rfl

theorem RES_eq : math.u256_math.U64_RESOLUTION = 64#u32 := by
  unfold math.u256_math.U64_RESOLUTION; rfl

theorem and_max (x : U128) : (x &&& UScalar.cast .U128 core.num.U64.MAX).val = x.val % 2 ^ 64 := by
  have : U64.rMax = 2 ^ 64 - 1 := rfl
  simp [core.num.U64.MAX, this]
  rw [show (18446744073709551615:Nat) = 2^64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem lo_ok {x : U128} {r : U64} (h : U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo x = ok r) :
    r.val = x.val % 2 ^ 64 := by
  simp only [U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo, U64_MAX_eq, lift, bind_ok] at h
  simp at h; subst h
  rw [UScalar.cast_val_eq, and_max]; simp

theorem lo_u128_ok {x r : U128} (h : U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 x = ok r) :
    r.val = x.val % 2 ^ 64 := by
  simp only [U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128, U64_MAX_eq, bind_ok] at h
  simp at h; subst h; rw [and_max]

theorem hi_ok {x : U128} {r : U64} (h : U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi x = ok r) :
    r.val = x.val / 2 ^ 64 := by
  simp only [U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi, RES_eq] at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  have := (shr_ok ha).2
  simp at h; subst h
  rw [UScalar.cast_val_eq, this]
  have := x.hBounds
  simp only [Nat.shiftRight_eq_div_pow] at *
  simp at *
  omega

theorem hi_u128_ok {x r : U128} (h : U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 x = ok r) :
    r.val = x.val / 2 ^ 64 := by
  simp only [U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128, RES_eq] at h
  have := (shr_ok h).2
  rw [this]; simp [Nat.shiftRight_eq_div_pow]

theorem or_add (a b k : Nat) (hb : b < 2 ^ k) : (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb]

theorem hi_lo_ok {a b : U64} {r : U128} (h : math.u256_math.hi_lo a b = ok r) :
    r.val = a.val * 2 ^ 64 + b.val := by
  simp only [math.u256_math.hi_lo, RES_eq, lift, bind_ok] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  have := (shl_ok hc).2
  simp at h; subst h
  simp only [UScalar.val_or, this]
  have ha := a.hBounds; have hb := b.hBounds
  simp at *
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), or_add _ _ _ (by simpa using hb)]; rfl

def dg (a : math.u256_math.U256Muldiv) (i : Nat) : Nat := (a.items.val.getD i 0#u64).val

theorem index_ok {a : Std.Array U64 4#usize} {i : Usize} {x : U64} (h : Array.index_usize a i = ok x) :
    i.val < 4 ∧ x.val = (a.val.getD i.val 0#u64).val := by
  simp only [Array.index_usize] at h
  split at h
  · simp at h
  · simp at h; subst h
    rename_i heq
    simp at heq
    have hl : (a.val).length = 4 := by simp
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp heq
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem?_getD, heq]; rfl

theorem update_ok {a a' : Std.Array U64 4#usize} {i : Usize} {x : U64} (h : Array.update a i x = ok a') :
    i.val < 4 ∧ ∀ k, (a'.val.getD k 0#u64).val = B030.upd (fun k => (a.val.getD k 0#u64).val) i.val x.val k := by
  simp only [Array.update] at h
  split at h
  · simp at h
  · simp at h; subst h
    rename_i heq
    simp at heq
    have hl : (a.val).length = 4 := by simp
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp heq
    refine ⟨by omega, ?_⟩
    intro k
    simp only [B030.upd, List.getD_eq_getElem?_getD]
    by_cases hk : k = i.val
    · subst hk; have : i.val < 4 := by omega
      simp [this]
    · simp [hk, Ne.symm hk]

theorem dg_lt (a : math.u256_math.U256Muldiv) (i : Nat) : dg a i < B030.B := by
  have := (a.items.val.getD i 0#u64).hBounds
  simpa [dg, B030.B] using this

theorem dg_ge (a : math.u256_math.U256Muldiv) (i : Nat) (h : 4 ≤ i) : dg a i = 0 := by
  have hl : a.items.val.length = 4 := by simp
  simp [dg, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : a.items.val.length ≤ i)]

theorem get_word_ok {a : math.u256_math.U256Muldiv} {i : Usize} {x : U64}
    (h : math.u256_math.U256Muldiv.get_word a i = ok x) : i.val < 4 ∧ x.val = dg a i.val :=
  index_ok h

theorem get_word_u128_ok {a : math.u256_math.U256Muldiv} {i : Usize} {x : U128}
    (h : math.u256_math.U256Muldiv.get_word_u128 a i = ok x) : i.val < 4 ∧ x.val = dg a i.val := by
  simp only [math.u256_math.U256Muldiv.get_word_u128] at h
  obtain ⟨y, hy, h⟩ := bind_eq_ok h
  simp at h; subst h
  have := index_ok hy
  refine ⟨this.1, ?_⟩
  simp [this.2, dg]

theorem update_word_ok {a a' : math.u256_math.U256Muldiv} {i : Usize} {x : U64}
    (h : math.u256_math.U256Muldiv.update_word a i x = ok a') :
    i.val < 4 ∧ dg a' = B030.upd (dg a) i.val x.val := by
  simp only [math.u256_math.U256Muldiv.update_word] at h
  obtain ⟨y, hy, h⟩ := bind_eq_ok h
  simp at h; subst h
  have := update_ok hy
  exact ⟨this.1, funext this.2⟩

open B030 in
theorem val_add (f : Nat → Nat) (a m k : Nat) : val f a (m + k) = val f a m + B ^ m * val f (a + m) k := by
  induction k with
  | zero => simp [val]
  | succ k ih =>
    rw [← Nat.add_assoc, val, val, ih, show a + (m + k) = a + m + k by omega]; ring

open B030 in
theorem val_congr (f g : Nat → Nat) (a m : Nat) (h : ∀ i, a ≤ i → i < a + m → f i = g i) :
    val f a m = val g a m := by
  induction m with
  | zero => simp [val]
  | succ m ih =>
    rw [val, val, ih (fun i h1 h2 => h i h1 (by omega)), h (a + m) (by omega) (by omega)]

open B030 in
theorem val_lt (f : Nat → Nat) (a m : Nat) (h : ∀ i, f i < B) : val f a m < B ^ m := by
  induction m with
  | zero => simp [val]
  | succ m ih =>
    rw [val, pow_succ]
    have := h (a + m)
    have : f (a + m) * B ^ m ≤ (B - 1) * B ^ m := Nat.mul_le_mul_right _ (by omega)
    have : (B - 1) * B ^ m + B ^ m = B ^ m * B := by
      rw [Nat.sub_mul, one_mul, Nat.mul_comm]; have : B ^ m ≤ B ^ m * B := Nat.le_mul_of_pos_right _ (by simp [B]); omega
    omega

open B030 in
theorem val_eq_zero (f : Nat → Nat) (a m : Nat) (h : val f a m = 0) : ∀ i, a ≤ i → i < a + m → f i = 0 := by
  induction m with
  | zero => intro i h1 h2; omega
  | succ m ih =>
    rw [val] at h
    intro i h1 h2
    have hB : 0 < B ^ m := by simp [B]
    by_cases hi : i = a + m
    · subst hi
      have : f (a + m) * B ^ m = 0 := by omega
      rcases Nat.mul_eq_zero.mp this with h3 | h3
      · exact h3
      · omega
    · exact ih (by omega) i h1 (by omega)

open B030 in
theorem val_upd (f : Nat → Nat) (a m j x : Nat) (hj : f j = 0) (h1 : a ≤ j) (h2 : j < a + m) :
    val (upd f j x) a m = val f a m + x * B ^ (j - a) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [val, val]
    by_cases hjm : j = a + m
    · subst hjm
      rw [val_congr (upd f (a + m) x) f a m (fun i _ h => by simp [upd]; omega)]
      simp [upd, hj, show a + m - a = m by omega]
    · rw [ih (by omega)]
      simp [upd, show a + m ≠ j from fun h => hjm h.symm]
      ring

theorem range_next (a b : Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨a, b⟩ = if h : a.val < b.val then
      ok (some a, ⟨UScalar.ofNatCore (a.val + 1) (by have := b.hBounds; omega), b⟩)
      else ok (none, ⟨a, b⟩) := by
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepUsize, core.iter.range.UScalarStep,
    liftFun2, bind_ok]
  by_cases h : a.val < b.val
  · have h1 : a.val < UScalar.max .Usize := by have := b.hBounds; scalar_tac
    split
    · simp [core.iter.range.UScalarStep.forward_checked, h, h1, bind_ok, core.clone.impls.CloneUsize.clone]
    · rename_i hc; exact absurd (decide_eq_true h) hc
  · split
    · rename_i hc; exact absurd (of_decide_eq_true hc) h
    · simp [h]

theorem refine_ok (d1 qhat rhat d1_2 cmp1 cmp2 r : U128)
    (h : math.u256_math.div_loop_loop0 d1 qhat rhat d1_2 cmp1 cmp2 = ok r) :
    B030.refine d1.val d1_2.val qhat.val rhat.val cmp1.val cmp2.val = some r.val := by
  induction hq : qhat.val using Nat.strong_induction_on generalizing qhat rhat cmp1 cmp2 with
  | _ N ih =>
  subst hq
  unfold math.u256_math.div_loop_loop0 at h
  rw [loop.eq_1] at h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  simp only [math.u256_math.div_loop_loop0.body] at hcf
  obtain ⟨i, hi, hcf⟩ := bind_eq_ok hcf
  have hi' := hi_ok hi
  rw [B030.refine]
  split at hcf
  · rename_i hc
    have hc' : qhat.val / B030.B % B030.B ≠ 0 := by
      simp [UScalar.eq_equiv] at hc; simp [B030.B]; have := qhat.hBounds; simp at this; omega
    rw [if_pos (Or.inl hc')]
    obtain ⟨qhat1, hq1, hcf⟩ := bind_eq_ok hcf
    have hq1' := sub_ok hq1
    obtain ⟨rhat1, hr1, hcf⟩ := bind_eq_ok hcf
    have hr1' := add_ok hr1
    obtain ⟨i1, hi1, hcf⟩ := bind_eq_ok hcf
    have hi1' := hi_ok hi1
    have hq0 : ¬ qhat.val = 0 := by simp at hq1'; omega
    have hM : ¬ (B030.M ≤ rhat.val + d1.val) := by
      have := rhat1.hBounds; simp [B030.M] at *; omega
    rw [if_neg hq0, if_neg hM]
    split at hcf
    · rename_i hc3
      have hc3' : (rhat.val + d1.val) / B030.B % B030.B ≠ 0 := by
        simp [UScalar.eq_equiv] at hc3; simp [B030.B]; have := rhat1.hBounds; simp at this; omega
      rw [if_pos hc3']
      simp at hcf; subst hcf; simp at h; subst h; simp at hq1' ⊢; omega
    · rename_i hc3
      have hc3' : ¬ (rhat.val + d1.val) / B030.B % B030.B ≠ 0 := by
        simp [UScalar.eq_equiv] at hc3; simp [B030.B]; have := rhat1.hBounds; simp at this; omega
      rw [if_neg hc3']
      obtain ⟨i2, hi2, hcf⟩ := bind_eq_ok hcf
      have hi2' := lo_ok hi2
      obtain ⟨i3, hi3, hcf⟩ := bind_eq_ok hcf
      have hi3' := lo_ok hi3
      obtain ⟨c11, hc11, hcf⟩ := bind_eq_ok hcf
      have hc11' := hi_lo_ok hc11
      obtain ⟨c21, hc21, hcf⟩ := bind_eq_ok hcf
      have hc21' := sub_ok hc21
      have hd : ¬ cmp2.val < d1_2.val := by omega
      rw [if_neg hd]
      simp at hcf; subst hcf
      simp at h
      have := ih qhat1.val (by simp at hq1'; omega) qhat1 rhat1 c11 c21
        (by unfold math.u256_math.div_loop_loop0; exact h) rfl
      rw [← this]
      congr 1
      · simp at hq1'; omega
      · omega
      · rw [hc11', hi2', hi3', hr1']; simp [B030.B]
      · omega
  · rename_i hc
    split at hcf
    · rename_i hc2
      have hc2' : cmp2.val > cmp1.val := by simpa using hc2
      rw [if_pos (Or.inr hc2')]
      obtain ⟨qhat1, hq1, hcf⟩ := bind_eq_ok hcf
      have hq1' := sub_ok hq1
      obtain ⟨rhat1, hr1, hcf⟩ := bind_eq_ok hcf
      have hr1' := add_ok hr1
      obtain ⟨i1, hi1, hcf⟩ := bind_eq_ok hcf
      have hi1' := hi_ok hi1
      have hq0 : ¬ qhat.val = 0 := by simp at hq1'; omega
      have hM : ¬ (B030.M ≤ rhat.val + d1.val) := by
        have := rhat1.hBounds; simp [B030.M] at *; omega
      rw [if_neg hq0, if_neg hM]
      split at hcf
      · rename_i hc3
        have hc3' : (rhat.val + d1.val) / B030.B % B030.B ≠ 0 := by
          simp [UScalar.eq_equiv] at hc3; simp [B030.B]; have := rhat1.hBounds; simp at this; omega
        rw [if_pos hc3']
        simp at hcf; subst hcf; simp at h; subst h; simp at hq1' ⊢; omega
      · rename_i hc3
        have hc3' : ¬ (rhat.val + d1.val) / B030.B % B030.B ≠ 0 := by
          simp [UScalar.eq_equiv] at hc3; simp [B030.B]; have := rhat1.hBounds; simp at this; omega
        rw [if_neg hc3']
        obtain ⟨i2, hi2, hcf⟩ := bind_eq_ok hcf
        have hi2' := lo_ok hi2
        obtain ⟨i3, hi3, hcf⟩ := bind_eq_ok hcf
        have hi3' := lo_ok hi3
        obtain ⟨c11, hc11, hcf⟩ := bind_eq_ok hcf
        have hc11' := hi_lo_ok hc11
        obtain ⟨c21, hc21, hcf⟩ := bind_eq_ok hcf
        have hc21' := sub_ok hc21
        have hd : ¬ cmp2.val < d1_2.val := by omega
        rw [if_neg hd]
        simp at hcf; subst hcf
        simp at h
        have := ih qhat1.val (by simp at hq1'; omega) qhat1 rhat1 c11 c21
          (by unfold math.u256_math.div_loop_loop0; exact h) rfl
        rw [← this]
        congr 1
        · simp at hq1'; omega
        · omega
        · rw [hc11', hi2', hi3', hr1']; simp [B030.B]
        · omega
    · rename_i hc2
      have hc' : ¬ (qhat.val / B030.B % B030.B ≠ 0 ∨ cmp2.val > cmp1.val) := by
        simp [UScalar.eq_equiv] at hc hc2; simp [B030.B]; have := qhat.hBounds; simp at this; omega
      rw [if_neg hc']
      simp at hcf; subst hcf; simp at h; subst h; rfl

theorem wsub128 (x y : U128) : (core.num.U128.wrapping_sub x y).val = B030.wsub x.val y.val := by
  rw [core.num.U128.wrapping_sub_val_eq]
  have := y.hBounds
  simp [B030.wsub, B030.M, U128.size_def, U128.numBits_def] at *
  congr 1; omega

theorem wsub64 (x y : U64) : (core.num.U64.wrapping_sub x y).val = (x.val + B030.B - y.val) % B030.B := by
  rw [core.num.U64.wrapping_sub_val_eq]
  have := y.hBounds
  simp [B030.B, U64.size_def, U64.numBits_def] at *
  congr 1; omega

theorem mulsub_ok (index : Usize) (v : math.u256_math.U256Muldiv) (qhat : U128) (i e : Usize)
    (u : math.u256_math.U256Muldiv) (k : U128) (u' : math.u256_math.U256Muldiv) (k' : U128)
    (h : math.u256_math.div_loop_loop1 ⟨i, e⟩ index u v qhat k = ok (u', k')) :
    B030.mulsub index.val e.val (dg v) qhat.val i.val (dg u) k.val = some (dg u', k'.val) := by
  induction hm : e.val - i.val generalizing i u k with
  | zero =>
    unfold math.u256_math.div_loop_loop1 at h
    rw [loop.eq_1] at h
    simp only [math.u256_math.div_loop_loop1.body] at h
    rw [range_next, dif_neg (by omega)] at h
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    rw [B030.mulsub, if_neg (by omega)]
  | succ m ih =>
    unfold math.u256_math.div_loop_loop1 at h
    rw [loop.eq_1] at h
    simp only [math.u256_math.div_loop_loop1.body] at h
    rw [range_next, dif_pos (by omega)] at h
    try simp only [bind_ok] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, hcf⟩ := bind_eq_ok hcf
    have hi1' := get_word_u128_ok hi1
    obtain ⟨p, hp, hcf⟩ := bind_eq_ok hcf
    have hp' := mul_ok hp
    obtain ⟨i2, hi2, hcf⟩ := bind_eq_ok hcf
    have hi2' := add_ok hi2
    obtain ⟨i3, hi3, hcf⟩ := bind_eq_ok hcf
    have hi3' := get_word_u128_ok hi3
    obtain ⟨i4, hi4, hcf⟩ := bind_eq_ok hcf
    have hi4' := lift_ok hi4
    obtain ⟨i5, hi5, hcf⟩ := bind_eq_ok hcf
    have hi5' := lo_u128_ok hi5
    obtain ⟨t, ht, hcf⟩ := bind_eq_ok hcf
    have ht' := lift_ok ht
    obtain ⟨i6, hi6, hcf⟩ := bind_eq_ok hcf
    have hi6' := lo_ok hi6
    obtain ⟨u1, hu1, hcf⟩ := bind_eq_ok hcf
    have hu1' := update_word_ok hu1
    obtain ⟨i7, hi7, hcf⟩ := bind_eq_ok hcf
    have hi7' := (shr_ok hi7).2
    obtain ⟨i8, hi8, hcf⟩ := bind_eq_ok hcf
    have hi8' := lift_ok hi8
    obtain ⟨i9, hi9, hcf⟩ := bind_eq_ok hcf
    have hi9' := (shr_ok hi9).2
    obtain ⟨i10, hi10, hcf⟩ := bind_eq_ok hcf
    have hi10' := lift_ok hi10
    obtain ⟨i11, hi11, hcf⟩ := bind_eq_ok hcf
    have hi11' := lift_ok hi11
    obtain ⟨k1, hk1, hcf⟩ := bind_eq_ok hcf
    have hk1' := lift_ok hk1
    simp at hcf; subst hcf
    simp at h
    have := ih _ u1 k1 (by unfold math.u256_math.div_loop_loop1; exact h) (by simp; omega)
    rw [B030.mulsub, if_pos (by omega)]
    have hM : ¬ B030.M ≤ qhat.val * dg v i.val := by
      rw [← hi1'.2, ← hp']; have := p.hBounds; simp [B030.M] at *; omega
    have h4 : ¬ 4 ≤ index.val + i.val := by rw [← hi2']; exact Nat.not_le.mpr hu1'.1
    simp only []
    rw [if_neg hM, if_neg h4]
    have hB : (2:Nat) ^ 64 = B030.B := rfl
    have ht2 : t.val = B030.wsub (B030.wsub (dg u (index.val + i.val)) k.val) (qhat.val * dg v i.val % B030.B) := by
      rw [ht', wsub128, hi4', wsub128, hi5', hi3'.2, hi2', hp', hi1'.2, hB]
    have hk2 : k1.val = ((qhat.val * dg v i.val) / B030.B % B030.B + B030.B - t.val / B030.B % B030.B) % B030.B := by
      rw [hk1', UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by simp), hi11', wsub64, hi8', hi10',
        UScalar.cast_val_eq, UScalar.cast_val_eq, hi7', hi9', RES_eq]
      simp only [Nat.shiftRight_eq_div_pow, ← hp', ← hi1'.2]
      rfl
    rw [← ht2, ← hk2]
    have hu2 : B030.upd (dg u) (index.val + i.val) (t.val % B030.B) = dg u1 := by
      rw [hu1'.2, hi6', hi2']; rfl
    rw [hu2]
    convert this using 2
    simp

theorem wadd128 (x y : U128) : (core.num.U128.wrapping_add x y).val = (x.val + y.val) % B030.M := by
  rw [core.num.U128.wrapping_add_val_eq]
  simp [B030.M, U128.size_def, U128.numBits_def]

theorem addback_ok (index : Usize) (v : math.u256_math.U256Muldiv) (i e : Usize)
    (u : math.u256_math.U256Muldiv) (k t : U128) (u' : math.u256_math.U256Muldiv) (k' : U128)
    (h : math.u256_math.div_loop_loop2 ⟨i, e⟩ index u v k t = ok (u', k')) :
    B030.addback index.val e.val (dg v) i.val (dg u) k.val = some (dg u', k'.val) := by
  induction hm : e.val - i.val generalizing i u k t with
  | zero =>
    unfold math.u256_math.div_loop_loop2 at h
    rw [loop.eq_1] at h
    simp only [math.u256_math.div_loop_loop2.body] at h
    rw [range_next, dif_neg (by omega)] at h
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    rw [B030.addback, if_neg (by omega)]
  | succ m ih =>
    unfold math.u256_math.div_loop_loop2 at h
    rw [loop.eq_1] at h
    simp only [math.u256_math.div_loop_loop2.body] at h
    rw [range_next, dif_pos (by omega)] at h
    try simp only [bind_ok] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, hcf⟩ := bind_eq_ok hcf
    have hi1' := add_ok hi1
    obtain ⟨i2, hi2, hcf⟩ := bind_eq_ok hcf
    have hi2' := get_word_u128_ok hi2
    obtain ⟨i3, hi3, hcf⟩ := bind_eq_ok hcf
    have hi3' := get_word_u128_ok hi3
    obtain ⟨i4, hi4, hcf⟩ := bind_eq_ok hcf
    have hi4' := lift_ok hi4
    obtain ⟨t1, ht1, hcf⟩ := bind_eq_ok hcf
    have ht1' := lift_ok ht1
    obtain ⟨i5, hi5, hcf⟩ := bind_eq_ok hcf
    have hi5' := lo_ok hi5
    obtain ⟨u1, hu1, hcf⟩ := bind_eq_ok hcf
    have hu1' := update_word_ok hu1
    obtain ⟨k1, hk1, hcf⟩ := bind_eq_ok hcf
    have hk1' := (shr_ok hk1).2
    simp at hcf; subst hcf
    simp at h
    have := ih _ u1 k1 t1 (by unfold math.u256_math.div_loop_loop2; exact h) (by simp; omega)
    rw [B030.addback, if_pos (by omega)]
    have h4 : ¬ 4 ≤ index.val + i.val := by rw [← hi1']; exact Nat.not_le.mpr hu1'.1
    rw [if_neg h4]
    simp only []
    have hB : (2:Nat) ^ 64 = B030.B := rfl
    have ht2 : t1.val = (dg u (index.val + i.val) + dg v i.val + k.val) % B030.M := by
      rw [ht1', wadd128, hi4', wadd128, hi2'.2, hi3'.2, hi1', Nat.mod_add_mod]
    have hk2 : k1.val = t1.val / B030.B := by
      rw [hk1', RES_eq]; simp [Nat.shiftRight_eq_div_pow, B030.B]
    rw [← ht2]
    have hu2 : B030.upd (dg u) (index.val + i.val) (t1.val % B030.B) = dg u1 := by
      rw [hu1'.2, hi5', hi1']; rfl
    rw [hu2, ← hk2]
    convert this using 2
    simp

theorem NUM_eq : math.u256_math.NUM_WORDS = 4#usize := by
  unfold math.u256_math.NUM_WORDS; rfl

theorem div_loop_ok (j n : Usize) (u : math.u256_math.U256Muldiv) (c : U64)
    (v q : math.u256_math.U256Muldiv) (q' u' : math.u256_math.U256Muldiv) (c' : U64)
    (h : math.u256_math.div_loop j n u c v q = ok ((q', u'), c')) :
    ∃ qd, B030.step j.val n.val (dg u) c.val (dg v) = some (dg u', c'.val, qd) ∧ qd < B030.B ∧
      j.val < 4 ∧ dg q' = B030.upd (dg q) j.val qd := by
  unfold math.u256_math.div_loop at h
  rw [NUM_eq] at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  have hi' := add_ok hi
  by_cases hc : i = 4#usize
  · have hc' : j.val + n.val = 4 := by rw [← hi', hc]; rfl
    simp only [hc, ↓reduceIte] at h
    try simp only [bind_ok] at h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    have hi1' := sub_ok hi1
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    have hi2' := get_word_ok hi2
    obtain ⟨d0, hd0, h⟩ := bind_eq_ok h
    have hd0' := hi_lo_ok hd0
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    have hi3' := sub_ok hi3
    obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
    have hd1' := get_word_u128_ok hd1
    obtain ⟨qhat, hqhat, h⟩ := bind_eq_ok h
    have hqhat' := div_ok hqhat
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    have hi4' := mul_ok hi4
    obtain ⟨rhat, hrhat, h⟩ := bind_eq_ok h
    have hrhat' := sub_ok hrhat
    obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
    have hi5' := sub_ok hi5
    obtain ⟨d0_2, hd0_2, h⟩ := bind_eq_ok h
    have hd0_2' := get_word_ok hd0_2
    obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
    have hi6' := sub_ok hi6
    obtain ⟨d1_2, hd1_2, h⟩ := bind_eq_ok h
    have hd1_2' := get_word_u128_ok hd1_2
    obtain ⟨i7, hi7, h⟩ := bind_eq_ok h
    have hi7' := lo_ok hi7
    obtain ⟨cmp1, hcmp1, h⟩ := bind_eq_ok h
    have hcmp1' := hi_lo_ok hcmp1
    obtain ⟨cmp2, hcmp2, h⟩ := bind_eq_ok h
    have hcmp2' := lift_ok hcmp2
    obtain ⟨qhat1, hqhat1, h⟩ := bind_eq_ok h
    have hqhat1' := refine_ok _ _ _ _ _ _ _ hqhat1
    obtain ⟨⟨dv1, k⟩, hml, h⟩ := bind_eq_ok h
    have hml' := mulsub_ok _ _ _ _ _ _ _ _ _ hml
    try simp only [bind_ok] at h
    obtain ⟨t, ht, h⟩ := bind_eq_ok h
    have ht' := lift_ok ht
    obtain ⟨⟨dv2, cs1⟩, hd2, h⟩ := bind_eq_ok h
    obtain ⟨cs2, hcs2, hd2⟩ := bind_eq_ok hd2
    have hcs2' := lo_ok hcs2
    simp at hd2
    have hB : (2:Nat) ^ 64 = B030.B := rfl
    have hD1 : d1.val = dg v (n.val - 1) := by rw [hd1'.2]; congr 1; simp at hi3'; omega
    have hD12 : d1_2.val = dg v (n.val - 2) := by rw [hd1_2'.2]; congr 1; simp at hi6'; omega
    have hU1 : i2.val = dg u (j.val + n.val - 1) := by rw [hi2'.2]; congr 1; simp at hi1'; omega
    have hU2 : d0_2.val = dg u (j.val + n.val - 2) := by rw [hd0_2'.2]; congr 1; simp at hi5'; omega
    have hQ : qhat.val = (c.val * B030.B + dg u (j.val + n.val - 1)) / dg v (n.val - 1) := by
      rw [hqhat'.1, hd0', hD1, hU1, hB]
    have hR : rhat.val = (c.val * B030.B + dg u (j.val + n.val - 1)) - dg v (n.val - 1) *
        ((c.val * B030.B + dg u (j.val + n.val - 1)) / dg v (n.val - 1)) := by
      rw [← hQ, ← hD1, ← hi4', ← hU1, ← hB, ← hd0']; omega
    have hC1 : cmp1.val = rhat.val % B030.B * B030.B + dg u (j.val + n.val - 2) := by
      rw [hcmp1', hi7', hU2, hB]
    have hC2 : cmp2.val = qhat.val * dg v (n.val - 2) % B030.M := by
      rw [hcmp2', core.num.U128.wrapping_mul_val_eq, hD12]; simp [B030.M, U128.size_def, U128.numBits_def]
    rw [hD1, hD12, hC1, hC2, hR, hQ] at hqhat1'
    simp at hml'
    have hT : t.val = B030.wsub c.val k.val := by
      rw [ht', wsub128, UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by simp)]
    rw [hc'] at hqhat1'
    have hd1nz : dg v (n.val - 1) ≠ 0 := by rw [← hD1]; exact hqhat'.2
    unfold B030.step
    simp only [hc', ↓reduceIte, hqhat1', hml', lt_self_iff_false, hd1nz]
    obtain ⟨rfl, rfl⟩ := hd2
    try simp only [] at h
    split at h
    · rename_i hk
      obtain ⟨qhat2, hq2, h⟩ := bind_eq_ok h
      obtain ⟨⟨dv3, k1⟩, hab, h⟩ := bind_eq_ok h
      obtain ⟨i8, hi8, h⟩ := bind_eq_ok h
      obtain ⟨i9, hi9, h⟩ := bind_eq_ok h
      have := (get_word_u128_ok hi9).1; have := add_ok hi8; omega
    · rename_i hk
      have hk' : ¬ k.val > c.val := by
        simpa [UScalar.cast_val_mod_pow_greater_numBits_eq] using hk
      obtain ⟨i8, hi8, h⟩ := bind_eq_ok h
      obtain ⟨q1, hq1, h⟩ := bind_eq_ok h
      simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨qhat1.val % B030.B, ?_, Nat.mod_lt _ (by simp [B030.B]), (update_word_ok hq1).1, ?_⟩
      · simp only [hk', ↓reduceIte]; rw [hcs2', hT, hB]
      · rw [(update_word_ok hq1).2, lo_ok hi8, hB]
  · have hc' : ¬ j.val + n.val = 4 := by
      rw [← hi']; intro h0; apply hc; apply UScalar.eq_imp; rw [h0]; rfl
    simp only [hc, ↓reduceIte] at h
    obtain ⟨dh, hdh, h⟩ := bind_eq_ok h
    have hdh' := get_word_ok hdh
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    have hi1' := sub_ok hi1
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    have hi2' := get_word_ok hi2
    obtain ⟨d0, hd0, h⟩ := bind_eq_ok h
    have hd0' := hi_lo_ok hd0
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    have hi3' := sub_ok hi3
    obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
    have hd1' := get_word_u128_ok hd1
    obtain ⟨qhat, hqhat, h⟩ := bind_eq_ok h
    have hqhat' := div_ok hqhat
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    have hi4' := mul_ok hi4
    obtain ⟨rhat, hrhat, h⟩ := bind_eq_ok h
    have hrhat' := sub_ok hrhat
    obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
    have hi5' := sub_ok hi5
    obtain ⟨d0_2, hd0_2, h⟩ := bind_eq_ok h
    have hd0_2' := get_word_ok hd0_2
    obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
    have hi6' := sub_ok hi6
    obtain ⟨d1_2, hd1_2, h⟩ := bind_eq_ok h
    have hd1_2' := get_word_u128_ok hd1_2
    obtain ⟨i7, hi7, h⟩ := bind_eq_ok h
    have hi7' := lo_ok hi7
    obtain ⟨cmp1, hcmp1, h⟩ := bind_eq_ok h
    have hcmp1' := hi_lo_ok hcmp1
    obtain ⟨cmp2, hcmp2, h⟩ := bind_eq_ok h
    have hcmp2' := lift_ok hcmp2
    obtain ⟨qhat1, hqhat1, h⟩ := bind_eq_ok h
    have hqhat1' := refine_ok _ _ _ _ _ _ _ hqhat1
    obtain ⟨⟨dv1, k⟩, hml, h⟩ := bind_eq_ok h
    have hml' := mulsub_ok _ _ _ _ _ _ _ _ _ hml
    obtain ⟨dhd, hdhd, h⟩ := bind_eq_ok h
    obtain ⟨i8, hi8, hdhd⟩ := bind_eq_ok hdhd
    have hi8' := add_ok hi8
    have hdhd' := get_word_u128_ok hdhd
    obtain ⟨t, ht, h⟩ := bind_eq_ok h
    have ht' := lift_ok ht
    obtain ⟨⟨dv2, cs1⟩, hd2, h⟩ := bind_eq_ok h
    obtain ⟨i8b, hi8b, hd2⟩ := bind_eq_ok hd2
    have hi8'' := add_ok hi8b
    obtain ⟨i9, hi9, hd2⟩ := bind_eq_ok hd2
    have hi9' := lo_ok hi9
    obtain ⟨dv3, hdv3, hd2⟩ := bind_eq_ok hd2
    have hdv3' := update_word_ok hdv3
    simp at hd2
    obtain ⟨rfl, rfl⟩ := hd2
    have hB : (2:Nat) ^ 64 = B030.B := rfl
    have hD1 : d1.val = dg v (n.val - 1) := by rw [hd1'.2]; congr 1; simp at hi3'; omega
    have hD12 : d1_2.val = dg v (n.val - 2) := by rw [hd1_2'.2]; congr 1; simp at hi6'; omega
    have hU0 : dh.val = dg u (j.val + n.val) := by rw [hdh'.2, hi']
    have hU1 : i2.val = dg u (j.val + n.val - 1) := by rw [hi2'.2]; congr 1; simp at hi1'; omega
    have hU2 : d0_2.val = dg u (j.val + n.val - 2) := by rw [hd0_2'.2]; congr 1; simp at hi5'; omega
    have hQ : qhat.val = (dg u (j.val + n.val) * B030.B + dg u (j.val + n.val - 1)) / dg v (n.val - 1) := by
      rw [hqhat'.1, hd0', hD1, hU1, hB, hU0]
    have hR : rhat.val = (dg u (j.val + n.val) * B030.B + dg u (j.val + n.val - 1)) - dg v (n.val - 1) *
        ((dg u (j.val + n.val) * B030.B + dg u (j.val + n.val - 1)) / dg v (n.val - 1)) := by
      rw [← hQ, ← hD1, ← hi4', ← hU1, ← hU0, ← hB, ← hd0']; omega
    have hC1 : cmp1.val = rhat.val % B030.B * B030.B + dg u (j.val + n.val - 2) := by
      rw [hcmp1', hi7', hU2, hB]
    have hC2 : cmp2.val = qhat.val * dg v (n.val - 2) % B030.M := by
      rw [hcmp2', core.num.U128.wrapping_mul_val_eq, hD12]; simp [B030.M, U128.size_def, U128.numBits_def]
    rw [hD1, hD12, hC1, hC2, hR, hQ] at hqhat1'
    simp at hml'
    have hDH : dhd.val = dg dv1 (j.val + n.val) := by rw [hdhd'.2, hi8']
    have hT : t.val = B030.wsub (dg dv1 (j.val + n.val)) k.val := by
      rw [ht', wsub128, hDH]
    have hdv3'' : dg dv3 = B030.upd (dg dv1) (j.val + n.val) (B030.wsub (dg dv1 (j.val + n.val)) k.val % B030.B) := by
      rw [hdv3'.2, hi9', hT, hi8'', hB]
    have hd1nz : dg v (n.val - 1) ≠ 0 := by rw [← hD1]; exact hqhat'.2
    have h4 : ¬ 4 < j.val + n.val := by rw [← hi']; have := hdh'.1; omega
    unfold B030.step
    simp only [hc', ↓reduceIte, hqhat1', hml', h4, hd1nz]
    try simp only [] at h
    split at h
    · rename_i hk
      have hk' : k.val > dg dv1 (j.val + n.val) := by rw [← hDH]; simpa using hk
      obtain ⟨qhat2, hq2, h⟩ := bind_eq_ok h
      have hq2' := sub_ok hq2
      obtain ⟨⟨dv4, k1⟩, hab, h⟩ := bind_eq_ok h
      have hab' := addback_ok _ _ _ _ _ _ _ _ _ hab
      simp at hab'
      obtain ⟨i10, hi10, h⟩ := bind_eq_ok h
      obtain ⟨i11, hi11, h⟩ := bind_eq_ok h
      obtain ⟨i12, hi12, h⟩ := bind_eq_ok h
      obtain ⟨i13, hi13, h⟩ := bind_eq_ok h
      obtain ⟨⟨dv5, cs3⟩, hd5, h⟩ := bind_eq_ok h
      obtain ⟨i14, hi14, hd5⟩ := bind_eq_ok hd5
      have hi14' := get_word_u128_ok hi14
      obtain ⟨i15, hi15, hd5⟩ := bind_eq_ok hd5
      have hi15' := lift_ok hi15
      obtain ⟨i16, hi16, hd5⟩ := bind_eq_ok hd5
      have hi16' := lo_ok hi16
      obtain ⟨dv6, hdv6, hd5⟩ := bind_eq_ok hd5
      have hdv6' := update_word_ok hdv6
      simp at hd5
      obtain ⟨rfl, rfl⟩ := hd5
      try simp only [] at h
      obtain ⟨i17, hi17, h⟩ := bind_eq_ok h
      have hi17' := lo_ok hi17
      obtain ⟨q1, hq1, h⟩ := bind_eq_ok h
      simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
      have hq0 : ¬ qhat1.val = 0 := by simp at hq2'; omega
      refine ⟨(qhat1.val - 1) % B030.B, ?_, Nat.mod_lt _ (by simp [B030.B]), (update_word_ok hq1).1, ?_⟩
      · simp only [hk', ↓reduceIte, hq0]
        rw [← hdv3'', hab']
        simp only [hc', ↓reduceIte]
        rw [hdv6'.2, hi16', hi15', wadd128, hi14'.2, add_ok hi10, hB]
      · rw [(update_word_ok hq1).2, hi17', hB]; simp at hq2'; congr 2; omega
    · rename_i hk
      have hk' : ¬ k.val > dg dv1 (j.val + n.val) := by rw [← hDH]; simpa using hk
      obtain ⟨i10, hi10, h⟩ := bind_eq_ok h
      obtain ⟨q1, hq1, h⟩ := bind_eq_ok h
      simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨qhat1.val % B030.B, ?_, Nat.mod_lt _ (by simp [B030.B]), (update_word_ok hq1).1, ?_⟩
      · simp only [hk', ↓reduceIte]; rw [hdv3'']
      · rw [(update_word_ok hq1).2, lo_ok hi10, hB]

/-- The dividend digits with the carry word on top (position 4). -/
def ext (f : Nat → Nat) (c : Nat) (i : Nat) : Nat := if i < 4 then f i else if i = 4 then c else 0

/-- The full value of the dividend digits plus the carry word. -/
def Tot (f : Nat → Nat) (c : Nat) : Nat := B030.val f 0 4 + c * B030.B ^ 4

theorem tot_ext (f : Nat → Nat) (c : Nat) : B030.val (ext f c) 0 5 = Tot f c := by
  rw [show (5 : Nat) = 4 + 1 from rfl, B030.val, Tot,
    val_congr (ext f c) f 0 4 (fun i _ h => by simp [ext]; omega)]
  simp [ext]

theorem tot_split (f : Nat → Nat) (c j n : Nat) (hjn : j + n ≤ 4) :
    Tot f c = B030.val f 0 j + B030.B ^ j * (B030.window j n f c +
      B030.B ^ (n + 1) * B030.val (ext f c) (j + n + 1) (4 - (j + n))) := by
  rw [← tot_ext, show (5 : Nat) = j + ((n + 1) + (4 - (j + n))) by omega, val_add, val_add]
  rw [val_congr (ext f c) f 0 j (fun i _ h => by simp [ext]; omega)]
  rw [show 0 + j = j by omega, show j + (n + 1) = j + n + 1 by omega]
  congr 3
  rw [B030.val, B030.window, val_congr (ext f c) f j n (fun i _ h => by simp [ext]; omega)]
  congr 2
  by_cases h4 : j + n = 4
  · simp [ext, h4]
  · simp [ext, h4]; omega

/-- The invariant of the outer loop with `t` steps left: digits and quotient account for the
normalized dividend, the dividend part is below `V' * B^t`, and quotient words below `t` are still 0. -/
def Inv (Vn Un t : Nat) (u : math.u256_math.U256Muldiv) (c : Nat) (q : math.u256_math.U256Muldiv) : Prop :=
  Tot (dg u) c + Vn * B030.val (dg q) 0 4 = Un ∧ Tot (dg u) c < Vn * B030.B ^ t ∧
    ∀ k, k < t → dg q k = 0

theorem dg_ltB (a : math.u256_math.U256Muldiv) : ∀ i, dg a i < B030.B := dg_lt a

theorem B_pos : 0 < B030.B := by simp [B030.B]

theorem val_pos_of_top (f : Nat → Nat) (n : Nat) (hn : 1 ≤ n) (ht : 0 < f (n - 1)) : 0 < B030.val f 0 n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [B030.val, Nat.zero_add]
  simp at ht
  have : 0 < f m * B030.B ^ m := Nat.mul_pos ht (pow_pos B_pos _)
  omega

theorem step_inv (j n : Usize) (u : math.u256_math.U256Muldiv) (c : U64)
    (v q : math.u256_math.U256Muldiv) (q' u' : math.u256_math.U256Muldiv) (c' : U64)
    (h : math.u256_math.div_loop j n u c v q = ok ((q', u'), c'))
    (Vn Un : Nat) (hn : 2 ≤ n.val) (hjn : j.val + n.val ≤ 4)
    (hnorm : 2 ^ 63 ≤ dg v (n.val - 1)) (hVn : Vn = B030.val (dg v) 0 n.val)
    (inv : Inv Vn Un (j.val + 1) u c.val q) : Inv Vn Un j.val u' c'.val q' := by
  obtain ⟨qd, hs, hqd, hj4, hq'⟩ := div_loop_ok _ _ _ _ _ _ _ _ _ h
  obtain ⟨i1, i2, i3⟩ := inv
  have hVpos : 0 < Vn := by rw [hVn]; exact val_pos_of_top _ _ (by omega) (by omega)
  have hVlt : Vn < B030.B ^ n.val := by rw [hVn]; exact val_lt _ _ _ (dg_ltB v)
  have hsp := tot_split (dg u) c.val j.val n.val hjn
  set W := B030.window j.val n.val (dg u) c.val with hW
  set L := B030.val (dg u) 0 j.val with hL
  set R := B030.val (ext (dg u) c.val) (j.val + n.val + 1) (4 - (j.val + n.val)) with hR
  have hBj : 0 < B030.B ^ j.val := pow_pos B_pos _
  have hpow : B030.B ^ (j.val + 1) = B030.B ^ j.val * B030.B := pow_succ _ _
  have hpow2 : B030.B ^ (n.val + (j.val + 1)) = B030.B ^ j.val * B030.B ^ (n.val + 1) := by
    rw [← pow_add]; congr 1; omega
  have hR0 : R = 0 := by
    by_contra hR0
    have h1 : B030.B ^ j.val * B030.B ^ (n.val + 1) ≤ B030.B ^ j.val * (B030.B ^ (n.val + 1) * R) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
    have h2 : Vn * B030.B ^ (j.val + 1) < B030.B ^ n.val * B030.B ^ (j.val + 1) :=
      Nat.mul_lt_mul_of_pos_right hVlt (pow_pos B_pos _)
    rw [← pow_add, hpow2] at h2
    have h3 : B030.B ^ j.val * (B030.B ^ (n.val + 1) * R) ≤ Tot (dg u) c.val := by
      rw [hsp, Nat.mul_add]; omega
    omega
  have hwin : W < Vn * B030.B := by
    have h1 : B030.B ^ j.val * W ≤ Tot (dg u) c.val := by rw [hsp, Nat.mul_add]; omega
    rw [hpow] at i2
    have : B030.B ^ j.val * W < B030.B ^ j.val * (Vn * B030.B) := by
      rw [show B030.B ^ j.val * (Vn * B030.B) = Vn * (B030.B ^ j.val * B030.B) by ring]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hc := c.hBounds
  have hstep := B030.step_correct j.val n.val (dg u) c.val (dg v) hn hjn (dg_ltB u)
    (by simpa [B030.B] using hc) (dg_ltB v) hnorm (by rw [← hVn]; exact hwin) (dg u') c'.val qd hs
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hstep
  rw [← hVn] at s1 s2
  have hsp' := tot_split (dg u') c'.val j.val n.val hjn
  have hL' : B030.val (dg u') 0 j.val = L :=
    val_congr _ _ _ _ (fun i _ h => s3 i (Or.inl (by omega)))
  have hR' : B030.val (ext (dg u') c'.val) (j.val + n.val + 1) (4 - (j.val + n.val)) = R := by
    apply val_congr
    intro i h1 h2
    simp only [ext]
    by_cases hi4 : i < 4
    · simp [hi4, s3 i (Or.inr (by omega))]
    · by_cases hi5 : i = 4
      · simp [hi4, hi5]; exact s4 (by omega)
      · simp [hi4, hi5]
  rw [hL', hR', hR0, s2, ← hW] at hsp'
  rw [hR0] at hsp
  have hQ' : B030.val (dg q') 0 4 = B030.val (dg q) 0 4 + qd * B030.B ^ j.val := by
    rw [hq', val_upd _ _ _ _ _ (i3 j.val (by omega)) (by omega) (by omega)]; simp
  have hWd := Nat.div_add_mod W Vn
  rw [← s1] at hWd
  refine ⟨?_, ?_, ?_⟩
  · rw [hQ', hsp', ← i1, hsp]
    generalize W % Vn = r at hWd
    rw [← hWd]; ring
  · rw [hsp']
    have hm : W % Vn < Vn := Nat.mod_lt _ hVpos
    have hLlt : L < B030.B ^ j.val := val_lt _ _ _ (dg_ltB u)
    have : B030.B ^ j.val * (W % Vn + 1) ≤ B030.B ^ j.val * Vn := Nat.mul_le_mul_left _ hm
    rw [Nat.mul_add] at this
    simp at this ⊢
    rw [Nat.mul_comm Vn]; omega
  · intro k hk
    rw [hq']; simp [B030.upd, show k ≠ j.val by omega]; exact i3 k (by omega)

theorem rev_next (a b : Usize) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) ⟨⟨a, b⟩⟩ =
      if h : a.val < b.val then
      ok (some (UScalar.ofNatCore (b.val - 1) (by have := b.hBounds; omega)),
        ⟨⟨a, UScalar.ofNatCore (b.val - 1) (by have := b.hBounds; omega)⟩⟩)
      else ok (none, ⟨⟨a, b⟩⟩) := by
  simp only [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.StepUsize, core.iter.range.UScalarStep, liftFun2, bind_ok]
  by_cases h : a.val < b.val
  · have h1 : (1 : Nat) ≤ b.val := by omega
    split
    · simp [core.iter.range.UScalarStep.backward_checked, h, h1, bind_ok]
    · rename_i hc; exact absurd (decide_eq_true h) hc
  · split
    · rename_i hc; exact absurd (of_decide_eq_true hc) h
    · simp [h]

theorem loop1_inv (e : Usize) (v u q : math.u256_math.U256Muldiv) (n : Usize) (c : U64)
    (u' q' : math.u256_math.U256Muldiv)
    (h : math.u256_math.U256Muldiv.div_loop1 ⟨⟨0#usize, e⟩⟩ v u q n c = ok (u', q'))
    (Vn Un : Nat) (hn : 2 ≤ n.val) (hen : e.val + n.val ≤ 5)
    (hnorm : 2 ^ 63 ≤ dg v (n.val - 1)) (hVn : Vn = B030.val (dg v) 0 n.val)
    (inv : Inv Vn Un e.val u c.val q) : ∃ c' : Nat, Inv Vn Un 0 u' c' q' := by
  induction hm : e.val generalizing e u q c with
  | zero =>
    unfold math.u256_math.U256Muldiv.div_loop1 at h
    rw [loop.eq_1] at h
    simp only [math.u256_math.U256Muldiv.div_loop1.body] at h
    rw [rev_next, dif_neg (by simp; omega)] at h
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨c.val, hm ▸ inv⟩
  | succ m ih =>
    unfold math.u256_math.U256Muldiv.div_loop1 at h
    rw [loop.eq_1] at h
    simp only [math.u256_math.U256Muldiv.div_loop1.body] at h
    rw [rev_next, dif_pos (by simp; omega)] at h
    simp only [bind_ok] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    obtain ⟨⟨⟨q1, u1⟩, c1⟩, hdl, hcf⟩ := bind_eq_ok hcf
    simp at hcf; subst hcf
    simp at h
    have hj : (UScalar.ofNatCore (e.val - 1) (by have := e.hBounds; omega) : Usize).val = m := by
      simp; omega
    have := step_inv _ _ _ _ _ _ _ _ _ hdl Vn Un hn (by rw [hj]; omega) hnorm hVn
      (by rw [hj, ← hm]; exact inv)
    exact ih _ u1 q1 c1 (by unfold math.u256_math.U256Muldiv.div_loop1; exact h) (by rw [hj]; omega)
      this hj

/-- `r` is the number of significant words of `a`. -/
def NW (a : math.u256_math.U256Muldiv) (r : Nat) : Prop :=
  r ≤ 4 ∧ (∀ i, r ≤ i → dg a i = 0) ∧ (0 < r → dg a (r - 1) ≠ 0)

theorem nw_loop (a : math.u256_math.U256Muldiv) (e : Usize) (r : Usize)
    (h : math.u256_math.U256Muldiv.num_words_loop ⟨⟨0#usize, e⟩⟩ a.items = ok r)
    (he : e.val ≤ 4) (hz : ∀ i, e.val ≤ i → dg a i = 0) : NW a r.val := by
  induction hm : e.val generalizing e with
  | zero =>
    unfold math.u256_math.U256Muldiv.num_words_loop at h
    rw [loop.eq_1] at h
    simp only [math.u256_math.U256Muldiv.num_words_loop.body] at h
    rw [rev_next, dif_neg (by simp; omega)] at h
    simp at h; subst h
    refine ⟨by simp, fun i _ => hz i (by omega), by simp⟩
  | succ m ih =>
    unfold math.u256_math.U256Muldiv.num_words_loop at h
    rw [loop.eq_1] at h
    simp only [math.u256_math.U256Muldiv.num_words_loop.body] at h
    rw [rev_next, dif_pos (by simp; omega)] at h
    simp only [bind_ok] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, hcf⟩ := bind_eq_ok hcf
    have hi1' := index_ok hi1
    have hj : (UScalar.ofNatCore (e.val - 1) (by have := e.hBounds; omega) : Usize).val = m := by
      simp; omega
    rw [hj] at hi1'
    split at hcf
    · rename_i hc
      obtain ⟨i2, hi2, hcf⟩ := bind_eq_ok hcf
      have hi2' := add_ok hi2
      simp at hcf; subst hcf; dsimp only at h; simp at h; subst h
      rw [hj] at hi2'; simp at hi2'
      have hnz : i1.val ≠ 0 := by simpa using hc
      refine ⟨by omega, fun i hi => hz i (by omega), fun _ => ?_⟩
      rw [hi2', show m + 1 - 1 = m by omega]; simp only [dg]; rw [← hi1'.2]; exact hnz
    · rename_i hc
      simp at hcf; subst hcf; dsimp only at h
      have hz' : i1.val = 0 := by simpa using hc
      apply ih _ (by unfold math.u256_math.U256Muldiv.num_words_loop; exact h) (by rw [hj]; omega) _ hj
      intro i hi
      rw [hj] at hi
      by_cases him : i = m
      · subst him; simp only [dg]; rw [← hi1'.2, hz']
      · exact hz i (by omega)

theorem num_words_ok {a : math.u256_math.U256Muldiv} {r : Usize}
    (h : math.u256_math.U256Muldiv.num_words a = ok r) : NW a r.val := by
  unfold math.u256_math.U256Muldiv.num_words at h
  simp only [lift, bind_ok, Array.to_slice, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default] at h
  have hlen : (Slice.from a.items.val (by simp; scalar_tac)).len = 4#usize := by
    simp [Slice.len]; scalar_tac
  rw [hlen] at h
  exact nw_loop a 4#usize r h (by simp) (fun i hi => dg_ge a i (by simpa using hi))

theorem copy_ok {a r : math.u256_math.U256Muldiv} (h : math.u256_math.U256Muldiv.copy a = ok r) :
    dg r = dg a := by
  unfold math.u256_math.U256Muldiv.copy at h
  simp only [lift, bind_ok, Array.to_slice_mut, Array.to_slice] at h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  simp only [core.slice.Slice.copy_from_slice] at hs2
  split at hs2
  · simp at hs2; subst hs2
    simp at h; subst h
    funext i
    simp [dg, Array.from_slice]
  · simp at hs2

theorem new_ok {hh l : U128} {r : math.u256_math.U256Muldiv} (h : math.u256_math.U256Muldiv.new hh l = ok r) :
    B030.val (dg r) 0 4 = hh.val * B030.B ^ 2 + l.val ∧ dg r 2 = hh.val % B030.B ∧ dg r 3 = hh.val / B030.B ∧
      dg r 0 = l.val % B030.B ∧ dg r 1 = l.val / B030.B := by
  unfold math.u256_math.U256Muldiv.new at h
  obtain ⟨a0, h0, h⟩ := bind_eq_ok h
  obtain ⟨a1, h1, h⟩ := bind_eq_ok h
  obtain ⟨a2, h2, h⟩ := bind_eq_ok h
  obtain ⟨a3, h3, h⟩ := bind_eq_ok h
  simp at h; subst h
  have e0 := lo_ok h0; have e1 := hi_ok h1; have e2 := lo_ok h2; have e3 := hi_ok h3
  have hb := hh.hBounds; have lb := l.hBounds
  simp at hb lb
  have hB : (2:Nat) ^ 64 = B030.B := rfl
  rw [hB] at e0 e1 e2 e3
  simp only [dg, B030.val, Array.make]
  simp
  rw [e0, e1, e2, e3]
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  have := Nat.div_add_mod hh.val B030.B
  have := Nat.div_add_mod l.val B030.B
  simp only [B030.B] at *
  omega

theorem new00 {r : math.u256_math.U256Muldiv} (h : math.u256_math.U256Muldiv.new 0#u128 0#u128 = ok r) :
    ∀ i, dg r i = 0 := by
  have := new_ok h
  simp at this
  obtain ⟨_, h2, h3, h0, h1⟩ := this
  intro i
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | hi
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact dg_ge r i hi

theorem unwrap_ok {T E : Type} {inst : core.fmt.Debug E} {r : core.result.Result T E} {x : T}
    (h : core.result.Result.unwrap inst r = ok x) : r = core.result.Result.Ok x := by
  unfold core.result.Result.unwrap at h
  split at h
  · simp at h; subst h; rfl
  · simp at h

theorem try_into_ok {a : math.u256_math.U256Muldiv} {x : U128}
    (h : math.u256_math.U256Muldiv.try_into_u128 a = ok (core.result.Result.Ok x)) :
    x.val = dg a 1 * B030.B + dg a 0 := by
  unfold math.u256_math.U256Muldiv.try_into_u128 at h
  obtain ⟨w, hw, h⟩ := bind_eq_ok h
  split at h
  · simp at h
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
    obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
    simp at h; subst h
    have e1 := index_ok hi1; have e2 := lift_ok hi2; have e3 := shl_ok hi3
    have e4 := index_ok hi4; have e5 := lift_ok hi5; have e6 := lift_ok hi6
    rw [RES_eq] at e3
    subst e2 e5 e6
    simp only [UScalar.val_or, e3.2]
    have e1' := e1.2; have e4' := e4.2
    simp only [dg]
    simp at e1' e4'
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp), ← e1', ← e4']
    have ha := i1.hBounds; have hb := i4.hBounds
    simp at ha hb ⊢
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), or_add _ _ _ (by simpa using hb)]; rfl

theorem lz_ok (x : U64) (hx : x.val ≠ 0) :
    (core.num.U64.leading_zeros x).val < 64 ∧
    2 ^ 63 ≤ x.val * 2 ^ (core.num.U64.leading_zeros x).val ∧
    x.val * 2 ^ (core.num.U64.leading_zeros x).val < 2 ^ 64 := by
  have hb := x.hBounds
  simp at hb
  set L := Nat.log 2 x.val with hL
  have h1 : 2 ^ L ≤ x.val := Nat.pow_log_le_self 2 hx
  have h2 : x.val < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hL64 : L < 64 := by
    by_contra hc
    have : 2 ^ 64 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hs : (core.num.U64.leading_zeros x).val = 63 - L := by
    have hbv : x.bv ≠ 0 := by
      intro h0; apply hx; simp [UScalar.val, h0]
    have hbv' : ¬ x.bv = 0#64 := hbv
    simp only [core.num.U64.leading_zeros, BitVec.leadingZeros, hbv', ↓reduceIte]
    simp only [UScalar.val, BitVec.toNat_ofNat]
    rw [if_neg hbv]
    have : x.bv.toNat = x.val := rfl
    rw [this, ← hL]
    simp
    omega
  rw [hs]
  refine ⟨by omega, ?_, ?_⟩
  · calc 2 ^ 63 = 2 ^ L * 2 ^ (63 - L) := by rw [← pow_add]; congr 1; omega
      _ ≤ x.val * 2 ^ (63 - L) := Nat.mul_le_mul_right _ h1
  · calc x.val * 2 ^ (63 - L) < 2 ^ (L + 1) * 2 ^ (63 - L) :=
          Nat.mul_lt_mul_of_pos_right h2 (by positivity)
      _ = 2 ^ 64 := by rw [← pow_add]; congr 1; omega

theorem shl_word (x y s : Nat) (hy : y < 2 ^ 64) (hs : s ≤ 64) :
    (x <<< s) % 2 ^ 64 ||| (y >>> (64 - s)) = (x % 2 ^ (64 - s)) * 2 ^ s + y / 2 ^ (64 - s) := by
  have hP : (2:Nat) ^ 64 = 2 ^ (64 - s) * 2 ^ s := by rw [← pow_add]; congr 1; omega
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, hP, Nat.mul_mod_mul_right]
  apply or_add
  rw [hP] at hy
  exact Nat.div_lt_of_lt_mul hy

theorem shr_word (x y s : Nat) (hx : x < 2 ^ 64) (hs : s ≤ 64) :
    (x >>> s) ||| (y <<< (64 - s)) % 2 ^ 64 = x / 2 ^ s + (y % 2 ^ s) * 2 ^ (64 - s) := by
  have hP : (2:Nat) ^ 64 = 2 ^ s * 2 ^ (64 - s) := by rw [← pow_add]; congr 1; omega
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, hP, Nat.mul_mod_mul_right, Nat.lor_comm]
  rw [or_add _ _ _ ?_]; · ring
  rw [hP] at hx
  exact Nat.div_lt_of_lt_mul hx

theorem shl_loop (s : U32) (hs0 : 0 < s.val) (hs : s.val < 64) (e : Usize)
    (cur r : math.u256_math.U256Muldiv) (x : Nat → Nat) (hx : ∀ i, x i < B030.B)
    (h : math.u256_math.U256Muldiv.shift_left_loop1 ⟨⟨1#usize, e⟩⟩ s cur = ok r)
    (he : 1 ≤ e.val) (he4 : e.val ≤ 4)
    (hlo : ∀ i, i < e.val → dg cur i = x i)
    (hhi : ∀ i, e.val ≤ i → i < 4 → dg cur i = (x i % 2 ^ (64 - s.val)) * 2 ^ s.val + x (i - 1) / 2 ^ (64 - s.val)) :
    dg r 0 = x 0 ∧ ∀ i, 1 ≤ i → i < 4 → dg r i = (x i % 2 ^ (64 - s.val)) * 2 ^ s.val + x (i - 1) / 2 ^ (64 - s.val) := by
  induction hm : e.val generalizing e cur with
  | zero => omega
  | succ m ih =>
    unfold math.u256_math.U256Muldiv.shift_left_loop1 at h
    rw [loop.eq_1] at h
    simp only [math.u256_math.U256Muldiv.shift_left_loop1.body] at h
    by_cases hm0 : m = 0
    · subst hm0
      rw [rev_next, dif_neg (by simp; omega)] at h
      simp at h; subst h
      exact ⟨hlo 0 (by omega), fun i h1 h2 => hhi i (by omega) h2⟩
    rw [rev_next, dif_pos (by simp; omega)] at h
    simp only [bind_ok] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    have hj : (UScalar.ofNatCore (e.val - 1) (by have := e.hBounds; omega) : Usize).val = m := by
      simp; omega
    obtain ⟨i1, hi1, hcf⟩ := bind_eq_ok hcf
    have hi1' := index_ok hi1
    obtain ⟨i2, hi2, hcf⟩ := bind_eq_ok hcf
    have hi2' := shl_ok hi2
    obtain ⟨i3, hi3, hcf⟩ := bind_eq_ok hcf
    have hi3' := sub_ok hi3
    obtain ⟨i4, hi4, hcf⟩ := bind_eq_ok hcf
    have hi4' := index_ok hi4
    obtain ⟨i5, hi5, hcf⟩ := bind_eq_ok hcf
    have hi5' := sub_ok hi5
    obtain ⟨i6, hi6, hcf⟩ := bind_eq_ok hcf
    have hi6' := shr_ok hi6
    obtain ⟨i7, hi7, hcf⟩ := bind_eq_ok hcf
    have hi7' := lift_ok hi7
    obtain ⟨a, ha, hcf⟩ := bind_eq_ok hcf
    have ha' := update_ok ha
    simp at hcf; subst hcf; dsimp only at h
    rw [hj] at hi1' hi3' ha'
    simp at hi3'
    rw [RES_eq] at hi5'; simp at hi5'
    have e1 : i1.val = x m := by rw [hi1'.2]; exact hlo m (by omega)
    have e4 : i4.val = x (m - 1) := by rw [hi4'.2, show i3.val = m - 1 by omega]; exact hlo (m - 1) (by omega)
    have hw : i7.val = (x m % 2 ^ (64 - s.val)) * 2 ^ s.val + x (m - 1) / 2 ^ (64 - s.val) := by
      rw [hi7', UScalar.val_or, hi2'.2, hi6'.2, e1, e4, show i5.val = 64 - s.val by omega]
      have := hx (m - 1); simp [B030.B] at this
      exact shl_word _ _ _ this (by omega)
    apply ih _ { items := a } (by unfold math.u256_math.U256Muldiv.shift_left_loop1; exact h) (by rw [hj]; omega)
      (by rw [hj]; omega) _ _ hj
    · intro i hi; rw [hj] at hi
      simp only [dg]; rw [ha'.2 i]; simp [B030.upd, show i ≠ m by omega]; exact hlo i (by omega)
    · intro i hi hi4; rw [hj] at hi
      simp only [dg]; rw [ha'.2 i]
      by_cases him : i = m
      · subst him; simp [B030.upd]; exact hw
      · simp [B030.upd, him]; exact hhi i (by omega) hi4

theorem shr_loop (s : U32) (hs0 : 0 < s.val) (hs : s.val < 64) (st e : Usize)
    (cur r : math.u256_math.U256Muldiv) (x : Nat → Nat) (hx : ∀ i, x i < B030.B) (he : e.val = 3)
    (h : math.u256_math.U256Muldiv.shift_right_loop1 ⟨st, e⟩ s cur = ok r) (hst : st.val ≤ 3)
    (hlo : ∀ i, i < st.val → dg cur i = x i / 2 ^ s.val + (x (i + 1) % 2 ^ s.val) * 2 ^ (64 - s.val))
    (hhi : ∀ i, st.val ≤ i → dg cur i = x i) :
    (∀ i, i < 3 → dg r i = x i / 2 ^ s.val + (x (i + 1) % 2 ^ s.val) * 2 ^ (64 - s.val)) ∧
      ∀ i, 3 ≤ i → dg r i = x i := by
  induction hm : 3 - st.val generalizing st cur with
  | zero =>
    unfold math.u256_math.U256Muldiv.shift_right_loop1 at h
    rw [loop.eq_1] at h
    simp only [math.u256_math.U256Muldiv.shift_right_loop1.body] at h
    rw [range_next, dif_neg (by omega)] at h
    simp at h; subst h
    exact ⟨fun i hi => hlo i (by omega), fun i hi => hhi i (by omega)⟩
  | succ m ih =>
    unfold math.u256_math.U256Muldiv.shift_right_loop1 at h
    rw [loop.eq_1] at h
    simp only [math.u256_math.U256Muldiv.shift_right_loop1.body] at h
    rw [range_next, dif_pos (by omega)] at h
    simp only [bind_ok] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, hcf⟩ := bind_eq_ok hcf
    have hi1' := index_ok hi1
    obtain ⟨i2, hi2, hcf⟩ := bind_eq_ok hcf
    have hi2' := shr_ok hi2
    obtain ⟨i3, hi3, hcf⟩ := bind_eq_ok hcf
    have hi3' := add_ok hi3
    obtain ⟨i4, hi4, hcf⟩ := bind_eq_ok hcf
    have hi4' := index_ok hi4
    obtain ⟨i5, hi5, hcf⟩ := bind_eq_ok hcf
    have hi5' := sub_ok hi5
    obtain ⟨i6, hi6, hcf⟩ := bind_eq_ok hcf
    have hi6' := shl_ok hi6
    obtain ⟨i7, hi7, hcf⟩ := bind_eq_ok hcf
    have hi7' := lift_ok hi7
    obtain ⟨a, ha, hcf⟩ := bind_eq_ok hcf
    have ha' := update_ok ha
    simp at hcf; subst hcf; dsimp only at h
    simp at hi3'
    rw [RES_eq] at hi5'; simp at hi5'
    have e1 : i1.val = x st.val := by rw [hi1'.2]; exact hhi st.val (by omega)
    have e4 : i4.val = x (st.val + 1) := by rw [hi4'.2, hi3']; exact hhi _ (by omega)
    have hw : i7.val = x st.val / 2 ^ s.val + (x (st.val + 1) % 2 ^ s.val) * 2 ^ (64 - s.val) := by
      rw [hi7', UScalar.val_or, hi2'.2, hi6'.2, e1, e4, show i5.val = 64 - s.val by omega]
      have := hx st.val; simp [B030.B] at this
      exact shr_word _ _ _ this (by omega)
    have hj : (UScalar.ofNatCore (st.val + 1) (by have := e.hBounds; omega) : Usize).val = st.val + 1 := by
      simp
    apply ih _ { items := a } (by unfold math.u256_math.U256Muldiv.shift_right_loop1; exact h) (by rw [hj]; omega)
      _ _ (by rw [hj]; omega)
    · intro i hi; rw [hj] at hi
      simp only [dg]; rw [ha'.2 i]
      by_cases him : i = st.val
      · subst him; simp [B030.upd]; exact hw
      · simp [B030.upd, him]; exact hlo i (by omega)
    · intro i hi; rw [hj] at hi
      simp only [dg]; rw [ha'.2 i]; simp [B030.upd, show i ≠ st.val by omega]; exact hhi i (by omega)

theorem shl_val (x0 x1 x2 x3 P Q B : Nat) (hB : B = P * Q) :
    (x0 % Q) * P + ((x1 % Q) * P + x0 / Q) * B + ((x2 % Q) * P + x1 / Q) * B ^ 2 +
      ((x3 % Q) * P + x2 / Q) * B ^ 3 + x3 / Q * B ^ 4 = (x0 + x1 * B + x2 * B ^ 2 + x3 * B ^ 3) * P := by
  have h0 := Nat.div_add_mod x0 Q; have h1 := Nat.div_add_mod x1 Q
  have h2 := Nat.div_add_mod x2 Q; have h3 := Nat.div_add_mod x3 Q
  generalize x0 / Q = a0, x0 % Q = m0 at h0 ⊢
  generalize x1 / Q = a1, x1 % Q = m1 at h1 ⊢
  generalize x2 / Q = a2, x2 % Q = m2 at h2 ⊢
  generalize x3 / Q = a3, x3 % Q = m3 at h3 ⊢
  subst h0 h1 h2 h3 hB; ring

theorem shr_val (x0 x1 x2 x3 P Q B : Nat) (hB : B = P * Q) (hP : 0 < P) :
    (x0 + x1 * B + x2 * B ^ 2 + x3 * B ^ 3) / P =
      (x0 / P + (x1 % P) * Q) + (x1 / P + (x2 % P) * Q) * B + (x2 / P + (x3 % P) * Q) * B ^ 2 +
        x3 / P * B ^ 3 := by
  have h0 := Nat.div_add_mod x0 P; have h1 := Nat.div_add_mod x1 P
  have h2 := Nat.div_add_mod x2 P; have h3 := Nat.div_add_mod x3 P
  have hm := Nat.mod_lt x0 hP
  generalize x0 / P = a0, x0 % P = m0 at h0 hm ⊢
  generalize x1 / P = a1, x1 % P = m1 at h1 ⊢
  generalize x2 / P = a2, x2 % P = m2 at h2 ⊢
  generalize x3 / P = a3, x3 % P = m3 at h3 ⊢
  subst h0 h1 h2 h3 hB
  rw [show P * a0 + m0 + (P * a1 + m1) * (P * Q) + (P * a2 + m2) * (P * Q) ^ 2 + (P * a3 + m3) * (P * Q) ^ 3 =
    P * ((a0 + m1 * Q) + (a1 + m2 * Q) * (P * Q) + (a2 + m3 * Q) * (P * Q) ^ 2 + a3 * (P * Q) ^ 3) + m0 by ring]
  rw [Nat.mul_add_div hP, Nat.div_eq_of_lt hm, Nat.add_zero]

theorem val4 (f : Nat → Nat) : B030.val f 0 4 = f 0 + f 1 * B030.B + f 2 * B030.B ^ 2 + f 3 * B030.B ^ 3 := by
  simp [B030.val]

theorem shift_left_ok {a r : math.u256_math.U256Muldiv} {s : U32} (hs : s.val < 64)
    (h : math.u256_math.U256Muldiv.shift_left a s = ok r) :
    B030.val (dg r) 0 4 + dg a 3 / 2 ^ (64 - s.val) * B030.B ^ 4 = B030.val (dg a) 0 4 * 2 ^ s.val := by
  unfold math.u256_math.U256Muldiv.shift_left at h
  simp only [lift, bind_ok, NUM_eq, RES_eq] at h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  have hi1' := mul_ok hi1
  simp at hi1'
  have hlt : ¬ s ≥ i1 := by simp; omega
  rw [if_neg hlt] at h
  obtain ⟨res, hres, h⟩ := bind_eq_ok h
  have hres' := copy_ok hres
  obtain ⟨⟨s1, r1⟩, hl0, h⟩ := bind_eq_ok h
  unfold math.u256_math.U256Muldiv.shift_left_loop0 at hl0
  rw [loop.eq_1] at hl0
  simp only [math.u256_math.U256Muldiv.shift_left_loop0.body, RES_eq] at hl0
  have hlt2 : ¬ s ≥ 64#u32 := by simp; omega
  simp only [hlt2, ↓reduceIte, bind_ok] at hl0
  simp at hl0
  obtain ⟨rfl, rfl⟩ := hl0
  simp only [uncurry_apply_pair] at h
  have hx3 := dg_lt a 3
  split at h
  · rename_i hs0
    simp at h; subst h
    have : s.val = 0 := by rw [hs0]; rfl
    rw [this, hres']; simp [B030.B] at hx3 ⊢; omega
  · rename_i hs0
    have hs0' : 0 < s.val := by
      rcases Nat.eq_zero_or_pos s.val with h0 | h0
      · exfalso; apply hs0; apply UScalar.eq_imp; rw [h0]; rfl
      · exact h0
    simp only [core.iter.traits.iterator.Iterator.rev.trait_default,
      core.iter.traits.iterator.Iterator.rev.default, bind_ok] at h
    obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    have hl := shl_loop s hs0' hs 4#usize res r2 (dg a) (dg_ltB a) hr2 (by simp) (by simp)
      (fun i hi => by rw [hres']) (fun i hi hi4 => by simp at hi; omega)
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    have hi2' := index_ok hi2
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    have hi3' := shl_ok hi3
    obtain ⟨a', ha', h⟩ := bind_eq_ok h
    have ha'' := update_ok ha'
    simp at h; subst h
    have hd : ∀ k, dg { items := a' } k = B030.upd (dg r2) 0 i3.val k := ha''.2
    rw [val4, val4, hd, hd, hd, hd]
    simp only [B030.upd, ↓reduceIte, show (1:Nat) ≠ 0 by omega, show (2:Nat) ≠ 0 by omega,
      show (3:Nat) ≠ 0 by omega]
    rw [hl.2 1 (by omega) (by omega), hl.2 2 (by omega) (by omega), hl.2 3 (by omega) (by omega)]
    have e3 : i3.val = (dg a 0 % 2 ^ (64 - s.val)) * 2 ^ s.val := by
      rw [hi3'.2, hi2'.2, show ((0#usize : Usize).val) = 0 from rfl]
      have : (dg r2 0) = dg a 0 := hl.1
      simp only [dg] at this; rw [this]
      have hP : (2:Nat) ^ 64 = 2 ^ (64 - s.val) * 2 ^ s.val := by rw [← pow_add]; congr 1; omega
      simp only [UScalarTy.U64_numBits_eq]
      rw [Nat.shiftLeft_eq, hP, Nat.mul_mod_mul_right]; rfl
    rw [e3]
    have := shl_val (dg a 0) (dg a 1) (dg a 2) (dg a 3) (2 ^ s.val) (2 ^ (64 - s.val)) B030.B
      (by simp only [B030.B]; rw [← pow_add]; congr 1; omega)
    simp only [Nat.sub_self] at this ⊢
    linarith

theorem shift_right_ok {a r : math.u256_math.U256Muldiv} {s : U32} (hs : s.val < 64)
    (h : math.u256_math.U256Muldiv.shift_right a s = ok r) :
    B030.val (dg r) 0 4 = B030.val (dg a) 0 4 / 2 ^ s.val := by
  unfold math.u256_math.U256Muldiv.shift_right at h
  simp only [lift, bind_ok, NUM_eq, RES_eq] at h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  have hi1' := mul_ok hi1
  simp at hi1'
  have hlt : ¬ s ≥ i1 := by simp; omega
  rw [if_neg hlt] at h
  obtain ⟨res, hres, h⟩ := bind_eq_ok h
  have hres' := copy_ok hres
  obtain ⟨⟨s1, r1⟩, hl0, h⟩ := bind_eq_ok h
  unfold math.u256_math.U256Muldiv.shift_right_loop0 at hl0
  rw [loop.eq_1] at hl0
  simp only [math.u256_math.U256Muldiv.shift_right_loop0.body, RES_eq] at hl0
  have hlt2 : ¬ s ≥ 64#u32 := by simp; omega
  simp only [hlt2, ↓reduceIte, bind_ok] at hl0
  simp at hl0
  obtain ⟨rfl, rfl⟩ := hl0
  simp only [uncurry_apply_pair] at h
  split at h
  · rename_i hs0
    simp at h; subst h
    have : s.val = 0 := by rw [hs0]; rfl
    rw [this, hres']; simp
  · rename_i hs0
    have hs0' : 0 < s.val := by
      rcases Nat.eq_zero_or_pos s.val with h0 | h0
      · exfalso; apply hs0; apply UScalar.eq_imp; rw [h0]; rfl
      · exact h0
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    have hi2' := sub_ok hi2
    obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    have hl := shr_loop s hs0' hs 0#usize i2 res r2 (dg a) (dg_ltB a) (by simp at hi2'; omega) hr2 (by simp)
      (fun i hi => by simp at hi) (fun i hi => by rw [hres'])
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    have hi3' := index_ok hi3
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    have hi4' := shr_ok hi4
    obtain ⟨a', ha', h⟩ := bind_eq_ok h
    have ha'' := update_ok ha'
    simp at h; subst h
    have hd : ∀ k, dg { items := a' } k = B030.upd (dg r2) 3 i4.val k := ha''.2
    rw [val4, val4, hd, hd, hd, hd]
    simp only [B030.upd, ↓reduceIte, show (1:Nat) ≠ 3 by omega, show (2:Nat) ≠ 3 by omega,
      show (0:Nat) ≠ 3 by omega]
    rw [hl.1 0 (by omega), hl.1 1 (by omega), hl.1 2 (by omega)]
    have e4 : i4.val = dg a 3 / 2 ^ s.val := by
      rw [hi4'.2, hi3'.2, show ((3#usize : Usize).val) = 3 from rfl]
      have : (dg r2 3) = dg a 3 := hl.2 3 (by omega)
      simp only [dg] at this; rw [this, Nat.shiftRight_eq_div_pow]; rfl
    rw [e4]
    rw [shr_val (dg a 0) (dg a 1) (dg a 2) (dg a 3) (2 ^ s.val) (2 ^ (64 - s.val)) B030.B
      (by simp only [B030.B]; rw [← pow_add]; congr 1; omega) (by positivity)]

/-- Invariant of the single-word-divisor loop with `t` words left. -/
def Inv0 (U v0 t : Nat) (u q : math.u256_math.U256Muldiv) (k : Nat) : Prop :=
  U = B030.val (dg u) 0 t + B030.B ^ t * k + v0 * B030.val (dg q) 0 4 ∧ k < v0 ∧ ∀ i, i < t → dg q i = 0

theorem loop0_inv (e : Usize) (v u q : math.u256_math.U256Muldiv) (k : U128)
    (q' : math.u256_math.U256Muldiv) (k' : U128)
    (h : math.u256_math.U256Muldiv.div_loop0 ⟨⟨0#usize, e⟩⟩ v u q k = ok (q', k'))
    (U : Nat) (he : e.val ≤ 4) (hv0 : 0 < dg v 0)
    (inv : Inv0 U (dg v 0) e.val u q k.val) : Inv0 U (dg v 0) 0 u q' k'.val := by
  induction hm : e.val generalizing e q k with
  | zero =>
    unfold math.u256_math.U256Muldiv.div_loop0 at h
    rw [loop.eq_1] at h
    simp only [math.u256_math.U256Muldiv.div_loop0.body] at h
    rw [rev_next, dif_neg (by simp; omega)] at h
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact hm ▸ inv
  | succ m ih =>
    unfold math.u256_math.U256Muldiv.div_loop0 at h
    rw [loop.eq_1] at h
    simp only [math.u256_math.U256Muldiv.div_loop0.body] at h
    rw [rev_next, dif_pos (by simp; omega)] at h
    simp only [bind_ok] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    have hj : (UScalar.ofNatCore (e.val - 1) (by have := e.hBounds; omega) : Usize).val = m := by
      simp; omega
    obtain ⟨i0, hi0, hcf⟩ := bind_eq_ok hcf
    have hi0' := lo_ok hi0
    obtain ⟨i1, hi1, hcf⟩ := bind_eq_ok hcf
    have hi1' := get_word_ok hi1
    obtain ⟨d1, hd1, hcf⟩ := bind_eq_ok hcf
    have hd1' := hi_lo_ok hd1
    obtain ⟨d2, hd2, hcf⟩ := bind_eq_ok hcf
    have hd2' := get_word_u128_ok hd2
    obtain ⟨qq, hqq, hcf⟩ := bind_eq_ok hcf
    have hqq' := div_ok hqq
    obtain ⟨i2, hi2, hcf⟩ := bind_eq_ok hcf
    have hi2' := mul_ok hi2
    obtain ⟨k1, hk1, hcf⟩ := bind_eq_ok hcf
    have hk1' := sub_ok hk1
    obtain ⟨i3, hi3, hcf⟩ := bind_eq_ok hcf
    have hi3' := lo_ok hi3
    obtain ⟨q1, hq1, hcf⟩ := bind_eq_ok hcf
    have hq1' := update_word_ok hq1
    simp at hcf; subst hcf; dsimp only at h
    rw [hj] at hi1' hq1'
    simp at hd2'
    have hB : (2:Nat) ^ 64 = B030.B := rfl
    obtain ⟨i_1, i_2, i_3⟩ := inv
    rw [hm] at i_1 i_3
    have hv0B := dg_lt v 0
    have hkB : k.val < B030.B := by omega
    rw [hB, Nat.mod_eq_of_lt hkB] at hi0'
    have hD2 : d2.val = dg v 0 := hd2'
    have hD1 : d1.val = k.val * B030.B + dg u m := by rw [hd1', hi0', hi1'.2, hB]
    have hdm := Nat.div_add_mod d1.val d2.val
    have hQ : qq.val = d1.val / d2.val := hqq'.1
    have hK : k1.val = d1.val % d2.val := by
      have := Nat.div_add_mod d1.val d2.val; rw [← hQ, ← hi2'] at this; omega
    have hqB : qq.val < B030.B := by
      rw [hQ, Nat.div_lt_iff_lt_mul (by omega), hD1, hD2]
      have := dg_lt u m
      calc k.val * B030.B + dg u m < k.val * B030.B + B030.B := by omega
        _ = (k.val + 1) * B030.B := by ring
        _ ≤ B030.B * dg v 0 := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left B030.B (by omega)
    have hI3 : i3.val = qq.val := by rw [hi3', hB, Nat.mod_eq_of_lt hqB]
    apply ih _ q1 k1 (by unfold math.u256_math.U256Muldiv.div_loop0; exact h) (by rw [hj]; omega) _ hj
    rw [hj]
    refine ⟨?_, ?_, ?_⟩
    · rw [hq1'.2, val_upd _ _ _ _ _ (i_3 m (by omega)) (by omega) (by omega), hI3]
      rw [i_1, B030.val, pow_succ, hK]
      simp only [Nat.zero_add, Nat.sub_zero]
      have := Nat.div_add_mod d1.val d2.val
      rw [← hQ, hD1, hD2] at this
      rw [hD1, hD2]
      generalize (k.val * B030.B + dg u m) % dg v 0 = r at this ⊢
      have e : B030.B ^ m * (k.val * B030.B + dg u m) = B030.B ^ m * (dg v 0 * qq.val + r) := by rw [this]
      nlinarith [e]
    · rw [hK, hD2]; exact Nat.mod_lt _ hv0
    · intro i hi; rw [hq1'.2]; simp [B030.upd, show i ≠ m by omega]; exact i_3 i (by omega)

theorem val_zero_digits (f : Nat → Nat) (a k : Nat) (h : ∀ i, a ≤ i → i < a + k → f i = 0) :
    B030.val f a k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [B030.val, ih (fun i h1 h2 => h i h1 (by omega)), h (a + k) (by omega) (by omega)]; simp

theorem val_trunc (f : Nat → Nat) (m : Nat) (hm : m ≤ 4) (h : ∀ i, m ≤ i → i < 4 → f i = 0) :
    B030.val f 0 4 = B030.val f 0 m := by
  rw [show (4:Nat) = m + (4 - m) by omega, val_add, val_zero_digits f (0 + m) (4 - m)
    (fun i h1 h2 => h i (by omega) (by omega))]
  simp

theorem val_top (f : Nat → Nat) (n : Nat) (hn : 1 ≤ n) :
    B030.val f 0 n = B030.val f 0 (n - 1) + f (n - 1) * B030.B ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [B030.val]; simp

theorem high_zero (f : Nat → Nat) (n : Nat) (hn : n ≤ 4) (h : B030.val f 0 4 < B030.B ^ n) :
    ∀ i, n ≤ i → i < 4 → f i = 0 := by
  rw [show (4:Nat) = n + (4 - n) by omega, val_add] at h
  have hB : 0 < B030.B ^ n := pow_pos B_pos _
  have : B030.val f (0 + n) (4 - n) = 0 := by
    by_contra hc
    have : B030.B ^ n * 1 ≤ B030.B ^ n * B030.val f (0 + n) (4 - n) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  intro i h1 h2
  exact val_eq_zero f (0 + n) (4 - n) this i (by omega) (by omega)

/-- `V u = Σ_{i<4} (word i) * 2^(64 i)`. -/
def V (a : math.u256_math.U256Muldiv) : Nat :=
  ∑ i ∈ Finset.range 4, (a.items.val.getD i 0#u64).val * 2 ^ (64 * i)

theorem V_eq (a : math.u256_math.U256Muldiv) : V a = B030.val (dg a) 0 4 := by
  simp [V, Finset.sum_range_succ, B030.val, dg, B030.B]

theorem div_exact (a d q r : math.u256_math.U256Muldiv) (rr : Bool)
    (h : math.u256_math.U256Muldiv.div a d rr = ok (q, r)) :
    V q = V a / V d ∧ (rr = true → V r = V a % V d) ∧ (rr = false → V r = 0) := by
  rw [V_eq, V_eq, V_eq, V_eq]
  unfold math.u256_math.U256Muldiv.div at h
  obtain ⟨dv, hdv, h⟩ := bind_eq_ok h
  have hdv' := copy_ok hdv
  obtain ⟨q0, hq0, h⟩ := bind_eq_ok h
  have hq0' := new00 hq0
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  have hm' : NW a m.val := by have := num_words_ok hm; unfold NW at this ⊢; rwa [hdv'] at this
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  have hn' := num_words_ok hn
  obtain ⟨u0, hass, h⟩ := bind_eq_ok h
  have hn0 : n.val ≠ 0 := by simp [massert] at hass; simpa using hass
  have hQ0 : B030.val (dg q0) 0 4 = 0 := val_zero_digits _ _ _ (fun i _ _ => hq0' i)
  have hU := val_trunc (dg a) m.val hm'.1 (fun i h1 _ => hm'.2.1 i h1)
  have hVd := val_trunc (dg d) n.val hn'.1 (fun i h1 _ => hn'.2.1 i h1)
  have hVtop := val_top (dg d) n.val (by omega)
  have hdtop := hn'.2.2 (by omega)
  have hVge : B030.B ^ (n.val - 1) ≤ B030.val (dg d) 0 4 := by
    rw [hVd, hVtop]
    have : B030.B ^ (n.val - 1) * 1 ≤ B030.B ^ (n.val - 1) * dg d (n.val - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_comm (dg d _)]; omega
  have hUlt : B030.val (dg a) 0 4 < B030.B ^ m.val := by rw [hU]; exact val_lt _ _ _ (dg_ltB a)
  split at h
  · -- no dividend words
    rename_i hm0
    have hm0' : m.val = 0 := by rw [hm0]; rfl
    simp only [Result.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    rw [hU, hm0', hQ0]; simp [B030.val]
  split at h
  · -- dividend shorter than divisor
    rename_i hm0 hmn
    have hmn' : m.val < n.val := by simpa using hmn
    have hlt : B030.val (dg a) 0 4 < B030.val (dg d) 0 4 := by
      calc _ < B030.B ^ m.val := hUlt
        _ ≤ B030.B ^ (n.val - 1) := Nat.pow_le_pow_right B_pos (by omega)
        _ ≤ _ := hVge
    split at h
    · rename_i hrr
      simp only [Result.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      rw [hQ0, hdv', Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      exact ⟨rfl, fun _ => rfl, fun hf => by rw [hrr] at hf; cases hf⟩
    · rename_i hrr
      simp only [Result.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      rw [hQ0, Nat.div_eq_of_lt hlt]
      exact ⟨rfl, fun ht => absurd ht hrr, fun _ => rfl⟩
  rename_i hm0 hmn
  have hmn' : n.val ≤ m.val := by simp at hmn; omega
  have hm0' : m.val ≠ 0 := by intro h0; apply hm0; apply UScalar.eq_imp; rw [h0]; rfl
  split at h
  · -- at most two dividend words: u128 arithmetic
    rename_i hm3
    have hm3' : m.val < 3 := by simpa using hm3
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    obtain ⟨x, hx, h⟩ := bind_eq_ok h
    rw [unwrap_ok hx] at hr0
    have hx' := try_into_ok hr0
    obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
    obtain ⟨y, hy, h⟩ := bind_eq_ok h
    rw [unwrap_ok hy] at hr1
    have hy' := try_into_ok hr1
    obtain ⟨qq, hqq, h⟩ := bind_eq_ok h
    have hqq' := div_ok hqq
    rw [hdv'] at hx'
    have hUx : B030.val (dg a) 0 4 = x.val := by
      rw [hx', val_trunc (dg a) 2 (by omega) (fun i h1 _ => hm'.2.1 i (by omega))]; simp [B030.val]; ring
    have hVy : B030.val (dg d) 0 4 = y.val := by
      rw [hy', val_trunc (dg d) 2 (by omega) (fun i h1 _ => hn'.2.1 i (by omega))]; simp [B030.val]; ring
    split at h
    · rename_i hrr
      obtain ⟨rm, hrm, h⟩ := bind_eq_ok h
      have hrm' := rem_ok hrm
      obtain ⟨um, hum, h⟩ := bind_eq_ok h
      obtain ⟨um1, hum1, h⟩ := bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      rw [(new_ok hum).1, (new_ok hum1).1, hUx, hVy, ← hqq'.1, ← hrm'.1]; simp
      intro hf; rw [hrr] at hf; cases hf
    · rename_i hrr
      obtain ⟨um, hum, h⟩ := bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      rw [(new_ok hum).1, hQ0, hUx, hVy, ← hqq'.1]; simp
      intro ht; exact absurd ht hrr
  rename_i hm3
  have hm3' : 3 ≤ m.val := by simp at hm3; omega
  split at h
  · -- single-word divisor
    rename_i hn1
    have hn1' : n.val = 1 := by rw [hn1]; rfl
    simp only [core.iter.traits.iterator.Iterator.rev.trait_default,
      core.iter.traits.iterator.Iterator.rev.default, bind_ok] at h
    obtain ⟨⟨q1, k⟩, hl, h⟩ := bind_eq_ok h
    have hv0 : 0 < dg d 0 := by have := hn'.2.2 (by omega); rw [hn1'] at this; simp at this; omega
    have hI := loop0_inv m d dv q0 0#u128 q1 k hl (B030.val (dg a) 0 4) hm'.1 hv0
      ⟨by rw [hdv', hQ0, ← hU]; simp, by simpa using hv0, fun i _ => hq0' i⟩
    obtain ⟨j1, j2, _⟩ := hI
    rw [show B030.val (dg dv) 0 0 = 0 from rfl, pow_zero, one_mul, Nat.zero_add] at j1
    have hVd1 : B030.val (dg d) 0 4 = dg d 0 := by rw [hVd, hn1']; simp [B030.val]
    rw [hVd1]
    have hdiv : B030.val (dg a) 0 4 / dg d 0 = B030.val (dg q1) 0 4 := by
      rw [j1, Nat.add_comm, Nat.mul_add_div hv0, Nat.div_eq_of_lt j2]; simp
    have hmod : B030.val (dg a) 0 4 % dg d 0 = k.val := by
      rw [j1, Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j2]
    simp only [uncurry_apply_pair] at h
    split at h
    · rename_i hrr
      obtain ⟨um, hum, h⟩ := bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      rw [(new_ok hum).1, hdiv, hmod]; simp
      intro hf; rw [hrr] at hf; cases hf
    · rename_i hrr
      simp only [Result.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      rw [hdiv, hQ0]; simp
      intro ht; exact absurd ht hrr
  rename_i hn1
  have hn2 : 2 ≤ n.val := by
    have : n.val ≠ 1 := by intro h1; apply hn1; apply UScalar.eq_imp; rw [h1]; rfl
    omega
  -- general case: normalize, run the Knuth loop, denormalize the remainder
  simp only [NUM_eq] at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  have hi' := sub_ok hi
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  have hi1' := get_word_ok hi1
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hs' := lift_ok hs
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  have hi2' := sub_ok hi2
  obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
  have hi3' := get_word_ok hi3
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  have hb' := lift_ok hb
  simp at hi' hi2'
  have htop : i1.val = dg d (n.val - 1) := by rw [hi1'.2]; congr 1; omega
  have hi1nz : i1.val ≠ 0 := by rw [htop]; exact hdtop
  have hlz := lz_ok i1 hi1nz
  rw [← hs'] at hlz
  have hs64 := hlz.1
  set sv := s.val with hsv
  have hP : 0 < 2 ^ sv := by positivity
  have hBP : B030.B = 2 ^ (64 - sv) * 2 ^ sv := by simp only [B030.B]; rw [← pow_add]; congr 1; omega
  -- the overflow word of the dividend
  obtain ⟨⟨dv1, cs⟩, hcs, h⟩ := bind_eq_ok h
  have hcs' : dv1 = dv ∧ cs.val = dg a 3 / 2 ^ (64 - sv) := by
    split at hcs
    · rename_i hm4
      have hm4' : m.val = 4 := by rw [hm4]; rfl
      have hi3top : i3.val = dg a 3 := by rw [hi3'.2, hdv']; congr 1; omega
      split at hcs
      · obtain ⟨i4, hi4, hcs⟩ := bind_eq_ok hcs
        have hi4' := index_ok hi4
        obtain ⟨i5, hi5, hcs⟩ := bind_eq_ok hcs
        have hi5' := sub_ok hi5
        obtain ⟨cs1, hcs1, hcs⟩ := bind_eq_ok hcs
        have hcs1' := shr_ok hcs1
        simp only [Result.ok.injEq, Prod.mk.injEq] at hcs; obtain ⟨rfl, rfl⟩ := hcs
        refine ⟨rfl, ?_⟩
        rw [hcs1'.2, Nat.shiftRight_eq_div_pow, hi4'.2]
        rw [RES_eq] at hi5'; simp at hi5'
        rw [show i5.val = 64 - sv by omega]
        have : (dv.items.val.getD i2.val 0#u64).val = dg a 3 := by
          rw [show i2.val = 3 by omega]; exact congrFun hdv' 3
        rw [this]
      · rename_i hbs
        simp only [Result.ok.injEq, Prod.mk.injEq] at hcs; obtain ⟨rfl, rfl⟩ := hcs
        refine ⟨rfl, ?_⟩
        have hbs' : sv ≤ b.val := by simp at hbs; omega
        have hi3nz : i3.val ≠ 0 := by
          rw [hi3top]; have := hm'.2.2 (by omega); rw [hm4'] at this; exact this
        have hlzb := lz_ok i3 hi3nz
        rw [← hb'] at hlzb
        have : i3.val * 2 ^ sv < 2 ^ 64 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hbs')) hlzb.2.2
        rw [← hi3top, Nat.div_eq_of_lt]; · rfl
        rw [show (2:Nat) ^ 64 = 2 ^ (64 - sv) * 2 ^ sv by rw [← pow_add]; congr 1; omega] at this
        exact Nat.lt_of_mul_lt_mul_right this
    · rename_i hm4
      have hm4' : m.val ≠ 4 := by intro h4; apply hm4; apply UScalar.eq_imp; rw [h4]; rfl
      simp only [Result.ok.injEq, Prod.mk.injEq] at hcs; obtain ⟨rfl, rfl⟩ := hcs
      refine ⟨rfl, ?_⟩
      rw [hm'.2.1 3 (by omega)]; simp
  obtain ⟨hdv1, hcsv⟩ := hcs'
  rw [hdv1] at h
  obtain ⟨dv2, hdv2, h⟩ := bind_eq_ok h
  have hdv2' := shift_left_ok hs64 hdv2
  obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
  have hd1' := shift_left_ok hs64 hd1
  obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
  have hi4' := sub_ok hi4
  obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
  have hi5' := add_ok hi5
  simp at hi5'
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, bind_ok] at h
  obtain ⟨⟨dv3, q1⟩, hl, h⟩ := bind_eq_ok h
  -- facts about the normalized divisor
  set U := B030.val (dg a) 0 4 with hUdef
  set Vd := B030.val (dg d) 0 4 with hVddef
  have hd3 : dg d 3 / 2 ^ (64 - sv) = 0 := by
    apply Nat.div_eq_of_lt
    by_cases hn4 : n.val = 4
    · rw [show (3:Nat) = n.val - 1 by omega, ← htop]
      have := hlz.2.2
      rw [show (2:Nat) ^ 64 = 2 ^ (64 - sv) * 2 ^ sv by rw [← pow_add]; congr 1; omega] at this
      exact Nat.lt_of_mul_lt_mul_right this
    · rw [hn'.2.1 3 (by omega)]; positivity
  rw [hd3, Nat.zero_mul, Nat.add_zero] at hd1'
  have hVdtop : Vd = B030.val (dg d) 0 (n.val - 1) + i1.val * B030.B ^ (n.val - 1) := by
    rw [hVd, hVtop, htop]
  have hlow := val_lt (dg d) 0 (n.val - 1) (dg_ltB d)
  have hi1lt : i1.val + 1 ≤ 2 ^ (64 - sv) := by
    have := hlz.2.2
    rw [show (2:Nat) ^ 64 = 2 ^ (64 - sv) * 2 ^ sv by rw [← pow_add]; congr 1; omega] at this
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  have hVnB : Vd * 2 ^ sv < B030.B ^ n.val := by
    have h1 : Vd < (i1.val + 1) * B030.B ^ (n.val - 1) := by
      rw [hVdtop, Nat.add_mul, Nat.one_mul]; omega
    have h2 : (i1.val + 1) * 2 ^ sv ≤ B030.B := by
      rw [hBP]; exact Nat.mul_le_mul_right _ hi1lt
    calc Vd * 2 ^ sv < (i1.val + 1) * B030.B ^ (n.val - 1) * 2 ^ sv := Nat.mul_lt_mul_of_pos_right h1 hP
      _ = (i1.val + 1) * 2 ^ sv * B030.B ^ (n.val - 1) := by ring
      _ ≤ B030.B * B030.B ^ (n.val - 1) := Nat.mul_le_mul_right _ h2
      _ = B030.B ^ n.val := by rw [← pow_succ']; congr 1; omega
  have hd1z := high_zero (dg d1) n.val hn'.1 (by rw [hd1']; exact hVnB)
  have hVn : B030.val (dg d1) 0 n.val = Vd * 2 ^ sv := by
    rw [← hd1', val_trunc (dg d1) n.val hn'.1 hd1z]
  have hnorm : 2 ^ 63 ≤ dg d1 (n.val - 1) := by
    have e1 := val_top (dg d1) n.val (by omega)
    rw [hVn] at e1
    have hl1 := val_lt (dg d1) 0 (n.val - 1) (dg_ltB d1)
    have hge : i1.val * 2 ^ sv * B030.B ^ (n.val - 1) ≤ Vd * 2 ^ sv := by
      have : i1.val * B030.B ^ (n.val - 1) ≤ Vd := by rw [hVdtop]; omega
      calc i1.val * 2 ^ sv * B030.B ^ (n.val - 1) = (i1.val * B030.B ^ (n.val - 1)) * 2 ^ sv := by ring
        _ ≤ Vd * 2 ^ sv := Nat.mul_le_mul_right _ this
    have hBpos : 0 < B030.B ^ (n.val - 1) := pow_pos B_pos _
    have : i1.val * 2 ^ sv < dg d1 (n.val - 1) + 1 := by
      by_contra hc
      have : (dg d1 (n.val - 1) + 1) * B030.B ^ (n.val - 1) ≤ i1.val * 2 ^ sv * B030.B ^ (n.val - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have := hlz.2.1
    omega
  -- the normalized dividend
  have hTot0 : Tot (dg dv2) cs.val = U * 2 ^ sv := by
    rw [Tot, hcsv, ← hdv', hdv2', hdv']
  have hinit : Inv (Vd * 2 ^ sv) (U * 2 ^ sv) i5.val dv2 cs.val q0 := by
    refine ⟨by rw [hTot0, hQ0]; simp, ?_, fun k _ => hq0' k⟩
    rw [hTot0]
    have h1 : U < Vd * B030.B ^ i5.val := by
      calc U < B030.B ^ m.val := hUlt
        _ = B030.B ^ (n.val - 1) * B030.B ^ i5.val := by rw [← pow_add]; congr 1; omega
        _ ≤ Vd * B030.B ^ i5.val := Nat.mul_le_mul_right _ hVge
    calc U * 2 ^ sv < Vd * B030.B ^ i5.val * 2 ^ sv := Nat.mul_lt_mul_of_pos_right h1 hP
      _ = Vd * 2 ^ sv * B030.B ^ i5.val := by ring
  obtain ⟨c', k1, k2, _⟩ := loop1_inv i5 d1 dv2 q0 n cs dv3 q1 hl (Vd * 2 ^ sv) (U * 2 ^ sv) hn2
    (by omega) hnorm hVn.symm hinit
  rw [pow_zero, Nat.mul_one] at k2
  have hVdpos : 0 < Vd := by have := pow_pos B_pos (n.val - 1); omega
  have hQ : B030.val (dg q1) 0 4 = U / Vd := by
    rw [← Nat.mul_div_mul_right U Vd hP, ← k1, Nat.add_comm, Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt k2, Nat.add_zero]
  have hR : Tot (dg dv3) c' = U % Vd * 2 ^ sv := by
    rw [← Nat.mul_mod_mul_right, ← k1, Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k2]
  have hc0 : c' = 0 := by
    by_contra hc
    have h1 : Vd * 2 ^ sv < B030.B ^ 4 :=
      lt_of_lt_of_le hVnB (Nat.pow_le_pow_right B_pos hn'.1)
    have h2 : B030.B ^ 4 ≤ Tot (dg dv3) c' := by
      unfold Tot; have : B030.B ^ 4 ≤ c' * B030.B ^ 4 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    omega
  rw [hc0, Tot, Nat.zero_mul, Nat.add_zero] at hR
  simp only [uncurry_apply_pair] at h
  split at h
  · rename_i hrr
    obtain ⟨dv4, hdv4, h⟩ := bind_eq_ok h
    have hdv4' := shift_right_ok hs64 hdv4
    simp only [Result.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨hQ, fun _ => ?_, fun hf => by rw [hrr] at hf; cases hf⟩
    rw [hdv4', hR, Nat.mul_div_cancel _ hP]
  · rename_i hrr
    simp only [Result.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hQ, fun ht => absurd ht hrr, fun _ => hQ0⟩

end B030C

theorem B030C.V_foldr (x : orca_whirlpool_math.math.u256_math.U256Muldiv) :
    x.items.val.foldr (fun (w : Aeneas.Std.U64) (acc : Nat) => w.val + 2 ^ 64 * acc) 0 = B030C.V x := by
  unfold B030C.V
  have hl : x.items.val.length = 4 := by simp
  generalize x.items.val = l at hl ⊢
  match l, hl with
  | [a, b, c, d], _ =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.foldr, List.getD_cons_zero,
      List.getD_cons_succ]
    ring

theorem orca_whirlpool_math.math.u256_math.U256Muldiv.div_ok_spec
    (n d q r : orca_whirlpool_math.math.u256_math.U256Muldiv) (return_remainder : Bool)
    (h : orca_whirlpool_math.math.u256_math.U256Muldiv.div n d return_remainder =
      Aeneas.Std.Result.ok (q, r)) :
    let v : orca_whirlpool_math.math.u256_math.U256Muldiv → Nat :=
      fun x => x.items.val.foldr (fun (w : Aeneas.Std.U64) (acc : Nat) => w.val + 2 ^ 64 * acc) 0
    v q = v n / v d ∧ v r = (if return_remainder then v n % v d else 0) := by
  intro v
  obtain ⟨h1, h2, h3⟩ := B030C.div_exact n d q r return_remainder h
  simp only [v, B030C.V_foldr]
  refine ⟨h1, ?_⟩
  cases return_remainder
  · simp [h3 rfl]
  · simp [h2 rfl]
