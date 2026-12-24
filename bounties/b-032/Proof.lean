import OrcaWhirlpoolMath
/-! A plain-`Nat` model of Orca's `sqrt_price_from_tick_index` (tick_math.rs at 0f478e7a), mirroring the Rust:
bit `i` of the tick (or of its absolute value, for negative ticks) multiplies the ratio by a fixed constant
and shifts right, positive ticks in Q96 (`mul_shift_96`) with a final `>> 32`, negative ticks in Q64. -/

namespace B031

def MIN_TICK : Int := -443636
def MAX_TICK : Int := 443636

/-- Multipliers for bits 1..18 of a positive tick (Q96). -/
def posMul : List Nat := [79236085330515764027303304731, 79244008939048815603706035061,
  79259858533276714757314932305, 79291567232598584799939703904, 79355022692464371645785046466,
  79482085999252804386437311141, 79736823300114093921829183326, 80248749790819932309965073892,
  81282483887344747381513967011, 83390072131320151908154831281, 87770609709833776024991924138,
  97234110755111693312479820773, 119332217159966728226237229890, 179736315981702064433883588727,
  407748233172238350107850275304, 2098478828474011932436660412517, 55581415166113811149459800483533,
  38992368544603139932233054999993551]

/-- Multipliers for bits 1..18 of the absolute value of a negative tick (Q64). -/
def negMul : List Nat := [18444899583751176498, 18443055278223354162, 18439367220385604838,
  18431993317065449817, 18417254355718160513, 18387811781193591352, 18329067761203520168,
  18212142134806087854, 17980523815641551639, 17526086738831147013, 16651378430235024244,
  15030750278693429944, 12247334978882834399, 8131365268884726200, 3584323654723342297,
  696457651847595233, 26294789957452057, 37481735321082]

/-- The Q96 ratio of a positive tick before the final shift: the value `get_sqrt_price_positive_tick`
holds just before `ratio >> 32`. -/
def posPre (t : Nat) : Nat :=
  (List.range 18).foldl (fun r i => if t.testBit (i + 1) then r * posMul[i]! / 2 ^ 96 else r)
    (if t.testBit 0 then 79232123823359799118286999567 else 2 ^ 96)

/-- `get_sqrt_price_negative_tick`, on the absolute value `a` of the tick. -/
def negVal (a : Nat) : Nat :=
  (List.range 18).foldl (fun r i => if a.testBit (i + 1) then r * negMul[i]! / 2 ^ 64 else r)
    (if a.testBit 0 then 18445821805675392311 else 2 ^ 64)

/-- `sqrt_price_from_tick_index`. -/
def sqrtPrice (t : Int) : Nat :=
  if 0 ≤ t then posPre t.toNat / 2 ^ 32 else negVal t.natAbs


/-! Proof helpers. -/

/-- One positive step, with the bit predicate abstracted. -/
def pstep (p : Nat → Bool) (r i : Nat) : Nat := if p (i + 1) then r * posMul[i]! / 2 ^ 96 else r

/-- The positive starting value, with the bit predicate abstracted. -/
def pinit (p : Nat → Bool) : Nat := if p 0 then 79232123823359799118286999567 else 2 ^ 96

/-- One negative step, with the bit predicate abstracted. -/
def nstep (p : Nat → Bool) (r i : Nat) : Nat := if p (i + 1) then r * negMul[i]! / 2 ^ 64 else r

/-- The negative starting value, with the bit predicate abstracted. -/
def ninit (p : Nat → Bool) : Nat := if p 0 then 18445821805675392311 else 2 ^ 64

/-- Every negative step applied (worst-case gap shrink). -/
def nall (r i : Nat) : Nat := r * negMul[i]! / 2 ^ 64

theorem posPre_eq (t : Nat) : posPre t = (List.range 18).foldl (pstep t.testBit) (pinit t.testBit) := rfl

theorem negVal_eq (a : Nat) : negVal a = (List.range 18).foldl (nstep a.testBit) (ninit a.testBit) := rfl

theorem posMul_ge : ∀ i, i < 18 → 2 ^ 96 ≤ posMul[i]! := by decide

theorem negMul_le : ∀ i, i < 18 → negMul[i]! ≤ 2 ^ 64 := by decide

/-- A step `x ↦ x*c/D` with `c ≥ D` keeps an additive gap. -/
theorem mul_div_gap {x y g c D : Nat} (hD : 0 < D) (hc : D ≤ c) (h : x + g ≤ y) :
    x * c / D + g ≤ y * c / D := by
  rw [← Nat.add_mul_div_right _ _ hD]
  apply Nat.div_le_div_right
  calc x * c + g * D ≤ x * c + g * c := Nat.add_le_add_left (Nat.mul_le_mul_left g hc) _
    _ = (x + g) * c := (Nat.add_mul x g c).symm
    _ ≤ y * c := Nat.mul_le_mul_right c h

/-- A step `x ↦ x*d/D` maps a gap `g` to at least `g*d/D`. -/
theorem mul_div_gap' {x y g d D : Nat} (h : x + g ≤ y) :
    x * d / D + g * d / D ≤ y * d / D := by
  refine Nat.le_trans Nat.div_add_div_le_add_div (Nat.div_le_div_right ?_)
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right d h

theorem pfold_congr (p q : Nat → Bool) :
    ∀ (L : List Nat) (x : Nat), (∀ i ∈ L, p (i + 1) = q (i + 1)) →
      L.foldl (pstep p) x = L.foldl (pstep q) x := by
  intro L
  induction L with
  | nil => intro x _; rfl
  | cons a L ih =>
    intro x h
    simp only [List.foldl_cons]
    have ha : pstep p x a = pstep q x a := by
      unfold pstep; rw [h a (List.mem_cons_self ..)]
    rw [ha]
    exact ih _ (fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem nfold_congr (p q : Nat → Bool) :
    ∀ (L : List Nat) (x : Nat), (∀ i ∈ L, p (i + 1) = q (i + 1)) →
      L.foldl (nstep p) x = L.foldl (nstep q) x := by
  intro L
  induction L with
  | nil => intro x _; rfl
  | cons a L ih =>
    intro x h
    simp only [List.foldl_cons]
    have ha : nstep p x a = nstep q x a := by
      unfold nstep; rw [h a (List.mem_cons_self ..)]
    rw [ha]
    exact ih _ (fun i hi => h i (List.mem_cons_of_mem _ hi))

/-- Positive side: common steps keep an additive gap. -/
theorem pfold_gap (p q : Nat → Bool) :
    ∀ (L : List Nat) (x y g : Nat), (∀ i ∈ L, p (i + 1) = q (i + 1)) → (∀ i ∈ L, i < 18) →
      x + g ≤ y → L.foldl (pstep p) x + g ≤ L.foldl (pstep q) y := by
  intro L
  induction L with
  | nil => intro x y g _ _ h; exact h
  | cons a L ih =>
    intro x y g hpq hL h
    simp only [List.foldl_cons]
    apply ih _ _ _ (fun i hi => hpq i (List.mem_cons_of_mem _ hi))
      (fun i hi => hL i (List.mem_cons_of_mem _ hi))
    unfold pstep
    rw [hpq a (List.mem_cons_self ..)]
    split
    · exact mul_div_gap (Nat.two_pow_pos 96) (posMul_ge a (hL a (List.mem_cons_self ..))) h
    · exact h

/-- Negative side: common steps shrink a gap `g` to at least its image under all the steps. -/
theorem nfold_gap (p q : Nat → Bool) :
    ∀ (L : List Nat) (x y g : Nat), (∀ i ∈ L, p (i + 1) = q (i + 1)) → (∀ i ∈ L, i < 18) →
      x + g ≤ y → L.foldl (nstep p) x + L.foldl nall g ≤ L.foldl (nstep q) y := by
  intro L
  induction L with
  | nil => intro x y g _ _ h; exact h
  | cons a L ih =>
    intro x y g hpq hL h
    simp only [List.foldl_cons]
    apply ih _ _ _ (fun i hi => hpq i (List.mem_cons_of_mem _ hi))
      (fun i hi => hL i (List.mem_cons_of_mem _ hi))
    unfold nstep nall
    rw [hpq a (List.mem_cons_self ..)]
    split
    · exact mul_div_gap' h
    · refine Nat.le_trans (Nat.add_le_add_left ?_ x) h
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right g (negMul_le a (hL a (List.mem_cons_self ..)))

theorem foldl_range_split {β : Type} (f : β → Nat → β) (x : β) (k : Nat) (hk : k ≤ 18) :
    (List.range 18).foldl f x =
      ((List.range (18 - k)).map (k + ·)).foldl f ((List.range k).foldl f x) := by
  have e : List.range 18 = List.range (k + (18 - k)) := by congr 1; omega
  rw [e, List.range_add, List.foldl_append]

theorem mem_tail {k i : Nat} (hk : k ≤ 18) (hi : i ∈ (List.range (18 - k)).map (k + ·)) :
    k ≤ i ∧ i < 18 := by
  simp only [List.mem_map, List.mem_range] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  omega

/-- The 19 literal positive gap facts: with only bit `k` set the prefix beats
bits `0..k-1` set by at least `2^32`. -/
theorem pos_lit : ∀ k, k < 19 →
    (List.range k).foldl (pstep (fun j => decide (j < k))) (pinit (fun j => decide (j < k))) + 2 ^ 32 ≤
      (List.range k).foldl (pstep (fun j => decide (j = k))) (pinit (fun j => decide (j = k))) := by
  decide

/-- The 19 literal negative gap facts. -/
theorem neg_lit : ∀ k, k < 19 →
    (List.range k).foldl (nstep (fun j => decide (j = k))) (ninit (fun j => decide (j = k))) ≤
      (List.range k).foldl (nstep (fun j => decide (j < k))) (ninit (fun j => decide (j < k))) ∧
    1 ≤ ((List.range (18 - k)).map (k + ·)).foldl nall
      ((List.range k).foldl (nstep (fun j => decide (j < k))) (ninit (fun j => decide (j < k))) -
        (List.range k).foldl (nstep (fun j => decide (j = k))) (ninit (fun j => decide (j = k)))) := by
  decide



/-- Bits of `t` and `t+1` when `k` is the number of trailing one bits of `t`. -/
theorem bits_succ (t k : Nat) (hlow : ∀ i < k, t.testBit i = true) (hk : t.testBit k = false) :
    (∀ i, i < k → t.testBit i = true ∧ (t + 1).testBit i = false) ∧ (t + 1).testBit k = true ∧
      (∀ i, k < i → (t + 1).testBit i = t.testBit i) ∧ 2 ^ k ≤ t + 1 := by
  have hmod : t % 2 ^ (k + 1) = 2 ^ k - 1 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < k
    · simp [hi, hlow i hi, show i < k + 1 by omega]
    · by_cases hik : i = k
      · subst hik; simp [hk]
      · simp [hi, show ¬ i < k + 1 by omega]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hlt : 2 ^ k - 1 < 2 ^ (k + 1) := by omega
  have hlt2 : 2 ^ k < 2 ^ (k + 1) := by omega
  have ht : t = 2 ^ (k + 1) * (t / 2 ^ (k + 1)) + (2 ^ k - 1) := by
    rw [← hmod]; exact (Nat.div_add_mod t _).symm
  generalize t / 2 ^ (k + 1) = h at ht
  have ht1 : t + 1 = 2 ^ (k + 1) * h + 2 ^ k := by omega
  have b0 : ∀ i, t.testBit i = if i < k + 1 then decide (i < k) else h.testBit (i - (k + 1)) := by
    intro i; rw [ht, Nat.testBit_two_pow_mul_add _ hlt, Nat.testBit_two_pow_sub_one]
  have b1 : ∀ i, (t + 1).testBit i = if i < k + 1 then decide (k = i) else h.testBit (i - (k + 1)) := by
    intro i; rw [ht1, Nat.testBit_two_pow_mul_add _ hlt2, Nat.testBit_two_pow]
  refine ⟨fun i hi => ?_, ?_, fun i hi => ?_, by omega⟩
  · rw [b0, b1]; simp [hi, show i < k + 1 by omega, show k ≠ i by omega]
  · rw [b1]; simp
  · rw [b0, b1]; simp [show ¬ i < k + 1 by omega]

/-- Trailing ones: some `k ≤ 18` with bits `0..k-1` of `t` set and bit `k` clear. -/
theorem trailing (t : Nat) (ht : t + 1 < 2 ^ 19) :
    ∃ k, k ≤ 18 ∧ (∀ i < k, t.testBit i = true) ∧ t.testBit k = false := by
  classical
  have hex : ∃ k, t.testBit k = false := ⟨19, Nat.testBit_lt_two_pow (by omega)⟩
  have hlow : ∀ i < Nat.find hex, t.testBit i = true := by
    intro i hi; have := Nat.find_min hex hi; simpa using this
  have hk := Nat.find_spec hex
  refine ⟨Nat.find hex, ?_, hlow, hk⟩
  have h4 := (bits_succ t _ hlow hk).2.2.2
  by_contra hc
  have : 2 ^ 19 ≤ 2 ^ Nat.find hex := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- The positive single step: consecutive ticks differ by at least `2^32` before the final shift. -/
theorem posPre_step (t : Nat) (ht : t + 1 < 2 ^ 19) : posPre t + 2 ^ 32 ≤ posPre (t + 1) := by
  obtain ⟨k, hk18, hlow, hk⟩ := trailing t ht
  obtain ⟨ha, hb, hc, -⟩ := bits_succ t k hlow hk
  have pt : ∀ j, j ≤ k → t.testBit j = decide (j < k) := by
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with h | h
    · simp [h, (ha j h).1]
    · subst h; simp [hk]
  have pt1 : ∀ j, j ≤ k → (t + 1).testBit j = decide (j = k) := by
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with h | h
    · simp [(ha j h).2, Nat.ne_of_lt h]
    · subst h; simp [hb]
  have e0 : (List.range k).foldl (pstep t.testBit) (pinit t.testBit) =
      (List.range k).foldl (pstep (fun j => decide (j < k))) (pinit (fun j => decide (j < k))) := by
    have : pinit t.testBit = pinit (fun j => decide (j < k)) := by
      unfold pinit; rw [pt 0 (Nat.zero_le _)]
    rw [this]
    exact pfold_congr _ _ _ _ (fun i hi => pt _ (by simp at hi; omega))
  have e1 : (List.range k).foldl (pstep (t + 1).testBit) (pinit (t + 1).testBit) =
      (List.range k).foldl (pstep (fun j => decide (j = k))) (pinit (fun j => decide (j = k))) := by
    have : pinit (t + 1).testBit = pinit (fun j => decide (j = k)) := by
      unfold pinit; rw [pt1 0 (Nat.zero_le _)]
    rw [this]
    exact pfold_congr _ _ _ _ (fun i hi => pt1 _ (by simp at hi; omega))
  rw [posPre_eq, posPre_eq, foldl_range_split _ _ k hk18, foldl_range_split _ _ k hk18, e0, e1]
  apply pfold_gap
  · intro i hi; exact (hc _ (by have := mem_tail hk18 hi; omega)).symm
  · intro i hi; exact (mem_tail hk18 hi).2
  · exact pos_lit k (by omega)

/-- The negative single step on absolute values: `negVal (a+1) < negVal a`. -/
theorem negVal_step (a : Nat) (ha1 : a + 1 < 2 ^ 19) : negVal (a + 1) < negVal a := by
  obtain ⟨k, hk18, hlow, hk⟩ := trailing a ha1
  obtain ⟨ha, hb, hc, -⟩ := bits_succ a k hlow hk
  have pt : ∀ j, j ≤ k → a.testBit j = decide (j < k) := by
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with h | h
    · simp [h, (ha j h).1]
    · subst h; simp [hk]
  have pt1 : ∀ j, j ≤ k → (a + 1).testBit j = decide (j = k) := by
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with h | h
    · simp [(ha j h).2, Nat.ne_of_lt h]
    · subst h; simp [hb]
  have e0 : (List.range k).foldl (nstep a.testBit) (ninit a.testBit) =
      (List.range k).foldl (nstep (fun j => decide (j < k))) (ninit (fun j => decide (j < k))) := by
    have : ninit a.testBit = ninit (fun j => decide (j < k)) := by
      unfold ninit; rw [pt 0 (Nat.zero_le _)]
    rw [this]
    exact nfold_congr _ _ _ _ (fun i hi => pt _ (by simp at hi; omega))
  have e1 : (List.range k).foldl (nstep (a + 1).testBit) (ninit (a + 1).testBit) =
      (List.range k).foldl (nstep (fun j => decide (j = k))) (ninit (fun j => decide (j = k))) := by
    have : ninit (a + 1).testBit = ninit (fun j => decide (j = k)) := by
      unfold ninit; rw [pt1 0 (Nat.zero_le _)]
    rw [this]
    exact nfold_congr _ _ _ _ (fun i hi => pt1 _ (by simp at hi; omega))
  rw [negVal_eq, negVal_eq, foldl_range_split _ _ k hk18, foldl_range_split _ _ k hk18, e0, e1]
  obtain ⟨hle, hone⟩ := neg_lit k (by omega)
  have := nfold_gap (a + 1).testBit a.testBit ((List.range (18 - k)).map (k + ·)) _ _ _
    (fun i hi => hc _ (by have := mem_tail hk18 hi; omega)) (fun i hi => (mem_tail hk18 hi).2)
    (Nat.add_sub_of_le hle).le
  omega

theorem posPre_le_of_le (t s : Nat) (hts : t ≤ s) (hs : s < 2 ^ 19) : posPre t ≤ posPre s := by
  induction s with
  | zero => rw [Nat.le_zero.mp hts]
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hts with h | h
    · have := posPre_step n hs
      have := ih (by omega) (by omega)
      omega
    · rw [h]

theorem sqrtPrice_step (t : Int) (h1 : MIN_TICK ≤ t) (h2 : t + 1 ≤ MAX_TICK) :
    sqrtPrice t < sqrtPrice (t + 1) := by
  unfold MIN_TICK at h1
  unfold MAX_TICK at h2
  unfold sqrtPrice
  rcases Int.lt_or_le t (-1) with h | h
  · simp only [show ¬ (0 : Int) ≤ t by omega, show ¬ (0 : Int) ≤ t + 1 by omega, ↓reduceIte]
    obtain ⟨a, ha⟩ : ∃ a : Nat, (t + 1).natAbs = a ∧ t.natAbs = a + 1 := ⟨(t + 1).natAbs, rfl, by omega⟩
    rw [ha.1, ha.2]
    exact negVal_step a (by omega)
  · rcases Int.lt_or_le t 0 with h' | h'
    · have : t = -1 := by omega
      subst this
      decide
    · simp only [h', show (0 : Int) ≤ t + 1 by omega, ↓reduceIte]
      have e : (t + 1).toNat = t.toNat + 1 := by omega
      rw [e]
      have := posPre_step t.toNat (by omega)
      have h32 : (posPre t.toNat + 2 ^ 32) / 2 ^ 32 = posPre t.toNat / 2 ^ 32 + 1 :=
        Nat.add_div_right _ (Nat.two_pow_pos 32)
      have := Nat.div_le_div_right (c := 2 ^ 32) this
      omega

/-- Strictly increasing on the valid ticks. -/
theorem sqrtPrice_strictMono (t1 t2 : Int) (h1 : MIN_TICK ≤ t1) (h12 : t1 < t2) (h2 : t2 ≤ MAX_TICK) :
    sqrtPrice t1 < sqrtPrice t2 := by
  have key : ∀ n : Nat, ∀ t : Int, MIN_TICK ≤ t → t + n + 1 ≤ MAX_TICK →
      sqrtPrice t < sqrtPrice (t + n + 1) := by
    intro n
    induction n with
    | zero => intro t ht h; simpa using sqrtPrice_step t ht (by simpa using h)
    | succ n ih =>
      intro t ht h
      have h1 := ih t ht (by push_cast at h; omega)
      have h2 := sqrtPrice_step (t + n + 1) (by omega) (by push_cast at h; omega)
      have e : t + ((n + 1 : Nat) : Int) + 1 = t + n + 1 + 1 := by push_cast; ring
      rw [e]
      omega
  have e : t2 = t1 + ((t2 - t1 - 1).toNat : Nat) + 1 := by omega
  rw [e]
  exact key _ t1 h1 (by omega)

/-- Every intermediate Q96 ratio of a valid positive tick stays below `2^128`, so `mul_shift_96`'s
`try_into_u128().unwrap()` never panics: the ratio after bits `0..i` is `posPre (t % 2^(i+1))`. -/
theorem posPre_lt (t : Nat) (ht : t ≤ 443636) : posPre t < 2 ^ 128 := by
  have h := posPre_le_of_le t 443636 ht (by norm_num)
  have h2 : posPre 443636 < 2 ^ 128 := by decide
  omega

end B031

/-! A plain-`Nat`/`Int` model of Orca's `tick_index_from_sqrt_price` (tick_math.rs), mirroring the Rust. -/

namespace B032

/-- One step of the binary-log loop: square `r`, read the bit at 127, renormalize. Returns the bit. -/
def sq (r : Nat) : Nat × Nat :=
  let r2 := r * r
  let b := r2 / 2 ^ 127
  (b, r2 / 2 ^ (63 + b))

/-- The fraction loop: 14 iterations from `bit = 2^63` down, accumulating `bit * b`. -/
def fracLoop : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | n + 1, r, bit, acc =>
    let s := sq r
    fracLoop n s.2 (bit / 2) (acc + bit * s.1)

/-- The normalized mantissa `r` before the loop. -/
def r0 (p : Nat) : Nat :=
  let msb := Nat.log2 p
  if 64 ≤ msb then p / 2 ^ (msb - 63) else p * 2 ^ (63 - msb)

/-- `log2p_x32`: the Q32 estimate of `log2 (p / 2^64)`. -/
def log2x32 (p : Nat) : Int :=
  ((Nat.log2 p : Int) - 64) * 2 ^ 32 + ((fracLoop 14 (r0 p) (2 ^ 63) 0 / 2 ^ 32 : Nat) : Int)

def LOG_B_2_X32 : Int := 59543866431248
def ERR_LO : Int := 184467440737095516
def ERR_HI : Int := 15793534762490258745

def tickLow (p : Nat) : Int := (log2x32 p * LOG_B_2_X32 - ERR_LO) / 2 ^ 64
def tickHigh (p : Nat) : Int := (log2x32 p * LOG_B_2_X32 + ERR_HI) / 2 ^ 64

def MIN_SQRT : Nat := 4295048016
def MAX_SQRT : Nat := 79226673515401279992447579055

def MIN_TICK : Int := -443636
def MAX_TICK : Int := 443636

/-- What `tick_index_from_sqrt_price` returns, mirroring the Rust's final `if`. -/
def answer (p : Nat) : Int :=
  if tickLow p = tickHigh p then tickLow p
  else if B031.sqrtPrice (tickHigh p) ≤ p then tickHigh p else tickLow p

/-! Kernel-fast forms of the models (raw `Nat` primitives, `Bool.rec` selection), each proved equal
to the model below, and a per-tick boolean check run by `decide +kernel` over every tick. -/

noncomputable def kstP (t k c r : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (Nat.div (Nat.mul r c) 79228162514264337593543950336) r (Nat.beq (Nat.land t (Nat.pow 2 k)) 0)
noncomputable def kstN (t k c r : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (Nat.div (Nat.mul r c) 18446744073709551616) r (Nat.beq (Nat.land t (Nat.pow 2 k)) 0)
noncomputable def kposD (t : Nat) : Nat :=
  (kstP t 18 38992368544603139932233054999993551
    (kstP t 17 55581415166113811149459800483533
    (kstP t 16 2098478828474011932436660412517
    (kstP t 15 407748233172238350107850275304
    (kstP t 14 179736315981702064433883588727
    (kstP t 13 119332217159966728226237229890
    (kstP t 12 97234110755111693312479820773
    (kstP t 11 87770609709833776024991924138
    (kstP t 10 83390072131320151908154831281
    (kstP t 9 81282483887344747381513967011
    (kstP t 8 80248749790819932309965073892
    (kstP t 7 79736823300114093921829183326
    (kstP t 6 79482085999252804386437311141
    (kstP t 5 79355022692464371645785046466
    (kstP t 4 79291567232598584799939703904
    (kstP t 3 79259858533276714757314932305
    (kstP t 2 79244008939048815603706035061
    (kstP t 1 79236085330515764027303304731
    (Bool.rec (motive := fun _ => Nat) 79232123823359799118286999567 79228162514264337593543950336 (Nat.beq (Nat.land t (Nat.pow 2 0)) 0))))))))))))))))))))
noncomputable def knegD (t : Nat) : Nat :=
  (kstN t 18 37481735321082
    (kstN t 17 26294789957452057
    (kstN t 16 696457651847595233
    (kstN t 15 3584323654723342297
    (kstN t 14 8131365268884726200
    (kstN t 13 12247334978882834399
    (kstN t 12 15030750278693429944
    (kstN t 11 16651378430235024244
    (kstN t 10 17526086738831147013
    (kstN t 9 17980523815641551639
    (kstN t 8 18212142134806087854
    (kstN t 7 18329067761203520168
    (kstN t 6 18387811781193591352
    (kstN t 5 18417254355718160513
    (kstN t 4 18431993317065449817
    (kstN t 3 18439367220385604838
    (kstN t 2 18443055278223354162
    (kstN t 1 18444899583751176498
    (Bool.rec (motive := fun _ => Nat) 18445821805675392311 18446744073709551616 (Nat.beq (Nat.land t (Nat.pow 2 0)) 0))))))))))))))))))))
/-- The price of tick `i - 443636`. -/
noncomputable def kspF (i : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (knegD (Nat.sub 443636 i)) (Nat.div (kposD (Nat.sub i 443636)) 4294967296)
    (Nat.ble 443636 i)
/-- Binary search for `Nat.log2` on `[lo, lo + 2^d)`. -/
noncomputable def klg (d : Nat) : Nat → Nat → Nat :=
  Nat.rec (fun lo _ => lo) (fun d ih lo p => Bool.rec (motive := fun _ => Nat) (ih (Nat.add lo (Nat.pow 2 d)) p)
    (ih lo p) (Nat.blt p (Nat.pow 2 (Nat.add lo (Nat.pow 2 d))))) d
noncomputable def klgT0_2 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 1 0 (Nat.blt p (Nat.pow 2 1))
noncomputable def klgT2_4 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 3 2 (Nat.blt p (Nat.pow 2 3))
noncomputable def klgT0_4 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT2_4 p) (klgT0_2 p) (Nat.blt p (Nat.pow 2 2))
noncomputable def klgT4_6 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 5 4 (Nat.blt p (Nat.pow 2 5))
noncomputable def klgT6_8 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 7 6 (Nat.blt p (Nat.pow 2 7))
noncomputable def klgT4_8 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT6_8 p) (klgT4_6 p) (Nat.blt p (Nat.pow 2 6))
noncomputable def klgT0_8 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT4_8 p) (klgT0_4 p) (Nat.blt p (Nat.pow 2 4))
noncomputable def klgT8_10 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 9 8 (Nat.blt p (Nat.pow 2 9))
noncomputable def klgT10_12 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 11 10 (Nat.blt p (Nat.pow 2 11))
noncomputable def klgT8_12 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT10_12 p) (klgT8_10 p) (Nat.blt p (Nat.pow 2 10))
noncomputable def klgT12_14 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 13 12 (Nat.blt p (Nat.pow 2 13))
noncomputable def klgT14_16 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 15 14 (Nat.blt p (Nat.pow 2 15))
noncomputable def klgT12_16 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT14_16 p) (klgT12_14 p) (Nat.blt p (Nat.pow 2 14))
noncomputable def klgT8_16 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT12_16 p) (klgT8_12 p) (Nat.blt p (Nat.pow 2 12))
noncomputable def klgT0_16 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT8_16 p) (klgT0_8 p) (Nat.blt p (Nat.pow 2 8))
noncomputable def klgT16_18 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 17 16 (Nat.blt p (Nat.pow 2 17))
noncomputable def klgT18_20 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 19 18 (Nat.blt p (Nat.pow 2 19))
noncomputable def klgT16_20 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT18_20 p) (klgT16_18 p) (Nat.blt p (Nat.pow 2 18))
noncomputable def klgT20_22 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 21 20 (Nat.blt p (Nat.pow 2 21))
noncomputable def klgT22_24 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 23 22 (Nat.blt p (Nat.pow 2 23))
noncomputable def klgT20_24 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT22_24 p) (klgT20_22 p) (Nat.blt p (Nat.pow 2 22))
noncomputable def klgT16_24 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT20_24 p) (klgT16_20 p) (Nat.blt p (Nat.pow 2 20))
noncomputable def klgT24_26 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 25 24 (Nat.blt p (Nat.pow 2 25))
noncomputable def klgT26_28 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 27 26 (Nat.blt p (Nat.pow 2 27))
noncomputable def klgT24_28 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT26_28 p) (klgT24_26 p) (Nat.blt p (Nat.pow 2 26))
noncomputable def klgT28_30 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 29 28 (Nat.blt p (Nat.pow 2 29))
noncomputable def klgT30_32 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 31 30 (Nat.blt p (Nat.pow 2 31))
noncomputable def klgT28_32 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT30_32 p) (klgT28_30 p) (Nat.blt p (Nat.pow 2 30))
noncomputable def klgT24_32 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT28_32 p) (klgT24_28 p) (Nat.blt p (Nat.pow 2 28))
noncomputable def klgT16_32 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT24_32 p) (klgT16_24 p) (Nat.blt p (Nat.pow 2 24))
noncomputable def klgT0_32 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT16_32 p) (klgT0_16 p) (Nat.blt p (Nat.pow 2 16))
noncomputable def klgT32_34 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 33 32 (Nat.blt p (Nat.pow 2 33))
noncomputable def klgT34_36 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 35 34 (Nat.blt p (Nat.pow 2 35))
noncomputable def klgT32_36 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT34_36 p) (klgT32_34 p) (Nat.blt p (Nat.pow 2 34))
noncomputable def klgT36_38 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 37 36 (Nat.blt p (Nat.pow 2 37))
noncomputable def klgT38_40 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 39 38 (Nat.blt p (Nat.pow 2 39))
noncomputable def klgT36_40 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT38_40 p) (klgT36_38 p) (Nat.blt p (Nat.pow 2 38))
noncomputable def klgT32_40 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT36_40 p) (klgT32_36 p) (Nat.blt p (Nat.pow 2 36))
noncomputable def klgT40_42 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 41 40 (Nat.blt p (Nat.pow 2 41))
noncomputable def klgT42_44 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 43 42 (Nat.blt p (Nat.pow 2 43))
noncomputable def klgT40_44 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT42_44 p) (klgT40_42 p) (Nat.blt p (Nat.pow 2 42))
noncomputable def klgT44_46 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 45 44 (Nat.blt p (Nat.pow 2 45))
noncomputable def klgT46_48 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 47 46 (Nat.blt p (Nat.pow 2 47))
noncomputable def klgT44_48 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT46_48 p) (klgT44_46 p) (Nat.blt p (Nat.pow 2 46))
noncomputable def klgT40_48 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT44_48 p) (klgT40_44 p) (Nat.blt p (Nat.pow 2 44))
noncomputable def klgT32_48 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT40_48 p) (klgT32_40 p) (Nat.blt p (Nat.pow 2 40))
noncomputable def klgT48_50 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 49 48 (Nat.blt p (Nat.pow 2 49))
noncomputable def klgT50_52 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 51 50 (Nat.blt p (Nat.pow 2 51))
noncomputable def klgT48_52 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT50_52 p) (klgT48_50 p) (Nat.blt p (Nat.pow 2 50))
noncomputable def klgT52_54 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 53 52 (Nat.blt p (Nat.pow 2 53))
noncomputable def klgT54_56 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 55 54 (Nat.blt p (Nat.pow 2 55))
noncomputable def klgT52_56 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT54_56 p) (klgT52_54 p) (Nat.blt p (Nat.pow 2 54))
noncomputable def klgT48_56 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT52_56 p) (klgT48_52 p) (Nat.blt p (Nat.pow 2 52))
noncomputable def klgT56_58 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 57 56 (Nat.blt p (Nat.pow 2 57))
noncomputable def klgT58_60 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 59 58 (Nat.blt p (Nat.pow 2 59))
noncomputable def klgT56_60 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT58_60 p) (klgT56_58 p) (Nat.blt p (Nat.pow 2 58))
noncomputable def klgT60_62 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 61 60 (Nat.blt p (Nat.pow 2 61))
noncomputable def klgT62_64 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 63 62 (Nat.blt p (Nat.pow 2 63))
noncomputable def klgT60_64 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT62_64 p) (klgT60_62 p) (Nat.blt p (Nat.pow 2 62))
noncomputable def klgT56_64 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT60_64 p) (klgT56_60 p) (Nat.blt p (Nat.pow 2 60))
noncomputable def klgT48_64 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT56_64 p) (klgT48_56 p) (Nat.blt p (Nat.pow 2 56))
noncomputable def klgT32_64 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT48_64 p) (klgT32_48 p) (Nat.blt p (Nat.pow 2 48))
noncomputable def klgT0_64 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT32_64 p) (klgT0_32 p) (Nat.blt p (Nat.pow 2 32))
noncomputable def klgT64_66 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 65 64 (Nat.blt p (Nat.pow 2 65))
noncomputable def klgT66_68 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 67 66 (Nat.blt p (Nat.pow 2 67))
noncomputable def klgT64_68 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT66_68 p) (klgT64_66 p) (Nat.blt p (Nat.pow 2 66))
noncomputable def klgT68_70 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 69 68 (Nat.blt p (Nat.pow 2 69))
noncomputable def klgT70_72 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 71 70 (Nat.blt p (Nat.pow 2 71))
noncomputable def klgT68_72 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT70_72 p) (klgT68_70 p) (Nat.blt p (Nat.pow 2 70))
noncomputable def klgT64_72 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT68_72 p) (klgT64_68 p) (Nat.blt p (Nat.pow 2 68))
noncomputable def klgT72_74 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 73 72 (Nat.blt p (Nat.pow 2 73))
noncomputable def klgT74_76 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 75 74 (Nat.blt p (Nat.pow 2 75))
noncomputable def klgT72_76 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT74_76 p) (klgT72_74 p) (Nat.blt p (Nat.pow 2 74))
noncomputable def klgT76_78 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 77 76 (Nat.blt p (Nat.pow 2 77))
noncomputable def klgT78_80 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 79 78 (Nat.blt p (Nat.pow 2 79))
noncomputable def klgT76_80 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT78_80 p) (klgT76_78 p) (Nat.blt p (Nat.pow 2 78))
noncomputable def klgT72_80 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT76_80 p) (klgT72_76 p) (Nat.blt p (Nat.pow 2 76))
noncomputable def klgT64_80 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT72_80 p) (klgT64_72 p) (Nat.blt p (Nat.pow 2 72))
noncomputable def klgT80_82 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 81 80 (Nat.blt p (Nat.pow 2 81))
noncomputable def klgT82_84 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 83 82 (Nat.blt p (Nat.pow 2 83))
noncomputable def klgT80_84 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT82_84 p) (klgT80_82 p) (Nat.blt p (Nat.pow 2 82))
noncomputable def klgT84_86 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 85 84 (Nat.blt p (Nat.pow 2 85))
noncomputable def klgT86_88 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 87 86 (Nat.blt p (Nat.pow 2 87))
noncomputable def klgT84_88 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT86_88 p) (klgT84_86 p) (Nat.blt p (Nat.pow 2 86))
noncomputable def klgT80_88 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT84_88 p) (klgT80_84 p) (Nat.blt p (Nat.pow 2 84))
noncomputable def klgT88_90 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 89 88 (Nat.blt p (Nat.pow 2 89))
noncomputable def klgT90_92 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 91 90 (Nat.blt p (Nat.pow 2 91))
noncomputable def klgT88_92 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT90_92 p) (klgT88_90 p) (Nat.blt p (Nat.pow 2 90))
noncomputable def klgT92_94 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 93 92 (Nat.blt p (Nat.pow 2 93))
noncomputable def klgT94_96 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 95 94 (Nat.blt p (Nat.pow 2 95))
noncomputable def klgT92_96 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT94_96 p) (klgT92_94 p) (Nat.blt p (Nat.pow 2 94))
noncomputable def klgT88_96 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT92_96 p) (klgT88_92 p) (Nat.blt p (Nat.pow 2 92))
noncomputable def klgT80_96 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT88_96 p) (klgT80_88 p) (Nat.blt p (Nat.pow 2 88))
noncomputable def klgT64_96 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT80_96 p) (klgT64_80 p) (Nat.blt p (Nat.pow 2 80))
noncomputable def klgT96_98 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 97 96 (Nat.blt p (Nat.pow 2 97))
noncomputable def klgT98_100 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 99 98 (Nat.blt p (Nat.pow 2 99))
noncomputable def klgT96_100 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT98_100 p) (klgT96_98 p) (Nat.blt p (Nat.pow 2 98))
noncomputable def klgT100_102 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 101 100 (Nat.blt p (Nat.pow 2 101))
noncomputable def klgT102_104 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 103 102 (Nat.blt p (Nat.pow 2 103))
noncomputable def klgT100_104 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT102_104 p) (klgT100_102 p) (Nat.blt p (Nat.pow 2 102))
noncomputable def klgT96_104 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT100_104 p) (klgT96_100 p) (Nat.blt p (Nat.pow 2 100))
noncomputable def klgT104_106 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 105 104 (Nat.blt p (Nat.pow 2 105))
noncomputable def klgT106_108 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 107 106 (Nat.blt p (Nat.pow 2 107))
noncomputable def klgT104_108 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT106_108 p) (klgT104_106 p) (Nat.blt p (Nat.pow 2 106))
noncomputable def klgT108_110 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 109 108 (Nat.blt p (Nat.pow 2 109))
noncomputable def klgT110_112 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 111 110 (Nat.blt p (Nat.pow 2 111))
noncomputable def klgT108_112 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT110_112 p) (klgT108_110 p) (Nat.blt p (Nat.pow 2 110))
noncomputable def klgT104_112 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT108_112 p) (klgT104_108 p) (Nat.blt p (Nat.pow 2 108))
noncomputable def klgT96_112 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT104_112 p) (klgT96_104 p) (Nat.blt p (Nat.pow 2 104))
noncomputable def klgT112_114 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 113 112 (Nat.blt p (Nat.pow 2 113))
noncomputable def klgT114_116 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 115 114 (Nat.blt p (Nat.pow 2 115))
noncomputable def klgT112_116 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT114_116 p) (klgT112_114 p) (Nat.blt p (Nat.pow 2 114))
noncomputable def klgT116_118 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 117 116 (Nat.blt p (Nat.pow 2 117))
noncomputable def klgT118_120 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 119 118 (Nat.blt p (Nat.pow 2 119))
noncomputable def klgT116_120 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT118_120 p) (klgT116_118 p) (Nat.blt p (Nat.pow 2 118))
noncomputable def klgT112_120 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT116_120 p) (klgT112_116 p) (Nat.blt p (Nat.pow 2 116))
noncomputable def klgT120_122 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 121 120 (Nat.blt p (Nat.pow 2 121))
noncomputable def klgT122_124 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 123 122 (Nat.blt p (Nat.pow 2 123))
noncomputable def klgT120_124 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT122_124 p) (klgT120_122 p) (Nat.blt p (Nat.pow 2 122))
noncomputable def klgT124_126 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 125 124 (Nat.blt p (Nat.pow 2 125))
noncomputable def klgT126_128 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 127 126 (Nat.blt p (Nat.pow 2 127))
noncomputable def klgT124_128 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT126_128 p) (klgT124_126 p) (Nat.blt p (Nat.pow 2 126))
noncomputable def klgT120_128 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT124_128 p) (klgT120_124 p) (Nat.blt p (Nat.pow 2 124))
noncomputable def klgT112_128 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT120_128 p) (klgT112_120 p) (Nat.blt p (Nat.pow 2 120))
noncomputable def klgT96_128 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT112_128 p) (klgT96_112 p) (Nat.blt p (Nat.pow 2 112))
noncomputable def klgT64_128 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT96_128 p) (klgT64_96 p) (Nat.blt p (Nat.pow 2 96))
noncomputable def klgT0_128 (p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (klgT64_128 p) (klgT0_64 p) (Nat.blt p (Nat.pow 2 64))
/-- The fraction loop, accumulating the bits as `2 * acc + b`. -/
noncomputable def klp (n : Nat) : Nat → Nat → Nat :=
  Nat.rec (fun _ acc => acc) (fun _ ih r acc => ih (Nat.div (Nat.mul r r) (Nat.pow 2 (Nat.add 63 (Nat.div (Nat.mul r r) 170141183460469231731687303715884105728))))
    (Nat.add (Nat.mul acc 2) (Nat.div (Nat.mul r r) 170141183460469231731687303715884105728))) n
noncomputable def kr0F (p m : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (Nat.mul p (Nat.pow 2 (Nat.sub 63 m))) (Nat.div p (Nat.pow 2 (Nat.sub m 63))) (Nat.ble 64 m)
noncomputable def kyM (p m : Nat) : Nat := Nat.add (Nat.mul m 4294967296) (Nat.mul (klp 14 (kr0F p m) 0) 262144)
/-- `log2x32 p + 2^38`. -/
noncomputable def kyF (p : Nat) : Nat := kyM p (klgT0_128 p)
/-- The two comparisons, with the constants as parameters (so that unfolding it on open terms stays cheap). -/
noncomputable def kokYg (a b c d e f i y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Nat.blt (Nat.add (Nat.mul y a) e) (Nat.add (Nat.mul i b) f))
    (Nat.ble (Nat.add (Nat.mul i b) c) (Nat.add (Nat.mul y a) d))
noncomputable def kokY (i y : Nat) : Bool := kokYg 59543866431248 18446744073709551616 16367293375974553117786112 8183655547418973130974521 8183639753884210640715776 16367293560441993854881628 i y
noncomputable def kokP (i p : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false (kokY i (kyF p)) (Nat.blt p 340282366920938463463374607431768211456)) (Nat.blt 1 p)
/-- The per-tick check for tick `i - 443636`. -/
noncomputable def kokI (i : Nat) : Bool := kokP i (kspF i)
/-- The check for the ticks `s, s+1, ..., s+n-1` (as indices). -/
noncomputable def kokR (n : Nat) : Nat → Bool :=
  Nat.rec (fun _ => true) (fun _ ih i => Bool.rec (motive := fun _ => Bool) false (ih (Nat.succ i)) (kokI i)) n

/-! Equalities between the fast forms and the models. -/

theorem k_ite_tb {α : Sort _} (t k : Nat) (x y : α) :
    (if t.testBit k then x else y) =
      Bool.rec (motive := fun _ => α) x y (Nat.beq (Nat.land t (Nat.pow 2 k)) 0) := by
  have h : Nat.land t (Nat.pow 2 k) = (t.testBit k).toNat * 2 ^ k := Nat.and_two_pow t k
  cases hb : t.testBit k
  · rw [hb] at h
    simp only [Bool.toNat_false, Nat.zero_mul] at h
    rw [h]
    rfl
  · rw [hb] at h
    simp only [Bool.toNat_true, Nat.one_mul] at h
    have hne : Nat.beq (2 ^ k) 0 = false := by
      cases e : Nat.beq (2 ^ k) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e) (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos k))
    rw [h, hne]
    rfl

theorem k_pos (t : Nat) : B031.posPre t = kposD t := by
  unfold B031.posPre
  simp only [k_ite_tb]
  rfl

theorem k_neg (t : Nat) : B031.negVal t = knegD t := by
  unfold B031.negVal
  simp only [k_ite_tb]
  rfl

theorem k_sp (i : Nat) : kspF i = B031.sqrtPrice ((i : Int) - 443636) := by
  unfold kspF B031.sqrtPrice
  cases hb : Nat.ble 443636 i
  · have h : ¬ 443636 ≤ i := fun h => by rw [Nat.ble_eq_true_of_le h] at hb; cases hb
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ← k_neg]
    have : ((i : Int) - 443636).natAbs = 443636 - i := by omega
    rw [this]
    rfl
  · have h : 443636 ≤ i := Nat.le_of_ble_eq_true hb
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ← k_pos]
    have : ((i : Int) - 443636).toNat = i - 443636 := by omega
    rw [this]
    rfl

theorem klg_eq : ∀ d lo p, 2 ^ lo ≤ p → p < 2 ^ (lo + 2 ^ d) → klg d lo p = Nat.log2 p := by
  intro d
  induction d with
  | zero =>
    intro lo p h1 h2
    have hp : p ≠ 0 := by have := Nat.two_pow_pos lo; omega
    exact ((Nat.log2_eq_iff hp).mpr ⟨h1, by simpa using h2⟩).symm
  | succ d ih =>
    intro lo p h1 h2
    show Bool.rec (motive := fun _ => Nat) (klg d (lo + 2 ^ d) p) (klg d lo p)
      (Nat.blt p (2 ^ (lo + 2 ^ d))) = Nat.log2 p
    have e : lo + 2 ^ (d + 1) = lo + 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    cases hb : Nat.blt p (2 ^ (lo + 2 ^ d))
    · have h : ¬ p < 2 ^ (lo + 2 ^ d) := fun h => by
        rw [show Nat.blt p (2 ^ (lo + 2 ^ d)) = true from Nat.ble_eq_true_of_le h] at hb; cases hb
      exact ih _ _ (by omega) (by rw [e] at h2; exact h2)
    · exact ih _ _ h1 (Nat.le_of_ble_eq_true hb)

theorem klgT_eq (p : Nat) : klgT0_128 p = klg 7 0 p := rfl

theorem klgT_log2 (p : Nat) (h0 : 0 < p) (h1 : p < 2 ^ 128) : klgT0_128 p = Nat.log2 p := by
  rw [klgT_eq]
  exact klg_eq 7 0 p (by rw [Nat.pow_zero]; omega) (by simpa using h1)

theorem klp_zero (r acc : Nat) : klp 0 r acc = acc := rfl

theorem klp_succ (n r acc : Nat) :
    klp (n + 1) r acc = klp n (r * r / 2 ^ (63 + r * r / 2 ^ 127)) (acc * 2 + r * r / 2 ^ 127) := rfl

theorem k_frac (n : Nat) : ∀ r A, fracLoop n r (2 ^ (49 + n)) (2 ^ (50 + n) * A) = 2 ^ 50 * klp n r A := by
  induction n with
  | zero => intro r A; rfl
  | succ n ih =>
    intro r A
    rw [klp_succ, ← ih]
    show fracLoop n (sq r).2 (2 ^ (49 + (n + 1)) / 2) (2 ^ (50 + (n + 1)) * A + 2 ^ (49 + (n + 1)) * (sq r).1) = _
    have e1 : 2 ^ (49 + (n + 1)) / 2 = 2 ^ (49 + n) := by
      rw [show 49 + (n + 1) = (49 + n) + 1 by omega, Nat.pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    have e2 : 2 ^ (50 + (n + 1)) * A + 2 ^ (49 + (n + 1)) * (sq r).1 = 2 ^ (50 + n) * (A * 2 + (sq r).1) := by
      rw [show 50 + (n + 1) = (50 + n) + 1 by omega, show 49 + (n + 1) = 50 + n by omega, Nat.pow_succ]
      ring
    rw [e1, e2]
    rfl

theorem k_frac14 (r : Nat) : fracLoop 14 r (2 ^ 63) 0 / 2 ^ 32 = klp 14 r 0 * 262144 := by
  have h := k_frac 14 r 0
  simp only [Nat.mul_zero] at h
  rw [show (2 : Nat) ^ 63 = 2 ^ (49 + 14) by norm_num, h,
    show (2 : Nat) ^ 50 = 2 ^ 32 * 262144 by norm_num, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by norm_num),
    Nat.mul_comm]

theorem k_r0 (p m : Nat) : kr0F p m = if 64 ≤ m then p / 2 ^ (m - 63) else p * 2 ^ (63 - m) := by
  unfold kr0F
  cases hb : Nat.ble 64 m
  · have h : ¬ 64 ≤ m := fun h => by rw [Nat.ble_eq_true_of_le h] at hb; cases hb
    rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; rfl
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.le_of_ble_eq_true hb))]; rfl

theorem k_y (p : Nat) (h0 : 0 < p) (h1 : p < 2 ^ 128) :
    kyF p = Nat.log2 p * 2 ^ 32 + klp 14 (kr0F p (Nat.log2 p)) 0 * 262144 := by
  unfold kyF kyM
  rw [klgT_log2 p h0 h1]
  rfl

theorem k_log2x32 (p : Nat) (h0 : 0 < p) (h1 : p < 2 ^ 128) :
    log2x32 p = (kyF p : Int) - 274877906944 := by
  rw [k_y p h0 h1]
  unfold log2x32
  have e : r0 p = kr0F p (Nat.log2 p) := by rw [k_r0]; rfl
  rw [e, k_frac14]
  push_cast
  ring

/-! Monotonicity of `kyF`. -/

theorem k_inv (r : Nat) (h1 : 2 ^ 63 ≤ r) (h2 : r < 2 ^ 64) :
    r * r / 2 ^ 127 ≤ 1 ∧ 2 ^ 63 ≤ r * r / 2 ^ (63 + r * r / 2 ^ 127) ∧
      r * r / 2 ^ (63 + r * r / 2 ^ 127) < 2 ^ 64 := by
  have s1 : 2 ^ 63 * 2 ^ 63 ≤ r * r := Nat.mul_le_mul h1 h1
  have s2 : r * r < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' h2 h2
  generalize r * r = s at s1 s2
  norm_num at s1 s2 ⊢
  rcases Nat.lt_or_ge s 170141183460469231731687303715884105728 with h | h
  · have hb : s / 170141183460469231731687303715884105728 = 0 := by omega
    rw [hb]; norm_num; omega
  · have hb : s / 170141183460469231731687303715884105728 = 1 := by omega
    rw [hb]; norm_num; omega

theorem klp_lin (n : Nat) : ∀ r acc, klp n r acc = acc * 2 ^ n + klp n r 0 := by
  induction n with
  | zero => intro r acc; simp [klp_zero]
  | succ n ih =>
    intro r acc
    rw [klp_succ, klp_succ, ih, ih _ (0 * 2 + _)]
    ring

theorem klp_lt (n : Nat) : ∀ r, 2 ^ 63 ≤ r → r < 2 ^ 64 → klp n r 0 < 2 ^ n := by
  induction n with
  | zero => intro r _ _; simp [klp_zero]
  | succ n ih =>
    intro r h1 h2
    obtain ⟨hb, hr1, hr2⟩ := k_inv r h1 h2
    rw [klp_succ, klp_lin]
    have h3 := ih _ hr1 hr2
    have h4 : (0 * 2 + r * r / 2 ^ 127) * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
    have e : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    generalize klp n (r * r / 2 ^ (63 + r * r / 2 ^ 127)) 0 = x at *
    generalize (0 * 2 + r * r / 2 ^ 127) * 2 ^ n = A at *
    rw [e]
    omega

theorem klp_mono (n : Nat) : ∀ r r', 2 ^ 63 ≤ r → r ≤ r' → r' < 2 ^ 64 → klp n r 0 ≤ klp n r' 0 := by
  induction n with
  | zero => intro r r' _ _ _; simp [klp_zero]
  | succ n ih =>
    intro r r' h1 h12 h2
    obtain ⟨hb, hr1, hr2⟩ := k_inv r h1 (by omega)
    obtain ⟨hb', hr1', hr2'⟩ := k_inv r' (by omega) h2
    have hss : r * r ≤ r' * r' := Nat.mul_le_mul h12 h12
    have hbb : r * r / 2 ^ 127 ≤ r' * r' / 2 ^ 127 := Nat.div_le_div_right hss
    rw [klp_succ, klp_succ, klp_lin, klp_lin (r := r' * r' / _)]
    rcases Nat.lt_or_ge (r * r / 2 ^ 127) (r' * r' / 2 ^ 127) with h | h
    · have h3 := klp_lt n _ hr1 hr2
      have e0 : r * r / 2 ^ 127 = 0 := by omega
      have e1 : r' * r' / 2 ^ 127 = 1 := by omega
      have eA : (0 * 2 + r * r / 2 ^ 127) * 2 ^ n = 0 := by rw [e0]; simp
      have eB : (0 * 2 + r' * r' / 2 ^ 127) * 2 ^ n = 2 ^ n := by rw [e1]; simp
      rw [eA, eB]
      omega
    · have e : r * r / 2 ^ 127 = r' * r' / 2 ^ 127 := by omega
      have hle : r * r / 2 ^ (63 + r * r / 2 ^ 127) ≤ r' * r' / 2 ^ (63 + r' * r' / 2 ^ 127) := by
        rw [e]; exact Nat.div_le_div_right hss
      have h3 := ih _ _ hr1 hle hr2'
      have eA : (0 * 2 + r * r / 2 ^ 127) * 2 ^ n = (0 * 2 + r' * r' / 2 ^ 127) * 2 ^ n := by rw [e]
      rw [eA]
      omega

theorem k_r0_range (q : Nat) (hq : q ≠ 0) :
    2 ^ 63 ≤ kr0F q (Nat.log2 q) ∧ kr0F q (Nat.log2 q) < 2 ^ 64 := by
  have h1 := Nat.log2_self_le hq
  have h2 := Nat.lt_log2_self (n := q)
  generalize Nat.log2 q = m at h1 h2
  rw [k_r0]
  split
  · rename_i h
    obtain ⟨k, rfl⟩ : ∃ k, m = 63 + k := ⟨m - 63, by omega⟩
    rw [show 63 + k - 63 = k by omega]
    rw [Nat.pow_add] at h1
    rw [show 63 + k + 1 = 64 + k by omega, Nat.pow_add] at h2
    exact ⟨(Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr h1,
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr h2⟩
  · rename_i h
    have e1 : 2 ^ m * 2 ^ (63 - m) = 2 ^ 63 := by rw [← Nat.pow_add]; congr 1; omega
    have e2 : 2 ^ (m + 1) * 2 ^ (63 - m) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
    constructor
    · rw [← e1]; exact Nat.mul_le_mul_right _ h1
    · rw [← e2]; exact Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)

theorem k_r0_mono (q q' m : Nat) (h : q ≤ q') : kr0F q m ≤ kr0F q' m := by
  rw [k_r0, k_r0]
  split
  · exact Nat.div_le_div_right h
  · exact Nat.mul_le_mul_right _ h

theorem ky_mono (p : Nat) (h0 : 2 ≤ p) (h1 : p < 2 ^ 128) : kyF (p - 1) ≤ kyF p := by
  rw [k_y p (by omega) h1, k_y (p - 1) (by omega) (by omega)]
  have hm : Nat.log2 (p - 1) ≤ Nat.log2 p := by
    have := Nat.lt_log2_self (n := p)
    have := (Nat.log2_lt (n := p - 1) (k := Nat.log2 p + 1) (by omega)).mpr (by omega)
    omega
  obtain ⟨ra, rb⟩ := k_r0_range (p - 1) (by omega)
  obtain ⟨sa, sb⟩ := k_r0_range p (by omega)
  rcases Nat.lt_or_ge (Nat.log2 (p - 1)) (Nat.log2 p) with h | h
  · have := klp_lt 14 _ ra rb
    norm_num at this ⊢
    omega
  · have e : Nat.log2 (p - 1) = Nat.log2 p := by omega
    have hr : kr0F (p - 1) (Nat.log2 p) ≤ kr0F p (Nat.log2 p) := k_r0_mono _ _ _ (by omega)
    rw [e] at ra rb ⊢
    have := klp_mono 14 _ _ ra hr sb
    omega

/-! From the boolean checks to the statements. -/

theorem kokR_succ (n s : Nat) :
    kokR (n + 1) s = Bool.rec (motive := fun _ => Bool) false (kokR n (s + 1)) (kokI s) := rfl

theorem kokR_get : ∀ n s, kokR n s = true → ∀ k, k < n → kokI (s + k) = true := by
  intro n
  induction n with
  | zero => intro s _ k hk; omega
  | succ n ih =>
    intro s h k hk
    rw [kokR_succ] at h
    cases hI : kokI s
    · rw [hI] at h; cases h
    · rw [hI] at h
      rcases k with _ | k
      · exact hI
      · have := ih (s + 1) h k (by omega)
        rwa [show s + 1 + k = s + (k + 1) by omega] at this

theorem kokR_app (a b c s s' : Nat) (hc : a + b = c) (hs : s + a = s') (h1 : kokR a s = true)
    (h2 : kokR b s' = true) : kokR c s = true := by
  subst hc hs
  induction a generalizing s with
  | zero => simpa using h2
  | succ a ih =>
    rw [kokR_succ] at h1
    rw [show a + 1 + b = (a + b) + 1 by omega, kokR_succ]
    cases hI : kokI s
    · rw [hI] at h1; cases h1
    · rw [hI] at h1
      exact ih (s + 1) h1 (by rwa [show s + 1 + a = s + (a + 1) by omega])

theorem k_and {c x : Bool} (h : Bool.rec (motive := fun _ => Bool) false x c = true) :
    c = true ∧ x = true := by
  cases c
  · exact Bool.noConfusion h
  · exact ⟨rfl, h⟩

theorem kokYg_spec (a b c d e f i y : Nat) (h : kokYg a b c d e f i y = true) :
    i * b + c ≤ y * a + d ∧ y * a + e < i * b + f := by
  unfold kokYg at h
  obtain ⟨h3, h4⟩ := k_and h
  exact ⟨Nat.le_of_ble_eq_true h3, Nat.le_of_ble_eq_true h4⟩

theorem kokI_spec (i : Nat) (h : kokI i = true) :
    1 < kspF i ∧ kspF i < 340282366920938463463374607431768211456 ∧
    i * 18446744073709551616 + 16367293375974553117786112 ≤ kyF (kspF i) * 59543866431248 + 8183655547418973130974521 ∧
    kyF (kspF i) * 59543866431248 + 8183639753884210640715776 < i * 18446744073709551616 + 16367293560441993854881628 := by
  unfold kokI kokP at h
  generalize hc1 : Nat.blt 1 (kspF i) = c1 at h
  obtain ⟨h1, h⟩ := k_and h
  generalize hc2 : Nat.blt (kspF i) 340282366920938463463374607431768211456 = c2 at h
  obtain ⟨h2, h⟩ := k_and h
  obtain ⟨h3, h4⟩ := kokYg_spec _ _ _ _ _ _ _ _ h
  subst h1 h2
  exact ⟨Nat.le_of_ble_eq_true hc1, Nat.le_of_ble_eq_true hc2, h3, h4⟩

/-! The kernel computation: `decide +kernel` on blocks of 300 ticks (each becomes its own auxiliary
lemma, so the kernel caches stay small), chained with `kokR_app`, 64 blocks per theorem. -/

section
set_option maxRecDepth 100000

theorem kback (c : Nat) (h1 : kokR (c - 300) 0 = true) (h2 : kokR 300 (c - 300) = true)
    (hc : 300 ≤ c) : kokR c 0 = true :=
  kokR_app (c - 300) 300 c 0 (c - 300) (by omega) (by omega) h1 h2

theorem kc19200 : kokR 19200 0 = true := by
  iterate 63 refine kback _ ?_ (by decide +kernel) (by decide)
  decide +kernel

theorem kc38400 : kokR 38400 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc19200

theorem kc57600 : kokR 57600 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc38400

theorem kc76800 : kokR 76800 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc57600

theorem kc96000 : kokR 96000 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc76800

theorem kc115200 : kokR 115200 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc96000

theorem kc134400 : kokR 134400 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc115200

theorem kc153600 : kokR 153600 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc134400

theorem kc172800 : kokR 172800 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc153600

theorem kc192000 : kokR 192000 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc172800

theorem kc211200 : kokR 211200 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc192000

theorem kc230400 : kokR 230400 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc211200

theorem kc249600 : kokR 249600 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc230400

theorem kc268800 : kokR 268800 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc249600

theorem kc288000 : kokR 288000 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc268800

theorem kc307200 : kokR 307200 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc288000

theorem kc326400 : kokR 326400 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc307200

theorem kc345600 : kokR 345600 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc326400

theorem kc364800 : kokR 364800 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc345600

theorem kc384000 : kokR 384000 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc364800

theorem kc403200 : kokR 403200 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc384000

theorem kc422400 : kokR 422400 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc403200

theorem kc441600 : kokR 441600 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc422400

theorem kc460800 : kokR 460800 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc441600

theorem kc480000 : kokR 480000 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc460800

theorem kc499200 : kokR 499200 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc480000

theorem kc518400 : kokR 518400 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc499200

theorem kc537600 : kokR 537600 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc518400

theorem kc556800 : kokR 556800 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc537600

theorem kc576000 : kokR 576000 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc556800

theorem kc595200 : kokR 595200 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc576000

theorem kc614400 : kokR 614400 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc595200

theorem kc633600 : kokR 633600 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc614400

theorem kc652800 : kokR 652800 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc633600

theorem kc672000 : kokR 672000 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc652800

theorem kc691200 : kokR 691200 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc672000

theorem kc710400 : kokR 710400 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc691200

theorem kc729600 : kokR 729600 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc710400

theorem kc748800 : kokR 748800 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc729600

theorem kc768000 : kokR 768000 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc748800

theorem kc787200 : kokR 787200 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc768000

theorem kc806400 : kokR 806400 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc787200

theorem kc825600 : kokR 825600 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc806400

theorem kc844800 : kokR 844800 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc825600

theorem kc864000 : kokR 864000 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc844800

theorem kc883200 : kokR 883200 0 = true := by
  iterate 64 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc864000

theorem kc887273 : kokR 887273 0 = true := by
  refine kokR_app 887100 173 887273 0 887100 rfl rfl ?_ (by decide +kernel)
  iterate 13 refine kback _ ?_ (by decide +kernel) (by decide)
  exact kc883200

end

theorem kall : kokR 887273 0 = true := kc887273

theorem k_all_get (i : Nat) (hi : i < 887273) : kokI i = true := by
  have h := kokR_get 887273 0 kall i hi
  rwa [Nat.zero_add] at h

/-- Per-tick certificate, upper estimate: at the price of tick `t`, `tick_high` is at least `t`. -/
theorem checkHigh (t : Int) (h1 : MIN_TICK ≤ t) (h2 : t ≤ MAX_TICK) :
    t ≤ tickHigh (B031.sqrtPrice t) := by
  unfold MIN_TICK at h1
  unfold MAX_TICK at h2
  obtain ⟨i, rfl⟩ : ∃ i : Nat, t = (i : Int) - 443636 := ⟨(t + 443636).toNat, by omega⟩
  obtain ⟨hp1, hp2, hH, -⟩ := kokI_spec i (k_all_get i (by omega))
  rw [k_sp] at hp1 hp2 hH
  generalize B031.sqrtPrice ((i : Int) - 443636) = p at *
  unfold tickHigh LOG_B_2_X32 ERR_HI
  rw [k_log2x32 p (by omega) (by norm_num; omega)]
  generalize kyF p = y at *
  rw [show (2 : Int) ^ 64 = 18446744073709551616 by norm_num]
  omega

/-- Per-tick certificate, lower estimate: just below the price of tick `t + 1`, `tick_low` is at most `t`. -/
theorem checkLow (t : Int) (h1 : MIN_TICK ≤ t) (h2 : t < MAX_TICK) :
    tickLow (B031.sqrtPrice (t + 1) - 1) ≤ t := by
  unfold MIN_TICK at h1
  unfold MAX_TICK at h2
  obtain ⟨i, hi⟩ : ∃ i : Nat, t + 1 = (i : Int) - 443636 := ⟨(t + 1 + 443636).toNat, by omega⟩
  rw [hi]
  obtain ⟨hp1, hp2, -, hL⟩ := kokI_spec i (k_all_get i (by omega))
  have hm := ky_mono (kspF i) (by omega) (by norm_num; omega)
  rw [k_sp] at hp1 hp2 hL hm
  generalize B031.sqrtPrice ((i : Int) - 443636) = p at *
  unfold tickLow LOG_B_2_X32 ERR_LO
  rw [k_log2x32 (p - 1) (by omega) (by norm_num; omega)]
  generalize kyF p = y at *
  generalize kyF (p - 1) = y' at *
  rw [show (2 : Int) ^ 64 = 18446744073709551616 by norm_num]
  omega

/-! Proof helpers for `tick_bounds` and `answer_correct`. -/

theorem fracLoop_acc : ∀ (n r bit acc : Nat), fracLoop n r bit acc = acc + fracLoop n r bit 0 := by
  intro n
  induction n with
  | zero => intro r bit acc; simp [fracLoop]
  | succ n ih =>
    intro r bit acc
    simp only [fracLoop]
    rw [ih _ _ (acc + _), ih _ _ (0 + _)]
    omega

theorem fracLoop_succ (n r bit : Nat) :
    fracLoop (n + 1) r bit 0 = bit * (sq r).1 + fracLoop n (sq r).2 (bit / 2) 0 := by
  simp only [fracLoop]
  rw [fracLoop_acc, Nat.zero_add]

theorem sq_fst_le (r : Nat) (h : r < 2 ^ 64) : (sq r).1 ≤ 1 := by
  have h2 : r * r < 2 ^ 128 :=
    calc r * r < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' h h
      _ = 2 ^ 128 := by norm_num
  show r * r / 2 ^ 127 ≤ 1
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 127)]
  have : (1 + 1) * 2 ^ 127 = 2 ^ 128 := by norm_num
  omega

theorem sq_snd_lt (r : Nat) (h : r < 2 ^ 64) : (sq r).2 < 2 ^ 64 := by
  have h2 : r * r < 2 ^ 128 :=
    calc r * r < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' h h
      _ = 2 ^ 128 := by norm_num
  have hb := sq_fst_le r h
  show r * r / 2 ^ (63 + r * r / 2 ^ 127) < 2 ^ 64
  have hb' : r * r / 2 ^ 127 ≤ 1 := hb
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb' with e | e
  · rw [e, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    have : r * r < 2 ^ 127 := by
      by_contra hc
      have := Nat.div_pos (Nat.le_of_not_lt hc) (Nat.two_pow_pos 127)
      omega
    have : 2 ^ 64 * 2 ^ (63 + 0) = 2 ^ 127 := by norm_num
    omega
  · rw [e, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    have : 2 ^ 64 * 2 ^ (63 + 1) = 2 ^ 128 := by norm_num
    omega

theorem sq_fst_mono {r r' : Nat} (h : r ≤ r') : (sq r).1 ≤ (sq r').1 :=
  Nat.div_le_div_right (Nat.mul_le_mul h h)

theorem sq_snd_mono {r r' : Nat} (h : r ≤ r') (e : (sq r).1 = (sq r').1) : (sq r).2 ≤ (sq r').2 := by
  show r * r / 2 ^ (63 + (sq r).1) ≤ r' * r' / 2 ^ (63 + (sq r').1)
  rw [e]
  exact Nat.div_le_div_right (Nat.mul_le_mul h h)

/-- The accumulated fraction never exceeds `2*bit - 1`. -/
theorem fracLoop_bound : ∀ (n r bit : Nat), r < 2 ^ 64 → fracLoop n r bit 0 ≤ 2 * bit - 1 := by
  intro n
  induction n with
  | zero => intro r bit _; simp [fracLoop]
  | succ n ih =>
    intro r bit hr
    rw [fracLoop_succ]
    have h1 := ih (sq r).2 (bit / 2) (sq_snd_lt r hr)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (sq_fst_le r hr) with e | e
    · rw [e]; omega
    · rw [e]; omega

/-- The fraction loop is monotone in the mantissa (below `2^64`). -/
theorem fracLoop_mono : ∀ (n r r' bit : Nat), r ≤ r' → r' < 2 ^ 64 →
    fracLoop n r bit 0 ≤ fracLoop n r' bit 0 := by
  intro n
  induction n with
  | zero => intro r r' bit _ _; simp [fracLoop]
  | succ n ih =>
    intro r r' bit h hr'
    have hr : r < 2 ^ 64 := Nat.lt_of_le_of_lt h hr'
    rw [fracLoop_succ, fracLoop_succ]
    have hb := sq_fst_mono h
    have hb' := sq_fst_le r' hr'
    rcases Nat.lt_or_eq_of_le hb with hlt | heq
    · have e0 : (sq r).1 = 0 := by omega
      have e1 : (sq r').1 = 1 := by omega
      rw [e0, e1]
      have := fracLoop_bound n (sq r).2 (bit / 2) (sq_snd_lt r hr)
      omega
    · rw [heq]
      have := ih (sq r).2 (sq r').2 (bit / 2) (sq_snd_mono h heq) (sq_snd_lt r' hr')
      omega

theorem r0_lt (p : Nat) : r0 p < 2 ^ 64 := by
  have hlt : p < 2 ^ (Nat.log2 p + 1) := Nat.lt_log2_self
  unfold r0
  simp only
  split
  · rename_i h
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    have : 64 + (Nat.log2 p - 63) = Nat.log2 p + 1 := by omega
    rw [this]; exact hlt
  · rename_i h
    have : 2 ^ (Nat.log2 p + 1) * 2 ^ (63 - Nat.log2 p) = 2 ^ 64 := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [← this]
    exact Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)

theorem r0_mono {p q : Nat} (hpq : p ≤ q) (e : Nat.log2 p = Nat.log2 q) : r0 p ≤ r0 q := by
  unfold r0
  simp only
  rw [e]
  split
  · exact Nat.div_le_div_right hpq
  · exact Nat.mul_le_mul_right _ hpq

theorem log2_mono {p q : Nat} (hp : p ≠ 0) (hpq : p ≤ q) : Nat.log2 p ≤ Nat.log2 q :=
  (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le hp) hpq)

theorem frac_lt (p : Nat) : fracLoop 14 (r0 p) (2 ^ 63) 0 / 2 ^ 32 < 2 ^ 32 := by
  have := fracLoop_bound 14 (r0 p) (2 ^ 63) (r0_lt p)
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  have : 2 ^ 32 * 2 ^ 32 = 2 * 2 ^ 63 := by norm_num
  omega

/-- `log2x32` is monotone on positive prices. -/
theorem log2x32_mono {p q : Nat} (hp : 0 < p) (hpq : p ≤ q) : log2x32 p ≤ log2x32 q := by
  have hp0 : p ≠ 0 := by omega
  have hq0 : q ≠ 0 := by omega
  have hL := log2_mono hp0 hpq
  have fp := frac_lt p
  have fq := frac_lt q
  unfold log2x32
  rcases Nat.lt_or_eq_of_le hL with hlt | heq
  · generalize fracLoop 14 (r0 p) (2 ^ 63) 0 / 2 ^ 32 = a at fp ⊢
    generalize fracLoop 14 (r0 q) (2 ^ 63) 0 / 2 ^ 32 = b at fq ⊢
    generalize Nat.log2 p = lp at hlt ⊢
    generalize Nat.log2 q = lq at hlt ⊢
    have e : (2 : Int) ^ 32 = 4294967296 := by norm_num
    have e' : (2 : Nat) ^ 32 = 4294967296 := by norm_num
    rw [e]; rw [e'] at fp fq
    omega
  · rw [heq]
    have := fracLoop_mono 14 (r0 p) (r0 q) (2 ^ 63) (r0_mono hpq heq) (r0_lt q)
    have := Nat.div_le_div_right (c := 2 ^ 32) this
    have : ((fracLoop 14 (r0 p) (2 ^ 63) 0 / 2 ^ 32 : Nat) : Int) ≤
        ((fracLoop 14 (r0 q) (2 ^ 63) 0 / 2 ^ 32 : Nat) : Int) := by exact_mod_cast this
    omega

/-- `tickLow` is monotone on positive prices. -/
theorem tickLow_mono {p q : Nat} (hp : 0 < p) (hpq : p ≤ q) : tickLow p ≤ tickLow q := by
  unfold tickLow
  apply Int.ediv_le_ediv (by norm_num)
  have := log2x32_mono hp hpq
  unfold LOG_B_2_X32
  omega

/-- `tickHigh` is monotone on positive prices. -/
theorem tickHigh_mono {p q : Nat} (hp : 0 < p) (hpq : p ≤ q) : tickHigh p ≤ tickHigh q := by
  unfold tickHigh
  apply Int.ediv_le_ediv (by norm_num)
  have := log2x32_mono hp hpq
  unfold LOG_B_2_X32
  omega

theorem tickLow_le_tickHigh (p : Nat) : tickLow p ≤ tickHigh p := by
  unfold tickLow tickHigh ERR_LO ERR_HI
  generalize log2x32 p * LOG_B_2_X32 = y
  omega

theorem tickHigh_le_tickLow_succ (p : Nat) : tickHigh p ≤ tickLow p + 1 := by
  unfold tickLow tickHigh ERR_LO ERR_HI
  generalize log2x32 p * LOG_B_2_X32 = y
  omega

theorem tickLow_MIN : tickLow MIN_SQRT = -443637 := by decide +kernel
theorem tickHigh_MIN : tickHigh MIN_SQRT = -443636 := by decide +kernel
theorem tickLow_MAX : tickLow MAX_SQRT = 443635 := by decide +kernel
theorem tickHigh_MAX : tickHigh MAX_SQRT = 443636 := by decide +kernel
theorem sqrtPrice_MIN : B031.sqrtPrice (-443636) = MIN_SQRT := by decide +kernel
theorem sqrtPrice_MAX : B031.sqrtPrice 443636 = MAX_SQRT := by decide +kernel
theorem MIN_SQRT_pos : 0 < MIN_SQRT := by decide

/-- Valid ticks have price at least `MIN_SQRT`. -/
theorem sqrtPrice_ge_MIN (t : Int) (h1 : MIN_TICK ≤ t) (h2 : t ≤ MAX_TICK) :
    MIN_SQRT ≤ B031.sqrtPrice t := by
  rcases Int.lt_or_eq_of_le h1 with h | h
  · have := B031.sqrtPrice_strictMono (-443636) t (by decide) h h2
    rw [sqrtPrice_MIN] at this
    exact Nat.le_of_lt this
  · rw [← h]; exact sqrtPrice_MIN.ge

/-- Ranges the code needs: `tick_low`/`tick_high` fit in `i32`, and `tick_high` is a valid tick
(so `sqrt_price_from_tick_index (tick_high)` returns). -/
theorem tick_bounds (p : Nat) (h1 : MIN_SQRT ≤ p) (h2 : p ≤ MAX_SQRT) :
    MIN_TICK - 1 ≤ tickLow p ∧ tickLow p ≤ tickHigh p ∧ tickHigh p ≤ tickLow p + 1 ∧
    MIN_TICK ≤ tickHigh p ∧ tickHigh p ≤ MAX_TICK := by
  have hp : 0 < p := Nat.lt_of_lt_of_le MIN_SQRT_pos h1
  have a1 := tickLow_mono MIN_SQRT_pos h1
  have a2 := tickHigh_mono MIN_SQRT_pos h1
  have a3 := tickHigh_mono hp h2
  rw [tickLow_MIN] at a1
  rw [tickHigh_MIN] at a2
  rw [tickHigh_MAX] at a3
  have a4 := tickLow_le_tickHigh p
  have a5 := tickHigh_le_tickLow_succ p
  unfold MIN_TICK MAX_TICK
  omega

/-- The bounty claim on the model: the answer is the highest valid tick whose price is at or below `p`. -/
theorem answer_correct (p : Nat) (h1 : MIN_SQRT ≤ p) (h2 : p ≤ MAX_SQRT) :
    MIN_TICK ≤ answer p ∧ answer p ≤ MAX_TICK ∧ B031.sqrtPrice (answer p) ≤ p ∧
    (answer p < MAX_TICK → p < B031.sqrtPrice (answer p + 1)) := by
  classical
  have hp : 0 < p := Nat.lt_of_lt_of_le MIN_SQRT_pos h1
  obtain ⟨b1, b2, b3, b4, b5⟩ := tick_bounds p h1 h2
  -- the greatest valid tick whose price is at most `p`
  let P : Nat → Prop := fun k => MIN_TICK + k = MAX_TICK ∨ p < B031.sqrtPrice (MIN_TICK + k + 1)
  have hex : ∃ k, P k := ⟨887272, Or.inl (by decide)⟩
  have hkmax : Nat.find hex ≤ 887272 := Nat.find_min' hex (Or.inl (by decide))
  have hspec := Nat.find_spec hex
  set k := Nat.find hex with hk
  set T : Int := MIN_TICK + k with hT
  have T1 : MIN_TICK ≤ T := by omega
  have T2 : T ≤ MAX_TICK := by unfold MIN_TICK MAX_TICK at *; omega
  have T3 : T < MAX_TICK → p < B031.sqrtPrice (T + 1) := by
    intro h
    rcases hspec with h' | h'
    · omega
    · exact h'
  have T4 : B031.sqrtPrice T ≤ p := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · have : T = -443636 := by rw [hT, h0]; rfl
      rw [this, sqrtPrice_MIN]; exact h1
    · have hn := Nat.find_min hex (show k - 1 < k by omega)
      simp only [P, not_or, not_lt] at hn
      have e : MIN_TICK + ((k - 1 : Nat) : Int) + 1 = T := by rw [hT]; push_cast [Nat.cast_sub (show 1 ≤ k by omega)]; ring
      rw [e] at hn
      exact hn.2
  -- `T` lies between `tickLow p` and `tickHigh p`
  have U1 : T ≤ tickHigh p := by
    have c := checkHigh T T1 T2
    have hpos : 0 < B031.sqrtPrice T := Nat.lt_of_lt_of_le MIN_SQRT_pos (sqrtPrice_ge_MIN T T1 T2)
    exact Int.le_trans c (tickHigh_mono hpos T4)
  have U2 : tickLow p ≤ T := by
    rcases Int.lt_or_eq_of_le T2 with h | h
    · have c := checkLow T T1 h
      have := T3 h
      exact Int.le_trans (tickLow_mono hp (by omega)) c
    · omega
  have hans : answer p = T := by
    unfold answer
    split
    · omega
    · split
      · rename_i _ hle
        by_contra hne
        have hTl : T = tickLow p := by omega
        have := T3 (by omega)
        have e : T + 1 = tickHigh p := by omega
        rw [e] at this
        omega
      · rename_i _ hle
        by_contra hne
        have hTh : T = tickHigh p := by omega
        rw [hTh] at T4
        exact hle T4
  rw [hans]
  exact ⟨T1, T2, T4, T3⟩

end B032

open Aeneas Aeneas.Std Result orca_whirlpool_math

namespace B031Proof

theorem U64_MAX_eq : math.u256_math.U64_MAX = ok (UScalar.cast .U128 core.num.U64.MAX) := by
  unfold math.u256_math.U64_MAX; rfl

theorem RES_eq : math.u256_math.U64_RESOLUTION = 64#u32 := by
  unfold math.u256_math.U64_RESOLUTION; rfl

theorem and_rmax (n : Nat) : n &&& U64.rMax = n % 18446744073709551616 := by
  rw [show U64.rMax = 2^64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem u128_lt (x : U128) : x.val < 340282366920938463463374607431768211456 := by
  have := x.hBounds; simpa using this

theorem and_max (x : U128) : (x &&& UScalar.cast .U128 core.num.U64.MAX).val = x.val % 2 ^ 64 := by
  have : U64.rMax = 2 ^ 64 - 1 := rfl
  simp [core.num.U64.MAX, this]
  rw [show (18446744073709551615:Nat) = 2^64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem lo_u128_spec (x : U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 x ⦃ r => r.val = x.val % 2 ^ 64 ⦄ := by
  simp only [U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128, U64_MAX_eq, bind_ok]
  simp [WP.spec_ok]
  rw [and_rmax]

theorem hi_u128_spec (x : U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 x ⦃ r => r.val = x.val / 2 ^ 64 ⦄ := by
  simp only [U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128, RES_eq]
  apply WP.spec_mono (UScalar.ShiftRight_spec x 64#u32 (by simp))
  intro z hz; rw [hz.1]; simp [Nat.shiftRight_eq_div_pow]

theorem lo_spec (x : U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo x ⦃ r => r.val = x.val % 2 ^ 64 ⦄ := by
  simp only [U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo, U64_MAX_eq, lift, bind_ok]
  simp [WP.spec_ok]
  rw [and_rmax, Nat.mod_mod]

theorem hi_spec (x : U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi x ⦃ r => r.val = x.val / 2 ^ 64 ⦄ := by
  simp only [U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi, RES_eq]
  apply WP.spec_bind (UScalar.ShiftRight_spec x 64#u32 (by simp))
  intro z hz
  simp [WP.spec_ok]
  rw [hz.1, Nat.shiftRight_eq_div_pow]
  have := u128_lt x
  have h64 : (64#u32).val = 64 := by simp
  rw [h64]; omega

theorem or_add (a b k : Nat) (hb : b < 2 ^ k) : (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb]

theorem hi_lo_spec (a b : U64) :
    math.u256_math.hi_lo a b ⦃ r => r.val = a.val * 2 ^ 64 + b.val ⦄ := by
  simp only [math.u256_math.hi_lo, RES_eq, lift, bind_ok]
  apply WP.spec_bind (UScalar.ShiftLeft_spec (UScalar.cast .U128 a) 64#u32 _ (by simp) rfl)
  intro c hc
  simp [WP.spec_ok]
  simp only [UScalar.val_or, hc.1]
  have ha := a.hBounds; have hb := b.hBounds
  have hs : U128.size = 2^128 := by simp [U128.size, U128.numBits]
  simp [hs] at *
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), or_add _ _ _ (by simpa using hb)]; rfl

def dg (a : math.u256_math.U256Muldiv) (i : Nat) : Nat := (a.items.val.getD i 0#u64).val

def V (a : math.u256_math.U256Muldiv) : Nat := dg a 0 + dg a 1 * 2 ^ 64 + dg a 2 * 2 ^ 128 + dg a 3 * 2 ^ 192

theorem new_spec (h l : U128) : math.u256_math.U256Muldiv.new h l ⦃ r =>
    dg r 0 = l.val % 2 ^ 64 ∧ dg r 1 = l.val / 2 ^ 64 ∧ dg r 2 = h.val % 2 ^ 64 ∧ dg r 3 = h.val / 2 ^ 64 ⦄ := by
  unfold math.u256_math.U256Muldiv.new
  apply WP.spec_bind (lo_spec l); intro a0 h0
  apply WP.spec_bind (hi_spec l); intro a1 h1
  apply WP.spec_bind (lo_spec h); intro a2 h2
  apply WP.spec_bind (hi_spec h); intro a3 h3
  simp only [WP.spec_ok, dg, Array.make]
  simp [h0, h1, h2, h3]

theorem U128_max_eq : UScalar.max .U128 = 2 ^ 128 - 1 := by simp [UScalar.max, UScalarTy.numBits, U128.max, U128.numBits]

theorem mul64 (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : a * b ≤ UScalar.max .U128 := by
  rw [U128_max_eq]
  have := Nat.mul_lt_mul'' ha hb
  rw [← pow_add] at this; omega

theorem mul_arith (B vh nh c0 a1 b0 : Nat) :
    (vh * nh + (c0 / B + a1 % B + b0 % B) / B + a1 / B + b0 / B) * B ^ 2 +
      ((c0 / B + a1 % B + b0 % B) % B) * B + c0 % B = vh * nh * B ^ 2 + (a1 + b0) * B + c0 := by
  have h0 := Nat.div_add_mod c0 B; have h1 := Nat.div_add_mod a1 B; have h2 := Nat.div_add_mod b0 B
  generalize c0 / B = q0, c0 % B = r0 at *
  generalize a1 / B = q1, a1 % B = r1 at *
  generalize b0 / B = q2, b0 % B = r2 at *
  subst h0 h1 h2
  have h3 := Nat.div_add_mod (q0 + r1 + r2) B
  generalize (q0 + r1 + r2) / B = q3, (q0 + r1 + r2) % B = r3 at *
  have h4 : (B * q3 + r3) * B = (q0 + r1 + r2) * B := by rw [h3]
  nlinarith [h4]

theorem mul_u256_spec (v n : U128) : math.u256_math.mul_u256 v n ⦃ r => V r = v.val * n.val ⦄ := by
  unfold math.u256_math.mul_u256
  have hv := u128_lt v; have hn := u128_lt n
  apply WP.spec_bind (lo_u128_spec v); intro i hi
  apply WP.spec_bind (lo_u128_spec n); intro i1 hi1
  have hil : i.val < 2 ^ 64 := by rw [hi]; omega
  have hi1l : i1.val < 2 ^ 64 := by rw [hi1]; omega
  apply WP.spec_bind (UScalar.mul_spec (mul64 _ _ hil hi1l)); intro c0 hc0
  apply WP.spec_bind (hi_u128_spec n); intro i2 hi2
  have hi2l : i2.val < 2 ^ 64 := by rw [hi2]; omega
  apply WP.spec_bind (UScalar.mul_spec (mul64 _ _ hil hi2l)); intro a1 ha1
  apply WP.spec_bind (hi_u128_spec v); intro i3 hi3
  have hi3l : i3.val < 2 ^ 64 := by rw [hi3]; omega
  apply WP.spec_bind (UScalar.mul_spec (mul64 _ _ hi3l hi1l)); intro b0 hb0
  apply WP.spec_bind (hi_u128_spec c0); intro i4 hi4
  apply WP.spec_bind (lo_u128_spec a1); intro i5 hi5
  have hc0l := u128_lt c0
  apply WP.spec_bind (UScalar.add_spec (by rw [U128_max_eq, hi4, hi5]; omega)); intro i6 hi6
  apply WP.spec_bind (lo_u128_spec b0); intro i7 hi7
  apply WP.spec_bind (UScalar.add_spec (by rw [U128_max_eq, hi6, hi7, hi4, hi5]; omega)); intro c1 hc1
  apply WP.spec_bind (lo_spec c1); intro i8 hi8
  apply WP.spec_bind (lo_spec c0); intro i9 hi9
  apply WP.spec_bind (hi_lo_spec i8 i9); intro c01 hc01
  have key := mul_arith (2 ^ 64) i3.val i2.val c0.val a1.val b0.val
  have hvn : v.val * n.val = i3.val * i2.val * (2 ^ 64) ^ 2 + (a1.val + b0.val) * 2 ^ 64 + c0.val := by
    rw [ha1, hb0, hc0, hi, hi1, hi2, hi3]
    have e1 := Nat.div_add_mod v.val (2 ^ 64); have e2 := Nat.div_add_mod n.val (2 ^ 64)
    generalize v.val / 2 ^ 64 = p1, v.val % 2 ^ 64 = p2 at *
    generalize n.val / 2 ^ 64 = p3, n.val % 2 ^ 64 = p4 at *
    rw [← e1, ← e2]; ring
  have hprod : v.val * n.val < 2 ^ 256 := by
    have := Nat.mul_lt_mul'' hv hn; norm_num at this ⊢; exact this
  rw [← hvn] at key
  rw [← hi4, ← hi5, ← hi7] at key
  rw [show i4.val + i5.val + i7.val = c1.val by rw [hc1, hi6]] at key
  have hC : i3.val * i2.val + c1.val / 2 ^ 64 + a1.val / 2 ^ 64 + b0.val / 2 ^ 64 < 2 ^ 128 := by
    generalize i3.val * i2.val + c1.val / 2 ^ 64 + a1.val / 2 ^ 64 + b0.val / 2 ^ 64 = C at key ⊢
    by_contra hc
    have h1 := Nat.mul_le_mul_right ((2 ^ 64) ^ 2) (not_lt.mp hc)
    have h2 : C * (2 ^ 64) ^ 2 ≤ v.val * n.val := by
      rw [← key]; exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have h3 : (2:Nat) ^ 128 * (2 ^ 64) ^ 2 = 2 ^ 256 := by norm_num
    have := h1.trans h2; rw [h3] at this
    exact absurd hprod (not_lt.mpr this)
  apply WP.spec_bind (UScalar.mul_spec (mul64 _ _ hi3l hi2l)); intro i10 hi10
  apply WP.spec_bind (hi_u128_spec c1); intro i11 hi11
  apply WP.spec_bind (UScalar.add_spec (by rw [U128_max_eq, hi10, hi11]; omega)); intro i12 hi12
  apply WP.spec_bind (hi_u128_spec a1); intro i13 hi13
  apply WP.spec_bind (UScalar.add_spec (by rw [U128_max_eq, hi12, hi10, hi11, hi13]; omega)); intro i14 hi14
  apply WP.spec_bind (hi_u128_spec b0); intro i15 hi15
  apply WP.spec_bind (UScalar.add_spec (by rw [U128_max_eq, hi14, hi12, hi10, hi11, hi13, hi15]; omega)); intro c11 hc11
  apply WP.spec_mono (new_spec c11 c01)
  rintro r ⟨d0, d1, d2, d3⟩
  have hc11' : c11.val = i3.val * i2.val + c1.val / 2 ^ 64 + a1.val / 2 ^ 64 + b0.val / 2 ^ 64 := by
    rw [hc11, hi14, hi12, hi10, hi11, hi13, hi15]
  have hi8l : i8.val < 2 ^ 64 := by rw [hi8]; omega
  have hi9l : i9.val < 2 ^ 64 := by rw [hi9]; omega
  rw [V, d0, d1, d2, d3, hc01, ← key, ← hc11', ← hi8, ← hi9]
  have e1 := Nat.div_add_mod c11.val (2 ^ 64)
  generalize c11.val / 2 ^ 64 = p, c11.val % 2 ^ 64 = q at e1
  rw [← e1]
  omega

theorem range_next (a b : Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨a, b⟩ = if h : a.val < b.val then
      ok (some a, ⟨UScalar.ofNatCore (a.val + 1) (by have := b.hBounds; omega), b⟩)
      else ok (none, ⟨a, b⟩) := by
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepUsize, core.iter.range.UScalarStep,
    liftFun2, bind_ok]
  by_cases h : a.val < b.val
  · have h1 : a.val < UScalar.max .Usize := by have := b.hBounds; scalar_tac
    split
    · simp [core.iter.range.UScalarStep.forward_checked, h1, bind_ok, core.clone.impls.CloneUsize.clone]
    · rename_i hc; exact absurd (decide_eq_true h) hc
  · split
    · rename_i hc; exact absurd (of_decide_eq_true hc) h
    · simp

theorem NUM_eq : math.u256_math.NUM_WORDS = 4#usize := by
  unfold math.u256_math.NUM_WORDS; rfl

theorem idx_spec (a : Std.Array U64 4#usize) (i : Usize) (hi : i.val < 4) :
    Array.index_usize a i ⦃ x => x.val = (a.val.getD i.val 0#u64).val ⦄ := by
  apply WP.spec_mono (Array.index_usize_spec a i (by simpa using hi))
  intro x hx; rw [hx, List.getD_eq_getElem]

theorem upd_spec (a : Std.Array U64 4#usize) (i : Usize) (x : U64) (hi : i.val < 4) :
    Array.update a i x ⦃ a' => ∀ k, (a'.val.getD k 0#u64).val =
      if k = i.val then x.val else (a.val.getD k 0#u64).val ⦄ := by
  apply WP.spec_mono (Array.update_spec a i x (by simpa using hi))
  intro a' ha' k; subst ha'
  simp only [Array.set_val_eq, List.getD_eq_getElem?_getD]
  by_cases hk : k = i.val
  · subst hk; have : i.val < a.val.length := by simpa using hi
    rw [List.getElem?_set_self this]; simp
  · simp [hk, List.getElem?_set_ne (Ne.symm hk)]

theorem dg_ge (a : math.u256_math.U256Muldiv) (i : Nat) (h : 4 ≤ i) : dg a i = 0 := by
  have hl : a.items.val.length = 4 := by simp
  simp [dg, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : a.items.val.length ≤ i)]

theorem dg_lt (a : math.u256_math.U256Muldiv) (i : Nat) : dg a i < 2 ^ 64 := by
  have := (a.items.val.getD i 0#u64).hBounds
  simpa [dg] using this

theorem usize_sub (x y : Usize) (h : y.val ≤ x.val) : (x - y) ⦃ z => z.val = x.val - y.val ⦄ := by
  apply WP.spec_mono (UScalar.sub_spec h); intro z hz; omega

theorem usize_add (x y : Usize) (h : x.val + y.val ≤ 10) : (x + y) ⦃ z => z.val = x.val + y.val ⦄ := by
  apply WP.spec_mono (UScalar.add_spec (by scalar_tac)); intro z hz; exact hz

theorem swr_spec (a : math.u256_math.U256Muldiv) : math.u256_math.U256Muldiv.shift_word_right a ⦃ r =>
    ∀ i, dg r i = if i < 3 then dg a (i + 1) else 0 ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_word_right math.u256_math.U256Muldiv.shift_word_right_loop
  apply WP.spec_bind (new_spec 0#u128 0#u128); rintro res ⟨d0, d1, d2, d3⟩
  rw [NUM_eq]
  apply WP.spec_bind (usize_sub 4#usize 1#usize (by simp)); intro e he
  simp at he d0 d1 d2 d3
  apply loop.spec_decr_nat (fun p => 3 - p.1.start.val)
    (fun p => p.1.end.val = 3 ∧ p.1.start.val ≤ 3 ∧ (∀ i, i < p.1.start.val → dg p.2 i = dg a (i + 1)) ∧
      ∀ i, p.1.start.val ≤ i → dg p.2 i = 0)
  · rintro ⟨⟨st, en⟩, cur⟩ ⟨hen, hst, hlo, hhi⟩
    simp only at hen hst hlo hhi ⊢
    simp only [math.u256_math.U256Muldiv.shift_word_right_loop.body, range_next]
    split
    · rename_i hlt
      simp only [bind_ok]
      apply WP.spec_bind (usize_add st 1#usize (by simp; omega)); intro i1 hi1
      simp at hi1
      apply WP.spec_bind (idx_spec a.items i1 (by omega)); intro i2 hi2
      apply WP.spec_bind (upd_spec cur.items st i2 (by omega)); intro a' ha'
      simp only [WP.spec_ok]
      refine ⟨⟨hen, by simp; omega, ?_, ?_⟩, by simp; omega⟩
      · intro i hi; simp at hi
        simp only [dg]; rw [ha']
        by_cases him : i = st.val
        · subst him; simp only [if_pos rfl]; rw [hi2, hi1]; rfl
        · rw [if_neg him]; exact hlo i (by omega)
      · intro i hi; simp at hi
        simp only [dg]; rw [ha', if_neg (by omega)]; exact hhi i (by omega)
    · rename_i hlt
      simp only [bind_ok]
      refine (WP.spec_ok (ControlFlow.done cur)).mpr ?_
      intro i
      split
      · exact hlo i (by omega)
      · exact hhi i (by omega)
  · refine ⟨he, by simp, fun i hi => by simp at hi, fun i _ => ?_⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | hi
    · exact d0
    · exact d1
    · exact d2
    · exact d3
    · exact dg_ge _ _ hi

theorem shr_word (x y s : Nat) (hx : x < 2 ^ 64) (hs : s ≤ 64) :
    (x >>> s) ||| (y <<< (64 - s)) % 2 ^ 64 = x / 2 ^ s + (y % 2 ^ s) * 2 ^ (64 - s) := by
  have hP : (2:Nat) ^ 64 = 2 ^ s * 2 ^ (64 - s) := by rw [← pow_add]; congr 1; omega
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, hP, Nat.mul_mod_mul_right, Nat.lor_comm]
  rw [or_add _ _ _ ?_]; · ring
  rw [hP] at hx
  exact Nat.div_lt_of_lt_mul hx

theorem copy_spec (a : math.u256_math.U256Muldiv) :
    math.u256_math.U256Muldiv.copy a ⦃ r => dg r = dg a ⦄ := by
  unfold math.u256_math.U256Muldiv.copy
  simp only [lift, bind_ok, Array.to_slice_mut, Array.to_slice]
  simp only [core.slice.Slice.copy_from_slice]
  simp [Slice.len]
  funext i
  simp [dg, Array.from_slice]

theorem loop1_spec (s : U32) (hs0 : 0 < s.val) (hs : s.val < 64) (e : Usize) (he : e.val = 3)
    (cur : math.u256_math.U256Muldiv) :
    math.u256_math.U256Muldiv.shift_right_loop1 ⟨0#usize, e⟩ s cur ⦃ r =>
      (∀ i, i < 3 → dg r i = dg cur i / 2 ^ s.val + (dg cur (i + 1) % 2 ^ s.val) * 2 ^ (64 - s.val)) ∧
      dg r 3 = dg cur 3 ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_right_loop1
  apply loop.spec_decr_nat (fun p => 3 - p.1.start.val)
    (fun p => p.1.end.val = 3 ∧ p.1.start.val ≤ 3 ∧
      (∀ i, i < p.1.start.val → dg p.2 i = dg cur i / 2 ^ s.val + (dg cur (i + 1) % 2 ^ s.val) * 2 ^ (64 - s.val)) ∧
      ∀ i, p.1.start.val ≤ i → dg p.2 i = dg cur i)
  · rintro ⟨⟨st, en⟩, w⟩ ⟨hen, hst, hlo, hhi⟩
    simp only at hen hst hlo hhi ⊢
    simp only [math.u256_math.U256Muldiv.shift_right_loop1.body, range_next]
    split
    · rename_i hlt
      simp only [bind_ok]
      apply WP.spec_bind (idx_spec w.items st (by omega)); intro i1 hi1
      apply WP.spec_bind (UScalar.ShiftRight_spec i1 s (by simpa using hs)); intro i2 hi2
      apply WP.spec_bind (usize_add st 1#usize (by simp; omega)); intro i3 hi3
      simp at hi3
      apply WP.spec_bind (idx_spec w.items i3 (by omega)); intro i4 hi4
      rw [RES_eq]
      apply WP.spec_bind (UScalar.sub_spec (x := 64#u32) (y := s) (by simp; omega)); intro i5 hi5
      simp at hi5
      apply WP.spec_bind (UScalar.ShiftLeft_spec i4 i5 _ (by simp; omega) rfl); intro i6 hi6
      simp only [lift, bind_ok]
      apply WP.spec_bind (upd_spec w.items st (i2 ||| i6) (by omega)); intro a' ha'
      simp only [WP.spec_ok]
      have e1 : i1.val = dg cur st.val := by rw [hi1]; exact hhi st.val (le_refl _)
      have e4 : i4.val = dg cur (st.val + 1) := by rw [hi4, hi3]; exact hhi _ (by omega)
      have hw : (i2 ||| i6).val = dg cur st.val / 2 ^ s.val + (dg cur (st.val + 1) % 2 ^ s.val) * 2 ^ (64 - s.val) := by
        rw [UScalar.val_or, hi2.1, hi6.1, e1, e4, show i5.val = 64 - s.val by omega]
        have hsz : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
        rw [hsz]
        exact shr_word _ _ _ (dg_lt cur _) (by omega)
      refine ⟨⟨hen, by simp; omega, ?_, ?_⟩, by simp; omega⟩
      · intro i hi; simp at hi
        simp only [dg]; rw [ha']
        by_cases him : i = st.val
        · subst him; rw [if_pos rfl]; exact hw
        · rw [if_neg him]; exact hlo i (by omega)
      · intro i hi; simp at hi
        simp only [dg]; rw [ha', if_neg (by omega)]; exact hhi i (by omega)
    · rename_i hlt
      simp only [bind_ok]
      refine (WP.spec_ok (ControlFlow.done w)).mpr ?_
      exact ⟨fun i hi => hlo i (by omega), hhi 3 (by omega)⟩
  · exact ⟨he, by simp, fun i hi => by simp at hi, fun i _ => rfl⟩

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

theorem word_div (d0 d1 d2 d3 B : Nat) (h0 : d0 < B) :
    (d0 + d1 * B + d2 * B ^ 2 + d3 * B ^ 3) / B = d1 + d2 * B + d3 * B ^ 2 := by
  rw [show d0 + d1 * B + d2 * B ^ 2 + d3 * B ^ 3 = d0 + B * (d1 + d2 * B + d3 * B ^ 2) by ring,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h0, Nat.zero_add]

theorem shift_right_96_spec (a : math.u256_math.U256Muldiv) :
    math.u256_math.U256Muldiv.shift_right a 96#u32 ⦃ r => V r = V a / 2 ^ 96 ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_right
  simp only [lift, bind_ok, NUM_eq, RES_eq]
  apply WP.spec_bind (UScalar.mul_spec (x := 64#u32) (y := UScalar.cast .U32 4#usize) (by simp [U32.max, U32.numBits])); intro i1 hi1
  simp at hi1
  rw [if_neg (by intro h; have := h; simp [hi1] at this)]
  apply WP.spec_bind (copy_spec a); intro res hres
  have post : ∀ p : U32 × math.u256_math.U256Muldiv, (p.1.val = 32 ∧ ∀ i, dg p.2 i = if i < 3 then dg a (i + 1) else 0) →
      (p.1.val = 32 ∧ ∀ i, dg p.2 i = if i < 3 then dg a (i + 1) else 0) := fun p h => h
  apply WP.spec_bind (Pₘ := fun p : U32 × math.u256_math.U256Muldiv =>
    p.1.val = 32 ∧ ∀ i, dg p.2 i = if i < 3 then dg a (i + 1) else 0)
  · unfold math.u256_math.U256Muldiv.shift_right_loop0
    apply loop.spec_decr_nat (fun p => p.1.val)
      (fun p => (p.1.val = 96 ∧ dg p.2 = dg a) ∨ (p.1.val = 32 ∧ ∀ i, dg p.2 i = if i < 3 then dg a (i + 1) else 0))
    · rintro ⟨s, w⟩ hinv
      simp only [math.u256_math.U256Muldiv.shift_right_loop0.body, RES_eq]
      split
      · rename_i hge
        have hge' : 64 ≤ s.val := by simpa using hge
        rcases hinv with ⟨hs, hw⟩ | ⟨hs, hw⟩
        · simp only at hs hw
          apply WP.spec_bind (swr_spec w); intro w1 hw1
          apply WP.spec_bind (UScalar.sub_spec (x := s) (y := 64#u32) (by simp; omega)); intro s1 hs1
          simp only [WP.spec_ok]
          simp at hs1
          have hs1' : s1.val = 32 := by omega
          have hlt : s1.val < s.val := by omega
          exact ⟨Or.inr ⟨hs1', fun i => by rw [hw1, hw]⟩, hlt⟩
        · simp only at hs; omega
      · rename_i hlt
        have hlt' : s.val < 64 := by simpa using hlt
        simp only [WP.spec_ok]
        rcases hinv with ⟨hs, hw⟩ | ⟨hs, hw⟩
        · simp only at hs; omega
        · exact ⟨hs, hw⟩
    · exact Or.inl ⟨by simp, hres⟩
  rintro ⟨s1, r1⟩ ⟨hs1, hr1⟩
  simp only at hs1 hr1
  simp only [uncurry_apply_pair]
  rw [if_neg (by intro h; rw [h] at hs1; simp at hs1)]
  apply WP.spec_bind (usize_sub 4#usize 1#usize (by simp)); intro e he
  simp at he
  apply WP.spec_bind (loop1_spec s1 (by omega) (by omega) e he r1); rintro r2 ⟨hl, h3⟩
  apply WP.spec_bind (idx_spec r2.items 3#usize (by simp)); intro i3 hi3
  apply WP.spec_bind (UScalar.ShiftRight_spec i3 s1 (by simp; omega)); intro i4 hi4
  apply WP.spec_bind (upd_spec r2.items 3#usize i4 (by simp)); intro a' ha'
  simp only [WP.spec_ok]
  have hd : ∀ k, dg { items := a' } k = if k = 3 then i4.val else dg r2 k := by
    intro k; simp only [dg]; rw [ha']; simp
  have e4 : i4.val = 0 := by
    rw [hi4.1, hi3]
    have : (r2.items.val.getD 3 0#u64).val = 0 := by
      have := h3; simp only [dg] at this; rw [this]
      show dg r1 3 = 0
      rw [hr1]; simp
    simp only [show ((3#usize : Usize).val) = 3 from rfl]; rw [this]; simp
  rw [V, V, hd, hd, hd, hd]
  simp only [show (0:Nat) ≠ 3 by omega, show (1:Nat) ≠ 3 by omega, show (2:Nat) ≠ 3 by omega, if_false, if_true, e4]
  rw [hl 0 (by omega), hl 1 (by omega), hl 2 (by omega), hr1, hr1, hr1, hr1, hs1]
  simp only [show (0:Nat) < 3 by omega, show (1:Nat) < 3 by omega, show (2:Nat) < 3 by omega,
    show ¬ (3:Nat) < 3 by omega, if_true, if_false]
  rw [show (2:Nat) ^ 96 = 2 ^ 64 * 2 ^ 32 by norm_num, ← Nat.div_div_eq_div_mul,
    show (2:Nat) ^ 128 = (2 ^ 64) ^ 2 by norm_num, show (2:Nat) ^ 192 = (2 ^ 64) ^ 3 by norm_num,
    word_div _ _ _ _ _ (dg_lt a 0)]
  rw [show dg a 1 + dg a 2 * 2 ^ 64 + dg a 3 * (2 ^ 64) ^ 2 =
    dg a 1 + dg a 2 * 2 ^ 64 + dg a 3 * (2 ^ 64) ^ 2 + 0 * (2 ^ 64) ^ 3 by ring,
    shr_val (dg a 1) (dg a 2) (dg a 3) 0 (2 ^ 32) (2 ^ 32) (2 ^ 64) (by norm_num) (by norm_num)]
  norm_num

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

theorem num_words_spec (a : math.u256_math.U256Muldiv) (h2 : dg a 2 = 0) (h3 : dg a 3 = 0) :
    math.u256_math.U256Muldiv.num_words a ⦃ r => r.val ≤ 2 ⦄ := by
  unfold math.u256_math.U256Muldiv.num_words math.u256_math.U256Muldiv.num_words_loop
  simp only [lift, bind_ok, Array.to_slice, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default]
  apply loop.spec_decr_nat (fun p => p.iter.end.val)
    (fun p => p.iter.start.val = 0 ∧ p.iter.end.val ≤ 4)
  · rintro ⟨⟨st, en⟩⟩ ⟨hst, hen⟩
    simp only at hst hen ⊢
    simp only [math.u256_math.U256Muldiv.num_words_loop.body, rev_next]
    split
    · rename_i hlt
      simp only [bind_ok]
      apply WP.spec_bind (idx_spec a.items _ (by simp; omega)); intro i1 hi1
      simp at hi1
      split
      · rename_i hne
        apply WP.spec_bind (usize_add _ 1#usize (by simp; omega)); intro i2 hi2
        simp only [WP.spec_ok]
        simp at hi2
        have hnz : i1.val ≠ 0 := by
          intro h0
          have hne' : i1 ≠ 0#u64 := by simpa using hne
          apply hne'
          exact UScalar.eq_of_val_eq (by simp [h0])
        rw [hi2]
        by_contra hc
        have : en.val - 1 = 2 ∨ en.val - 1 = 3 := by omega
        rcases this with h | h
        · apply hnz; rw [hi1, h]; exact h2
        · apply hnz; rw [hi1, h]; exact h3
      · simp only [WP.spec_ok]
        refine ⟨⟨hst, by simp; omega⟩, by simp; omega⟩
    · simp only [bind_ok]
      refine (WP.spec_ok (ControlFlow.done 0#usize)).mpr ?_
      simp
  · refine ⟨by simp, ?_⟩
    simp [Slice.len]

theorem try_into_spec (a : math.u256_math.U256Muldiv) (h : V a < 2 ^ 128) :
    math.u256_math.U256Muldiv.try_into_u128 a ⦃ r => ∃ x, r = core.result.Result.Ok x ∧ x.val = V a ⦄ := by
  have h2 : dg a 2 = 0 := by
    by_contra hc
    have : 2 ^ 128 ≤ dg a 2 * 2 ^ 128 := Nat.le_mul_of_pos_left _ (by omega)
    unfold V at h; omega
  have h3 : dg a 3 = 0 := by
    by_contra hc
    have : 2 ^ 192 ≤ dg a 3 * 2 ^ 192 := Nat.le_mul_of_pos_left _ (by omega)
    unfold V at h; omega
  unfold math.u256_math.U256Muldiv.try_into_u128
  apply WP.spec_bind (num_words_spec a h2 h3); intro i hi
  rw [if_neg (by simp; omega)]
  apply WP.spec_bind (idx_spec a.items 1#usize (by simp)); intro i1 hi1
  simp only [lift, bind_ok, RES_eq]
  apply WP.spec_bind (UScalar.ShiftLeft_spec (UScalar.cast .U128 i1) 64#u32 _ (by simp) rfl); intro i3 hi3
  apply WP.spec_bind (idx_spec a.items 0#usize (by simp)); intro i4 hi4
  simp only [WP.spec_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [UScalar.val_or, hi3.1]
  have ha := i1.hBounds; have hb := i4.hBounds
  have hs : U128.size = 2^128 := by simp [U128.size, U128.numBits]
  simp [hs] at *
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), or_add _ _ _ (by simpa using hb)]
  unfold V; rw [h2, h3, hi1, hi4]
  simp [dg]
  ring

theorem unwrap_ok {T E : Type} (inst : core.fmt.Debug E) (x : T) :
    core.result.Result.unwrap inst (core.result.Result.Ok x) = ok x := by
  unfold core.result.Result.unwrap; rfl

theorem mul_shift_96_spec (r c : U128) (h : r.val * c.val / 2 ^ 96 < 2 ^ 128) :
    math.tick_math.mul_shift_96 r c ⦃ z => z.val = r.val * c.val / 2 ^ 96 ⦄ := by
  unfold math.tick_math.mul_shift_96
  apply WP.spec_bind (mul_u256_spec r c); intro um hum
  apply WP.spec_bind (shift_right_96_spec um); intro um1 hum1
  rw [hum] at hum1
  apply WP.spec_bind (try_into_spec um1 (by rw [hum1]; exact h)); rintro x ⟨y, rfl, hy⟩
  rw [unwrap_ok, WP.spec_ok, hy, hum1]

/-! ## The model's folds, step by step -/

def acc (b : Nat → Bool) (L : List Nat) (S A B : Nat) (n : Nat) : Nat :=
  (List.range n).foldl (fun r i => if b (i + 1) then r * L[i]! / S else r) (if b 0 then A else B)

theorem acc_zero (b : Nat → Bool) (L : List Nat) (S A B : Nat) :
    acc b L S A B 0 = if b 0 then A else B := rfl

theorem acc_succ (b : Nat → Bool) (L : List Nat) (S A B n : Nat) :
    acc b L S A B (n + 1) = if b (n + 1) then acc b L S A B n * L[n]! / S else acc b L S A B n := by
  simp [acc, List.range_succ, List.foldl_append]

theorem acc_congr (b b' : Nat → Bool) (L : List Nat) (S A B : Nat) :
    ∀ n, (∀ i, i ≤ n → b i = b' i) → acc b L S A B n = acc b' L S A B n := by
  intro n
  induction n with
  | zero => intro h; simp [acc_zero, h 0 (le_refl _)]
  | succ n ih =>
    intro h
    rw [acc_succ, acc_succ, ih (fun i hi => h i (by omega)), h (n + 1) (le_refl _)]

theorem acc_const (b : Nat → Bool) (L : List Nat) (S A B k : Nat) (h : ∀ i, k < i → b i = false) :
    ∀ n, k ≤ n → acc b L S A B n = acc b L S A B k := by
  intro n hn
  induction n with
  | zero => have : k = 0 := by omega
            subst this; rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hn with h1 | h1
    · rw [h1]
    · rw [acc_succ, h (n + 1) (by omega), if_neg (by simp), ih (by omega)]

def posA : Nat := 79232123823359799118286999567
def negA : Nat := 18445821805675392311

theorem posPre_eq (t : Nat) : B031.posPre t = acc t.testBit B031.posMul (2 ^ 96) posA (2 ^ 96) 18 := rfl

theorem negVal_eq (a : Nat) : B031.negVal a = acc a.testBit B031.negMul (2 ^ 64) negA (2 ^ 64) 18 := rfl

theorem acc_mod (t : Nat) (L : List Nat) (S A B n : Nat) (hn : n ≤ 18) :
    acc t.testBit L S A B n = acc (t % 2 ^ (n + 1)).testBit L S A B 18 := by
  rw [acc_const (t % 2 ^ (n + 1)).testBit L S A B n _ 18 hn]
  · apply acc_congr
    intro i hi
    rw [Nat.testBit_mod_two_pow]; simp; omega
  · intro i hi
    rw [Nat.testBit_mod_two_pow]; simp; omega

theorem pos_bound (t n : Nat) (ht : t ≤ 443636) (hn : n ≤ 18) :
    acc t.testBit B031.posMul (2 ^ 96) posA (2 ^ 96) n < 2 ^ 128 := by
  rw [acc_mod t _ _ _ _ n hn, ← posPre_eq]
  apply B031.posPre_lt
  exact le_trans (Nat.mod_le _ _) ht

theorem negMul_lt : ∀ n, n < 18 → B031.negMul[n]! < 2 ^ 64 := by
  decide

theorem neg_bound (a : Nat) : ∀ n, n ≤ 18 → acc a.testBit B031.negMul (2 ^ 64) negA (2 ^ 64) n ≤ 2 ^ 64 := by
  intro n hn
  induction n with
  | zero => rw [acc_zero]; split <;> simp [negA]
  | succ n ih =>
    rw [acc_succ]
    split
    · have h1 := ih (by omega)
      have h2 := negMul_lt n (by omega)
      apply le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ (le_of_lt h2)))
      rw [Nat.mul_div_cancel _ (by positivity)]
      exact h1
    · exact ih (by omega)

/-! ## Bit tests on `I32` -/

theorem bv_nonneg (x : I32) (hx : 0 ≤ x.val) : x.bv.toNat = x.val.toNat := by
  have e : x.val = x.bv.toInt := rfl
  have h := BitVec.toInt_eq_toNat_cond x.bv
  have hb := x.bv.isLt
  rw [e] at hx ⊢
  split at h
  · rw [h]; simp
  · rw [h] at hx ⊢; simp at hb hx; omega

theorem bit_test (x m : I32) (k : Nat) (hx : 0 ≤ x.val) (hm : m.val = 2 ^ k) :
    ((x &&& m) != 0#i32) = x.val.toNat.testBit k := by
  have hm' : m.bv.toNat = 2 ^ k := by
    rw [bv_nonneg m (by rw [hm]; positivity), hm, show (2:Int)^k = ((2^k:Nat):Int) by push_cast; rfl,
      Int.toNat_natCast]
  have e : ((x &&& m) != 0#i32) = decide ((x &&& m).bv.toNat ≠ 0) := by
    rcases h : (x &&& m) with ⟨b⟩
    simp
    by_cases hb : b = 0
    · subst hb; decide
    · have : b.toNat ≠ 0 := by intro h0; apply hb; exact BitVec.eq_of_toNat_eq (by simpa using h0)
      simp only [this, decide_false, Bool.not_false, bne_iff_ne, ne_eq]
      intro h2; apply hb; have := congrArg IScalar.bv h2; simpa using this
  rw [e, IScalar.bv_and, BitVec.toNat_and, hm', bv_nonneg x hx]
  rw [Nat.and_two_pow]
  cases x.val.toNat.testBit k <;> simp

/-! ## Positive ticks -/

abbrev PA (t n : Nat) : Nat := acc t.testBit B031.posMul (2 ^ 96) posA (2 ^ 96) n
abbrev NA (t n : Nat) : Nat := acc t.testBit B031.negMul (2 ^ 64) negA (2 ^ 64) n

theorem pos_init (tick : I32) (hx : 0 ≤ tick.val) :
    (if (tick &&& 1#i32) != 0#i32 then ok 79232123823359799118286999567#u128
      else ok 79228162514264337593543950336#u128) ⦃ z => z.val = PA tick.val.toNat 0 ⦄ := by
  rw [bit_test tick 1#i32 0 hx (by simp), PA, acc_zero]
  cases tick.val.toNat.testBit 0 <;> simp [WP.spec_ok, posA]

theorem pos_step (tick : I32) (hx : 0 ≤ tick.val) (ht : tick.val.toNat ≤ 443636) (n : Nat) (hn : n < 18)
    (m : I32) (hm : m.val = 2 ^ (n + 1)) (c : U128) (hc : c.val = B031.posMul[n]!) (r : U128)
    (hr : r.val = PA tick.val.toNat n) :
    (if (tick &&& m) != 0#i32 then math.tick_math.mul_shift_96 r c else ok r) ⦃ z =>
      z.val = PA tick.val.toNat (n + 1) ⦄ := by
  rw [bit_test tick m (n + 1) hx hm]
  have hb := pos_bound _ (n + 1) ht (by omega)
  rw [acc_succ] at hb
  rw [PA, acc_succ]
  cases hbit : tick.val.toNat.testBit (n + 1)
  · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hb ⊢
    rw [WP.spec_ok]; exact hr
  · simp only [hbit, ↓reduceIte] at hb ⊢
    apply WP.spec_mono (mul_shift_96_spec r c (by rw [hr, hc]; exact hb))
    intro z hz; rw [hz, hr, hc]

/-! ## Negative ticks -/

theorem neg_init (x : I32) (hx : 0 ≤ x.val) :
    (if (x &&& 1#i32) != 0#i32 then ok 18445821805675392311#u128
      else ok 18446744073709551616#u128) ⦃ z => z.val = NA x.val.toNat 0 ⦄ := by
  rw [bit_test x 1#i32 0 hx (by simp), NA, acc_zero]
  cases x.val.toNat.testBit 0 <;> simp [WP.spec_ok, negA]

theorem neg_step (x : I32) (hx : 0 ≤ x.val) (n : Nat) (hn : n < 18)
    (m : I32) (hm : m.val = 2 ^ (n + 1)) (d : U128) (hd : d.val = B031.negMul[n]!) (r : U128)
    (hr : r.val = NA x.val.toNat n) :
    (if (x &&& m) != 0#i32 then (do let i ← r * d; i >>> 64#i32) else ok r) ⦃ z =>
      z.val = NA x.val.toNat (n + 1) ⦄ := by
  rw [bit_test x m (n + 1) hx hm]
  have hb := neg_bound x.val.toNat n (by omega)
  have hdl := negMul_lt n hn
  rw [NA, acc_succ]
  cases hbit : x.val.toNat.testBit (n + 1)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [WP.spec_ok]; exact hr
  · simp only [↓reduceIte]
    have hmul : r.val * d.val ≤ UScalar.max .U128 := by
      rw [U128_max_eq, hr, hd]
      have h1 : NA x.val.toNat n * B031.negMul[n]! ≤ 2 ^ 64 * (2 ^ 64 - 1) := Nat.mul_le_mul hb (by omega)
      have h2 : (2:Nat) ^ 64 * (2 ^ 64 - 1) ≤ 2 ^ 128 - 1 := by norm_num
      exact h1.trans h2
    apply WP.spec_bind (UScalar.mul_spec hmul); intro i hi
    apply WP.spec_mono (UScalar.ShiftRight_IScalar_spec i 64#i32 (by simp) (by simp))
    intro z hz
    rw [hz.1, hi, hr, hd, Nat.shiftRight_eq_div_pow, show (64#i32).toNat = 64 by simp]

theorem abs_spec (x : I32) (h : -443636 ≤ x.val) (h' : x.val < 0) :
    core.num.I32.abs x ⦃ y => y.val = x.val.natAbs ∧ 0 ≤ y.val ⦄ := by
  have hb : IScalar.check_bounds .I32 (x.val.natAbs : Int) = true := by
    have e : ((x.val.natAbs : Int)) = -x.val := by omega
    have e2 : IScalarTy.I32.numBits = 32 := rfl
    simp only [IScalar.check_bounds, e, e2, decide_eq_true_eq]
    norm_num; omega
  rw [show core.num.I32.abs x = IScalar.tryMk .I32 (x.val.natAbs : Int) from rfl, IScalar.tryMk,
    IScalar.tryMkOpt, dif_pos hb]
  simp only [Result.ofOption, WP.spec_ok]
  have := I32.ofInt_val_eq (x := (x.val.natAbs : Int)) (IScalar.check_bounds_imp_inBounds hb)
  exact ⟨this, le_of_le_of_eq (Int.natCast_nonneg _) this.symm⟩

set_option maxHeartbeats 1000000 in
theorem pos_spec (tick : I32) (hx : 0 ≤ tick.val) (ht : tick.val ≤ 443636) :
    math.tick_math.get_sqrt_price_positive_tick tick ⦃ z => z.val = B031.posPre tick.val.toNat / 2 ^ 32 ⦄ := by
  have ht' : tick.val.toNat ≤ 443636 := by omega
  unfold math.tick_math.get_sqrt_price_positive_tick
  simp only [lift, bind_ok]
  apply WP.spec_bind (pos_init tick hx); intro r0 h0
  refine WP.spec_bind (pos_step tick hx ht' 0 (by norm_num) _ (by simp) _ (by decide) r0 h0) ?_; intro r1 h1
  refine WP.spec_bind (pos_step tick hx ht' 1 (by norm_num) _ (by simp) _ (by decide) r1 h1) ?_; intro r2 h2
  refine WP.spec_bind (pos_step tick hx ht' 2 (by norm_num) _ (by simp) _ (by decide) r2 h2) ?_; intro r3 h3
  refine WP.spec_bind (pos_step tick hx ht' 3 (by norm_num) _ (by simp) _ (by decide) r3 h3) ?_; intro r4 h4
  refine WP.spec_bind (pos_step tick hx ht' 4 (by norm_num) _ (by simp) _ (by decide) r4 h4) ?_; intro r5 h5
  refine WP.spec_bind (pos_step tick hx ht' 5 (by norm_num) _ (by simp) _ (by decide) r5 h5) ?_; intro r6 h6
  refine WP.spec_bind (pos_step tick hx ht' 6 (by norm_num) _ (by simp) _ (by decide) r6 h6) ?_; intro r7 h7
  refine WP.spec_bind (pos_step tick hx ht' 7 (by norm_num) _ (by simp) _ (by decide) r7 h7) ?_; intro r8 h8
  refine WP.spec_bind (pos_step tick hx ht' 8 (by norm_num) _ (by simp) _ (by decide) r8 h8) ?_; intro r9 h9
  refine WP.spec_bind (pos_step tick hx ht' 9 (by norm_num) _ (by simp) _ (by decide) r9 h9) ?_; intro r10 h10
  refine WP.spec_bind (pos_step tick hx ht' 10 (by norm_num) _ (by simp) _ (by decide) r10 h10) ?_; intro r11 h11
  refine WP.spec_bind (pos_step tick hx ht' 11 (by norm_num) _ (by simp) _ (by decide) r11 h11) ?_; intro r12 h12
  refine WP.spec_bind (pos_step tick hx ht' 12 (by norm_num) _ (by simp) _ (by decide) r12 h12) ?_; intro r13 h13
  refine WP.spec_bind (pos_step tick hx ht' 13 (by norm_num) _ (by simp) _ (by decide) r13 h13) ?_; intro r14 h14
  refine WP.spec_bind (pos_step tick hx ht' 14 (by norm_num) _ (by simp) _ (by decide) r14 h14) ?_; intro r15 h15
  refine WP.spec_bind (pos_step tick hx ht' 15 (by norm_num) _ (by simp) _ (by decide) r15 h15) ?_; intro r16 h16
  refine WP.spec_bind (pos_step tick hx ht' 16 (by norm_num) _ (by simp) _ (by decide) r16 h16) ?_; intro r17 h17
  refine WP.spec_bind (pos_step tick hx ht' 17 (by norm_num) _ (by simp) _ (by decide) r17 h17) ?_; intro r18 h18
  apply WP.spec_mono (UScalar.ShiftRight_IScalar_spec r18 32#i32 (by simp) (by simp))
  intro z hz
  rw [hz.1, h18, posPre_eq, Nat.shiftRight_eq_div_pow]
  rfl


set_option maxHeartbeats 1000000 in
theorem neg_spec (tick : I32) (h1 : -443636 ≤ tick.val) (h2 : tick.val < 0) :
    math.tick_math.get_sqrt_price_negative_tick tick ⦃ z => z.val = B031.negVal tick.val.natAbs ⦄ := by
  unfold math.tick_math.get_sqrt_price_negative_tick
  apply WP.spec_bind (abs_spec tick h1 h2); rintro x ⟨hxv, hx⟩
  have hxn : x.val.toNat = tick.val.natAbs := by omega
  simp only [lift, bind_ok]
  apply WP.spec_bind (neg_init x hx); intro r0 h0
  refine WP.spec_bind (neg_step x hx 0 (by norm_num) _ (by simp) _ (by decide) r0 h0) ?_; intro r1 h1
  refine WP.spec_bind (neg_step x hx 1 (by norm_num) _ (by simp) _ (by decide) r1 h1) ?_; intro r2 h2
  refine WP.spec_bind (neg_step x hx 2 (by norm_num) _ (by simp) _ (by decide) r2 h2) ?_; intro r3 h3
  refine WP.spec_bind (neg_step x hx 3 (by norm_num) _ (by simp) _ (by decide) r3 h3) ?_; intro r4 h4
  refine WP.spec_bind (neg_step x hx 4 (by norm_num) _ (by simp) _ (by decide) r4 h4) ?_; intro r5 h5
  refine WP.spec_bind (neg_step x hx 5 (by norm_num) _ (by simp) _ (by decide) r5 h5) ?_; intro r6 h6
  refine WP.spec_bind (neg_step x hx 6 (by norm_num) _ (by simp) _ (by decide) r6 h6) ?_; intro r7 h7
  refine WP.spec_bind (neg_step x hx 7 (by norm_num) _ (by simp) _ (by decide) r7 h7) ?_; intro r8 h8
  refine WP.spec_bind (neg_step x hx 8 (by norm_num) _ (by simp) _ (by decide) r8 h8) ?_; intro r9 h9
  refine WP.spec_bind (neg_step x hx 9 (by norm_num) _ (by simp) _ (by decide) r9 h9) ?_; intro r10 h10
  refine WP.spec_bind (neg_step x hx 10 (by norm_num) _ (by simp) _ (by decide) r10 h10) ?_; intro r11 h11
  refine WP.spec_bind (neg_step x hx 11 (by norm_num) _ (by simp) _ (by decide) r11 h11) ?_; intro r12 h12
  refine WP.spec_bind (neg_step x hx 12 (by norm_num) _ (by simp) _ (by decide) r12 h12) ?_; intro r13 h13
  refine WP.spec_bind (neg_step x hx 13 (by norm_num) _ (by simp) _ (by decide) r13 h13) ?_; intro r14 h14
  refine WP.spec_bind (neg_step x hx 14 (by norm_num) _ (by simp) _ (by decide) r14 h14) ?_; intro r15 h15
  refine WP.spec_bind (neg_step x hx 15 (by norm_num) _ (by simp) _ (by decide) r15 h15) ?_; intro r16 h16
  refine WP.spec_bind (neg_step x hx 16 (by norm_num) _ (by simp) _ (by decide) r16 h16) ?_; intro r17 h17
  apply WP.spec_mono (neg_step x hx 17 (by norm_num) _ (by simp) _ (by decide) r17 h17)
  intro z hz
  rw [hz, NA, ← hxn, negVal_eq]


theorem main_spec (tick : I32) (h1 : -443636 ≤ tick.val) (h2 : tick.val ≤ 443636) :
    math.tick_math.sqrt_price_from_tick_index tick ⦃ p => p.val = B031.sqrtPrice tick.val ⦄ := by
  unfold math.tick_math.sqrt_price_from_tick_index
  split
  · rename_i hge
    have hx : 0 ≤ tick.val := by simpa using hge
    apply WP.spec_mono (pos_spec tick hx h2)
    intro z hz; rw [hz, B031.sqrtPrice, if_pos hx]
  · rename_i hlt
    have hx : tick.val < 0 := by simp at hlt; omega
    apply WP.spec_mono (neg_spec tick h1 hx)
    intro z hz; rw [hz, B031.sqrtPrice, if_neg (by omega)]

theorem spec_ex {α} {m : Result α} {p : α → Prop} (h : m ⦃ z => p z ⦄) : ∃ z, m = ok z ∧ p z := by
  cases m with
  | ret r => exact ⟨r, rfl, by simpa [WP.spec_ok] using h⟩
  | vis i k => simp [WP.spec_vis] at h
  | div => simp [WP.spec_div] at h

theorem returns_on_valid (tick : Std.I32) (h1 : -443636 ≤ tick.val) (h2 : tick.val ≤ 443636) :
    ∃ p, math.tick_math.sqrt_price_from_tick_index tick = ok p ∧ p.val = B031.sqrtPrice tick.val :=
  spec_ex (main_spec tick h1 h2)

theorem strictly_increasing (t1 t2 : Std.I32) (h1 : -443636 ≤ t1.val) (h12 : t1.val < t2.val)
    (h2 : t2.val ≤ 443636) (p1 p2 : Std.U128) (e1 : math.tick_math.sqrt_price_from_tick_index t1 = ok p1)
    (e2 : math.tick_math.sqrt_price_from_tick_index t2 = ok p2) : p1.val < p2.val := by
  obtain ⟨q1, f1, g1⟩ := returns_on_valid t1 h1 (by omega)
  obtain ⟨q2, f2, g2⟩ := returns_on_valid t2 (by omega) h2
  rw [e1] at f1; rw [e2] at f2
  simp at f1 f2
  rw [f1, f2, g1, g2]
  exact B031.sqrtPrice_strictMono t1.val t2.val h1 h12 h2

end B031Proof

/-! # `tick_index_from_sqrt_price` returns the model `B032.answer` -/

namespace B032Proof

theorem sq_bounds (r : Nat) (h1 : 2 ^ 63 ≤ r) (h2 : r < 2 ^ 64) :
    r * r ≤ 2 ^ 128 - 1 ∧ (B032.sq r).1 ≤ 1 ∧ (B032.sq r).1 = r * r / 2 ^ 127 ∧
      (B032.sq r).2 = r * r / 2 ^ (63 + (B032.sq r).1) ∧
      2 ^ 63 ≤ (B032.sq r).2 ∧ (B032.sq r).2 < 2 ^ 64 := by
  have a1 : 2 ^ 126 ≤ r * r := by
    have := Nat.mul_le_mul h1 h1
    rw [← pow_add] at this; exact this
  have a2 : r * r ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have a3 : ((2:Nat) ^ 64 - 1) * (2 ^ 64 - 1) < 2 ^ 128 - 2 ^ 64 := by norm_num
  refine ⟨by omega, ?_, rfl, rfl, ?_⟩ <;> simp only [B032.sq] <;> generalize r * r = x at a1 a2
  · rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]; norm_num; omega
  · by_cases hc : x < 2 ^ 127
    · rw [Nat.div_eq_of_lt hc]
      refine ⟨?_, ?_⟩
      · rw [Nat.le_div_iff_mul_le (by norm_num)]; norm_num at *; omega
      · rw [Nat.div_lt_iff_lt_mul (by norm_num)]; norm_num at *; omega
    · have hb : x / 2 ^ 127 = 1 := by
        apply le_antisymm
        · rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]; norm_num at *; omega
        · rw [Nat.le_div_iff_mul_le (by norm_num)]; omega
      rw [hb]
      refine ⟨?_, ?_⟩
      · rw [Nat.le_div_iff_mul_le (by norm_num)]; norm_num at *; omega
      · rw [Nat.div_lt_iff_lt_mul (by norm_num)]; norm_num at *; omega

theorem frac_step (k r A : Nat) (hk : k < 14) :
    B032.fracLoop (14 - k) r (2 ^ (63 - k)) A =
      B032.fracLoop (14 - (k + 1)) (B032.sq r).2 (2 ^ (63 - (k + 1))) (A + 2 ^ (63 - k) * (B032.sq r).1) := by
  obtain ⟨j, hj⟩ : ∃ j, 14 - k = j + 1 := ⟨13 - k, by omega⟩
  rw [hj, B032.fracLoop]
  have e : 14 - (k + 1) = j := by omega
  rw [e]
  have e2 : 2 ^ (63 - k) / 2 = 2 ^ (63 - (k + 1)) := by
    rw [show 63 - k = (63 - (k + 1)) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  rw [e2]

theorem r0_bounds (p : Nat) (hp : 0 < p) : 2 ^ 63 ≤ B032.r0 p ∧ B032.r0 p < 2 ^ 64 := by
  have l1 := Nat.log2_self_le (Nat.pos_iff_ne_zero.mp hp)
  have l2 := Nat.lt_log2_self (n := p)
  unfold B032.r0
  generalize Nat.log2 p = m at l1 l2
  simp only
  split
  · rename_i hm
    refine ⟨?_, ?_⟩
    · rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add, show 63 + (m - 63) = m by omega]; exact l1
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 64 + (m - 63) = m + 1 by omega]; exact l2
  · rename_i hm
    refine ⟨?_, ?_⟩
    · calc 2 ^ 63 = 2 ^ m * 2 ^ (63 - m) := by rw [← pow_add, show m + (63 - m) = 63 by omega]
        _ ≤ p * 2 ^ (63 - m) := Nat.mul_le_mul_right _ l1
    · calc p * 2 ^ (63 - m) < 2 ^ (m + 1) * 2 ^ (63 - m) := Nat.mul_lt_mul_of_pos_right l2 (by positivity)
        _ = 2 ^ 64 := by rw [← pow_add, show m + 1 + (63 - m) = 64 by omega]



theorem i128_in (n : Nat) (h : n ≤ 2 ^ 126) : IScalar.min .I128 ≤ (n : Int) ∧ (n : Int) ≤ IScalar.max .I128 := by
  simp only [IScalar.min_IScalarTy_I128_eq, IScalar.max_IScalarTy_I128_eq, I128.max_eq, I128.min_eq]
  omega

def Inv (F : Nat) (s : I128 × U32 × I128 × U128) : Prop :=
  s.2.1.val ≤ 14 ∧ s.1.val = ((2 ^ (63 - s.2.1.val) : Nat) : Int) ∧
  ∃ A : Nat, s.2.2.1.val = (A : Int) ∧ A + 2 ^ (64 - s.2.1.val) ≤ 2 ^ 64 ∧
  2 ^ 63 ≤ s.2.2.2.val ∧ s.2.2.2.val < 2 ^ 64 ∧
  B032.fracLoop (14 - s.2.1.val) s.2.2.2.val (2 ^ (63 - s.2.1.val)) A = F

theorem BP_eq : math.tick_math.BIT_PRECISION = 14#u32 := by unfold math.tick_math.BIT_PRECISION; rfl

theorem loop_spec (r : U128) (h1 : 2 ^ 63 ≤ r.val) (h2 : r.val < 2 ^ 64) :
    math.tick_math.tick_index_from_sqrt_price_loop 9223372036854775808#i128 0#u32 0#i128 r ⦃ y =>
      y.val = ((B032.fracLoop 14 r.val (2 ^ 63) 0 : Nat) : Int) ∧ B032.fracLoop 14 r.val (2 ^ 63) 0 < 2 ^ 64 ⦄ := by
  unfold math.tick_math.tick_index_from_sqrt_price_loop
  apply loop.spec_decr_nat (fun s => 14 - s.2.1.val) (Inv (B032.fracLoop 14 r.val (2 ^ 63) 0))
  · rintro ⟨bit, prec, acc, x⟩ ⟨hk, hbit, A, hA, hacc, hx1, hx2, hF⟩
    simp only at hk hbit hA hacc hx1 hx2 hF
    unfold math.tick_math.tick_index_from_sqrt_price_loop.body
    have hbpos : bit > 0#i128 := by
      have : (0 : Int) < ((2 ^ (63 - prec.val) : Nat) : Int) := by positivity
      simp; omega
    simp only [hbpos, ↓reduceIte, BP_eq]
    by_cases hk14 : prec.val < 14
    · have hpl : prec < 14#u32 := by simpa using hk14
      simp only [hpl, ↓reduceIte]
      obtain ⟨hmul, hb1, hbe, hre, hr1, hr2⟩ := sq_bounds x.val hx1 hx2
      apply WP.spec_bind (UScalar.mul_spec (x := x) (y := x) (by rw [B031Proof.U128_max_eq]; exact hmul)); intro x1 hx1'
      apply WP.spec_bind (UScalar.ShiftRight_spec x1 127#u32 (by simp)); rintro b ⟨hb, -⟩
      have hbv : b.val = (B032.sq x.val).1 := by rw [hb, hbe, hx1', Nat.shiftRight_eq_div_pow]; rfl
      apply WP.spec_bind (UScalar.add_spec (x := 63#u128) (y := b) (by rw [B031Proof.U128_max_eq]; simp; omega)); intro i hi
      have h63 : (63#u128).val = 63 := rfl
      rw [h63] at hi
      apply WP.spec_bind (UScalar.ShiftRight_spec x1 i (by simp; omega)); rintro x2 ⟨hx2', -⟩
      have hx2v : x2.val = (B032.sq x.val).2 := by
        rw [hx2', hre, hi, hx1', Nat.shiftRight_eq_div_pow, ← hbv]
      apply WP.spec_bind (UScalar.hcast_inBounds_spec .I128 b (by simp [I128.max_eq]; omega)); intro i1 hi1
      have hprod : bit.val * i1.val = ((2 ^ (63 - prec.val) * (B032.sq x.val).1 : Nat) : Int) := by
        rw [hbit, hi1, hbv]; push_cast; ring
      have hpb : 2 ^ (63 - prec.val) * (B032.sq x.val).1 ≤ 2 ^ (63 - prec.val) :=
        Nat.le_trans (Nat.mul_le_mul_left _ hb1) (by simp)
      have hpb2 : 2 ^ (63 - prec.val) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hsplit : 2 ^ (64 - prec.val) = 2 * 2 ^ (63 - prec.val) := by
        rw [show 64 - prec.val = (63 - prec.val) + 1 by omega, pow_succ]; ring
      have hb1' := i128_in _ (show 2 ^ (63 - prec.val) * (B032.sq x.val).1 ≤ 2 ^ 126 by omega)
      apply WP.spec_bind (IScalar.mul_spec (x := bit) (y := i1)
        (by rw [hprod]; exact hb1'.1) (by rw [hprod]; exact hb1'.2)); intro i2 hi2
      have hsum : acc.val + i2.val = ((A + 2 ^ (63 - prec.val) * (B032.sq x.val).1 : Nat) : Int) := by
        rw [hi2, hprod, hA]; push_cast; ring
      have hb2' := i128_in _ (show A + 2 ^ (63 - prec.val) * (B032.sq x.val).1 ≤ 2 ^ 126 by omega)
      apply WP.spec_bind (IScalar.add_spec (x := acc) (y := i2)
        (by rw [hsum]; exact hb2'.1) (by rw [hsum]; exact hb2'.2)); intro acc1 hacc1
      apply WP.spec_bind (IScalar.ShiftRight_IScalar_spec bit 1#i32 (by simp) (by simp)); rintro bit1 ⟨hbit1, -⟩
      apply WP.spec_bind (UScalar.add_spec (x := prec) (y := 1#u32) (by simp [U32.max_eq]; omega)); intro prec1 hprec1
      simp only [WP.spec_ok]
      have hp1 : prec1.val = prec.val + 1 := by rw [hprec1]; simp
      refine ⟨⟨?_, ?_, A + 2 ^ (63 - prec.val) * (B032.sq x.val).1, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp only; omega
      · simp only
        rw [hbit1, Int.shiftRight_eq_div_pow, hbit, hp1,
          show 63 - prec.val = (63 - (prec.val + 1)) + 1 by omega, pow_succ]
        simp
      · simp only; rw [hacc1, hsum]
      · simp only; rw [hp1]
        have : 2 ^ (64 - prec.val) = 2 * 2 ^ (64 - (prec.val + 1)) := by
          rw [show 64 - prec.val = (64 - (prec.val + 1)) + 1 by omega, pow_succ]; ring
        omega
      · simp only; rw [hx2v]; exact hr1
      · simp only; rw [hx2v]; exact hr2
      · simp only; rw [hp1, hx2v, ← hF, frac_step _ _ _ hk14]
      · show 14 - prec1.val < 14 - prec.val
        omega
    · have hk' : prec.val = 14 := by omega
      have hpl : ¬ prec < 14#u32 := by simpa using hk14
      rw [ite_eq_right_of_eq_false _ _ (eq_false hpl), WP.spec_ok]
      show acc.val = _ ∧ _
      rw [← hF, hA, hk']
      rw [hk'] at hacc
      have hA64 : A < 2 ^ 64 := by norm_num at hacc; omega
      exact ⟨rfl, hA64⟩
  · refine ⟨by simp, by simp, 0, by simp, by simp, h1, h2, by simp⟩


theorem lz_val (p : U128) (hp : 0 < p.val) : (core.num.U128.leading_zeros p).val = 127 - Nat.log2 p.val := by
  have hne : p.bv ≠ 0 := by
    intro h; have : p.val = 0 := by simp [UScalar.val, h]
    omega
  have hl : Nat.log2 p.val < 128 := by
    have := p.hBounds
    rw [Nat.log2_lt (by omega)]; simpa using this
  unfold core.num.U128.leading_zeros BitVec.leadingZeros
  simp only [hne, ↓reduceIte, ← Nat.log2_eq_log_two]
  simp only [UScalar.val]
  have e : p.bv.toNat = p.val := rfl
  rw [e]
  simp only [BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat]
  rw [show (2:Nat) ^ UScalarTy.U32.numBits = 2 ^ 32 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

theorem LOG_eq : math.tick_math.LOG_B_2_X32 = 59543866431248#i128 := by
  unfold math.tick_math.LOG_B_2_X32; rfl

theorem LO_eq : math.tick_math.LOG_B_P_ERR_MARGIN_LOWER_X64 = 184467440737095516#i128 := by
  unfold math.tick_math.LOG_B_P_ERR_MARGIN_LOWER_X64; rfl

theorem HI_eq : math.tick_math.LOG_B_P_ERR_MARGIN_UPPER_X64 = 15793534762490258745#i128 := by
  unfold math.tick_math.LOG_B_P_ERR_MARGIN_UPPER_X64; rfl

theorem i128_int (x : Int) (h1 : -2 ^ 126 ≤ x) (h2 : x ≤ 2 ^ 126) :
    IScalar.min .I128 ≤ x ∧ x ≤ IScalar.max .I128 := by
  simp only [IScalar.min_IScalarTy_I128_eq, IScalar.max_IScalarTy_I128_eq, I128.max_eq, I128.min_eq]
  omega

theorem try_from_spec (x : I128) (h1 : -2 ^ 31 ≤ x.val) (h2 : x.val < 2 ^ 31) :
    I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from x ⦃ r =>
      ∃ y : I32, r = core.result.Result.Ok y ∧ y.val = x.val ⦄ := by
  have hb : IScalar.check_bounds .I32 x.val = true := by
    have e2 : IScalarTy.I32.numBits = 32 := rfl
    simp only [IScalar.check_bounds, e2, decide_eq_true_eq]
    norm_num; omega
  unfold I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from
  simp only [IScalar.tryMkOpt, dif_pos hb, WP.spec_ok]
  exact ⟨_, rfl, I32.ofInt_val_eq (IScalar.check_bounds_imp_inBounds hb)⟩

theorem unwrap_spec {T E : Type} (inst : core.fmt.Debug E) (y : T) :
    core.result.Result.unwrap inst (core.result.Result.Ok y) ⦃ z => z = y ⦄ := by
  rw [B031Proof.unwrap_ok, WP.spec_ok]

theorem frac_lt (F : Nat) (hF : F < 2 ^ 64) : F / 2 ^ 32 < 2 ^ 32 := by
  rw [Nat.div_lt_iff_lt_mul (by norm_num)]; norm_num at *; omega

theorem log2x32_bounds (p : Nat) (hl : Nat.log2 p < 128) (hF : B032.fracLoop 14 (B032.r0 p) (2 ^ 63) 0 < 2 ^ 64) :
    -2 ^ 39 ≤ B032.log2x32 p ∧ B032.log2x32 p ≤ 2 ^ 39 := by
  have := frac_lt _ hF
  unfold B032.log2x32
  generalize B032.fracLoop 14 (B032.r0 p) (2 ^ 63) 0 / 2 ^ 32 = f at this
  generalize Nat.log2 p = m at hl
  constructor <;> push_cast <;> omega

theorem r_spec (p : U128) (msb : U32) (hm : msb.val = Nat.log2 p.val) (hp0 : 0 < p.val) :
    (if msb >= 64#u32 then (do
        let i4 ← msb - 63#u32
        Shared0U128.Insts.CoreOpsBitShrU32U128.shr p i4)
      else (do
        let i4 ← 63#u32 - msb
        Shared0U128.Insts.CoreOpsBitShlU32U128.shl p i4)) ⦃ r => r.val = B032.r0 p.val ⦄ := by
  have hl2 : Nat.log2 p.val < 128 := (Nat.log2_lt (by omega)).2 (by have := p.hBounds; simpa using this)
  split
  · rename_i hge
    have hge' : 64 ≤ msb.val := by simpa using hge
    apply WP.spec_bind (UScalar.sub_spec (x := msb) (y := 63#u32) (by simp; omega)); rintro i4 ⟨hi4, -⟩
    apply WP.spec_mono (UScalar.ShiftRight_spec p i4 (by rw [hi4]; simp; omega))
    rintro z ⟨hz, -⟩
    rw [hz, hi4, Nat.shiftRight_eq_div_pow, B032.r0]
    rw [← hm, if_pos (by omega), show (63#u32).val = 63 from rfl]
  · rename_i hlt
    have hlt' : msb.val < 64 := by simpa using hlt
    apply WP.spec_bind (UScalar.sub_spec (x := 63#u32) (y := msb) (by simp; omega)); rintro i4 ⟨hi4, -⟩
    apply WP.spec_mono (UScalar.ShiftLeft_spec p i4 _ (by rw [hi4]; simp; omega) rfl)
    rintro z ⟨hz, -⟩
    have hb := (r0_bounds p.val hp0).2
    have hi4' : i4.val = 63 - msb.val := by rw [hi4]; rfl
    have e : B032.r0 p.val = p.val * 2 ^ (63 - msb.val) := by
      rw [B032.r0, ← hm, if_neg (by omega)]
    have hsz : UScalar.size .U128 = 2 ^ 128 := by simp [U128.size, U128.numBits]
    rw [hz, hi4', Nat.shiftLeft_eq, ← e, hsz, Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 1000000 in
theorem main_spec (p : U128) (h1 : 4295048016 ≤ p.val) (h2 : p.val ≤ 79226673515401279992447579055) :
    math.tick_math.tick_index_from_sqrt_price p ⦃ t => t.val = B032.answer p.val ⦄ := by
  have hp0 : 0 < p.val := by omega
  have hl1 : 32 ≤ Nat.log2 p.val := (Nat.le_log2 (by omega)).2 (by norm_num; omega)
  have hl2 : Nat.log2 p.val < 128 := (Nat.log2_lt (by omega)).2 (by have := p.hBounds; simpa using this)
  have hlz := lz_val p hp0
  obtain ⟨tb1, tb2, tb3, tb4, tb5⟩ := B032.tick_bounds p.val h1 h2
  simp only [B032.MIN_TICK, B032.MAX_TICK] at tb1 tb2 tb3 tb4 tb5
  unfold math.tick_math.tick_index_from_sqrt_price
  rw [lift, bind_ok]
  rw [LOG_eq, LO_eq, HI_eq]
  apply WP.spec_bind (UScalar.sub_spec (x := 128#u32) (y := core.num.U128.leading_zeros p)
    (by rw [hlz]; simp; omega)); rintro i1 ⟨hi1, -⟩
  rw [hlz] at hi1
  apply WP.spec_bind (UScalar.sub_spec (x := i1) (y := 1#u32) (by rw [hi1]; simp; omega)); rintro msb ⟨hmsb, -⟩
  have hm : msb.val = Nat.log2 p.val := by rw [hmsb, hi1]; simp; omega
  apply WP.spec_bind (UScalar.hcast_inBounds_spec .I128 msb (by simp [I128.max_eq]; omega)); intro i2 hi2
  apply WP.spec_bind (IScalar.sub_spec (x := i2) (y := 64#i128)
    (by have := i128_int (i2.val - (64#i128).val) (by simp; omega) (by simp; omega); exact this.1)
    (by have := i128_int (i2.val - (64#i128).val) (by simp; omega) (by simp; omega); exact this.2)); intro i3 hi3
  have hi3' : i3.val = (Nat.log2 p.val : Int) - 64 := by rw [hi3, hi2, hm]; simp
  apply WP.spec_bind (IScalar.ShiftLeft_IScalar_spec i3 32#i32 (by simp) (by simp)); rintro li ⟨hli, -⟩
  have hli' : li.val = ((Nat.log2 p.val : Int) - 64) * 2 ^ 32 := by
    rw [hli, Int.shiftLeft_eq, hi3', show (32#i32).toNat = 32 by simp]
    apply Int.bmod_eq_of_le <;> norm_num <;> omega
  apply WP.spec_bind (r_spec p msb hm hp0); intro r hr
  obtain ⟨hr1, hr2⟩ := r0_bounds p.val hp0
  rw [← hr] at hr1 hr2
  apply WP.spec_bind (loop_spec r hr1 hr2); rintro fr ⟨hfr, hF⟩
  rw [hr] at hfr hF
  apply WP.spec_bind (IScalar.ShiftRight_IScalar_spec fr 32#i32 (by simp) (by simp)); rintro f32 ⟨hf32, -⟩
  have hf32' : f32.val = ((B032.fracLoop 14 (B032.r0 p.val) (2 ^ 63) 0 / 2 ^ 32 : Nat) : Int) := by
    rw [hf32, Int.shiftRight_eq_div_pow, hfr, show (32#i32).toNat = 32 by simp]; push_cast; rfl
  have hlb := log2x32_bounds p.val hl2 hF
  have hsum : li.val + f32.val = B032.log2x32 p.val := by rw [hli', hf32']; rfl
  apply WP.spec_bind (IScalar.add_spec (x := li) (y := f32)
    (by rw [hsum]; exact (i128_int _ (by omega) (by omega)).1)
    (by rw [hsum]; exact (i128_int _ (by omega) (by omega)).2)); intro l2 hl2'
  rw [hsum] at hl2'
  have hprodb : -2 ^ 86 ≤ l2.val * 59543866431248 ∧ l2.val * 59543866431248 ≤ 2 ^ 86 := by
    rw [hl2']; constructor <;> nlinarith [hlb.1, hlb.2]
  apply WP.spec_bind (IScalar.mul_spec (x := l2) (y := 59543866431248#i128)
    (by have := i128_int (l2.val * (59543866431248#i128).val) (by simp; omega) (by simp; omega); exact this.1)
    (by have := i128_int (l2.val * (59543866431248#i128).val) (by simp; omega) (by simp; omega); exact this.2));
    intro lb hlb'
  have hlbv : lb.val = B032.log2x32 p.val * B032.LOG_B_2_X32 := by rw [hlb', hl2']; rfl
  have hlbb : -2 ^ 86 ≤ lb.val ∧ lb.val ≤ 2 ^ 86 := by rw [hlb']; simpa using hprodb
  apply WP.spec_bind (IScalar.sub_spec (x := lb) (y := 184467440737095516#i128)
    (by have := i128_int (lb.val - (184467440737095516#i128).val) (by simp; omega) (by simp; omega); exact this.1)
    (by have := i128_int (lb.val - (184467440737095516#i128).val) (by simp; omega) (by simp; omega); exact this.2));
    intro i4 hi4
  apply WP.spec_bind (IScalar.ShiftRight_IScalar_spec i4 64#i32 (by simp) (by simp)); rintro i5 ⟨hi5, -⟩
  have hi5' : i5.val = B032.tickLow p.val := by
    rw [hi5, Int.shiftRight_eq_div_pow, hi4, hlbv, show (64#i32).toNat = 64 by simp]; rfl
  apply WP.spec_bind (try_from_spec i5 (by rw [hi5']; omega) (by rw [hi5']; omega)); rintro r1 ⟨tl, rfl, htl⟩
  rw [B031Proof.unwrap_ok, bind_ok]
  apply WP.spec_bind (IScalar.add_spec (x := lb) (y := 15793534762490258745#i128)
    (by have := i128_int (lb.val + (15793534762490258745#i128).val) (by simp; omega) (by simp; omega); exact this.1)
    (by have := i128_int (lb.val + (15793534762490258745#i128).val) (by simp; omega) (by simp; omega); exact this.2));
    intro i6 hi6
  apply WP.spec_bind (IScalar.ShiftRight_IScalar_spec i6 64#i32 (by simp) (by simp)); rintro i7 ⟨hi7, -⟩
  have hi7' : i7.val = B032.tickHigh p.val := by
    rw [hi7, Int.shiftRight_eq_div_pow, hi6, hlbv, show (64#i32).toNat = 64 by simp]; rfl
  apply WP.spec_bind (try_from_spec i7 (by rw [hi7']; omega) (by rw [hi7']; omega)); rintro r2 ⟨th, rfl, hth⟩
  rw [B031Proof.unwrap_ok, bind_ok]
  rw [hi5'] at htl
  rw [hi7'] at hth
  split
  · rename_i heq
    rw [WP.spec_ok, htl, B032.answer, if_pos (by rw [← htl, ← hth, heq])]
  · rename_i hne
    have hne' : B032.tickLow p.val ≠ B032.tickHigh p.val := by
      intro h; apply hne; apply IScalar.val_eq_imp_iff.mpr ?_ ; rw [htl, hth, h]
    apply WP.spec_bind (B031Proof.main_spec th (by rw [hth]; omega) (by rw [hth]; omega)); intro q hq
    rw [hth] at hq
    split
    · rename_i hle
      have hle' : q.val ≤ p.val := by simpa using hle
      rw [WP.spec_ok, hth, B032.answer, if_neg hne', if_pos (by rw [← hq]; exact hle')]
    · rename_i hle
      have hle' : ¬ q.val ≤ p.val := by simpa using hle
      rw [WP.spec_ok, htl, B032.answer, if_neg hne', if_neg (by rw [← hq]; exact hle')]

theorem returns_model (p : Std.U128) (h1 : 4295048016 ≤ p.val) (h2 : p.val ≤ 79226673515401279992447579055) :
    ∃ t, math.tick_math.tick_index_from_sqrt_price p = ok t ∧ t.val = B032.answer p.val :=
  B031Proof.spec_ex (main_spec p h1 h2)

theorem highest_tick_at_or_below (p : Std.U128) (h1 : 4295048016 ≤ p.val)
    (h2 : p.val ≤ 79226673515401279992447579055) :
    ∃ t, math.tick_math.tick_index_from_sqrt_price p = ok t ∧ -443636 ≤ t.val ∧ t.val ≤ 443636 ∧
      (∃ q, math.tick_math.sqrt_price_from_tick_index t = ok q ∧ q.val ≤ p.val) ∧
      (∀ t' : Std.I32, t.val < t'.val → t'.val ≤ 443636 →
        ∃ q', math.tick_math.sqrt_price_from_tick_index t' = ok q' ∧ p.val < q'.val) := by
  obtain ⟨t, ht, htv⟩ := returns_model p h1 h2
  obtain ⟨a1, a2, a3, a4⟩ := B032.answer_correct p.val h1 h2
  simp only [B032.MIN_TICK, B032.MAX_TICK] at a1 a2 a4
  rw [← htv] at a1 a2 a3 a4
  refine ⟨t, ht, a1, a2, ?_, ?_⟩
  · obtain ⟨q, hq, hqv⟩ := B031Proof.returns_on_valid t a1 a2
    exact ⟨q, hq, by rw [hqv]; exact a3⟩
  · intro t' h1' h2'
    obtain ⟨q, hq, hqv⟩ := B031Proof.returns_on_valid t' (by omega) h2'
    refine ⟨q, hq, ?_⟩
    rw [hqv]
    have hlt := a4 (by omega)
    rcases Int.lt_or_eq_of_le (show t.val + 1 ≤ t'.val by omega) with h | h
    · have := B031.sqrtPrice_strictMono (t.val + 1) t'.val (by simp [B031.MIN_TICK]; omega) h
        (by simp [B031.MAX_TICK]; omega)
      omega
    · rw [← h]; exact hlt

end B032Proof

theorem orca_whirlpool_math.math.tick_math.tick_index_from_sqrt_price_spec
    (p : Aeneas.Std.U128) (hlo : 4295048016 ≤ p.val) (hhi : p.val ≤ 79226673515401279992447579055) :
    ∃ t : Aeneas.Std.I32,
      orca_whirlpool_math.math.tick_math.tick_index_from_sqrt_price p = Aeneas.Std.Result.ok t ∧
      -443636 ≤ t.val ∧ t.val ≤ 443636 ∧
      (∃ q : Aeneas.Std.U128,
        orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t = Aeneas.Std.Result.ok q ∧
        q.val ≤ p.val) ∧
      ∀ (t' : Aeneas.Std.I32) (q' : Aeneas.Std.U128), t.val < t'.val → t'.val ≤ 443636 →
        orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t' = Aeneas.Std.Result.ok q' →
        p.val < q'.val := by
  obtain ⟨t, ht, h1, h2, hq, hall⟩ := B032Proof.highest_tick_at_or_below p hlo hhi
  refine ⟨t, ht, h1, h2, hq, ?_⟩
  intro t' q' hlt hle hq'
  obtain ⟨q'', hq'', hlt''⟩ := hall t' hlt hle
  rw [hq'] at hq''
  simp at hq''
  rw [hq'']
  exact hlt''
