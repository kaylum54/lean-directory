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

theorem orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index_strictMono
    (t t' : Aeneas.Std.I32) (hlo : -443636 ≤ t.val) (hlt : t.val < t'.val) (hhi : t'.val ≤ 443636) :
    ∃ p p' : Aeneas.Std.U128,
      orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t = Aeneas.Std.Result.ok p ∧
      orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t' = Aeneas.Std.Result.ok p' ∧
      p.val < p'.val := by
  obtain ⟨p, hp, -⟩ := B031Proof.returns_on_valid t hlo (by omega)
  obtain ⟨p', hp', -⟩ := B031Proof.returns_on_valid t' (by omega) hhi
  exact ⟨p, p', hp, hp', B031Proof.strictly_increasing t t' hlo hlt hhi p p' hp hp'⟩
