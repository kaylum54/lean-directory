import OrcaWhirlpoolMath

namespace B031

open Aeneas Aeneas.Std Result
open orca_whirlpool_math

/-!
## Part 1: Pure `Nat` model of `sqrt_price_from_tick_index`

We model the 19-step binary exponentiation loops for positive and negative ticks
in `Nat`, prove strict monotonicity by comparing `n` and `n + 1` at the lowest
zero bit of `n`, and derive the intermediate upper bounds needed for totality.
-/

def posConst : Nat → Nat
  | 0  => 79232123823359799118286999567
  | 1  => 79236085330515764027303304731
  | 2  => 79244008939048815603706035061
  | 3  => 79259858533276714757314932305
  | 4  => 79291567232598584799939703904
  | 5  => 79355022692464371645785046466
  | 6  => 79482085999252804386437311141
  | 7  => 79736823300114093921829183326
  | 8  => 80248749790819932309965073892
  | 9  => 81282483887344747381513967011
  | 10 => 83390072131320151908154831281
  | 11 => 87770609709833776024991924138
  | 12 => 97234110755111693312479820773
  | 13 => 119332217159966728226237229890
  | 14 => 179736315981702064433883588727
  | 15 => 407748233172238350107850275304
  | 16 => 2098478828474011932436660412517
  | 17 => 55581415166113811149459800483533
  | 18 => 38992368544603139932233054999993551
  | _  => 2 ^ 96

def negConst : Nat → Nat
  | 0  => 18445821805675392311
  | 1  => 18444899583751176498
  | 2  => 18443055278223354162
  | 3  => 18439367220385604838
  | 4  => 18431993317065449817
  | 5  => 18417254355718160513
  | 6  => 18387811781193591352
  | 7  => 18329067761203520168
  | 8  => 18212142134806087854
  | 9  => 17980523815641551639
  | 10 => 17526086738831147013
  | 11 => 16651378430235024244
  | 12 => 15030750278693429944
  | 13 => 12247334978882834399
  | 14 => 8131365268884726200
  | 15 => 3584323654723342297
  | 16 => 696457651847595233
  | 17 => 26294789957452057
  | 18 => 37481735321082
  | _  => 2 ^ 64

def posStep (k : Nat) (b : Bool) (r : Nat) : Nat :=
  if b then (r * posConst k) / 2 ^ 96 else r

def posRatioAt : Nat → Nat → Nat
  | 0, _ => 2 ^ 96
  | k + 1, n => posStep k (Nat.testBit n k) (posRatioAt k n)

def posRatio (n : Nat) : Nat := posRatioAt 19 n
def posPrice (n : Nat) : Nat := posRatio n / 2 ^ 32

def negStep (k : Nat) (b : Bool) (r : Nat) : Nat :=
  if b then (r * negConst k) / 2 ^ 64 else r

def negRatioAt : Nat → Nat → Nat
  | 0, _ => 2 ^ 64
  | k + 1, m => negStep k (Nat.testBit m k) (negRatioAt k m)

def negPrice (m : Nat) : Nat := negRatioAt 19 m

/-! ### Elementary `Nat` division and step monotonicity -/

theorem nat_div_add_le (a b m : Nat) : a / m + b / m ≤ (a + b) / m := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    rw [Nat.le_div_iff_mul_le hm_pos]
    have h1 : a / m * m ≤ a := Nat.div_mul_le_self a m
    have h2 : b / m * m ≤ b := Nat.div_mul_le_self b m
    calc
      (a / m + b / m) * m = a / m * m + b / m * m := Nat.add_mul _ _ _
      _ ≤ a + b := Nat.add_le_add h1 h2

theorem posConst_ge (k : Nat) : 2 ^ 96 ≤ posConst k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 =>
    decide
  | _ + 19 =>
    simp [posConst]

theorem negConst_le (k : Nat) : negConst k ≤ 2 ^ 64 := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 =>
    decide
  | _ + 19 =>
    simp [negConst]

theorem posStep_ge (k : Nat) (b : Bool) (x : Nat) : x ≤ posStep k b x := by
  unfold posStep
  cases b with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    have hC : 2 ^ 96 ≤ posConst k := posConst_ge k
    have hm : 0 < 2 ^ 96 := by decide
    rw [Nat.le_div_iff_mul_le hm]
    exact Nat.mul_le_mul_left x hC

theorem posStep_gap (k : Nat) (b : Bool) (x y d : Nat) (hxy : x + d ≤ y) :
    posStep k b x + d ≤ posStep k b y := by
  unfold posStep
  cases b with
  | false => simpa using hxy
  | true =>
    simp only [↓reduceIte]
    have hC : 2 ^ 96 ≤ posConst k := posConst_ge k
    have hm : 0 < 2 ^ 96 := by decide
    have h1 : d ≤ (d * posConst k) / 2 ^ 96 := by
      rw [Nat.le_div_iff_mul_le hm]
      exact Nat.mul_le_mul_left d hC
    have h2 : (x * posConst k) / 2 ^ 96 + (d * posConst k) / 2 ^ 96 ≤
        ((x + d) * posConst k) / 2 ^ 96 := by
      rw [Nat.add_mul]
      exact nat_div_add_le _ _ _
    have h3 : ((x + d) * posConst k) / 2 ^ 96 ≤ (y * posConst k) / 2 ^ 96 :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ hxy)
    omega

theorem negStep_le (k : Nat) (b : Bool) (x : Nat) (hx : x ≤ 2 ^ 64) :
    negStep k b x ≤ 2 ^ 64 := by
  unfold negStep
  cases b with
  | false => simpa using hx
  | true =>
    simp only [↓reduceIte]
    have hD : negConst k ≤ 2 ^ 64 := negConst_le k
    have hm : 0 < 2 ^ 64 := by decide
    rw [Nat.div_le_iff_le_mul_add_pred hm]
    have hmul : x * negConst k ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul hx hD
    omega

theorem negStep_gap (k : Nat) (b : Bool) (x y d : Nat) (hxy : x + d ≤ y) :
    negStep k b x + (d * negConst k) / 2 ^ 64 ≤ negStep k b y := by
  unfold negStep
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hD : negConst k ≤ 2 ^ 64 := negConst_le k
    have hm : 0 < 2 ^ 64 := by decide
    have h1 : (d * negConst k) / 2 ^ 64 ≤ d := by
      rw [Nat.div_le_iff_le_mul_add_pred hm]
      have hmul : d * negConst k ≤ d * 2 ^ 64 := Nat.mul_le_mul_left d hD
      omega
    omega
  | true =>
    simp only [↓reduceIte]
    have h1 : (x * negConst k) / 2 ^ 64 + (d * negConst k) / 2 ^ 64 ≤
        ((x + d) * negConst k) / 2 ^ 64 := by
      rw [Nat.add_mul]
      exact nat_div_add_le _ _ _
    have h2 : ((x + d) * negConst k) / 2 ^ 64 ≤ (y * negConst k) / 2 ^ 64 :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ hxy)
    omega

/-! ### Binary increment decomposition -/

def trailingOnes : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n % 2 = 1 then 1 + trailingOnes fuel (n / 2) else 0

theorem trailingOnes_spec (fuel : Nat) :
    ∀ n : Nat, n < 2 ^ fuel - 1 →
      let j := trailingOnes fuel n
      j < fuel ∧
      (∀ i < j, Nat.testBit n i = true ∧ Nat.testBit (n + 1) i = false) ∧
      Nat.testBit n j = false ∧
      Nat.testBit (n + 1) j = true ∧
      (∀ i, j < i → Nat.testBit n i = Nat.testBit (n + 1) i) := by
  induction fuel with
  | zero =>
    intro n hn
    simp at hn
  | succ fuel ih =>
    intro n hn
    by_cases hodd : n % 2 = 1
    · have hpow : 1 ≤ 2 ^ fuel := Nat.one_le_two_pow
      have hq : n / 2 < 2 ^ fuel - 1 := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hrec := ih (n / 2) hq
      have hj_eq : trailingOnes (fuel + 1) n = 1 + trailingOnes fuel (n / 2) := by
        simp [trailingOnes, hodd]
      have hdiv_succ : (n + 1) / 2 = n / 2 + 1 := by omega
      have hmod_succ : (n + 1) % 2 = 0 := by omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hj_eq]; omega
      · intro i hi
        rw [hj_eq] at hi
        cases i with
        | zero =>
          simp [Nat.testBit_zero, hodd, hmod_succ]
        | succ i' =>
          rw [Nat.testBit_succ, Nat.testBit_succ, hdiv_succ]
          exact hrec.2.1 i' (by omega)
      · rw [hj_eq, Nat.add_comm 1, Nat.testBit_succ]
        exact hrec.2.2.1
      · rw [hj_eq, Nat.add_comm 1, Nat.testBit_succ, hdiv_succ]
        exact hrec.2.2.2.1
      · intro i hi
        rw [hj_eq] at hi
        cases i with
        | zero => omega
        | succ i' =>
          rw [Nat.testBit_succ, Nat.testBit_succ, hdiv_succ]
          exact hrec.2.2.2.2 i' (by omega)
    · have heven : n % 2 = 0 := by omega
      have hj_eq : trailingOnes (fuel + 1) n = 0 := by
        simp [trailingOnes, hodd]
      have hdiv_succ : (n + 1) / 2 = n / 2 := by omega
      have hmod_succ : (n + 1) % 2 = 1 := by omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hj_eq]; omega
      · intro i hi; rw [hj_eq] at hi; omega
      · rw [hj_eq]; simp [Nat.testBit_zero, heven]
      · rw [hj_eq]; simp [Nat.testBit_zero, hmod_succ]
      · intro i hi
        rw [hj_eq] at hi
        cases i with
        | zero => omega
        | succ i' =>
          rw [Nat.testBit_succ, Nat.testBit_succ, hdiv_succ]

/-! ### Positive tick monotonicity and bounds -/

def posAllOnes : Nat → Nat
  | 0 => 2 ^ 96
  | k + 1 => (posAllOnes k * posConst k) / 2 ^ 96

theorem posRatioAt_allOnes (k n : Nat) (h : ∀ i < k, Nat.testBit n i = true) :
    posRatioAt k n = posAllOnes k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [posRatioAt, posAllOnes, posStep]
    rw [h k (Nat.lt_succ_self k)]
    simp only [↓reduceIte]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem posRatioAt_allZeros (k n : Nat) (h : ∀ i < k, Nat.testBit n i = false) :
    posRatioAt k n = 2 ^ 96 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [posRatioAt, posStep]
    rw [h k (Nat.lt_succ_self k)]
    simp [ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem pos_gap_base (j : Nat) (hj : j < 19) :
    posAllOnes j + 2 ^ 32 ≤ posConst j := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 =>
    decide
  | _ + 19 => omega

theorem posRatioAt_gap_tail (n m j d : Nat) (k : Nat) (hjk : j + 1 ≤ k)
    (heq : ∀ i, j < i → Nat.testBit n i = Nat.testBit m i)
    (hbase : posRatioAt (j + 1) n + d ≤ posRatioAt (j + 1) m) :
    posRatioAt k n + d ≤ posRatioAt k m := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : j + 1 = k + 1
    · have : k = j := by omega
      subst this
      exact hbase
    · have hjk' : j + 1 ≤ k := by omega
      have hih := ih hjk'
      simp only [posRatioAt]
      rw [heq k (by omega)]
      exact posStep_gap k _ _ _ d hih

theorem posRatio_step_gap (n : Nat) (hn : n < 2 ^ 19 - 1) :
    posRatio n + 2 ^ 32 ≤ posRatio (n + 1) := by
  have hspec := trailingOnes_spec 19 n hn
  set j := trailingOnes 19 n
  obtain ⟨hj, hbelow, hnj, hn1j, habove⟩ := hspec
  have hleft : posRatioAt (j + 1) n = posAllOnes j := by
    simp only [posRatioAt, posStep, hnj]
    simp [posRatioAt_allOnes j n (fun i hi => (hbelow i hi).1)]
  have hright : posRatioAt (j + 1) (n + 1) = posConst j := by
    simp only [posRatioAt, posStep, hn1j, ↓reduceIte]
    rw [posRatioAt_allZeros j (n + 1) (fun i hi => (hbelow i hi).2)]
    exact Nat.mul_div_cancel_left (posConst j) (by decide : 0 < 2 ^ 96)
  have hbase : posRatioAt (j + 1) n + 2 ^ 32 ≤ posRatioAt (j + 1) (n + 1) := by
    rw [hleft, hright]
    exact pos_gap_base j hj
  exact posRatioAt_gap_tail n (n + 1) j (2 ^ 32) 19 (by omega) habove hbase

theorem posPrice_step_lt (n : Nat) (hn : n < 2 ^ 19 - 1) :
    posPrice n < posPrice (n + 1) := by
  unfold posPrice
  have hgap := posRatio_step_gap n hn
  have hm : 0 < 2 ^ 32 := by decide
  have h1 : posRatio n / 2 ^ 32 + 1 = (posRatio n + 2 ^ 32) / 2 ^ 32 := by
    rw [Nat.add_div_right _ hm]
  have h2 : (posRatio n + 2 ^ 32) / 2 ^ 32 ≤ posRatio (n + 1) / 2 ^ 32 :=
    Nat.div_le_div_right hgap
  omega

theorem posRatio_mono (n1 n2 : Nat) (h12 : n1 ≤ n2) (h2 : n2 ≤ 443636) :
    posRatio n1 ≤ posRatio n2 := by
  induction n2 with
  | zero =>
    have : n1 = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ k ih =>
    by_cases heq : n1 = k + 1
    · subst heq; exact Nat.le_refl _
    · have h1 : posRatio n1 ≤ posRatio k := ih (by omega) (by omega)
      have h2' : posRatio k + 2 ^ 32 ≤ posRatio (k + 1) := posRatio_step_gap k (by omega)
      omega

theorem posPrice_strict_mono (n1 n2 : Nat) (h12 : n1 < n2) (h2 : n2 ≤ 443636) :
    posPrice n1 < posPrice n2 := by
  induction n2 with
  | zero => omega
  | succ k ih =>
    have hstep := posPrice_step_lt k (by omega)
    by_cases heq : n1 = k
    · subst heq; exact hstep
    · have hlt := ih (by omega) (by omega)
      omega

theorem posRatio_max_lt : posRatio 443636 < 2 ^ 128 := by
  decide

theorem posRatioAt_le_posRatioAt (k m n : Nat) (hkm : k ≤ m) :
    posRatioAt k n ≤ posRatioAt m n := by
  induction hkm with
  | refl => exact Nat.le_refl _
  | @step m' _ ih =>
    exact Nat.le_trans ih (posStep_ge m' (Nat.testBit n m') (posRatioAt m' n))

theorem posRatioAt_le_posRatio (k n : Nat) (hk : k ≤ 19) :
    posRatioAt k n ≤ posRatio n :=
  posRatioAt_le_posRatioAt k 19 n hk

theorem posRatioAt_lt_pow128 (k n : Nat) (hk : k ≤ 19) (hn : n ≤ 443636) :
    posRatioAt k n < 2 ^ 128 := by
  have h1 := posRatioAt_le_posRatio k n hk
  have h2 := posRatio_mono n 443636 hn (Nat.le_refl _)
  have h3 := posRatio_max_lt
  omega

/-! ### Negative tick strict antitonicity and bounds -/

def negAllOnes : Nat → Nat
  | 0 => 2 ^ 64
  | k + 1 => (negAllOnes k * negConst k) / 2 ^ 64

def negMinGap (j : Nat) : Nat → Nat
  | 0 => negAllOnes j - negConst j
  | k + 1 =>
    if j + 1 ≤ k then (negMinGap j k * negConst k) / 2 ^ 64
    else negAllOnes j - negConst j

theorem negRatioAt_le_pow64 (k m : Nat) : negRatioAt k m ≤ 2 ^ 64 := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact negStep_le k _ _ ih

theorem negRatioAt_allOnes (k m : Nat) (h : ∀ i < k, Nat.testBit m i = true) :
    negRatioAt k m = negAllOnes k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [negRatioAt, negAllOnes, negStep]
    rw [h k (Nat.lt_succ_self k)]
    simp only [↓reduceIte]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem negRatioAt_allZeros (k m : Nat) (h : ∀ i < k, Nat.testBit m i = false) :
    negRatioAt k m = 2 ^ 64 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [negRatioAt, negStep]
    rw [h k (Nat.lt_succ_self k)]
    simp [ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem neg_gap_base (j : Nat) (hj : j < 19) :
    negConst j ≤ negAllOnes j ∧ 1 ≤ negMinGap j 19 := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 =>
    decide
  | _ + 19 => omega

theorem negRatioAt_gap_tail (m n j : Nat) (k : Nat) (hjk : j + 1 ≤ k)
    (heq : ∀ i, j < i → Nat.testBit m i = Nat.testBit n i)
    (hbase : negRatioAt (j + 1) n + (negAllOnes j - negConst j) ≤ negRatioAt (j + 1) m) :
    negRatioAt k n + negMinGap j k ≤ negRatioAt k m := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : j + 1 = k + 1
    · have hk : j = k := by omega
      subst hk
      have hmg : negMinGap j (j + 1) = negAllOnes j - negConst j := by
        simp [negMinGap]
      rw [hmg]
      exact hbase
    · have hjk' : j + 1 ≤ k := by omega
      have hih := ih hjk'
      have hmg : negMinGap j (k + 1) = (negMinGap j k * negConst k) / 2 ^ 64 := by
        simp [negMinGap, hjk']
      rw [hmg]
      simp only [negRatioAt]
      rw [heq k (by omega)]
      exact negStep_gap k _ _ _ (negMinGap j k) hih

theorem negPrice_step_lt (m : Nat) (hm : m < 2 ^ 19 - 1) :
    negPrice (m + 1) < negPrice m := by
  have hspec := trailingOnes_spec 19 m hm
  set j := trailingOnes 19 m
  obtain ⟨hj, hbelow, hmj, hm1j, habove⟩ := hspec
  have hbase_facts := neg_gap_base j hj
  have hleft : negRatioAt (j + 1) m = negAllOnes j := by
    simp only [negRatioAt, negStep, hmj]
    simp [negRatioAt_allOnes j m (fun i hi => (hbelow i hi).1)]
  have hright : negRatioAt (j + 1) (m + 1) = negConst j := by
    simp only [negRatioAt, negStep, hm1j, ↓reduceIte]
    rw [negRatioAt_allZeros j (m + 1) (fun i hi => (hbelow i hi).2)]
    exact Nat.mul_div_cancel_left (negConst j) (by decide : 0 < 2 ^ 64)
  have hbase : negRatioAt (j + 1) (m + 1) + (negAllOnes j - negConst j) ≤ negRatioAt (j + 1) m := by
    rw [hleft, hright]
    omega
  have h19 := negRatioAt_gap_tail m (m + 1) j 19 (by omega) habove hbase
  unfold negPrice
  have hpos := hbase_facts.2
  omega

theorem negPrice_strict_anti (m1 m2 : Nat) (h12 : m1 < m2) (h2 : m2 ≤ 443636) :
    negPrice m2 < negPrice m1 := by
  induction m2 with
  | zero => omega
  | succ k ih =>
    have hstep := negPrice_step_lt k (by omega)
    by_cases heq : m1 = k
    · subst heq; exact hstep
    · have hlt := ih (by omega) (by omega)
      omega

theorem negPrice_one_lt_posPrice_zero : negPrice 1 < posPrice 0 := by
  decide

theorem posPrice_max_eq : posPrice 443636 = 79226673515401279992447579055 := by
  decide

theorem negPrice_max_eq : negPrice 443636 = 4295048016 := by
  decide

/-!
## Part 2: Aeneas specifications for `u256_math` and `mul_shift_96`
-/

theorem u128_and_u64max (x : Std.U128) :
    (x &&& UScalar.cast .U128 core.num.U64.MAX).val = x.val % 2 ^ 64 := by
  have h1 : (UScalar.cast .U128 core.num.U64.MAX).val = 2 ^ 64 - 1 := by decide
  rw [UScalar.val_and, h1, Nat.and_two_pow_sub_one_eq_mod]

theorem u128_shr_u32_ok (x : Std.U128) (s : Std.U32) (hs : s.val < 128) :
    ∃ z : Std.U128, (x >>> s) = ok z ∧ z.val = x.val / 2 ^ s.val := by
  refine ⟨⟨x.bv.ushiftRight s.val⟩, ?_, ?_⟩
  · simp only [HShiftRight.hShiftRight, UScalar.shiftRight_UScalar, UScalar.shiftRight,
      UScalarTy.numBits, hs, ↓reduceIte]
  · change (x.bv.ushiftRight s.val).toNat = x.bv.toNat / 2 ^ s.val
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem u128_shr_i32_ok (x : Std.U128) (s : Std.I32) (hs0 : 0 ≤ s.val) (hs : s.val < 128) :
    ∃ z : Std.U128, (x >>> s) = ok z ∧ z.val = x.val / 2 ^ s.val.toNat := by
  have hsn : s.toNat < 128 := by simp; omega
  refine ⟨⟨x.bv.ushiftRight s.toNat⟩, ?_, ?_⟩
  · simp only [HShiftRight.hShiftRight, UScalar.shiftRight_IScalar, UScalar.shiftRight,
      UScalarTy.numBits, ge_iff_le, hs0, hsn, ↓reduceIte]
  · change (x.bv.ushiftRight s.toNat).toNat = x.bv.toNat / 2 ^ s.val.toNat
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem u128_shl_u32_ok (x : Std.U128) (s : Std.U32) (hs : s.val < 128) :
    ∃ z : Std.U128, (x <<< s) = ok z ∧ z.val = (x.val * 2 ^ s.val) % 2 ^ 128 := by
  refine ⟨⟨x.bv.shiftLeft s.val⟩, ?_, ?_⟩
  · simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft,
      UScalarTy.numBits, hs, ↓reduceIte]
  · change (x.bv.shiftLeft s.val).toNat = (x.bv.toNat * 2 ^ s.val) % 2 ^ 128
    rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem u64_shr_u32_ok (x : Std.U64) (s : Std.U32) (hs : s.val < 64) :
    ∃ z : Std.U64, (x >>> s) = ok z ∧ z.val = x.val / 2 ^ s.val := by
  refine ⟨⟨x.bv.ushiftRight s.val⟩, ?_, ?_⟩
  · simp only [HShiftRight.hShiftRight, UScalar.shiftRight_UScalar, UScalar.shiftRight,
      UScalarTy.numBits, hs, ↓reduceIte]
  · change (x.bv.ushiftRight s.val).toNat = x.bv.toNat / 2 ^ s.val
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem u64_shl_u32_ok (x : Std.U64) (s : Std.U32) (hs : s.val < 64) :
    ∃ z : Std.U64, (x <<< s) = ok z ∧ z.val = (x.val * 2 ^ s.val) % 2 ^ 64 := by
  refine ⟨⟨x.bv.shiftLeft s.val⟩, ?_, ?_⟩
  · simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft,
      UScalarTy.numBits, hs, ↓reduceIte]
  · change (x.bv.shiftLeft s.val).toNat = (x.bv.toNat * 2 ^ s.val) % 2 ^ 64
    rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem u128_add_ok (x y : Std.U128) (h : x.val + y.val < 2 ^ 128) :
    ∃ z : Std.U128, (x + y) = ok z ∧ z.val = x.val + y.val := by
  have hcb : UScalar.check_bounds .U128 (x.val + y.val) = true := by
    simp [UScalar.check_bounds, UScalarTy.numBits]; omega
  refine ⟨UScalar.ofNatCore (x.val + y.val) (by simp [UScalarTy.numBits]; omega), ?_, ?_⟩
  · unfold HAdd.hAdd instHAddUScalarResult UScalar.add UScalar.tryMk UScalar.tryMkOpt
    change ofOption (if h' : UScalar.check_bounds .U128 (x.val + y.val) = true then _ else none)
      Error.integerOverflow = _
    simp only [hcb, ↓reduceDIte]
    rfl
  · rfl

theorem u128_mul_ok (x y : Std.U128) (h : x.val * y.val < 2 ^ 128) :
    ∃ z : Std.U128, (x * y) = ok z ∧ z.val = x.val * y.val := by
  have hcb : UScalar.check_bounds .U128 (x.val * y.val) = true := by
    simp [UScalar.check_bounds, UScalarTy.numBits]; omega
  refine ⟨UScalar.ofNatCore (x.val * y.val) (by simp [UScalarTy.numBits]; omega), ?_, ?_⟩
  · unfold HMul.hMul instHMulUScalarResult UScalar.mul UScalar.tryMk UScalar.tryMkOpt
    change ofOption (if h' : UScalar.check_bounds .U128 (x.val * y.val) = true then _ else none)
      Error.integerOverflow = _
    simp only [hcb, ↓reduceDIte]
    rfl
  · rfl

theorem u128_lo_u128_spec (x : Std.U128) :
    ∃ z : Std.U128,
      U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 x = ok z ∧
      z.val = x.val % 2 ^ 64 := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 math.u256_math.U64_MAX
  refine ⟨x &&& UScalar.cast .U128 core.num.U64.MAX, ?_, u128_and_u64max x⟩
  simp

theorem u128_hi_u128_spec (x : Std.U128) :
    ∃ z : Std.U128,
      U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 x = ok z ∧
      z.val = x.val / 2 ^ 64 := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 math.u256_math.U64_RESOLUTION
  obtain ⟨z, hz, hzv⟩ := u128_shr_u32_ok x 64#u32 (by decide)
  exact ⟨z, hz, by simpa using hzv⟩

theorem u128_cast_u64_val (x : Std.U128) :
    (UScalar.cast .U64 x).val = x.val % 2 ^ 64 := by
  change (BitVec.setWidth 64 x.bv).toNat = x.bv.toNat % 2 ^ 64
  exact BitVec.toNat_setWidth 64 x.bv

theorem u64_cast_u128_val (x : Std.U64) :
    (UScalar.cast .U128 x).val = x.val := by
  change (BitVec.setWidth 128 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  have hx : x.bv.toNat < 2 ^ 64 := x.bv.isLt
  exact Nat.mod_eq_of_lt (by omega)

theorem u128_lo_spec (x : Std.U128) :
    ∃ z : Std.U64,
      U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo x = ok z ∧
      z.val = x.val % 2 ^ 64 := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo math.u256_math.U64_MAX
  refine ⟨UScalar.cast .U64 (x &&& UScalar.cast .U128 core.num.U64.MAX), ?_, ?_⟩
  · simp [lift]
  · rw [u128_cast_u64_val, u128_and_u64max, Nat.mod_mod]

theorem u128_hi_spec (x : Std.U128) :
    ∃ z : Std.U64,
      U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi x = ok z ∧
      z.val = x.val / 2 ^ 64 := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi math.u256_math.U64_RESOLUTION
  obtain ⟨i, hi, hval⟩ := u128_shr_u32_ok x 64#u32 (by decide)
  have h64 : (64#u32 : Std.U32).val = 64 := by decide
  rw [h64] at hval
  refine ⟨UScalar.cast .U64 i, ?_, ?_⟩
  · rw [hi]; simp
  · have hx : x.val < 2 ^ 128 := x.bv.isLt
    rw [u128_cast_u64_val, hval]
    exact Nat.mod_eq_of_lt (by omega)

theorem nat_or_of_disjoint_pow (a b k : Nat) (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have h1 : (a * 2 ^ k + b).testBit i =
      if i < k then b.testBit i else a.testBit (i - k) := by
    rw [Nat.mul_comm a (2 ^ k), Nat.testBit_two_pow_mul_add _ hb]
  have h2 : (a * 2 ^ k).testBit i =
      if i < k then false else a.testBit (i - k) := by
    have h0 : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
    have h := Nat.testBit_two_pow_mul_add (a := a) (b := 0) (i := k) h0 i
    rw [Nat.mul_comm a (2 ^ k)]
    simpa using h
  rw [h1, h2]
  by_cases hi : i < k
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    have hb0 : b.testBit i = false :=
      Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hb0]

theorem hi_lo_spec (hi lo : Std.U64) :
    ∃ z : Std.U128,
      math.u256_math.hi_lo hi lo = ok z ∧
      z.val = lo.val + hi.val * 2 ^ 64 := by
  unfold math.u256_math.hi_lo math.u256_math.U64_RESOLUTION
  obtain ⟨i1, hi1, hi1_val⟩ := u128_shl_u32_ok (UScalar.cast .U128 hi) 64#u32 (by decide)
  refine ⟨i1 ||| UScalar.cast .U128 lo, ?_, ?_⟩
  · simp only [lift, bind_ok]
    rw [hi1]; simp
  · have hhi_lt : hi.val < 2 ^ 64 := hi.bv.isLt
    have hlo_lt : lo.val < 2 ^ 64 := lo.bv.isLt
    have h64 : (64#u32 : Std.U32).val = 64 := by decide
    have hi1_eq : i1.val = hi.val * 2 ^ 64 := by
      rw [hi1_val, u64_cast_u128_val, h64]
      exact Nat.mod_eq_of_lt (by omega)
    rw [UScalar.val_or, hi1_eq, u64_cast_u128_val, nat_or_of_disjoint_pow hi.val lo.val 64 hlo_lt]
    omega

theorem u256_new_spec (h l : Std.U128) :
    ∃ w0 w1 w2 w3 : Std.U64,
      math.u256_math.U256Muldiv.new h l =
        ok { items := Array.make 4#usize [w0, w1, w2, w3] } ∧
      w0.val = l.val % 2 ^ 64 ∧ w1.val = l.val / 2 ^ 64 ∧
      w2.val = h.val % 2 ^ 64 ∧ w3.val = h.val / 2 ^ 64 := by
  unfold math.u256_math.U256Muldiv.new
  obtain ⟨w0, hw0, hw0v⟩ := u128_lo_spec l
  obtain ⟨w1, hw1, hw1v⟩ := u128_hi_spec l
  obtain ⟨w2, hw2, hw2v⟩ := u128_lo_spec h
  obtain ⟨w3, hw3, hw3v⟩ := u128_hi_spec h
  refine ⟨w0, w1, w2, w3, ?_, hw0v, hw1v, hw2v, hw3v⟩
  simp only [hw0, hw1, hw2, hw3, bind_ok]

theorem mul_u256_spec (v n : Std.U128) :
    ∃ w0 w1 w2 w3 : Std.U64,
      math.u256_math.mul_u256 v n =
        ok { items := Array.make 4#usize [w0, w1, w2, w3] } ∧
      w0.val + w1.val * 2 ^ 64 + w2.val * 2 ^ 128 + w3.val * 2 ^ 192 = v.val * n.val := by
  unfold math.u256_math.mul_u256
  have hv_lt : v.val < 2 ^ 128 := v.bv.isLt
  have hn_lt : n.val < 2 ^ 128 := n.bv.isLt
  obtain ⟨v_lo, hv_lo, hv_lov⟩ := u128_lo_u128_spec v
  obtain ⟨n_lo, hn_lo, hn_lov⟩ := u128_lo_u128_spec n
  have hc0_lt : v_lo.val * n_lo.val < 2 ^ 128 := by
    have h1 : v_lo.val < 2 ^ 64 := by rw [hv_lov]; exact Nat.mod_lt _ (by decide)
    have h2 : n_lo.val < 2 ^ 64 := by rw [hn_lov]; exact Nat.mod_lt _ (by decide)
    calc v_lo.val * n_lo.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
      _ < 2 ^ 128 := by decide
  obtain ⟨c0, hc0, hc0v⟩ := u128_mul_ok v_lo n_lo hc0_lt
  obtain ⟨n_hi, hn_hi, hn_hiv⟩ := u128_hi_u128_spec n
  have ha1_lt : v_lo.val * n_hi.val < 2 ^ 128 := by
    have h1 : v_lo.val < 2 ^ 64 := by rw [hv_lov]; exact Nat.mod_lt _ (by decide)
    have h2 : n_hi.val < 2 ^ 64 := by rw [hn_hiv]; omega
    calc v_lo.val * n_hi.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
      _ < 2 ^ 128 := by decide
  obtain ⟨a1, ha1, ha1v⟩ := u128_mul_ok v_lo n_hi ha1_lt
  obtain ⟨v_hi, hv_hi, hv_hiv⟩ := u128_hi_u128_spec v
  have hb0_lt : v_hi.val * n_lo.val < 2 ^ 128 := by
    have h1 : v_hi.val < 2 ^ 64 := by rw [hv_hiv]; omega
    have h2 : n_lo.val < 2 ^ 64 := by rw [hn_lov]; exact Nat.mod_lt _ (by decide)
    calc v_hi.val * n_lo.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
      _ < 2 ^ 128 := by decide
  obtain ⟨b0, hb0, hb0v⟩ := u128_mul_ok v_hi n_lo hb0_lt
  obtain ⟨c0_hi, hc0_hi, hc0_hiv⟩ := u128_hi_u128_spec c0
  obtain ⟨a1_lo, ha1_lo, ha1_lov⟩ := u128_lo_u128_spec a1
  have hi6_lt : c0_hi.val + a1_lo.val < 2 ^ 128 := by
    have h1 : c0_hi.val < 2 ^ 64 := by rw [hc0_hiv]; have := c0.bv.isLt; omega
    have h2 : a1_lo.val < 2 ^ 64 := by rw [ha1_lov]; exact Nat.mod_lt _ (by decide)
    omega
  obtain ⟨i6, hi6, hi6v⟩ := u128_add_ok c0_hi a1_lo hi6_lt
  obtain ⟨b0_lo, hb0_lo, hb0_lov⟩ := u128_lo_u128_spec b0
  have hc1_lt : i6.val + b0_lo.val < 2 ^ 128 := by
    have h1 : c0_hi.val < 2 ^ 64 := by rw [hc0_hiv]; have := c0.bv.isLt; omega
    have h2 : a1_lo.val < 2 ^ 64 := by rw [ha1_lov]; exact Nat.mod_lt _ (by decide)
    have h3 : b0_lo.val < 2 ^ 64 := by rw [hb0_lov]; exact Nat.mod_lt _ (by decide)
    omega
  obtain ⟨c1, hc1, hc1v⟩ := u128_add_ok i6 b0_lo hc1_lt
  obtain ⟨c1_lo, hc1_lo, hc1_lov⟩ := u128_lo_spec c1
  obtain ⟨c0_lo, hc0_lo, hc0_lov⟩ := u128_lo_spec c0
  obtain ⟨c01, hc01, hc01v⟩ := hi_lo_spec c1_lo c0_lo
  have hi10_lt : v_hi.val * n_hi.val < 2 ^ 128 := by
    have h1 : v_hi.val < 2 ^ 64 := by rw [hv_hiv]; omega
    have h2 : n_hi.val < 2 ^ 64 := by rw [hn_hiv]; omega
    calc v_hi.val * n_hi.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
      _ < 2 ^ 128 := by decide
  obtain ⟨i10, hi10, hi10v⟩ := u128_mul_ok v_hi n_hi hi10_lt
  obtain ⟨c1_hi, hc1_hi, hc1_hiv⟩ := u128_hi_u128_spec c1
  obtain ⟨a1_hi, ha1_hi, ha1_hiv⟩ := u128_hi_u128_spec a1
  obtain ⟨b0_hi, hb0_hi, hb0_hiv⟩ := u128_hi_u128_spec b0
  have hi10_le : i10.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := by
    rw [hi10v]
    exact Nat.mul_le_mul (by rw [hv_hiv]; omega) (by rw [hn_hiv]; omega)
  have hc1_hi_le : c1_hi.val ≤ 2 := by
    have h1 : c0_hi.val < 2 ^ 64 := by rw [hc0_hiv]; have := c0.bv.isLt; omega
    have h2 : a1_lo.val < 2 ^ 64 := by rw [ha1_lov]; exact Nat.mod_lt _ (by decide)
    have h3 : b0_lo.val < 2 ^ 64 := by rw [hb0_lov]; exact Nat.mod_lt _ (by decide)
    omega
  have ha1_hi_le : a1_hi.val ≤ 2 ^ 64 - 2 := by
    have hle : a1.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := by
      rw [ha1v]
      exact Nat.mul_le_mul (by rw [hv_lov]; have := Nat.mod_lt v.val (by decide : 0 < 2 ^ 64); omega) (by rw [hn_hiv]; omega)
    rw [ha1_hiv]; omega
  have hb0_hi_le : b0_hi.val ≤ 2 ^ 64 - 2 := by
    have hle : b0.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := by
      rw [hb0v]
      exact Nat.mul_le_mul (by rw [hv_hiv]; omega) (by rw [hn_lov]; have := Nat.mod_lt n.val (by decide : 0 < 2 ^ 64); omega)
    rw [hb0_hiv]; omega
  obtain ⟨i12, hi12, hi12v⟩ := u128_add_ok i10 c1_hi (by omega)
  obtain ⟨i14, hi14, hi14v⟩ := u128_add_ok i12 a1_hi (by omega)
  obtain ⟨c11, hc11, hc11v⟩ := u128_add_ok i14 b0_hi (by omega)
  obtain ⟨w0, w1, w2, w3, hnew, hw0v, hw1v, hw2v, hw3v⟩ := u256_new_spec c11 c01
  refine ⟨w0, w1, w2, w3, ?_, ?_⟩
  · simp only [hv_lo, hn_lo, hc0, hn_hi, ha1, hv_hi, hb0, hc0_hi, ha1_lo, hi6, hb0_lo, hc1,
      hc1_lo, hc0_lo, hc01, hi10, hc1_hi, hi12, ha1_hi, hi14, hb0_hi, hc11, bind_ok]
    exact hnew
  · have hwords : w0.val + w1.val * 2 ^ 64 + w2.val * 2 ^ 128 + w3.val * 2 ^ 192 =
        c01.val + c11.val * 2 ^ 128 := by
      have hc01_eq : w0.val + w1.val * 2 ^ 64 = c01.val := by
        rw [hw0v, hw1v]; omega
      have hc11_eq : w2.val + w3.val * 2 ^ 64 = c11.val := by
        rw [hw2v, hw3v]; omega
      omega
    rw [hwords]
    have hv_eq : v.val = v_lo.val + v_hi.val * 2 ^ 64 := by rw [hv_lov, hv_hiv]; omega
    have hn_eq : n.val = n_lo.val + n_hi.val * 2 ^ 64 := by rw [hn_lov, hn_hiv]; omega
    have hc0_eq : c0.val = c0_lo.val + c0_hi.val * 2 ^ 64 := by rw [hc0_lov, hc0_hiv]; omega
    have ha1_eq : a1.val = a1_lo.val + a1_hi.val * 2 ^ 64 := by rw [ha1_lov, ha1_hiv]; omega
    have hb0_eq : b0.val = b0_lo.val + b0_hi.val * 2 ^ 64 := by rw [hb0_lov, hb0_hiv]; omega
    have hc1_eq : c1.val = c1_lo.val + c1_hi.val * 2 ^ 64 := by rw [hc1_lov, hc1_hiv]; omega
    rw [hv_eq, hn_eq, hc01v, hc11v, hi14v, hi12v, hi10v]
    have hmul_expand :
        (v_lo.val + v_hi.val * 2 ^ 64) * (n_lo.val + n_hi.val * 2 ^ 64) =
        v_lo.val * n_lo.val + (v_lo.val * n_hi.val + v_hi.val * n_lo.val) * 2 ^ 64 +
        v_hi.val * n_hi.val * 2 ^ 128 := by ring
    rw [hmul_expand, ← hc0v, ← ha1v, ← hb0v, hc0_eq, ha1_eq, hb0_eq]
    have hc1_sum : c1_lo.val + c1_hi.val * 2 ^ 64 = c0_hi.val + a1_lo.val + b0_lo.val := by
      rw [← hc1_eq, hc1v, hi6v]
    omega

theorem loop_step_cont {α β : Type _} (body : α → Result (ControlFlow α β)) (x x' : α)
    (h : body x = ok (ControlFlow.cont x')) :
    loop body x = loop body x' := by
  rw [loop, h, bind_ok]

theorem loop_step_done {α β : Type _} (body : α → Result (ControlFlow α β)) (x : α) (y : β)
    (h : body x = ok (ControlFlow.done y)) :
    loop body x = ok y := by
  rw [loop, h, bind_ok]

theorem bind_pair_match {α β γ : Type _} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  simp only [bind_ok]
  rfl

theorem u256_copy_spec (w0 w1 w2 w3 : Std.U64) :
    math.u256_math.U256Muldiv.copy { items := Array.make 4#usize [w0, w1, w2, w3] } =
      ok { items := Array.make 4#usize [w0, w1, w2, w3] } := by
  unfold math.u256_math.U256Muldiv.copy
  let items := Array.make 4#usize [w0, w1, w2, w3]
  have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU64
      (Array.to_slice_mut (Array.repeat 4#usize 0#u64)).1 (Array.to_slice items) =
      ok (Array.to_slice items) := by
    unfold core.slice.Slice.copy_from_slice
    have hlen : (Array.to_slice_mut (Array.repeat 4#usize 0#u64)).1.len =
        (Array.to_slice items).len := by
      apply UScalar.eq_of_val_eq
      simp [Array.to_slice_mut, Array.to_slice, Slice.len]
    simp only [hlen, ↓reduceIte]
  have hback : (Array.to_slice_mut (Array.repeat 4#usize 0#u64)).2 (Array.to_slice items) =
      items := by
    simp only [Array.to_slice_mut, Array.to_slice, Array.from_slice, items]
    have hlen : (Slice.from (Array.make 4#usize [w0, w1, w2, w3]).val (by simp; scalar_tac)).val.length =
        (4#usize : Std.Usize).val := by simp
    simp only [hlen, ↓reduceDIte]
    rfl
  simp only [lift, bind_ok]
  change (do
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64
      (Array.to_slice_mut (Array.repeat 4#usize 0#u64)).1 (Array.to_slice items)
    ok (math.u256_math.U256Muldiv.mk ((Array.to_slice_mut (Array.repeat 4#usize 0#u64)).2 s2))) =
    ok (math.u256_math.U256Muldiv.mk items)
  rw [hcopy, bind_ok, hback]

theorem usize_sub_ok (a b c : Std.Usize) (h : b.val ≤ a.val) (hc : a.val - b.val = c.val) :
    a - b = ok c := by
  have hnot : ¬ (a.val < b.val) := by omega
  unfold HSub.hSub instHSubUScalarResult UScalar.sub
  simp only [hnot, ↓reduceIte]
  congr 1
  apply UScalar.eq_of_val_eq
  change (BitVec.ofNat UScalarTy.Usize.numBits (a.val - b.val)).toNat = c.val
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by scalar_tac)]
  exact hc

theorem u32_sub_ok (a b c : Std.U32) (h : b.val ≤ a.val) (hc : a.val - b.val = c.val) :
    a - b = ok c := by
  have hnot : ¬ (a.val < b.val) := by omega
  unfold HSub.hSub instHSubUScalarResult UScalar.sub
  simp only [hnot, ↓reduceIte]
  congr 1
  apply UScalar.eq_of_val_eq
  change (BitVec.ofNat UScalarTy.U32.numBits (a.val - b.val)).toNat = c.val
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by scalar_tac)]
  exact hc

theorem usize_4_sub_1 : (4#usize : Std.Usize) - 1#usize = ok 3#usize :=
  usize_sub_ok 4#usize 1#usize 3#usize (by decide) (by decide)

theorem usize_add_1_ok (a b : Std.Usize) (h : a.val + 1 = b.val) :
    a + 1#usize = ok b := by
  have hcb : UScalar.check_bounds .Usize (a.val + (1#usize : Std.Usize).val) = true := by
    simp [UScalar.check_bounds]; scalar_tac
  change ofOption (if h' : UScalar.check_bounds .Usize (a.val + (1#usize : Std.Usize).val) = true
    then some _ else none) Error.integerOverflow = ok b
  simp only [hcb, ↓reduceDIte, ofOption]
  congr 1
  apply UScalar.eq_of_val_eq
  have h1 : (1#usize : Std.Usize).val = 1 := by decide
  change a.val + (1#usize : Std.Usize).val = b.val
  omega

theorem u32_64_mul_4 : (64#u32 : Std.U32) * UScalar.cast .U32 (4#usize : Std.Usize) = ok 256#u32 := by
  have hcast : UScalar.cast .U32 (4#usize : Std.Usize) = 4#u32 := by
    apply UScalar.eq_of_val_eq
    change (BitVec.setWidth 32 (4#usize : Std.Usize).bv).toNat = 4
    rw [BitVec.toNat_setWidth]
    have h4 : (4#usize : Std.Usize).bv.toNat = 4 := by decide
    rw [h4]
  rw [hcast]
  have hcb : UScalar.check_bounds .U32 ((64#u32 : Std.U32).val * (4#u32 : Std.U32).val) = true := by
    simp [UScalar.check_bounds, UScalarTy.numBits]
  change ofOption (if h' : UScalar.check_bounds .U32 ((64#u32 : Std.U32).val * (4#u32 : Std.U32).val) = true
    then some _ else none) Error.integerOverflow = ok 256#u32
  simp only [hcb, ↓reduceDIte, ofOption]
  congr 1

theorem u32_96_sub_64 : (96#u32 : Std.U32) - 64#u32 = ok 32#u32 :=
  u32_sub_ok 96#u32 64#u32 32#u32 (by decide) (by decide)

theorem u32_64_sub_32 : (64#u32 : Std.U32) - 32#u32 = ok 32#u32 :=
  u32_sub_ok 64#u32 32#u32 32#u32 (by decide) (by decide)

theorem range_usize_next_lt (s e s' : Std.Usize) (h : s.val < e.val) (hs' : s.val + 1 = s'.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨s, e⟩ =
      ok (some s, ⟨s', e⟩) := by
  unfold core.iter.range.IteratorRange.next
  simp only [core.iter.range.StepUsize, core.iter.range.UScalarStep,
    core.cmp.PartialOrdUsize, core.cmp.impls.PartialOrdUsize.lt,
    core.clone.CloneUsize, core.clone.impls.CloneUsize.clone,
    core.iter.range.UScalarStep.forward_checked, bind_ok]
  have hlt : decide (s.val < e.val) = true := by simp [h]
  have hle : s.val + (1#usize : Std.Usize).val ≤ UScalar.max .Usize := by scalar_tac
  simp only [hlt, hle, ↓reduceIte, ↓reduceDIte, bind_ok]
  congr 1; congr 1; congr 1
  apply UScalar.eq_of_val_eq
  have h1 : (1#usize : Std.Usize).val = 1 := by decide
  change s.val + (1#usize : Std.Usize).val = s'.val
  omega

theorem range_usize_next_ge (s e : Std.Usize) (h : e.val ≤ s.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨s, e⟩ =
      ok (none, ⟨s, e⟩) := by
  unfold core.iter.range.IteratorRange.next
  simp only [core.iter.range.StepUsize, core.iter.range.UScalarStep,
    core.cmp.PartialOrdUsize, core.cmp.impls.PartialOrdUsize.lt, bind_ok]
  have hlt : decide (s.val < e.val) = false := by
    simp only [decide_eq_false_iff_not]; omega
  simp only [hlt, Bool.false_eq_true, ↓reduceIte]

theorem rev_range_usize_next_lt (s e e' : Std.Usize) (h : s.val < e.val) (he' : e'.val + 1 = e.val) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize)
      ⟨⟨s, e⟩⟩ = ok (some e', ⟨⟨s, e'⟩⟩) := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
    core.ops.range.Range.Insts.DoubleEndedIterator
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back
  simp only [core.iter.range.StepUsize, core.iter.range.UScalarStep,
    core.cmp.PartialOrdUsize, core.cmp.impls.PartialOrdUsize.lt,
    core.iter.range.UScalarStep.backward_checked, bind_ok]
  have hlt : decide (s.val < e.val) = true := by simp [h]
  have hge : (1#usize : Std.Usize).val ≤ e.val := by
    have h1 : (1#usize : Std.Usize).val = 1 := by decide
    omega
  simp only [hlt, hge, ↓reduceIte, ↓reduceDIte, bind_ok]
  have heq : UScalar.ofNatCore (e.val - (1#usize : Std.Usize).val) (by scalar_tac) = e' := by
    apply UScalar.eq_of_val_eq
    have h1 : (1#usize : Std.Usize).val = 1 := by decide
    change e.val - (1#usize : Std.Usize).val = e'.val
    omega
  rw [heq]
  rfl

theorem rev_range_usize_next_ge (s e : Std.Usize) (h : e.val ≤ s.val) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize)
      ⟨⟨s, e⟩⟩ = ok (none, ⟨⟨s, e⟩⟩) := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
    core.ops.range.Range.Insts.DoubleEndedIterator
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back
  simp only [core.iter.range.StepUsize, core.iter.range.UScalarStep,
    core.cmp.PartialOrdUsize, core.cmp.impls.PartialOrdUsize.lt, bind_ok]
  have hlt : decide (s.val < e.val) = false := by
    simp only [decide_eq_false_iff_not]; omega
  simp only [hlt, Bool.false_eq_true, ↓reduceIte, bind_ok]
  rfl

theorem array4_index_0 (w0 w1 w2 w3 : Std.U64) :
    Array.index_usize (Array.make 4#usize [w0, w1, w2, w3]) 0#usize = ok w0 := by
  simp [Array.index_usize, Array.make]

theorem array4_index_1 (w0 w1 w2 w3 : Std.U64) :
    Array.index_usize (Array.make 4#usize [w0, w1, w2, w3]) 1#usize = ok w1 := by
  simp [Array.index_usize, Array.make]

theorem array4_index_2 (w0 w1 w2 w3 : Std.U64) :
    Array.index_usize (Array.make 4#usize [w0, w1, w2, w3]) 2#usize = ok w2 := by
  simp [Array.index_usize, Array.make]

theorem array4_index_3 (w0 w1 w2 w3 : Std.U64) :
    Array.index_usize (Array.make 4#usize [w0, w1, w2, w3]) 3#usize = ok w3 := by
  simp [Array.index_usize, Array.make]

theorem array4_update_0 (w0 w1 w2 w3 v : Std.U64) :
    Array.update (Array.make 4#usize [w0, w1, w2, w3]) 0#usize v =
      ok (Array.make 4#usize [v, w1, w2, w3]) := by
  simp [Array.update, Array.make]

theorem array4_update_1 (w0 w1 w2 w3 v : Std.U64) :
    Array.update (Array.make 4#usize [w0, w1, w2, w3]) 1#usize v =
      ok (Array.make 4#usize [w0, v, w2, w3]) := by
  simp [Array.update, Array.make]

theorem array4_update_2 (w0 w1 w2 w3 v : Std.U64) :
    Array.update (Array.make 4#usize [w0, w1, w2, w3]) 2#usize v =
      ok (Array.make 4#usize [w0, w1, v, w3]) := by
  simp [Array.update, Array.make]

theorem array4_update_3 (w0 w1 w2 w3 v : Std.U64) :
    Array.update (Array.make 4#usize [w0, w1, w2, w3]) 3#usize v =
      ok (Array.make 4#usize [w0, w1, w2, v]) := by
  simp [Array.update, Array.make]

theorem shift_word_right_body_step (src res : math.u256_math.U256Muldiv)
    (s e s' : Std.Usize) (v : Std.U64) (a' : Array Std.U64 4#usize)
    (hlt : s.val < e.val) (hs' : s.val + 1 = s'.val)
    (hidx : Array.index_usize src.items s' = ok v)
    (hupd : Array.update res.items s v = ok a') :
    math.u256_math.U256Muldiv.shift_word_right_loop.body src ⟨s, e⟩ res =
      ok (ControlFlow.cont (⟨s', e⟩, { items := a' })) := by
  unfold math.u256_math.U256Muldiv.shift_word_right_loop.body
  rw [range_usize_next_lt s e s' hlt hs', bind_pair_match]
  change (do
    let i1 ← s + 1#usize
    let i2 ← Array.index_usize src.items i1
    let a ← Array.update res.items s i2
    ok (ControlFlow.cont (core.ops.range.Range.mk s' e, math.u256_math.U256Muldiv.mk a))) = _
  rw [usize_add_1_ok s s' hs', bind_tc_ok, hidx, bind_tc_ok, hupd, bind_tc_ok]

theorem shift_word_right_body_done (src res : math.u256_math.U256Muldiv)
    (s e : Std.Usize) (hge : e.val ≤ s.val) :
    math.u256_math.U256Muldiv.shift_word_right_loop.body src ⟨s, e⟩ res =
      ok (ControlFlow.done res) := by
  unfold math.u256_math.U256Muldiv.shift_word_right_loop.body
  rw [range_usize_next_ge s e hge, bind_pair_match]

theorem u256_shift_word_right_spec (w0 w1 w2 w3 : Std.U64) :
    math.u256_math.U256Muldiv.shift_word_right
      { items := Array.make 4#usize [w0, w1, w2, w3] } =
      ok { items := Array.make 4#usize [w1, w2, w3, 0#u64] } := by
  unfold math.u256_math.U256Muldiv.shift_word_right
    math.u256_math.U256Muldiv.shift_word_right_loop
    math.u256_math.NUM_WORDS
  obtain ⟨z0, z1, z2, z3, hnew, _, _, _, hz3⟩ := u256_new_spec 0#u128 0#u128
  have hz3_eq : z3 = 0#u64 := UScalar.eq_of_val_eq (by simpa using hz3)
  rw [hnew, bind_ok, usize_4_sub_1, bind_ok]
  rw [loop_step_cont _ _ (⟨1#usize, 3#usize⟩, { items := Array.make 4#usize [w1, z1, z2, z3] })
    (shift_word_right_body_step _ _ 0#usize 3#usize 1#usize w1 _ (by decide) (by decide)
      (array4_index_1 _ _ _ _) (array4_update_0 _ _ _ _ _))]
  rw [loop_step_cont _ _ (⟨2#usize, 3#usize⟩, { items := Array.make 4#usize [w1, w2, z2, z3] })
    (shift_word_right_body_step _ _ 1#usize 3#usize 2#usize w2 _ (by decide) (by decide)
      (array4_index_2 _ _ _ _) (array4_update_1 _ _ _ _ _))]
  rw [loop_step_cont _ _ (⟨3#usize, 3#usize⟩, { items := Array.make 4#usize [w1, w2, w3, z3] })
    (shift_word_right_body_step _ _ 2#usize 3#usize 3#usize w3 _ (by decide) (by decide)
      (array4_index_3 _ _ _ _) (array4_update_2 _ _ _ _ _))]
  rw [hz3_eq]
  exact loop_step_done _ _ _ (shift_word_right_body_done _ _ 3#usize 3#usize (by decide))

theorem shift_right_loop1_body_step (res : math.u256_math.U256Muldiv)
    (s e s' : Std.Usize) (v1 v2 shr_v shl_v : Std.U64) (a' : Array Std.U64 4#usize)
    (hlt : s.val < e.val) (hs' : s.val + 1 = s'.val)
    (hidx1 : Array.index_usize res.items s = ok v1)
    (hshr : (v1 >>> 32#u32) = ok shr_v)
    (hidx2 : Array.index_usize res.items s' = ok v2)
    (hshl : (v2 <<< 32#u32) = ok shl_v)
    (hupd : Array.update res.items s (shr_v ||| shl_v) = ok a') :
    math.u256_math.U256Muldiv.shift_right_loop1.body 32#u32 ⟨s, e⟩ res =
      ok (ControlFlow.cont (⟨s', e⟩, { items := a' })) := by
  unfold math.u256_math.U256Muldiv.shift_right_loop1.body math.u256_math.U64_RESOLUTION
  rw [range_usize_next_lt s e s' hlt hs', bind_pair_match]
  change (do
    let i1 ← Array.index_usize res.items s
    let i2 ← i1 >>> 32#u32
    let i3 ← s + 1#usize
    let i4 ← Array.index_usize res.items i3
    let i5 ← 64#u32 - 32#u32
    let i6 ← i4 <<< i5
    let i7 ← lift (i2 ||| i6)
    let a ← Array.update res.items s i7
    ok (ControlFlow.cont (core.ops.range.Range.mk s' e, math.u256_math.U256Muldiv.mk a))) = _
  rw [hidx1, bind_tc_ok, hshr, bind_tc_ok, usize_add_1_ok s s' hs', bind_tc_ok, hidx2, bind_tc_ok,
    u32_64_sub_32, bind_tc_ok, hshl, bind_tc_ok]
  simp only [lift, bind_tc_ok]
  rw [hupd, bind_tc_ok]

theorem shift_right_loop1_body_done (res : math.u256_math.U256Muldiv)
    (s e : Std.Usize) (hge : e.val ≤ s.val) :
    math.u256_math.U256Muldiv.shift_right_loop1.body 32#u32 ⟨s, e⟩ res =
      ok (ControlFlow.done res) := by
  unfold math.u256_math.U256Muldiv.shift_right_loop1.body
  rw [range_usize_next_ge s e hge, bind_pair_match]

theorem u256_shift_right_96_spec (w0 w1 w2 w3 : Std.U64) :
    ∃ u0 u1 u2 : Std.U64,
      math.u256_math.U256Muldiv.shift_right
        { items := Array.make 4#usize [w0, w1, w2, w3] } 96#u32 =
        ok { items := Array.make 4#usize [u0, u1, u2, 0#u64] } ∧
      u0.val + u1.val * 2 ^ 64 + u2.val * 2 ^ 128 =
        (w0.val + w1.val * 2 ^ 64 + w2.val * 2 ^ 128 + w3.val * 2 ^ 192) / 2 ^ 96 := by
  unfold math.u256_math.U256Muldiv.shift_right
    math.u256_math.U256Muldiv.shift_right_loop0
    math.u256_math.U256Muldiv.shift_right_loop1
    math.u256_math.NUM_WORDS
    math.u256_math.U64_RESOLUTION
  obtain ⟨s0, hs0, hs0v⟩ := u64_shr_u32_ok w1 32#u32 (by decide)
  obtain ⟨t0, ht0, ht0v⟩ := u64_shl_u32_ok w2 32#u32 (by decide)
  obtain ⟨s1, hs1, hs1v⟩ := u64_shr_u32_ok w2 32#u32 (by decide)
  obtain ⟨t1, ht1, ht1v⟩ := u64_shl_u32_ok w3 32#u32 (by decide)
  obtain ⟨s2, hs2, hs2v⟩ := u64_shr_u32_ok w3 32#u32 (by decide)
  obtain ⟨t2, ht2, ht2v⟩ := u64_shl_u32_ok 0#u64 32#u32 (by decide)
  obtain ⟨s3, hs3, hs3v⟩ := u64_shr_u32_ok 0#u64 32#u32 (by decide)
  have ht2_eq : t2 = 0#u64 := UScalar.eq_of_val_eq (by simpa using ht2v)
  have hs3_eq : s3 = 0#u64 := UScalar.eq_of_val_eq (by simpa using hs3v)
  refine ⟨s0 ||| t0, s1 ||| t1, s2 ||| t2, ?_, ?_⟩
  · simp only [lift, bind_ok]
    rw [u32_64_mul_4, bind_ok]
    have hge : ¬ ((96#u32 : Std.U32) >= 256#u32) := by decide
    rw [ite_eq_right hge, u256_copy_spec, bind_ok]
    have hloop0_1 : math.u256_math.U256Muldiv.shift_right_loop0.body 96#u32
        { items := Array.make 4#usize [w0, w1, w2, w3] } =
        ok (ControlFlow.cont (32#u32, { items := Array.make 4#usize [w1, w2, w3, 0#u64] })) := by
      unfold math.u256_math.U256Muldiv.shift_right_loop0.body math.u256_math.U64_RESOLUTION
      have hge1 : (96#u32 : Std.U32) >= 64#u32 := by decide
      rw [ite_eq_left hge1, u256_shift_word_right_spec, bind_ok, u32_96_sub_64, bind_ok]
    have hloop0_2 : math.u256_math.U256Muldiv.shift_right_loop0.body 32#u32
        { items := Array.make 4#usize [w1, w2, w3, 0#u64] } =
        ok (ControlFlow.done (32#u32, { items := Array.make 4#usize [w1, w2, w3, 0#u64] })) := by
      unfold math.u256_math.U256Muldiv.shift_right_loop0.body math.u256_math.U64_RESOLUTION
      have hge2 : ¬ ((32#u32 : Std.U32) >= 64#u32) := by decide
      rw [ite_eq_right hge2]
    rw [loop_step_cont _ _ _ hloop0_1, loop_step_done _ _ _ hloop0_2, bind_pair_match]
    have hne0 : ¬ ((32#u32 : Std.U32) = 0#u32) := by decide
    rw [ite_eq_right hne0, usize_4_sub_1, bind_ok]
    rw [loop_step_cont _ _ (⟨1#usize, 3#usize⟩, { items := Array.make 4#usize [s0 ||| t0, w2, w3, 0#u64] })
      (shift_right_loop1_body_step _ 0#usize 3#usize 1#usize w1 w2 s0 t0 _ (by decide) (by decide)
        (array4_index_0 _ _ _ _) hs0 (array4_index_1 _ _ _ _) ht0 (array4_update_0 _ _ _ _ _))]
    rw [loop_step_cont _ _ (⟨2#usize, 3#usize⟩, { items := Array.make 4#usize [s0 ||| t0, s1 ||| t1, w3, 0#u64] })
      (shift_right_loop1_body_step _ 1#usize 3#usize 2#usize w2 w3 s1 t1 _ (by decide) (by decide)
        (array4_index_1 _ _ _ _) hs1 (array4_index_2 _ _ _ _) ht1 (array4_update_1 _ _ _ _ _))]
    rw [loop_step_cont _ _ (⟨3#usize, 3#usize⟩, { items := Array.make 4#usize [s0 ||| t0, s1 ||| t1, s2 ||| t2, 0#u64] })
      (shift_right_loop1_body_step _ 2#usize 3#usize 3#usize w3 0#u64 s2 t2 _ (by decide) (by decide)
        (array4_index_2 _ _ _ _) hs2 (array4_index_3 _ _ _ _) ht2 (array4_update_2 _ _ _ _ _))]
    rw [loop_step_done _ _ _ (shift_right_loop1_body_done _ 3#usize 3#usize (by decide))]
    rw [bind_ok, array4_index_3, bind_ok, hs3, bind_ok, hs3_eq, array4_update_3, bind_ok]
  · have h32 : (32#u32 : Std.U32).val = 32 := by decide
    rw [h32] at hs0v ht0v hs1v ht1v hs2v
    have hw0_lt : w0.val < 2 ^ 64 := w0.bv.isLt
    have hw1_lt : w1.val < 2 ^ 64 := w1.bv.isLt
    have hw2_lt : w2.val < 2 ^ 64 := w2.bv.isLt
    have hw3_lt : w3.val < 2 ^ 64 := w3.bv.isLt
    have hs0_lt : s0.val < 2 ^ 32 := by rw [hs0v]; omega
    have hs1_lt : s1.val < 2 ^ 32 := by rw [hs1v]; omega
    have ht0_eq : t0.val = (w2.val % 2 ^ 32) * 2 ^ 32 := by
      rw [ht0v]
      have : w2.val * 2 ^ 32 % 2 ^ 64 = (w2.val % 2 ^ 32) * 2 ^ 32 := by omega
      exact this
    have ht1_eq : t1.val = (w3.val % 2 ^ 32) * 2 ^ 32 := by
      rw [ht1v]
      have : w3.val * 2 ^ 32 % 2 ^ 64 = (w3.val % 2 ^ 32) * 2 ^ 32 := by omega
      exact this
    have hu0 : (s0 ||| t0).val = s0.val + t0.val := by
      rw [UScalar.val_or, Nat.or_comm, ht0_eq, nat_or_of_disjoint_pow _ _ 32 hs0_lt]
      omega
    have hu1 : (s1 ||| t1).val = s1.val + t1.val := by
      rw [UScalar.val_or, Nat.or_comm, ht1_eq, nat_or_of_disjoint_pow _ _ 32 hs1_lt]
      omega
    have hu2 : (s2 ||| t2).val = s2.val := by
      rw [ht2_eq, UScalar.val_or]
      simp
    rw [hu0, hu1, hu2, hs0v, ht0_eq, hs1v, ht1_eq, hs2v]
    omega

theorem num_words_body_cont (arr : Array Std.U64 4#usize) (s e e' : Std.Usize) (v : Std.U64)
    (hlt : s.val < e.val) (he' : e'.val + 1 = e.val)
    (hidx : Array.index_usize arr e' = ok v) (hv : ¬ ((v != 0#u64) = true)) :
    math.u256_math.U256Muldiv.num_words_loop.body arr ⟨⟨s, e⟩⟩ =
      ok (ControlFlow.cont ⟨⟨s, e'⟩⟩) := by
  unfold math.u256_math.U256Muldiv.num_words_loop.body
  rw [rev_range_usize_next_lt s e e' hlt he', bind_pair_match]
  change (do
    let i1 ← Array.index_usize arr e'
    if (i1 != 0#u64) = true then do
      let i2 ← e' + 1#usize
      ok (ControlFlow.done i2)
    else ok (ControlFlow.cont (core.iter.adapters.rev.Rev.mk (core.ops.range.Range.mk s e')))) = _
  rw [hidx, bind_tc_ok, ite_eq_right hv]

theorem num_words_body_done_nz (arr : Array Std.U64 4#usize) (s e e' : Std.Usize) (v : Std.U64)
    (hlt : s.val < e.val) (he' : e'.val + 1 = e.val)
    (hidx : Array.index_usize arr e' = ok v) (hv : (v != 0#u64) = true) :
    math.u256_math.U256Muldiv.num_words_loop.body arr ⟨⟨s, e⟩⟩ =
      ok (ControlFlow.done e) := by
  unfold math.u256_math.U256Muldiv.num_words_loop.body
  rw [rev_range_usize_next_lt s e e' hlt he', bind_pair_match]
  change (do
    let i1 ← Array.index_usize arr e'
    if (i1 != 0#u64) = true then do
      let i2 ← e' + 1#usize
      ok (ControlFlow.done i2)
    else ok (ControlFlow.cont (core.iter.adapters.rev.Rev.mk (core.ops.range.Range.mk s e')))) = _
  rw [hidx, bind_tc_ok, ite_eq_left hv, usize_add_1_ok e' e he', bind_tc_ok]

theorem num_words_body_done_end (arr : Array Std.U64 4#usize) (s e : Std.Usize)
    (hge : e.val ≤ s.val) :
    math.u256_math.U256Muldiv.num_words_loop.body arr ⟨⟨s, e⟩⟩ =
      ok (ControlFlow.done 0#usize) := by
  unfold math.u256_math.U256Muldiv.num_words_loop.body
  rw [rev_range_usize_next_ge s e hge, bind_pair_match]

theorem u256_num_words_le_two (u0 u1 : Std.U64) :
    ∃ n : Std.Usize,
      math.u256_math.U256Muldiv.num_words
        { items := Array.make 4#usize [u0, u1, 0#u64, 0#u64] } = ok n ∧
      n.val ≤ 2 := by
  unfold math.u256_math.U256Muldiv.num_words
    math.u256_math.U256Muldiv.num_words_loop
  simp only [lift, bind_ok]
  have hlen : Slice.len (Array.to_slice (Array.make 4#usize [u0, u1, 0#u64, 0#u64])) = 4#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.to_slice, Array.make]
  rw [hlen]
  have hrev : core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize)
      ⟨0#usize, 4#usize⟩ = ok ⟨⟨0#usize, 4#usize⟩⟩ := rfl
  rw [hrev, bind_ok]
  have h0 : ¬ ((0#u64 != 0#u64) = true) := by decide
  rw [loop_step_cont _ _ ⟨⟨0#usize, 3#usize⟩⟩
    (num_words_body_cont _ 0#usize 4#usize 3#usize 0#u64 (by decide) (by decide) (array4_index_3 _ _ _ _) h0)]
  rw [loop_step_cont _ _ ⟨⟨0#usize, 2#usize⟩⟩
    (num_words_body_cont _ 0#usize 3#usize 2#usize 0#u64 (by decide) (by decide) (array4_index_2 _ _ _ _) h0)]
  by_cases hu1 : (u1 != 0#u64) = true
  · refine ⟨2#usize, ?_, by decide⟩
    exact loop_step_done _ _ 2#usize
      (num_words_body_done_nz _ 0#usize 2#usize 1#usize u1 (by decide) (by decide) (array4_index_1 _ _ _ _) hu1)
  · rw [loop_step_cont _ _ ⟨⟨0#usize, 1#usize⟩⟩
      (num_words_body_cont _ 0#usize 2#usize 1#usize u1 (by decide) (by decide) (array4_index_1 _ _ _ _) hu1)]
    by_cases hu0 : (u0 != 0#u64) = true
    · refine ⟨1#usize, ?_, by decide⟩
      exact loop_step_done _ _ 1#usize
        (num_words_body_done_nz _ 0#usize 1#usize 0#usize u0 (by decide) (by decide) (array4_index_0 _ _ _ _) hu0)
    · refine ⟨0#usize, ?_, by decide⟩
      rw [loop_step_cont _ _ ⟨⟨0#usize, 0#usize⟩⟩
        (num_words_body_cont _ 0#usize 1#usize 0#usize u0 (by decide) (by decide) (array4_index_0 _ _ _ _) hu0)]
      exact loop_step_done _ _ 0#usize (num_words_body_done_end _ 0#usize 0#usize (by decide))

theorem u256_try_into_u128_spec (u0 u1 : Std.U64) :
    ∃ r : Std.U128,
      math.u256_math.U256Muldiv.try_into_u128
        { items := Array.make 4#usize [u0, u1, 0#u64, 0#u64] } =
        ok (core.result.Result.Ok r) ∧
      r.val = u0.val + u1.val * 2 ^ 64 := by
  unfold math.u256_math.U256Muldiv.try_into_u128 math.u256_math.U64_RESOLUTION
  obtain ⟨n, hn, hnle⟩ := u256_num_words_le_two u0 u1
  obtain ⟨i3, hi3, hi3v⟩ := u128_shl_u32_ok (UScalar.cast .U128 u1) 64#u32 (by decide)
  refine ⟨i3 ||| UScalar.cast .U128 u0, ?_, ?_⟩
  · rw [hn, bind_ok]
    have hngt : ¬ (n > 2#usize) := by
      intro hgt
      have hlt : (2#usize : Std.Usize).val < n.val := hgt
      have h2 : (2#usize : Std.Usize).val = 2 := by decide
      omega
    simp only [hngt, ↓reduceIte]
    simp only [Array.index_usize, Array.make, lift, bind_ok]
    simp [hi3]
  · have hu0_lt : u0.val < 2 ^ 64 := u0.bv.isLt
    have hu1_lt : u1.val < 2 ^ 64 := u1.bv.isLt
    have h64 : (64#u32 : Std.U32).val = 64 := by decide
    have hi3_eq : i3.val = u1.val * 2 ^ 64 := by
      rw [hi3v, u64_cast_u128_val, h64]
      exact Nat.mod_eq_of_lt (by omega)
    rw [UScalar.val_or, hi3_eq, u64_cast_u128_val, nat_or_of_disjoint_pow u1.val u0.val 64 hu0_lt]
    omega

theorem mul_shift_96_spec (n0 n1 : Std.U128)
    (h : (n0.val * n1.val) / 2 ^ 96 < 2 ^ 128) :
    ∃ r : Std.U128,
      math.tick_math.mul_shift_96 n0 n1 = ok r ∧
      r.val = (n0.val * n1.val) / 2 ^ 96 := by
  unfold math.tick_math.mul_shift_96
  obtain ⟨w0, w1, w2, w3, hmul, hmulv⟩ := mul_u256_spec n0 n1
  obtain ⟨u0, u1, u2, hshr, hshrv⟩ := u256_shift_right_96_spec w0 w1 w2 w3
  rw [hmulv] at hshrv
  have hu2_val : u2.val = 0 := by omega
  have hu2_eq : u2 = 0#u64 := UScalar.eq_of_val_eq (by simpa using hu2_val)
  rw [hu2_eq] at hshr
  obtain ⟨r, htry, htryv⟩ := u256_try_into_u128_spec u0 u1
  refine ⟨r, ?_, ?_⟩
  · rw [hmul, bind_ok, hshr, bind_ok, htry, bind_ok]
    rfl
  · omega

/-!
## Part 3: Specifications of `get_sqrt_price_positive_tick`, `get_sqrt_price_negative_tick`,
and `sqrt_price_from_tick_index`
-/

theorem i32_toNat_eq_bv_toNat (x : Std.I32) (hx0 : 0 ≤ x.val) :
    x.val.toNat = x.bv.toNat := by
  have hlt : x.bv.toNat < 2 ^ 31 := by
    have hval : x.val = x.bv.toInt := rfl
    rw [BitVec.toInt_eq_toNat_cond] at hval
    have hbv : x.bv.toNat < 2 ^ 32 := x.bv.isLt
    split_ifs at hval with h
    · omega
    · omega
  have hval : x.val = (x.bv.toNat : Int) := by
    change x.bv.toInt = (x.bv.toNat : Int)
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [show 2 * x.bv.toNat < 2 ^ 32 by omega, ↓reduceIte]
  rw [hval]
  exact Int.toNat_natCast x.bv.toNat

theorem i32_and_pow2_ne_zero (x mask : Std.I32) (k : Nat)
    (hx0 : 0 ≤ x.val) (hk : k < 31) (hmask : mask.bv = BitVec.ofNat 32 (2 ^ k)) :
    ((x &&& mask) != 0#i32) = Nat.testBit x.val.toNat k := by
  rw [i32_toNat_eq_bv_toNat x hx0]
  have hpow : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hand_nat : (x.bv &&& mask.bv).toNat = x.bv.toNat &&& (2 ^ k) := by
    rw [hmask, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow]
  have hiff : ((x &&& mask) != 0#i32) = true ↔ Nat.testBit x.bv.toNat k = true := by
    constructor
    · intro hne
      by_contra hfalse
      have htb : Nat.testBit x.bv.toNat k = false := by
        cases h : Nat.testBit x.bv.toNat k
        · rfl
        · exact absurd h hfalse
      have hzero_nat : (x.bv &&& mask.bv).toNat = 0 := by
        rw [hand_nat]
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases hik : k = i
        · subst hik; simp [htb]
        · simp [hik]
      have hzero : (x &&& mask) = 0#i32 := by
        cases x; cases mask
        apply congrArg IScalar.mk
        apply BitVec.eq_of_toNat_eq
        simpa using hzero_nat
      rw [hzero] at hne
      exact absurd hne (by decide)
    · intro htb
      by_contra hfalse
      have heq : (x &&& mask) = 0#i32 := by
        have hbeq : ((x &&& mask) == 0#i32) = true := by
          simp only [bne_iff_ne, ne_eq, not_not] at hfalse
          simp [hfalse]
        exact eq_of_beq hbeq
      have hzero_nat : (x.bv &&& mask.bv).toNat = 0 := by
        have := congrArg (fun z : Std.I32 => z.bv.toNat) heq
        simpa [IScalar.bv_and] using this
      rw [hand_nat] at hzero_nat
      have hk_bit : Nat.testBit (x.bv.toNat &&& 2 ^ k) k = false := by
        rw [hzero_nat]; simp
      rw [Nat.testBit_and, Nat.testBit_two_pow_self, htb] at hk_bit
      exact absurd hk_bit (by decide)
  cases h1 : ((x &&& mask) != 0#i32) <;> cases h2 : Nat.testBit x.bv.toNat k
  · rfl
  · exact absurd (hiff.mpr h2) (by simp [h1])
  · exact absurd (hiff.mp h1) (by simp [h2])
  · rfl

theorem pos_step_ok (tick : Std.I32) (k : Nat) (mask : Std.I32) (c r : Std.U128)
    (ht0 : 0 ≤ tick.val) (htmax : tick.val.toNat ≤ 443636)
    (hk : k < 19) (hmask : mask.bv = BitVec.ofNat 32 (2 ^ k))
    (hc : c.val = posConst k) (hr : r.val = posRatioAt k tick.val.toNat) :
    ∃ r' : Std.U128,
      (do
        let i ← lift (tick &&& mask)
        if i != 0#i32 then math.tick_math.mul_shift_96 r c else ok r) = ok r' ∧
      r'.val = posRatioAt (k + 1) tick.val.toNat := by
  simp only [lift, bind_ok]
  have hbit := i32_and_pow2_ne_zero tick mask k ht0 (by omega) hmask
  rw [hbit]
  cases hb : Nat.testBit tick.val.toNat k with
  | false =>
    refine ⟨r, by simp, ?_⟩
    simp only [posRatioAt, posStep, hb, Bool.false_eq_true, ↓reduceIte]
    exact hr
  | true =>
    have hlt : (r.val * c.val) / 2 ^ 96 < 2 ^ 128 := by
      rw [hr, hc]
      have hstep : (posRatioAt k tick.val.toNat * posConst k) / 2 ^ 96 =
          posRatioAt (k + 1) tick.val.toNat := by
        simp only [posRatioAt, posStep, hb, ↓reduceIte]
      rw [hstep]
      exact posRatioAt_lt_pow128 (k + 1) tick.val.toNat (by omega) htmax
    obtain ⟨r', hr', hr'v⟩ := mul_shift_96_spec r c hlt
    refine ⟨r', by simp [hr'], ?_⟩
    simp only [posRatioAt, posStep, hb, ↓reduceIte]
    rw [hr'v, hr, hc]

theorem get_sqrt_price_positive_tick_spec (tick : Std.I32)
    (ht0 : 0 ≤ tick.val) (htmax : tick.val ≤ 443636) :
    ∃ p : Std.U128,
      math.tick_math.get_sqrt_price_positive_tick tick = ok p ∧
      p.val = posPrice tick.val.toNat := by
  have htn : tick.val.toNat ≤ 443636 := by omega
  unfold math.tick_math.get_sqrt_price_positive_tick
  -- Step 0
  have h0 : ∃ r0 : Std.U128,
      (do
        let i ← lift (tick &&& 1#i32)
        if i != 0#i32 then ok 79232123823359799118286999567#u128
        else ok 79228162514264337593543950336#u128) = ok r0 ∧
      r0.val = posRatioAt 1 tick.val.toNat := by
    simp only [lift, bind_ok]
    rw [i32_and_pow2_ne_zero tick 1#i32 0 ht0 (by decide) (by decide)]
    cases hb : Nat.testBit tick.val.toNat 0 with
    | false =>
      refine ⟨79228162514264337593543950336#u128, by simp, ?_⟩
      simp only [posRatioAt, posStep, hb, Bool.false_eq_true, ↓reduceIte]
      decide
    | true =>
      refine ⟨79232123823359799118286999567#u128, by simp, ?_⟩
      simp only [posRatioAt, posStep, hb, ↓reduceIte]
      decide
  obtain ⟨r0, hr0, hr0v⟩ := h0
  obtain ⟨r1, hr1, hr1v⟩ := pos_step_ok tick 1 2#i32 79236085330515764027303304731#u128 r0 ht0 htn (by decide) (by decide) (by decide) hr0v
  obtain ⟨r2, hr2, hr2v⟩ := pos_step_ok tick 2 4#i32 79244008939048815603706035061#u128 r1 ht0 htn (by decide) (by decide) (by decide) hr1v
  obtain ⟨r3, hr3, hr3v⟩ := pos_step_ok tick 3 8#i32 79259858533276714757314932305#u128 r2 ht0 htn (by decide) (by decide) (by decide) hr2v
  obtain ⟨r4, hr4, hr4v⟩ := pos_step_ok tick 4 16#i32 79291567232598584799939703904#u128 r3 ht0 htn (by decide) (by decide) (by decide) hr3v
  obtain ⟨r5, hr5, hr5v⟩ := pos_step_ok tick 5 32#i32 79355022692464371645785046466#u128 r4 ht0 htn (by decide) (by decide) (by decide) hr4v
  obtain ⟨r6, hr6, hr6v⟩ := pos_step_ok tick 6 64#i32 79482085999252804386437311141#u128 r5 ht0 htn (by decide) (by decide) (by decide) hr5v
  obtain ⟨r7, hr7, hr7v⟩ := pos_step_ok tick 7 128#i32 79736823300114093921829183326#u128 r6 ht0 htn (by decide) (by decide) (by decide) hr6v
  obtain ⟨r8, hr8, hr8v⟩ := pos_step_ok tick 8 256#i32 80248749790819932309965073892#u128 r7 ht0 htn (by decide) (by decide) (by decide) hr7v
  obtain ⟨r9, hr9, hr9v⟩ := pos_step_ok tick 9 512#i32 81282483887344747381513967011#u128 r8 ht0 htn (by decide) (by decide) (by decide) hr8v
  obtain ⟨r10, hr10, hr10v⟩ := pos_step_ok tick 10 1024#i32 83390072131320151908154831281#u128 r9 ht0 htn (by decide) (by decide) (by decide) hr9v
  obtain ⟨r11, hr11, hr11v⟩ := pos_step_ok tick 11 2048#i32 87770609709833776024991924138#u128 r10 ht0 htn (by decide) (by decide) (by decide) hr10v
  obtain ⟨r12, hr12, hr12v⟩ := pos_step_ok tick 12 4096#i32 97234110755111693312479820773#u128 r11 ht0 htn (by decide) (by decide) (by decide) hr11v
  obtain ⟨r13, hr13, hr13v⟩ := pos_step_ok tick 13 8192#i32 119332217159966728226237229890#u128 r12 ht0 htn (by decide) (by decide) (by decide) hr12v
  obtain ⟨r14, hr14, hr14v⟩ := pos_step_ok tick 14 16384#i32 179736315981702064433883588727#u128 r13 ht0 htn (by decide) (by decide) (by decide) hr13v
  obtain ⟨r15, hr15, hr15v⟩ := pos_step_ok tick 15 32768#i32 407748233172238350107850275304#u128 r14 ht0 htn (by decide) (by decide) (by decide) hr14v
  obtain ⟨r16, hr16, hr16v⟩ := pos_step_ok tick 16 65536#i32 2098478828474011932436660412517#u128 r15 ht0 htn (by decide) (by decide) (by decide) hr15v
  obtain ⟨r17, hr17, hr17v⟩ := pos_step_ok tick 17 131072#i32 55581415166113811149459800483533#u128 r16 ht0 htn (by decide) (by decide) (by decide) hr16v
  obtain ⟨r18, hr18, hr18v⟩ := pos_step_ok tick 18 262144#i32 38992368544603139932233054999993551#u128 r17 ht0 htn (by decide) (by decide) (by decide) hr17v
  obtain ⟨p, hp, hpv⟩ := u128_shr_i32_ok r18 32#i32 (by decide) (by decide)
  refine ⟨p, ?_, ?_⟩
  · simp only [lift, bind_ok] at hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr10 hr11 hr12 hr13 hr14 hr15 hr16 hr17 hr18 ⊢
    rw [hr0, bind_ok, hr1, bind_ok, hr2, bind_ok, hr3, bind_ok, hr4, bind_ok,
      hr5, bind_ok, hr6, bind_ok, hr7, bind_ok, hr8, bind_ok, hr9, bind_ok,
      hr10, bind_ok, hr11, bind_ok, hr12, bind_ok, hr13, bind_ok, hr14, bind_ok,
      hr15, bind_ok, hr16, bind_ok, hr17, bind_ok, hr18, bind_ok, hp]
  · have h32 : (32#i32 : Std.I32).val.toNat = 32 := by decide
    rw [hpv, h32, hr18v]
    rfl

theorem i32_abs_neg_spec (tick : Std.I32) (hmin : (-443636 : Int) ≤ tick.val) (hneg : tick.val < 0) :
    ∃ a : Std.I32,
      core.num.I32.abs tick = ok a ∧
      0 ≤ a.val ∧ a.val.toNat = tick.val.natAbs := by
  have hnat : (tick.val.natAbs : Int) = -tick.val :=
    Int.ofNat_natAbs_of_nonpos (by omega)
  have hin : IScalar.inBounds .I32 (tick.val.natAbs : Int) := by
    rw [IScalar.inBounds, hnat]
    change -(2 ^ (32 - 1) : Int) ≤ -tick.val ∧ -tick.val < (2 ^ (32 - 1) : Int)
    omega
  have hcb : IScalar.check_bounds .I32 (tick.val.natAbs : Int) = true :=
    (IScalar.check_bounds_eq_inBounds .I32 (tick.val.natAbs : Int)).mpr hin
  have hv := IScalar.ofInt_val_eq (ty := .I32) (x := (tick.val.natAbs : Int))
    (IScalar.check_bounds_imp_inBounds hcb)
  refine ⟨IScalar.ofIntCore (ty := .I32) (tick.val.natAbs : Int)
    (IScalar.check_bounds_imp_inBounds hcb), ?_, ?_, ?_⟩
  · unfold core.num.I32.abs IScalar.tryMk IScalar.tryMkOpt
    rw [dite_eq_left hcb]
    rfl
  · omega
  · rw [hv]
    exact Int.toNat_natCast tick.val.natAbs

theorem neg_step_ok (abs_tick : Std.I32) (k : Nat) (mask : Std.I32) (c r : Std.U128)
    (ht0 : 0 ≤ abs_tick.val)
    (hk : k < 19) (hmask : mask.bv = BitVec.ofNat 32 (2 ^ k))
    (hc : c.val = negConst k) (hr : r.val = negRatioAt k abs_tick.val.toNat) :
    ∃ r' : Std.U128,
      (do
        let i ← lift (abs_tick &&& mask)
        if i != 0#i32 then do
          let prod ← r * c
          prod >>> 64#i32
        else ok r) = ok r' ∧
      r'.val = negRatioAt (k + 1) abs_tick.val.toNat := by
  simp only [lift, bind_ok]
  have hbit := i32_and_pow2_ne_zero abs_tick mask k ht0 (by omega) hmask
  rw [hbit]
  cases hb : Nat.testBit abs_tick.val.toNat k with
  | false =>
    refine ⟨r, by simp, ?_⟩
    simp only [negRatioAt, negStep, hb, Bool.false_eq_true, ↓reduceIte]
    exact hr
  | true =>
    have hr_le : r.val ≤ 2 ^ 64 := by
      rw [hr]; exact negRatioAt_le_pow64 k abs_tick.val.toNat
    have hc_lt : c.val < 2 ^ 64 := by
      rw [hc]
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
      | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 =>
        decide
      | _ + 19 => omega
    have hmul_lt : r.val * c.val < 2 ^ 128 := by
      calc r.val * c.val ≤ 2 ^ 64 * (2 ^ 64 - 1) := Nat.mul_le_mul hr_le (by omega)
        _ < 2 ^ 128 := by decide
    obtain ⟨prod, hprod, hprodv⟩ := u128_mul_ok r c hmul_lt
    obtain ⟨r', hr', hr'v⟩ := u128_shr_i32_ok prod 64#i32 (by decide) (by decide)
    refine ⟨r', ?_, ?_⟩
    · simp only [↓reduceIte, hprod, bind_ok, hr']
    · have h64 : (64#i32 : Std.I32).val.toNat = 64 := by decide
      simp only [negRatioAt, negStep, hb, ↓reduceIte]
      rw [hr'v, h64, hprodv, hr, hc]

theorem get_sqrt_price_negative_tick_spec (tick : Std.I32)
    (hmin : (-443636 : Int) ≤ tick.val) (hneg : tick.val < 0) :
    ∃ p : Std.U128,
      math.tick_math.get_sqrt_price_negative_tick tick = ok p ∧
      p.val = negPrice tick.val.natAbs := by
  unfold math.tick_math.get_sqrt_price_negative_tick
  obtain ⟨a, ha, ha0, hanat⟩ := i32_abs_neg_spec tick hmin hneg
  have h0 : ∃ r0 : Std.U128,
      (do
        let i ← lift (a &&& 1#i32)
        if i != 0#i32 then ok 18445821805675392311#u128
        else ok 18446744073709551616#u128) = ok r0 ∧
      r0.val = negRatioAt 1 a.val.toNat := by
    simp only [lift, bind_ok]
    rw [i32_and_pow2_ne_zero a 1#i32 0 ha0 (by decide) (by decide)]
    cases hb : Nat.testBit a.val.toNat 0 with
    | false =>
      refine ⟨18446744073709551616#u128, by simp, ?_⟩
      simp only [negRatioAt, negStep, hb, Bool.false_eq_true, ↓reduceIte]
      decide
    | true =>
      refine ⟨18445821805675392311#u128, by simp, ?_⟩
      simp only [negRatioAt, negStep, hb, ↓reduceIte]
      decide
  obtain ⟨r0, hr0, hr0v⟩ := h0
  obtain ⟨r1, hr1, hr1v⟩ := neg_step_ok a 1 2#i32 18444899583751176498#u128 r0 ha0 (by decide) (by decide) (by decide) hr0v
  obtain ⟨r2, hr2, hr2v⟩ := neg_step_ok a 2 4#i32 18443055278223354162#u128 r1 ha0 (by decide) (by decide) (by decide) hr1v
  obtain ⟨r3, hr3, hr3v⟩ := neg_step_ok a 3 8#i32 18439367220385604838#u128 r2 ha0 (by decide) (by decide) (by decide) hr2v
  obtain ⟨r4, hr4, hr4v⟩ := neg_step_ok a 4 16#i32 18431993317065449817#u128 r3 ha0 (by decide) (by decide) (by decide) hr3v
  obtain ⟨r5, hr5, hr5v⟩ := neg_step_ok a 5 32#i32 18417254355718160513#u128 r4 ha0 (by decide) (by decide) (by decide) hr4v
  obtain ⟨r6, hr6, hr6v⟩ := neg_step_ok a 6 64#i32 18387811781193591352#u128 r5 ha0 (by decide) (by decide) (by decide) hr5v
  obtain ⟨r7, hr7, hr7v⟩ := neg_step_ok a 7 128#i32 18329067761203520168#u128 r6 ha0 (by decide) (by decide) (by decide) hr6v
  obtain ⟨r8, hr8, hr8v⟩ := neg_step_ok a 8 256#i32 18212142134806087854#u128 r7 ha0 (by decide) (by decide) (by decide) hr7v
  obtain ⟨r9, hr9, hr9v⟩ := neg_step_ok a 9 512#i32 17980523815641551639#u128 r8 ha0 (by decide) (by decide) (by decide) hr8v
  obtain ⟨r10, hr10, hr10v⟩ := neg_step_ok a 10 1024#i32 17526086738831147013#u128 r9 ha0 (by decide) (by decide) (by decide) hr9v
  obtain ⟨r11, hr11, hr11v⟩ := neg_step_ok a 11 2048#i32 16651378430235024244#u128 r10 ha0 (by decide) (by decide) (by decide) hr10v
  obtain ⟨r12, hr12, hr12v⟩ := neg_step_ok a 12 4096#i32 15030750278693429944#u128 r11 ha0 (by decide) (by decide) (by decide) hr11v
  obtain ⟨r13, hr13, hr13v⟩ := neg_step_ok a 13 8192#i32 12247334978882834399#u128 r12 ha0 (by decide) (by decide) (by decide) hr12v
  obtain ⟨r14, hr14, hr14v⟩ := neg_step_ok a 14 16384#i32 8131365268884726200#u128 r13 ha0 (by decide) (by decide) (by decide) hr13v
  obtain ⟨r15, hr15, hr15v⟩ := neg_step_ok a 15 32768#i32 3584323654723342297#u128 r14 ha0 (by decide) (by decide) (by decide) hr14v
  obtain ⟨r16, hr16, hr16v⟩ := neg_step_ok a 16 65536#i32 696457651847595233#u128 r15 ha0 (by decide) (by decide) (by decide) hr15v
  obtain ⟨r17, hr17, hr17v⟩ := neg_step_ok a 17 131072#i32 26294789957452057#u128 r16 ha0 (by decide) (by decide) (by decide) hr16v
  obtain ⟨r18, hr18, hr18v⟩ := neg_step_ok a 18 262144#i32 37481735321082#u128 r17 ha0 (by decide) (by decide) (by decide) hr17v
  refine ⟨r18, ?_, ?_⟩
  · rw [ha, bind_ok]
    simp only [lift, bind_ok] at hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr10 hr11 hr12 hr13 hr14 hr15 hr16 hr17 hr18 ⊢
    rw [hr0, bind_ok, hr1, bind_ok, hr2, bind_ok, hr3, bind_ok, hr4, bind_ok,
      hr5, bind_ok, hr6, bind_ok, hr7, bind_ok, hr8, bind_ok, hr9, bind_ok,
      hr10, bind_ok, hr11, bind_ok, hr12, bind_ok, hr13, bind_ok, hr14, bind_ok,
      hr15, bind_ok, hr16, bind_ok, hr17, bind_ok, hr18]
  · rw [hr18v, hanat]
    rfl

theorem sqrt_price_from_tick_index_spec (tick : Std.I32)
    (hmin : (-443636 : Int) ≤ tick.val) (hmax : tick.val ≤ 443636) :
    ∃ p : Std.U128,
      math.tick_math.sqrt_price_from_tick_index tick = ok p ∧
      p.val = if 0 ≤ tick.val then posPrice tick.val.toNat else negPrice tick.val.natAbs := by
  unfold math.tick_math.sqrt_price_from_tick_index
  by_cases h0 : 0 ≤ tick.val
  · have hge : tick >= 0#i32 := h0
    obtain ⟨p, hp, hpv⟩ := get_sqrt_price_positive_tick_spec tick h0 hmax
    refine ⟨p, ?_, ?_⟩
    · simp only [hge, ↓reduceIte, hp]
    · simp only [h0, ↓reduceIte, hpv]
  · have hge : ¬ (tick >= 0#i32) := h0
    have hneg : tick.val < 0 := by omega
    obtain ⟨p, hp, hpv⟩ := get_sqrt_price_negative_tick_spec tick hmin hneg
    refine ⟨p, ?_, ?_⟩
    · simp only [hge, ↓reduceIte, hp]
    · simp only [h0, ↓reduceIte, hpv]

/-!
## Part 4: Main theorems for Bounty b-031
-/

/-- Every valid tick (`-443636 ≤ tick ≤ 443636`) produces an `ok` sqrt price. -/
theorem sqrt_price_from_tick_index_total
    (tick : Std.I32)
    (hmin : (-443636 : Int) ≤ tick.val)
    (hmax : tick.val ≤ 443636) :
    ∃ p : Std.U128,
      math.tick_math.sqrt_price_from_tick_index tick = ok p := by
  obtain ⟨p, hp, _⟩ := sqrt_price_from_tick_index_spec tick hmin hmax
  exact ⟨p, hp⟩

/-- `sqrt_price_from_tick_index` is strictly increasing on valid ticks. -/
theorem sqrt_price_from_tick_index_strict_mono
    (t1 t2 : Std.I32)
    (h1_min : (-443636 : Int) ≤ t1.val)
    (h2_max : t2.val ≤ 443636)
    (hlt : t1.val < t2.val) :
    ∃ p1 p2 : Std.U128,
      math.tick_math.sqrt_price_from_tick_index t1 = ok p1 ∧
      math.tick_math.sqrt_price_from_tick_index t2 = ok p2 ∧
      p1.val < p2.val := by
  obtain ⟨p1, hp1, hp1v⟩ := sqrt_price_from_tick_index_spec t1 h1_min (by omega)
  obtain ⟨p2, hp2, hp2v⟩ := sqrt_price_from_tick_index_spec t2 (by omega) h2_max
  refine ⟨p1, p2, hp1, hp2, ?_⟩
  rw [hp1v, hp2v]
  by_cases h1 : 0 ≤ t1.val
  · have h2 : 0 ≤ t2.val := by omega
    simp only [h1, h2, ↓reduceIte]
    exact posPrice_strict_mono t1.val.toNat t2.val.toNat (by omega) (by omega)
  · by_cases h2 : 0 ≤ t2.val
    · simp only [h1, h2, ↓reduceIte]
      have h1_le : negPrice t1.val.natAbs ≤ negPrice 1 := by
        by_cases heq : t1.val.natAbs = 1
        · rw [heq]
        · exact Nat.le_of_lt (negPrice_strict_anti 1 t1.val.natAbs (by omega) (by omega))
      have h2_ge : posPrice 0 ≤ posPrice t2.val.toNat := by
        by_cases heq : t2.val.toNat = 0
        · rw [heq]
        · exact Nat.le_of_lt (posPrice_strict_mono 0 t2.val.toNat (by omega) (by omega))
      have hcross := negPrice_one_lt_posPrice_zero
      omega
    · simp only [h1, h2, ↓reduceIte]
      exact negPrice_strict_anti t2.val.natAbs t1.val.natAbs (by omega) (by omega)

/-- Combined theorem: `sqrt_price_from_tick_index` returns on every valid tick, stays within
    `[MIN_SQRT_PRICE_X64, MAX_SQRT_PRICE_X64]`, and is strictly increasing. -/
theorem sqrt_price_from_tick_index_total_and_strict_mono :
    (∀ tick : Std.I32, (-443636 : Int) ≤ tick.val → tick.val ≤ 443636 →
      ∃ p : Std.U128,
        math.tick_math.sqrt_price_from_tick_index tick = ok p ∧
        4295048016 ≤ p.val ∧ p.val ≤ 79226673515401279992447579055) ∧
    (∀ t1 t2 : Std.I32,
      (-443636 : Int) ≤ t1.val → t2.val ≤ 443636 → t1.val < t2.val →
      ∀ p1 p2 : Std.U128,
        math.tick_math.sqrt_price_from_tick_index t1 = ok p1 →
        math.tick_math.sqrt_price_from_tick_index t2 = ok p2 →
        p1.val < p2.val) := by
  refine ⟨?_, ?_⟩
  · intro tick hmin hmax
    obtain ⟨p, hp, hpv⟩ := sqrt_price_from_tick_index_spec tick hmin hmax
    refine ⟨p, hp, ?_, ?_⟩
    · rw [hpv]
      by_cases h0 : 0 ≤ tick.val
      · simp only [h0, ↓reduceIte]
        have hpos0 : posPrice 0 ≤ posPrice tick.val.toNat := by
          by_cases heq : tick.val.toNat = 0
          · rw [heq]
          · exact Nat.le_of_lt (posPrice_strict_mono 0 tick.val.toNat (by omega) (by omega))
        have hmin_lt : 4295048016 ≤ posPrice 0 := by decide
        omega
      · simp only [h0, ↓reduceIte]
        rw [← negPrice_max_eq]
        by_cases heq : tick.val.natAbs = 443636
        · rw [heq]
        · exact Nat.le_of_lt (negPrice_strict_anti tick.val.natAbs 443636 (by omega) (Nat.le_refl _))
    · rw [hpv]
      by_cases h0 : 0 ≤ tick.val
      · simp only [h0, ↓reduceIte]
        rw [← posPrice_max_eq]
        by_cases heq : tick.val.toNat = 443636
        · rw [heq]
        · exact Nat.le_of_lt (posPrice_strict_mono tick.val.toNat 443636 (by omega) (Nat.le_refl _))
      · simp only [h0, ↓reduceIte]
        have hneg1 : negPrice tick.val.natAbs ≤ negPrice 1 := by
          by_cases heq : tick.val.natAbs = 1
          · rw [heq]
          · exact Nat.le_of_lt (negPrice_strict_anti 1 tick.val.natAbs (by omega) (by omega))
        have hmax_ge : negPrice 1 ≤ 79226673515401279992447579055 := by decide
        omega
  · intro t1 t2 h1_min h2_max hlt p1 p2 hp1 hp2
    obtain ⟨q1, q2, hq1, hq2, hqlt⟩ :=
      sqrt_price_from_tick_index_strict_mono t1 t2 h1_min h2_max hlt
    rw [hp1] at hq1
    rw [hp2] at hq2
    have h1eq : p1 = q1 := by simpa using hq1
    have h2eq : p2 = q2 := by simpa using hq2
    subst h1eq; subst h2eq
    exact hqlt

end B031

theorem orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index_strictMono
    (t t' : Aeneas.Std.I32) (hlo : -443636 ≤ t.val) (hlt : t.val < t'.val) (hhi : t'.val ≤ 443636) :
    ∃ p p' : Aeneas.Std.U128,
      orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t = Aeneas.Std.Result.ok p ∧
      orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t' = Aeneas.Std.Result.ok p' ∧
      p.val < p'.val := by
  exact B031.sqrt_price_from_tick_index_strict_mono t t' hlo hhi hlt
