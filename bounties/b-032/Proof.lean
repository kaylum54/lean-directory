import OrcaWhirlpoolMath
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

open Aeneas Aeneas.Std Result

namespace B031

/-- Positive-tick constants `dᵢ`, in bit order. -/
def FP : List ℕ :=
  [79232123823359799118286999567, 79236085330515764027303304731,
   79244008939048815603706035061, 79259858533276714757314932305,
   79291567232598584799939703904, 79355022692464371645785046466,
   79482085999252804386437311141, 79736823300114093921829183326,
   80248749790819932309965073892, 81282483887344747381513967011,
   83390072131320151908154831281, 87770609709833776024991924138,
   97234110755111693312479820773, 119332217159966728226237229890,
   179736315981702064433883588727, 407748233172238350107850275304,
   2098478828474011932436660412517, 55581415166113811149459800483533,
   38992368544603139932233054999993551]

/-- Negative-tick constants `cᵢ`, in bit order. -/
def FN : List ℕ :=
  [18445821805675392311, 18444899583751176498, 18443055278223354162,
   18439367220385604838, 18431993317065449817, 18417254355718160513,
   18387811781193591352, 18329067761203520168, 18212142134806087854,
   17980523815641551639, 17526086738831147013, 16651378430235024244,
   15030750278693429944, 12247334978882834399, 8131365268884726200,
   3584323654723342297, 696457651847595233, 26294789957452057,
   37481735321082]

/-- Exact (untruncated) product of the selected factors `c / S`. -/
def Erec (S : ℕ) : List ℕ → ℕ → ℚ
  | [], _ => 1
  | c :: cs, t => (if t % 2 = 1 then (c : ℚ) / S else 1) * Erec S cs (t / 2)

/-- The truncated computation: at each set bit, `r := r * c / S` (floor). -/
def run (S : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], r, _ => r
  | c :: cs, r, t => run S cs (if t % 2 = 1 then r * c / S else r) (t / 2)

/-- Worst adjacent ratio `E (t+1) / E t` over `t + 1 < 2 ^ length`, recursively:
`min (f₀) (Bup tail / f₀)`.  The base value is larger than any ratio that can
arise from the concrete lists (the case `t + 1 < 1` is vacuous). -/
def Bup (S : ℕ) : List ℕ → ℚ
  | [] => 10 ^ 12
  | c :: cs => min ((c : ℚ) / S) (Bup S cs / ((c : ℚ) / S))

/-- Worst adjacent ratio `E (a-1) / E a` over `1 ≤ a < 2 ^ length`, recursively:
`min (1 / f₀) (f₀ * Bdn tail)`. -/
def Bdn (S : ℕ) : List ℕ → ℚ
  | [] => 10 ^ 12
  | c :: cs => min ((S : ℚ) / c) (((c : ℚ) / S) * Bdn S cs)

lemma cast_div_gt {S : ℕ} (hS : 0 < S) (x : ℕ) :
    (x : ℚ) / S - 1 < ((x / S : ℕ) : ℚ) := by
  have hS' : (0 : ℚ) < S := by exact_mod_cast hS
  have h2 : (S : ℚ) * ((x / S : ℕ) : ℚ) + ((x % S : ℕ) : ℚ) = x := by
    exact_mod_cast Nat.div_add_mod x S
  have hm : ((x % S : ℕ) : ℚ) < S := by exact_mod_cast Nat.mod_lt x hS
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hS']
  nlinarith

lemma Erec_nonneg (S : ℕ) : ∀ (cs : List ℕ) (t : ℕ), 0 ≤ Erec S cs t := by
  intro cs
  induction cs with
  | nil => intro t; simp [Erec]
  | cons c cs ih =>
    intro t
    simp only [Erec]
    apply mul_nonneg _ (ih (t / 2))
    split_ifs
    · positivity
    · norm_num

lemma Erec_pos {S : ℕ} (hS : 0 < S) :
    ∀ (cs : List ℕ), (∀ c ∈ cs, 0 < c) → ∀ t : ℕ, 0 < Erec S cs t := by
  intro cs
  induction cs with
  | nil => intro _ t; simp [Erec]
  | cons c cs ih =>
    intro hcs t
    have hc : 0 < c := hcs c (by simp)
    have ih' := ih (fun x hx => hcs x (List.mem_cons_of_mem c hx)) (t / 2)
    simp only [Erec]
    split_ifs
    · exact mul_pos (div_pos (by exact_mod_cast hc) (by exact_mod_cast hS)) ih'
    · simpa using ih'

lemma Erec_ge_one {S : ℕ} (hS : 0 < S) :
    ∀ (cs : List ℕ), (∀ c ∈ cs, S ≤ c) → ∀ t : ℕ, 1 ≤ Erec S cs t := by
  intro cs
  induction cs with
  | nil => intro _ t; simp [Erec]
  | cons c cs ih =>
    intro hcs t
    have hc : S ≤ c := hcs c (by simp)
    have ih' := ih (fun x hx => hcs x (List.mem_cons_of_mem c hx)) (t / 2)
    simp only [Erec]
    split_ifs
    · apply one_le_mul_of_one_le_of_one_le _ ih'
      rw [one_le_div (by exact_mod_cast hS : (0 : ℚ) < S)]
      exact_mod_cast hc
    · simpa using ih'

lemma Erec_le_one {S : ℕ} (hS : 0 < S) :
    ∀ (cs : List ℕ), (∀ c ∈ cs, c ≤ S) → ∀ t : ℕ, Erec S cs t ≤ 1 := by
  intro cs
  induction cs with
  | nil => intro _ t; simp [Erec]
  | cons c cs ih =>
    intro hcs t
    have hc : c ≤ S := hcs c (by simp)
    have ih' := ih (fun x hx => hcs x (List.mem_cons_of_mem c hx)) (t / 2)
    have hpos := Erec_nonneg S cs (t / 2)
    simp only [Erec]
    split_ifs
    · have hf : (c : ℚ) / S ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hS : (0 : ℚ) < S)]
        exact_mod_cast hc
      have hf0 : (0 : ℚ) ≤ c / S := by positivity
      nlinarith
    · simpa using ih'

/-- Truncation only decreases the exact product. -/
lemma run_le {S : ℕ} (hS : 0 < S) :
    ∀ (cs : List ℕ) (r t : ℕ), ((run S cs r t : ℕ) : ℚ) ≤ r * Erec S cs t := by
  intro cs
  induction cs with
  | nil => intro r t; simp [run, Erec]
  | cons c cs ih =>
    intro r t
    have hA : 0 ≤ Erec S cs (t / 2) := Erec_nonneg S cs (t / 2)
    simp only [run, Erec]
    split_ifs with hb
    · calc ((run S cs (r * c / S) (t / 2) : ℕ) : ℚ)
          ≤ ((r * c / S : ℕ) : ℚ) * Erec S cs (t / 2) := ih _ _
        _ ≤ (r * ((c : ℚ) / S)) * Erec S cs (t / 2) := by
            apply mul_le_mul_of_nonneg_right _ hA
            calc ((r * c / S : ℕ) : ℚ) ≤ ((r * c : ℕ) : ℚ) / S := Nat.cast_div_le
              _ = r * ((c : ℚ) / S) := by push_cast; ring
        _ = r * (((c : ℚ) / S) * Erec S cs (t / 2)) := by ring
    · simpa using ih r (t / 2)

/-- Truncation loses at most `length * max 1 (exact product)`, when all factors
are on the same side of `1`. -/
lemma run_ge {S : ℕ} (hS : 0 < S) :
    ∀ (cs : List ℕ), ((∀ c ∈ cs, S ≤ c) ∨ (∀ c ∈ cs, c ≤ S)) → ∀ (r t : ℕ),
      (r : ℚ) * Erec S cs t - cs.length * max 1 (Erec S cs t) ≤ run S cs r t := by
  intro cs
  induction cs with
  | nil => intro _ r t; simp [run, Erec]
  | cons c cs ih =>
    intro hcs r t
    have htail : (∀ x ∈ cs, S ≤ x) ∨ (∀ x ∈ cs, x ≤ S) := by
      cases hcs with
      | inl h => exact Or.inl (fun x hx => h x (List.mem_cons_of_mem c hx))
      | inr h => exact Or.inr (fun x hx => h x (List.mem_cons_of_mem c hx))
    have hA0 : 0 ≤ Erec S cs (t / 2) := Erec_nonneg S cs (t / 2)
    have hf0 : (0 : ℚ) ≤ c / S := by positivity
    -- Facts about the tail product and the head factor, in each homogeneous case.
    have hcase : (1 ≤ Erec S cs (t / 2) ∧ 1 ≤ (c : ℚ) / S) ∨
        (Erec S cs (t / 2) ≤ 1 ∧ (c : ℚ) / S ≤ 1) := by
      cases hcs with
      | inl h =>
        left
        constructor
        · exact Erec_ge_one hS cs (fun x hx => h x (List.mem_cons_of_mem c hx)) (t / 2)
        · rw [one_le_div (by exact_mod_cast hS : (0 : ℚ) < S)]
          exact_mod_cast h c (by simp)
      | inr h =>
        right
        constructor
        · exact Erec_le_one hS cs (fun x hx => h x (List.mem_cons_of_mem c hx)) (t / 2)
        · rw [div_le_one (by exact_mod_cast hS : (0 : ℚ) < S)]
          exact_mod_cast h c (by simp)
    simp only [run, Erec, List.length_cons]
    split_ifs with hb
    · -- set bit: one floor, then the tail
      have ih' := ih htail (r * c / S) (t / 2)
      have hfloor : (r : ℚ) * ((c : ℚ) / S) - 1 ≤ ((r * c / S : ℕ) : ℚ) := by
        have h := (cast_div_gt hS (r * c)).le
        have heq : ((r * c : ℕ) : ℚ) / S = r * ((c : ℚ) / S) := by push_cast; ring
        rw [heq] at h
        exact h
      have hlen : (0 : ℚ) ≤ cs.length := by positivity
      cases hcase with
      | inl h =>
        obtain ⟨hA, hf⟩ := h
        rw [max_eq_right hA] at ih'
        have hfull : max 1 (((c : ℚ) / S) * Erec S cs (t / 2))
            = ((c : ℚ) / S) * Erec S cs (t / 2) :=
          max_eq_right (one_le_mul_of_one_le_of_one_le hf hA)
        rw [hfull]
        push_cast
        have hkey : Erec S cs (t / 2) + cs.length * Erec S cs (t / 2)
            ≤ (cs.length + 1) * (((c : ℚ) / S) * Erec S cs (t / 2)) := by
          have h1 : Erec S cs (t / 2) ≤ ((c : ℚ) / S) * Erec S cs (t / 2) := by
            calc Erec S cs (t / 2) = 1 * Erec S cs (t / 2) := by ring
              _ ≤ ((c : ℚ) / S) * Erec S cs (t / 2) :=
                  mul_le_mul_of_nonneg_right hf hA0
          have h2 : (cs.length : ℚ) * Erec S cs (t / 2)
              ≤ cs.length * (((c : ℚ) / S) * Erec S cs (t / 2)) :=
            mul_le_mul_of_nonneg_left h1 hlen
          nlinarith [h1, h2]
        have hfloor' := mul_le_mul_of_nonneg_right hfloor hA0
        linarith [ih', hfloor', hkey]
      | inr h =>
        obtain ⟨hA, hf⟩ := h
        rw [max_eq_left hA] at ih'
        have hfull : max 1 (((c : ℚ) / S) * Erec S cs (t / 2)) = 1 := by
          apply max_eq_left
          nlinarith [hf, hA, hA0, hf0]
        rw [hfull]
        push_cast
        nlinarith [ih', hfloor, hA, hf, hA0, hf0, hlen,
          mul_le_mul_of_nonneg_right hfloor hA0]
    · -- clear bit: only the tail truncation
      have ih' := ih htail r (t / 2)
      have hmax : (1 : ℚ) ≤ max 1 (Erec S cs (t / 2)) := le_max_left _ _
      simp only [one_mul]
      push_cast
      nlinarith [ih', hmax]

lemma run_zero (S : ℕ) : ∀ (cs : List ℕ) (r : ℕ), run S cs r 0 = r := by
  intro cs
  induction cs with
  | nil => intro r; rfl
  | cons c cs ih => intro r; simp [run, ih]

/-- Adjacent ratio bound, increasing direction. -/
lemma Erec_succ_ge {S : ℕ} (hS : 0 < S) :
    ∀ (cs : List ℕ), (∀ c ∈ cs, 0 < c) → ∀ t : ℕ, t + 1 < 2 ^ cs.length →
      Bup S cs * Erec S cs t ≤ Erec S cs (t + 1) := by
  intro cs
  induction cs with
  | nil => intro _ t ht; simp at ht
  | cons c cs ih =>
    intro hcs t ht
    have hc : 0 < c := hcs c (by simp)
    have hf : (0 : ℚ) < c / S :=
      div_pos (by exact_mod_cast hc) (by exact_mod_cast hS)
    have hlen : t + 1 < 2 * 2 ^ cs.length := by
      have := ht
      simp only [List.length_cons, pow_succ] at this
      omega
    have hA : 0 ≤ Erec S cs (t / 2) := Erec_nonneg S cs (t / 2)
    simp only [Bup, Erec, List.length_cons] at ht ⊢
    by_cases heven : t % 2 = 0
    · have h1 : (t + 1) % 2 = 1 := by omega
      have h2 : (t + 1) / 2 = t / 2 := by omega
      rw [if_neg (by omega : ¬ t % 2 = 1), if_pos h1, h2, one_mul]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) hA
    · have hodd : t % 2 = 1 := by omega
      have h1 : ¬ (t + 1) % 2 = 1 := by omega
      have h2 : (t + 1) / 2 = t / 2 + 1 := by omega
      rw [if_pos hodd, if_neg h1, h2, one_mul]
      have ih' := ih (fun x hx => hcs x (List.mem_cons_of_mem c hx)) (t / 2) (by
        have hpow : (0 : ℕ) < 2 ^ cs.length := by positivity
        omega)
      have hB : min ((c : ℚ) / S) (Bup S cs / ((c : ℚ) / S)) * ((c : ℚ) / S)
          ≤ Bup S cs := by
        have h := min_le_right ((c : ℚ) / S) (Bup S cs / ((c : ℚ) / S))
        calc min ((c : ℚ) / S) (Bup S cs / ((c : ℚ) / S)) * ((c : ℚ) / S)
            ≤ (Bup S cs / ((c : ℚ) / S)) * ((c : ℚ) / S) :=
              mul_le_mul_of_nonneg_right h hf.le
          _ = Bup S cs := div_mul_cancel₀ _ hf.ne'
      calc min ((c : ℚ) / S) (Bup S cs / ((c : ℚ) / S))
            * (((c : ℚ) / S) * Erec S cs (t / 2))
          = (min ((c : ℚ) / S) (Bup S cs / ((c : ℚ) / S)) * ((c : ℚ) / S))
            * Erec S cs (t / 2) := by ring
        _ ≤ Bup S cs * Erec S cs (t / 2) := mul_le_mul_of_nonneg_right hB hA
        _ ≤ Erec S cs (t / 2 + 1) := ih'

/-- Adjacent ratio bound, decreasing direction. -/
lemma Erec_pred_ge {S : ℕ} (hS : 0 < S) :
    ∀ (cs : List ℕ), (∀ c ∈ cs, 0 < c) → ∀ a : ℕ, 1 ≤ a → a < 2 ^ cs.length →
      Bdn S cs * Erec S cs a ≤ Erec S cs (a - 1) := by
  intro cs
  induction cs with
  | nil => intro _ a ha1 ha2; simp at ha2; omega
  | cons c cs ih =>
    intro hcs a ha1 ha2
    have hc : 0 < c := hcs c (by simp)
    have hf : (0 : ℚ) < c / S :=
      div_pos (by exact_mod_cast hc) (by exact_mod_cast hS)
    have hlen : a < 2 * 2 ^ cs.length := by
      have := ha2
      simp only [List.length_cons, pow_succ] at this
      omega
    have hA : 0 ≤ Erec S cs (a / 2) := Erec_nonneg S cs (a / 2)
    simp only [Bdn, Erec, List.length_cons] at ha2 ⊢
    by_cases hodd : a % 2 = 1
    · have h1 : ¬ (a - 1) % 2 = 1 := by omega
      have h2 : (a - 1) / 2 = a / 2 := by omega
      rw [if_pos hodd, if_neg h1, h2, one_mul]
      have hB : min ((S : ℚ) / c) (((c : ℚ) / S) * Bdn S cs) * ((c : ℚ) / S) ≤ 1 := by
        have h := min_le_left ((S : ℚ) / c) (((c : ℚ) / S) * Bdn S cs)
        have hSc : (S : ℚ) / c * ((c : ℚ) / S) = 1 := by
          have hS' : (S : ℚ) ≠ 0 := by exact_mod_cast hS.ne'
          have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
          field_simp
        calc min ((S : ℚ) / c) (((c : ℚ) / S) * Bdn S cs) * ((c : ℚ) / S)
            ≤ ((S : ℚ) / c) * ((c : ℚ) / S) :=
              mul_le_mul_of_nonneg_right h hf.le
          _ = 1 := hSc
      calc min ((S : ℚ) / c) (((c : ℚ) / S) * Bdn S cs)
            * (((c : ℚ) / S) * Erec S cs (a / 2))
          = (min ((S : ℚ) / c) (((c : ℚ) / S) * Bdn S cs) * ((c : ℚ) / S))
            * Erec S cs (a / 2) := by ring
        _ ≤ 1 * Erec S cs (a / 2) := mul_le_mul_of_nonneg_right hB hA
        _ = Erec S cs (a / 2) := one_mul _
    · have heven : a % 2 = 0 := by omega
      have ha2' : 2 ≤ a := by omega
      have h1 : (a - 1) % 2 = 1 := by omega
      have h2 : (a - 1) / 2 = a / 2 - 1 := by omega
      rw [if_neg (by omega : ¬ a % 2 = 1), if_pos h1, h2, one_mul]
      have ih' := ih (fun x hx => hcs x (List.mem_cons_of_mem c hx)) (a / 2)
        (by omega) (by
          have hpow : (0 : ℕ) < 2 ^ cs.length := by positivity
          omega)
      have hB : min ((S : ℚ) / c) (((c : ℚ) / S) * Bdn S cs)
          ≤ ((c : ℚ) / S) * Bdn S cs := min_le_right _ _
      calc min ((S : ℚ) / c) (((c : ℚ) / S) * Bdn S cs) * Erec S cs (a / 2)
          ≤ (((c : ℚ) / S) * Bdn S cs) * Erec S cs (a / 2) :=
            mul_le_mul_of_nonneg_right hB hA
        _ = ((c : ℚ) / S) * (Bdn S cs * Erec S cs (a / 2)) := by ring
        _ ≤ ((c : ℚ) / S) * Erec S cs (a / 2 - 1) :=
            mul_le_mul_of_nonneg_left ih' hf.le


lemma Erec_split (S : ℕ) : ∀ (j : ℕ) (cs : List ℕ) (t : ℕ),
    Erec S cs t = Erec S (cs.take j) t * Erec S (cs.drop j) (t / 2 ^ j) := by
  intro j
  induction j with
  | zero => intro cs t; simp [Erec]
  | succ j ih =>
    intro cs t
    cases cs with
    | nil => simp [Erec]
    | cons c cs =>
      have hdiv : t / 2 / 2 ^ j = t / 2 ^ (j + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
        congr 1
        ring
      simp only [List.take_succ_cons, List.drop_succ_cons, Erec]
      rw [ih cs (t / 2), hdiv]
      ring

lemma run_split (S : ℕ) : ∀ (j : ℕ) (cs : List ℕ) (r t : ℕ),
    run S cs r t = run S (cs.drop j) (run S (cs.take j) r t) (t / 2 ^ j) := by
  intro j
  induction j with
  | zero => intro cs r t; simp [run]
  | succ j ih =>
    intro cs r t
    cases cs with
    | nil => simp [run]
    | cons c cs =>
      have hdiv : t / 2 / 2 ^ j = t / 2 ^ (j + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
        congr 1
        ring
      simp only [List.take_succ_cons, List.drop_succ_cons, run]
      rw [ih cs _ (t / 2), hdiv]

lemma Erec_take_le {S : ℕ} (hS : 0 < S) {cs : List ℕ}
    (hcs : ∀ c ∈ cs, S ≤ c) (j t : ℕ) :
    Erec S (cs.take j) t ≤ Erec S cs t := by
  rw [Erec_split S j cs t]
  have hdrop : (1 : ℚ) ≤ Erec S (cs.drop j) (t / 2 ^ j) :=
    Erec_ge_one hS _ (fun c hc => hcs c (List.drop_subset _ _ hc)) _
  have htake : 0 ≤ Erec S (cs.take j) t := Erec_nonneg S _ _
  nlinarith [mul_le_mul_of_nonneg_left hdrop htake]


/-! ## Concrete facts about the two constant lists -/

lemma FP_length : FP.length = 19 := by rfl
lemma FN_length : FN.length = 19 := by rfl

lemma FP_pos : ∀ c ∈ FP, 0 < c := by decide
lemma FN_pos : ∀ c ∈ FN, 0 < c := by decide
lemma FP_ge : ∀ c ∈ FP, 2 ^ 96 ≤ c := by decide
lemma FN_le : ∀ c ∈ FN, c ≤ 2 ^ 64 := by decide

lemma Bup_ge {S c : ℕ} {cs : List ℕ} {m : ℚ} (hc : 0 < c) (hS : 0 < S)
    (h1 : m ≤ (c : ℚ) / S) (h2 : m * ((c : ℚ) / S) ≤ Bup S cs) :
    m ≤ Bup S (c :: cs) := by
  have hf : (0 : ℚ) < c / S :=
    div_pos (by exact_mod_cast hc) (by exact_mod_cast hS)
  simp only [Bup]
  refine le_min h1 ?_
  rw [le_div_iff₀ hf]
  exact h2

lemma Bdn_ge {S c : ℕ} {cs : List ℕ} {m : ℚ} (hc : 0 < c) (hS : 0 < S)
    (h1 : m ≤ (S : ℚ) / c) (h2 : m / ((c : ℚ) / S) ≤ Bdn S cs) :
    m ≤ Bdn S (c :: cs) := by
  have hf : (0 : ℚ) < c / S :=
    div_pos (by exact_mod_cast hc) (by exact_mod_cast hS)
  simp only [Bdn]
  refine le_min h1 ?_
  rw [div_le_iff₀ hf] at h2
  calc m ≤ Bdn S cs * ((c : ℚ) / S) := h2
    _ = ((c : ℚ) / S) * Bdn S cs := by ring

/-- Every adjacent exact ratio on the positive side is at least `1 + 1/25000`.
Each `norm_num` step is the concrete inequality
`(1+1/25000) * Π_{i<k} (dᵢ/2^96) ≤ d_k/2^96`. -/
lemma Bup_FP : (1 + 1 / 25000 : ℚ) ≤ Bup (2 ^ 96) FP := by
  unfold FP
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Bup]

/-- Every adjacent exact ratio on the negative side is at least `1 + 1/25000`. -/
lemma Bdn_FN : (1 + 1 / 25000 : ℚ) ≤ Bdn (2 ^ 64) FN := by
  unfold FN
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Bdn]

/-- Exact product at the top tick is below `2^32` (so the positive computation
never overflows `u128`, and the truncation error stays below 20). -/
lemma Erec_FP_max : Erec (2 ^ 96) FP 443636 < 2 ^ 32 := by
  norm_num [Erec, FP]

/-- Exact price at the bottom tick is above `4 * 10^9`. -/
lemma Erec_FN_min : (4000000000 : ℚ) ≤ 2 ^ 64 * Erec (2 ^ 64) FN 443636 := by
  norm_num [Erec, FN]

/-! ## Prices and their exact-product bounds -/

def pricePos (t : ℕ) : ℕ := run (2 ^ 96) FP (2 ^ 96) t / 2 ^ 32
def priceNeg (a : ℕ) : ℕ := run (2 ^ 64) FN (2 ^ 64) a
def EpricePos (t : ℕ) : ℚ := 2 ^ 64 * Erec (2 ^ 96) FP t
def EpriceNeg (a : ℕ) : ℚ := 2 ^ 64 * Erec (2 ^ 64) FN a

lemma Erec_FP_mono_aux : ∀ (d t : ℕ), t + d ≤ 443636 →
    Erec (2 ^ 96) FP t ≤ Erec (2 ^ 96) FP (t + d) := by
  intro d
  induction d with
  | zero => intro t _; simp
  | succ d ih =>
    intro t ht
    have hstep : Erec (2 ^ 96) FP t ≤ Erec (2 ^ 96) FP (t + 1) := by
      have h := Erec_succ_ge (by norm_num : 0 < 2 ^ 96) FP FP_pos t (by
        rw [FP_length]; omega)
      have hB : (1 : ℚ) ≤ Bup (2 ^ 96) FP := by
        have h2 := Bup_FP; norm_num at h2 ⊢; linarith
      have hpos := Erec_nonneg (2 ^ 96) FP t
      nlinarith [h, mul_le_mul_of_nonneg_right hB hpos]
    have heq : t + (d + 1) = (t + 1) + d := by omega
    rw [heq]
    exact le_trans hstep (ih (t + 1) (by omega))

lemma Erec_FP_mono {t : ℕ} (ht : t ≤ 443636) :
    Erec (2 ^ 96) FP t ≤ Erec (2 ^ 96) FP 443636 := by
  have h := Erec_FP_mono_aux (443636 - t) t (by omega)
  rwa [show t + (443636 - t) = 443636 by omega] at h

lemma Erec_FN_antitone_aux : ∀ (d a : ℕ), a + d ≤ 443636 →
    Erec (2 ^ 64) FN (a + d) ≤ Erec (2 ^ 64) FN a := by
  intro d
  induction d with
  | zero => intro a _; simp
  | succ d ih =>
    intro a ha
    have hstep : Erec (2 ^ 64) FN (a + 1) ≤ Erec (2 ^ 64) FN a := by
      have h := Erec_pred_ge (by norm_num : 0 < 2 ^ 64) FN FN_pos (a + 1)
        (by omega) (by rw [FN_length]; omega)
      have hB : (1 : ℚ) ≤ Bdn (2 ^ 64) FN := by
        have h2 := Bdn_FN; norm_num at h2 ⊢; linarith
      have hpos := Erec_nonneg (2 ^ 64) FN (a + 1)
      have heq : a + 1 - 1 = a := by omega
      rw [heq] at h
      nlinarith [h, mul_le_mul_of_nonneg_right hB hpos]
    have heq : a + (d + 1) = (a + 1) + d := by omega
    rw [heq]
    exact le_trans (ih (a + 1) (by omega)) hstep

lemma Erec_FN_antitone {a : ℕ} (ha : a ≤ 443636) :
    Erec (2 ^ 64) FN 443636 ≤ Erec (2 ^ 64) FN a := by
  have h := Erec_FN_antitone_aux (443636 - a) a (by omega)
  rwa [show a + (443636 - a) = 443636 by omega] at h

lemma pricePos_le (t : ℕ) : (pricePos t : ℚ) ≤ EpricePos t := by
  have h := run_le (by norm_num : 0 < 2 ^ 96) FP (2 ^ 96) t
  unfold pricePos EpricePos
  calc ((run (2 ^ 96) FP (2 ^ 96) t / 2 ^ 32 : ℕ) : ℚ)
      ≤ (run (2 ^ 96) FP (2 ^ 96) t : ℚ) / 2 ^ 32 := Nat.cast_div_le
    _ ≤ ((2 ^ 96 : ℕ) : ℚ) * Erec (2 ^ 96) FP t / 2 ^ 32 := by
        exact div_le_div_of_nonneg_right h (by positivity)
    _ = 2 ^ 64 * Erec (2 ^ 96) FP t := by norm_num; ring

lemma pricePos_ge {t : ℕ} (ht : t ≤ 443636) :
    EpricePos t - 20 ≤ pricePos t := by
  have hE1 : (1 : ℚ) ≤ Erec (2 ^ 96) FP t :=
    Erec_ge_one (by norm_num) FP FP_ge t
  have hE2 : Erec (2 ^ 96) FP t ≤ 2 ^ 32 :=
    le_trans (Erec_FP_mono ht) Erec_FP_max.le
  have h := run_ge (by norm_num : 0 < 2 ^ 96) FP (Or.inl FP_ge) (2 ^ 96) t
  rw [FP_length, max_eq_right hE1] at h
  have hfloor : (run (2 ^ 96) FP (2 ^ 96) t : ℚ) / 2 ^ 32 - 1 ≤ pricePos t := by
    unfold pricePos
    exact (cast_div_gt (by norm_num) _).le
  -- h : 2^96 * E - 19 * E ≤ run,  hE2 : E ≤ 2^32
  have hrun : ((2 ^ 96 : ℕ) : ℚ) * Erec (2 ^ 96) FP t - 19 * 2 ^ 32
      ≤ run (2 ^ 96) FP (2 ^ 96) t := by
    have h19 : (19 : ℚ) * Erec (2 ^ 96) FP t ≤ 19 * 2 ^ 32 := by
      apply mul_le_mul_of_nonneg_left hE2 (by norm_num)
    simp only [Nat.cast_ofNat] at h
    linarith only [h, h19]
  unfold EpricePos
  have hdiv : (((2 ^ 96 : ℕ) : ℚ) * Erec (2 ^ 96) FP t - 19 * 2 ^ 32) / 2 ^ 32
      ≤ (run (2 ^ 96) FP (2 ^ 96) t : ℚ) / 2 ^ 32 :=
    div_le_div_of_nonneg_right hrun (by positivity)
  have heq : (((2 ^ 96 : ℕ) : ℚ) * Erec (2 ^ 96) FP t - 19 * 2 ^ 32) / 2 ^ 32
      = 2 ^ 64 * Erec (2 ^ 96) FP t - 19 := by
    norm_num
    ring
  rw [heq] at hdiv
  calc 2 ^ 64 * Erec (2 ^ 96) FP t - 20
      = (2 ^ 64 * Erec (2 ^ 96) FP t - 19) - 1 := by ring
    _ ≤ (run (2 ^ 96) FP (2 ^ 96) t : ℚ) / 2 ^ 32 - 1 :=
        sub_le_sub_right hdiv 1
    _ ≤ pricePos t := hfloor

lemma priceNeg_le (a : ℕ) : (priceNeg a : ℚ) ≤ EpriceNeg a := by
  have h := run_le (by norm_num : 0 < 2 ^ 64) FN (2 ^ 64) a
  unfold priceNeg EpriceNeg
  norm_num at h ⊢
  exact h

lemma priceNeg_ge (a : ℕ) : EpriceNeg a - 20 ≤ priceNeg a := by
  have hE : Erec (2 ^ 64) FN a ≤ 1 := Erec_le_one (by norm_num) FN FN_le a
  have h := run_ge (by norm_num : 0 < 2 ^ 64) FN (Or.inr FN_le) (2 ^ 64) a
  rw [FN_length, max_eq_left hE] at h
  unfold priceNeg EpriceNeg at *
  norm_num at h ⊢
  linarith

lemma EpricePos_ge (t : ℕ) : (2 : ℚ) ^ 64 ≤ EpricePos t := by
  unfold EpricePos
  have h := Erec_ge_one (by norm_num : 0 < 2 ^ 96) FP FP_ge t
  calc (2 : ℚ) ^ 64 = 2 ^ 64 * 1 := by ring
    _ ≤ 2 ^ 64 * Erec (2 ^ 96) FP t :=
        mul_le_mul_of_nonneg_left h (by positivity)

lemma EpriceNeg_ge {a : ℕ} (ha : a ≤ 443636) :
    (4000000000 : ℚ) ≤ EpriceNeg a := by
  unfold EpriceNeg
  have h := Erec_FN_antitone ha
  have h2 := Erec_FN_min
  have h3 : (2 : ℚ) ^ 64 * Erec (2 ^ 64) FN 443636
      ≤ 2 ^ 64 * Erec (2 ^ 64) FN a :=
    mul_le_mul_of_nonneg_left h (by positivity)
  linarith [h2, h3]


/-- Every intermediate positive ratio fits in `u128`. -/
lemma run_FP_prefix_lt {i t : ℕ} (ht : t ≤ 443636) :
    run (2 ^ 96) (FP.take i) (2 ^ 96) t < 2 ^ 128 := by
  have h1 := run_le (by norm_num : 0 < 2 ^ 96) (FP.take i) (2 ^ 96) t
  have h2 : Erec (2 ^ 96) (FP.take i) t ≤ Erec (2 ^ 96) FP t :=
    Erec_take_le (by norm_num) FP_ge i t
  have h3 : Erec (2 ^ 96) FP t < 2 ^ 32 :=
    lt_of_le_of_lt (Erec_FP_mono ht) Erec_FP_max
  have h4 : ((run (2 ^ 96) (FP.take i) (2 ^ 96) t : ℕ) : ℚ) < 2 ^ 128 := by
    calc ((run (2 ^ 96) (FP.take i) (2 ^ 96) t : ℕ) : ℚ)
        ≤ ((2 ^ 96 : ℕ) : ℚ) * Erec (2 ^ 96) (FP.take i) t := h1
      _ ≤ ((2 ^ 96 : ℕ) : ℚ) * Erec (2 ^ 96) FP t :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ < ((2 ^ 96 : ℕ) : ℚ) * 2 ^ 32 :=
          mul_lt_mul_of_pos_left h3 (by positivity)
      _ = 2 ^ 128 := by norm_num
  exact_mod_cast h4

/-- Every intermediate negative ratio is at most `2^64`. -/
lemma run_FN_prefix_le (i a : ℕ) :
    run (2 ^ 64) (FN.take i) (2 ^ 64) a ≤ 2 ^ 64 := by
  have h1 := run_le (by norm_num : 0 < 2 ^ 64) (FN.take i) (2 ^ 64) a
  have h2 : Erec (2 ^ 64) (FN.take i) a ≤ 1 :=
    Erec_le_one (by norm_num) _
      (fun c hc => FN_le c (List.take_subset _ _ hc)) a
  have h3 : ((run (2 ^ 64) (FN.take i) (2 ^ 64) a : ℕ) : ℚ) ≤ 2 ^ 64 := by
    calc ((run (2 ^ 64) (FN.take i) (2 ^ 64) a : ℕ) : ℚ)
        ≤ ((2 ^ 64 : ℕ) : ℚ) * Erec (2 ^ 64) (FN.take i) a := h1
      _ ≤ ((2 ^ 64 : ℕ) : ℚ) * 1 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 ^ 64 := by norm_num
  exact_mod_cast h3

/-! ## Adjacent prices strictly increase -/

lemma pricePos_adjacent {t : ℕ} (ht : t < 443636) :
    pricePos t < pricePos (t + 1) := by
  have hstep : (1 + 1 / 25000 : ℚ) * EpricePos t ≤ EpricePos (t + 1) := by
    have h := Erec_succ_ge (by norm_num : 0 < 2 ^ 96) FP FP_pos t (by
      rw [FP_length]; omega)
    have h2 : (1 + 1 / 25000 : ℚ) * Erec (2 ^ 96) FP t
        ≤ Erec (2 ^ 96) FP (t + 1) :=
      le_trans (mul_le_mul_of_nonneg_right Bup_FP (Erec_nonneg _ _ _)) h
    unfold EpricePos
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℚ) ≤ 2 ^ 64)
    calc (1 + 1 / 25000 : ℚ) * (2 ^ 64 * Erec (2 ^ 96) FP t)
        = 2 ^ 64 * ((1 + 1 / 25000 : ℚ) * Erec (2 ^ 96) FP t) := by ring
      _ ≤ 2 ^ 64 * Erec (2 ^ 96) FP (t + 1) := h3
  have h1 := pricePos_le t
  have h2 := pricePos_ge (t := t + 1) (by omega)
  have h3 := EpricePos_ge t
  have : (pricePos t : ℚ) < pricePos (t + 1) := by
    have h4 : (20 : ℚ) < 2 ^ 64 / 25000 := by norm_num
    linarith [hstep, h1, h2, h3, h4]
  exact_mod_cast this

lemma priceNeg_adjacent {a : ℕ} (ha1 : 2 ≤ a) (ha2 : a ≤ 443636) :
    priceNeg a < priceNeg (a - 1) := by
  have hstep : (1 + 1 / 25000 : ℚ) * EpriceNeg a ≤ EpriceNeg (a - 1) := by
    have h := Erec_pred_ge (by norm_num : 0 < 2 ^ 64) FN FN_pos a (by omega) (by
      rw [FN_length]; omega)
    have h2 : (1 + 1 / 25000 : ℚ) * Erec (2 ^ 64) FN a
        ≤ Erec (2 ^ 64) FN (a - 1) :=
      le_trans (mul_le_mul_of_nonneg_right Bdn_FN (Erec_nonneg _ _ _)) h
    unfold EpriceNeg
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℚ) ≤ 2 ^ 64)
    calc (1 + 1 / 25000 : ℚ) * (2 ^ 64 * Erec (2 ^ 64) FN a)
        = 2 ^ 64 * ((1 + 1 / 25000 : ℚ) * Erec (2 ^ 64) FN a) := by ring
      _ ≤ 2 ^ 64 * Erec (2 ^ 64) FN (a - 1) := h3
  have h1 := priceNeg_le a
  have h2 := priceNeg_ge (a - 1)
  have h3 := EpriceNeg_ge ha2
  have : (priceNeg a : ℚ) < priceNeg (a - 1) := by
    nlinarith [hstep, h1, h2, h3]
  exact_mod_cast this

lemma priceNeg_one : priceNeg 1 = 18445821805675392311 := by
  unfold priceNeg FN
  simp [run, run_zero]

lemma pricePos_zero : pricePos 0 = 2 ^ 64 := by
  unfold pricePos
  rw [run_zero]
  norm_num

def priceOf (z : ℤ) : ℕ := if 0 ≤ z then pricePos z.toNat else priceNeg (-z).toNat

lemma priceOf_adjacent {z : ℤ} (hlo : -443636 ≤ z) (hhi : z < 443636) :
    priceOf z < priceOf (z + 1) := by
  by_cases hz : 0 ≤ z
  · have e1 : priceOf z = pricePos z.toNat := by simp [priceOf, hz]
    have e2 : priceOf (z + 1) = pricePos (z.toNat + 1) := by
      have : (z + 1).toNat = z.toNat + 1 := by omega
      simp [priceOf, this, show (0 : ℤ) ≤ z + 1 by omega]
    rw [e1, e2]
    apply pricePos_adjacent
    omega
  · by_cases hz1 : z = -1
    · subst hz1
      have e1 : priceOf (-1 : ℤ) = priceNeg 1 := by simp [priceOf]
      have e2 : priceOf (-1 + 1 : ℤ) = pricePos 0 := by simp [priceOf]
      rw [e1, e2, priceNeg_one, pricePos_zero]
      norm_num
    · have e1 : priceOf z = priceNeg (-z).toNat := by simp [priceOf, hz]
      have e2 : priceOf (z + 1) = priceNeg ((-z).toNat - 1) := by
        have h1 : ¬ (0 : ℤ) ≤ z + 1 := by omega
        have h2 : (-(z + 1)).toNat = (-z).toNat - 1 := by omega
        unfold priceOf
        rw [if_neg h1, h2]
      rw [e1, e2]
      apply priceNeg_adjacent <;> omega

lemma priceOf_strict_aux : ∀ (d : ℕ) (z : ℤ), -443636 ≤ z →
    z + (d + 1 : ℕ) ≤ 443636 → priceOf z < priceOf (z + (d + 1 : ℕ)) := by
  intro d
  induction d with
  | zero =>
    intro z hlo hhi
    simp only [Nat.cast_zero, zero_add] at hhi ⊢
    -- goal: priceOf z < priceOf (z + 1)
    have heq : z + ((0 + 1 : ℕ) : ℤ) = z + 1 := by norm_num
    rw [heq]
    exact priceOf_adjacent hlo (by omega)
  | succ d ih =>
    intro z hlo hhi
    have h1 : priceOf z < priceOf (z + (d + 1 : ℕ)) :=
      ih z hlo (by push_cast at hhi ⊢; omega)
    have h2 : priceOf (z + (d + 1 : ℕ)) < priceOf (z + (d + 1 + 1 : ℕ)) := by
      have heq : z + ((d + 1 + 1 : ℕ) : ℤ) = (z + ((d + 1 : ℕ) : ℤ)) + 1 := by
        push_cast; ring
      rw [heq]
      apply priceOf_adjacent <;> push_cast at hhi ⊢ <;> omega
    exact lt_trans h1 h2

lemma priceOf_strict {z w : ℤ} (hlo : -443636 ≤ z) (hlt : z < w)
    (hhi : w ≤ 443636) : priceOf z < priceOf w := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, w = z + (d + 1 : ℕ) := ⟨(w - z - 1).toNat, by
    have : ((w - z - 1).toNat : ℤ) = w - z - 1 := by omega
    push_cast
    omega⟩
  subst hd
  exact priceOf_strict_aux d z hlo hhi

open orca_whirlpool_math

lemma spec_exists_eq {α : Type} {m : Result α} {p : α → Prop}
    (h : m ⦃ z => p z ⦄) : ∃ z, m = ok z ∧ p z := by
  cases m with
  | ret z => exact ⟨z, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h
lemma and_mod_pow (x n : ℕ) : x &&& (2^n - 1) = x % 2^n := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp
theorem lo_u128_spec (x : U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 x ⦃ z => z.val = x.val % 2^64 ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128
  simp only [math.u256_math.U64_MAX, bind_ok]
  simp [U64.rMax]
  rw [show (18446744073709551615 : ℕ) = 2^64 - 1 by norm_num, and_mod_pow]
  norm_num
theorem hi_u128_spec (x : U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 x ⦃ z => z.val = x.val / 2^64 ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128
  simp only [math.u256_math.U64_RESOLUTION]
  have h := U128.ShiftRight_spec x 64#u32 (by decide)
  refine Aeneas.Std.WP.spec_mono h ?_
  intro z hz
  rw [hz.1]
  simp [Nat.shiftRight_eq_div_pow]
theorem lo_spec (x : U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo x ⦃ z => z.val = x.val % 2^64 ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo
  simp only [math.u256_math.U64_MAX, bind_ok, lift]
  simp [U64.rMax]
  rw [show (18446744073709551615 : ℕ) = 2^64 - 1 by norm_num, and_mod_pow]
  norm_num
theorem hi_spec (x : U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi x ⦃ z => z.val = x.val / 2^64 ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi
  simp only [math.u256_math.U64_RESOLUTION]
  have hstep1_lo_u128_spec := @lo_u128_spec
  have hstep1_hi_u128_spec := @hi_u128_spec
  have hstep1_lo_spec := @lo_spec
  step
  have hx : x.val < 2^128 := by scalar_tac
  simp [Nat.shiftRight_eq_div_pow] at i_post ⊢
  omega
abbrev U256 := math.u256_math.U256Muldiv
def val256 (w : U256) : ℕ :=
  (w.items.val.map UScalar.val).getD 0 0 +
  (w.items.val.map UScalar.val).getD 1 0 * 2^64 +
  (w.items.val.map UScalar.val).getD 2 0 * 2^128 +
  (w.items.val.map UScalar.val).getD 3 0 * 2^192
theorem hi_lo_spec (hi lo : U64) :
    math.u256_math.hi_lo hi lo ⦃ z => z.val = hi.val * 2^64 + lo.val ⦄ := by
  unfold math.u256_math.hi_lo
  simp only [math.u256_math.U64_RESOLUTION]
  have hstep2_lo_u128_spec := @lo_u128_spec
  have hstep2_hi_u128_spec := @hi_u128_spec
  have hstep2_lo_spec := @lo_spec
  have hstep2_hi_spec := @hi_spec
  step*
  have hhi : hi.val < 2^64 := by scalar_tac
  have hlo : lo.val < 2^64 := by scalar_tac
  simp [i_post, i2_post, i1_post, Nat.shiftLeft_eq, U128.size, U128.numBits]
  have hlt : hi.val * 18446744073709551616 < 2^128 := by
    have h := (Nat.mul_lt_mul_right (show 0 < 18446744073709551616 by norm_num)).mpr hhi
    norm_num at h ⊢
    omega
  norm_num at hlt
  rw [Nat.mod_eq_of_lt hlt]
  have h2 : (18446744073709551616 : ℕ) = 2^64 := by norm_num
  rw [h2, mul_comm hi.val (2^64)]
  exact (Nat.two_pow_add_eq_or_of_lt hlo hi.val).symm
theorem new_spec (h l : U128) :
    math.u256_math.U256Muldiv.new h l ⦃ w => val256 w = h.val * 2^128 + l.val ⦄ := by
  unfold math.u256_math.U256Muldiv.new
  have hstep3_lo_u128_spec := @lo_u128_spec
  have hstep3_hi_u128_spec := @hi_u128_spec
  have hstep3_lo_spec := @lo_spec
  have hstep3_hi_spec := @hi_spec
  have hstep3_hi_lo_spec := @hi_lo_spec
  step*
  simp [val256]
  omega
theorem mul_u256_spec (x y : U128) :
    math.u256_math.mul_u256 x y ⦃ w => val256 w = x.val * y.val ⦄ := by
  have hbound : ∀ v : U128, v.val % 2^64 < 2^64 ∧ v.val / 2^64 < 2^64 := by
    intro v
    constructor
    · exact Nat.mod_lt _ (by norm_num)
    · have hv : v.val < 2^128 := by scalar_tac
      omega
  have hxlo : x.val % 2^64 < 2^64 := (hbound x).1
  have hxhi : x.val / 2^64 < 2^64 := (hbound x).2
  have hylo : y.val % 2^64 < 2^64 := (hbound y).1
  have hyhi : y.val / 2^64 < 2^64 := (hbound y).2
  unfold math.u256_math.mul_u256
  have hstep4_lo_u128_spec := @lo_u128_spec
  have hstep4_hi_u128_spec := @hi_u128_spec
  have hstep4_lo_spec := @lo_spec
  have hstep4_hi_spec := @hi_spec
  have hstep4_hi_lo_spec := @hi_lo_spec
  have hstep4_new_spec := @new_spec
  step*
  have hx : x.val = i.val + 2^64 * i3.val := by rw [i_post, i3_post]; omega
  have hy : y.val = i1.val + 2^64 * i2.val := by rw [i1_post, i2_post]; omega
  have hxy : x.val * y.val
      = c0.val + (a1.val + b0.val) * 2^64 + i10.val * 2^128 := by
    rw [hx, hy, c0_post, a1_post, b0_post, i10_post]; ring
  rw [w_post, hxy]
  omega

theorem copy_spec (w : U256) : math.u256_math.U256Muldiv.copy w ⦃ w' => w' = w ⦄ := by
  unfold math.u256_math.U256Muldiv.copy
  have hstep5_lo_u128_spec := @lo_u128_spec
  have hstep5_hi_u128_spec := @hi_u128_spec
  have hstep5_lo_spec := @lo_spec
  have hstep5_hi_spec := @hi_spec
  have hstep5_hi_lo_spec := @hi_lo_spec
  have hstep5_new_spec := @new_spec
  step*
  rw [s2_post, s1_post, to_slice_mut_back_post]
  cases w
  simp [Array.from_slice, Array.to_slice]

theorem shift_word_right_loop_spec (a b c d : U64) (self result : U256)
    (hself : self.items.val = [a,b,c,d]) (hres0 : result.items.val = [0#u64,0#u64,0#u64,0#u64]) :
    math.u256_math.U256Muldiv.shift_word_right_loop ⟨0#usize, 3#usize⟩
      self result
      ⦃ w' => w'.items.val = [b,c,d,0#u64] ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_word_right_loop
  apply Aeneas.Std.loop.spec_decr_nat
    (measure := fun s : core.ops.range.Range Usize × U256 => 3 - s.1.start.val)
    (inv := fun s => ∃ i ≤ 3, s.1.start.val = i ∧ s.1.end.val = 3 ∧
      s.2.items.val = [b,c,d,0#u64].take i ++ [0#u64,0#u64,0#u64,0#u64].drop i)
    (post := fun w' : U256 => w'.items.val = [b,c,d,0#u64])
    (body := fun s : core.ops.range.Range Usize × U256 =>
      math.u256_math.U256Muldiv.shift_word_right_loop.body self s.1 s.2)
    (x := (⟨0#usize, 3#usize⟩, result))
  · intro s hinv
    obtain ⟨k, hk3, hs, he, hres⟩ := hinv
    have hstep6_lo_u128_spec := @lo_u128_spec
    have hstep6_hi_u128_spec := @hi_u128_spec
    have hstep6_lo_spec := @lo_spec
    have hstep6_hi_spec := @hi_spec
    have hstep6_hi_lo_spec := @hi_lo_spec
    have hstep6_new_spec := @new_spec
    have hstep6_copy_spec := @copy_spec
    interval_cases k <;>
      simp at hres <;>
      unfold math.u256_math.U256Muldiv.shift_word_right_loop.body <;>
      step* <;>
      first
        | (simp only [hs, he] at o_post
           obtain ⟨ho, hiter⟩ := o_post
           contradiction)
        | (simp only [hs, he] at o_post
           obtain ⟨ho, hiter⟩ := o_post
           have hi : i.val = s.1.start.val := by
             have h1 : o = some i := by assumption
             rw [ho] at h1
             injection h1 with h2
             rw [← h2]
           refine ⟨⟨s.1.start.val + 1, by omega, by omega,
             by rw [o_post1]; exact he, ?_⟩, by omega⟩
           simp [a_post, hres, hi, hs, i2_post, i1_post, hself]
           done)
        | (simp only [hs, he] at o_post
           obtain ⟨ho, hiter⟩ := o_post
           exact hres)
        | (simp only [hs, he] at o_post
           obtain ⟨ho, hiter⟩ := o_post
           have hi : i.val = s.1.start.val := by
             have h1 : o = some i := by assumption
             rw [ho] at h1
             injection h1 with h2
             rw [← h2]
           simp
           omega
           done)
        | (simp_all
           done)
        | (simp only [hs, he] at o_post
           obtain ⟨ho, hiter⟩ := o_post
           have hi : i.val = s.1.start.val := by
             have h1 : o = some i := by assumption
             rw [ho] at h1
             injection h1 with h2
             rw [← h2]
           cases System.Platform.numBits_eq with
           | inl hnb => simp [Usize.max, Usize.numBits, hnb]; omega
           | inr hnb => simp [Usize.max, Usize.numBits, hnb]; omega
           done)
        | (simp
           scalar_tac
           done)
  · exact ⟨0, by norm_num, rfl, rfl, by simpa using hres0⟩

lemma words4 (w : U256) : ∃ a b c d : U64, w.items.val = [a,b,c,d] := by
  have hlen : w.items.val.length = 4 := w.items.property
  exact List.length_eq_four.mp hlen

theorem new_words_spec (h l : U128) :
    math.u256_math.U256Muldiv.new h l ⦃ w =>
      (w.items.val.map UScalar.val) =
        [l.val % 2^64, l.val / 2^64, h.val % 2^64, h.val / 2^64] ⦄ := by
  unfold math.u256_math.U256Muldiv.new
  have hstep7_lo_u128_spec := @lo_u128_spec
  have hstep7_hi_u128_spec := @hi_u128_spec
  have hstep7_lo_spec := @lo_spec
  have hstep7_hi_spec := @hi_spec
  have hstep7_hi_lo_spec := @hi_lo_spec
  have hstep7_new_spec := @new_spec
  have hstep7_copy_spec := @copy_spec
  step*
  simp [i_post, i1_post, i2_post, i3_post]

theorem shift_word_right_spec (a b c d : U64) (w : U256)
    (hw : w.items.val = [a,b,c,d]) :
    math.u256_math.U256Muldiv.shift_word_right w
      ⦃ w' => w'.items.val = [b,c,d,0#u64] ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_word_right
  have hstep8_lo_u128_spec := @lo_u128_spec
  have hstep8_hi_u128_spec := @hi_u128_spec
  have hstep8_lo_spec := @lo_spec
  have hstep8_hi_spec := @hi_spec
  have hstep8_hi_lo_spec := @hi_lo_spec
  have hstep8_new_spec := @new_spec
  have hstep8_copy_spec := @copy_spec
  have hnew := new_words_spec 0#u128 0#u128
  step*
  · simp [math.u256_math.NUM_WORDS]
  · -- main goal
    have hi : i = 3#usize := by
      apply UScalar.eq_of_val_eq
      simp [math.u256_math.NUM_WORDS] at i_post ⊢
      omega
    subst hi
    obtain ⟨r0,r1,r2,r3,hr⟩ := words4 result
    have hr0 : result.items.val = [0#u64,0#u64,0#u64,0#u64] := by
      rw [hr] at result_post ⊢
      simp at result_post
      obtain ⟨h0,h1,h2,h3⟩ := result_post
      rw [UScalar.eq_of_val_eq (i := r0) (j := 0#u64) (by simpa using h0),
        UScalar.eq_of_val_eq (i := r1) (j := 0#u64) (by simpa using h1),
        UScalar.eq_of_val_eq (i := r2) (j := 0#u64) (by simpa using h2),
        UScalar.eq_of_val_eq (i := r3) (j := 0#u64) (by simpa using h3)]
    exact shift_word_right_loop_spec a b c d w result hw hr0

theorem shift_right_loop0_spec (a b c d : U64) (w : U256)
    (hw : w.items.val = [a,b,c,d]) :
    math.u256_math.U256Muldiv.shift_right_loop0 96#u32 w
      ⦃ p => p.1 = 32#u32 ∧ p.2.items.val = [b,c,d,0#u64] ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_right_loop0
  apply Aeneas.Std.loop.spec_decr_nat
    (measure := fun s : U32 × U256 => s.1.val)
    (inv := fun s => (s.1 = 96#u32 ∧ s.2.items.val = [a,b,c,d]) ∨
      (s.1 = 32#u32 ∧ s.2.items.val = [b,c,d,0#u64]))
    (post := fun p : U32 × U256 => p.1 = 32#u32 ∧ p.2.items.val = [b,c,d,0#u64])
    (body := fun s : U32 × U256 =>
      math.u256_math.U256Muldiv.shift_right_loop0.body s.1 s.2)
    (x := (96#u32, w))
  · intro s hinv
    unfold math.u256_math.U256Muldiv.shift_right_loop0.body
    simp only [math.u256_math.U64_RESOLUTION]
    cases hinv with
    | inl h =>
      obtain ⟨hs, hitems⟩ := h
      rw [hs]
      simp only [show (96#u32 >= 64#u32) = True by decide, if_true]
      have hstep9_lo_u128_spec := @lo_u128_spec
      have hstep9_hi_u128_spec := @hi_u128_spec
      have hstep9_lo_spec := @lo_spec
      have hstep9_hi_spec := @hi_spec
      have hstep9_hi_lo_spec := @hi_lo_spec
      have hstep9_new_spec := @new_spec
      have hstep9_copy_spec := @copy_spec
      have hstep9_shift_word_right_spec := @shift_word_right_spec
      step*
    | inr h =>
      obtain ⟨hs, hitems⟩ := h
      rw [hs]
      simp only [show (32#u32 >= 64#u32) = False by decide, if_false]
      simp [hs, hitems]
  · exact Or.inl ⟨rfl, hw⟩

def combine32 (x y : U64) : U64 :=
  ⟨x.val / 2^32 ||| (y.val * 2^32) % 2^64, by
    have hx : x.val < 2^64 := by scalar_tac
    simp only [UScalarTy.U64_numBits_eq]
    apply Nat.or_lt_two_pow
    · omega
    · exact Nat.mod_lt _ (by norm_num)⟩

lemma combine32_val (x y : U64) :
    (combine32 x y).val = x.val / 2^32 ||| (y.val * 2^32) % 2^64 := rfl

theorem shift_right_loop1_spec (b c d : U64) (w : U256)
    (hw : w.items.val = [b,c,d,0#u64]) :
    math.u256_math.U256Muldiv.shift_right_loop1 ⟨0#usize, 3#usize⟩
      32#u32 w
      ⦃ w' => w'.items.val =
        [combine32 b c, combine32 c d, combine32 d 0#u64, 0#u64] ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_right_loop1
  apply Aeneas.Std.loop.spec_decr_nat
    (measure := fun s : core.ops.range.Range Usize × U256 => 3 - s.1.start.val)
    (inv := fun s => ∃ i ≤ 3, s.1.start.val = i ∧ s.1.end.val = 3 ∧
      s.2.items.val =
        [combine32 b c, combine32 c d, combine32 d 0#u64, 0#u64].take i ++
        [b,c,d,0#u64].drop i)
    (post := fun w' : U256 => w'.items.val =
      [combine32 b c, combine32 c d, combine32 d 0#u64, 0#u64])
    (body := fun s : core.ops.range.Range Usize × U256 =>
      math.u256_math.U256Muldiv.shift_right_loop1.body 32#u32 s.1 s.2)
    (x := (⟨0#usize, 3#usize⟩, w))
  · intro s hinv
    obtain ⟨k, hk3, hs, he, hres⟩ := hinv
    have hstep10_lo_u128_spec := @lo_u128_spec
    have hstep10_hi_u128_spec := @hi_u128_spec
    have hstep10_lo_spec := @lo_spec
    have hstep10_hi_spec := @hi_spec
    have hstep10_hi_lo_spec := @hi_lo_spec
    have hstep10_new_spec := @new_spec
    have hstep10_copy_spec := @copy_spec
    have hstep10_shift_word_right_spec := @shift_word_right_spec
    have hstep10_shift_right_loop0_spec := @shift_right_loop0_spec
    interval_cases k <;>
      simp at hres <;>
      unfold math.u256_math.U256Muldiv.shift_right_loop1.body <;>
      simp only [math.u256_math.U64_RESOLUTION] <;>
      step* <;>
      first
        | (simp only [hs, he] at o_post
           obtain ⟨ho, hiter⟩ := o_post
           contradiction)
        | (simp only [hs, he] at o_post
           obtain ⟨ho, hiter⟩ := o_post
           have hi : i.val = s.1.start.val := by
             have h1 : o = some i := by assumption
             rw [ho] at h1
             injection h1 with h2
             rw [← h2]
           refine ⟨⟨s.1.start.val + 1, by omega, by omega,
             by rw [o_post1]; exact he, ?_⟩, by omega⟩
           simp [a_post, hres, hi, hs]
           apply UScalar.eq_of_val_eq
           simp [i7_post, i2_post, i6_post, i5_post, i1_post, i4_post,
             hres, hi, hs, i3_post, combine32_val,
             Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, U64.size, U64.numBits]
           done)
        | (simp only [hs, he] at o_post
           obtain ⟨ho, hiter⟩ := o_post
           exact hres)
        | (simp only [hs, he] at o_post
           obtain ⟨ho, hiter⟩ := o_post
           have hi : i.val = s.1.start.val := by
             have h1 : o = some i := by assumption
             rw [ho] at h1
             injection h1 with h2
             rw [← h2]
           simp [hres, hi, hs, i3_post]
           omega
           done)
        | (simp_all
           done)
        | (simp only [hs, he] at o_post
           obtain ⟨ho, hiter⟩ := o_post
           have hi : i.val = s.1.start.val := by
             have h1 : o = some i := by assumption
             rw [ho] at h1
             injection h1 with h2
             rw [← h2]
           cases System.Platform.numBits_eq with
           | inl hnb => simp [Usize.max, Usize.numBits, hnb, hi, hs] <;> omega
           | inr hnb => simp [Usize.max, Usize.numBits, hnb, hi, hs] <;> omega
           done)
  · exact ⟨0, by norm_num, rfl, rfl, by simpa using hw⟩

theorem shift_right_96_spec (a b c d : U64) (w : U256) (hw : w.items.val = [a,b,c,d]) :
    math.u256_math.U256Muldiv.shift_right w 96#u32
      ⦃ w' => w'.items.val =
        [combine32 b c, combine32 c d, combine32 d 0#u64, 0#u64] ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_right
  simp only [math.u256_math.NUM_WORDS, math.u256_math.U64_RESOLUTION]
  have hstep11_lo_u128_spec := @lo_u128_spec
  have hstep11_hi_u128_spec := @hi_u128_spec
  have hstep11_lo_spec := @lo_spec
  have hstep11_hi_spec := @hi_spec
  have hstep11_hi_lo_spec := @hi_lo_spec
  have hstep11_new_spec := @new_spec
  have hstep11_copy_spec := @copy_spec
  have hstep11_shift_word_right_spec := @shift_word_right_spec
  have hstep11_shift_right_loop0_spec := @shift_right_loop0_spec
  have hstep11_shift_right_loop1_spec := @shift_right_loop1_spec
  have hloop0 : ∀ result : U256, result.items.val = [a,b,c,d] →
      math.u256_math.U256Muldiv.shift_right_loop0 96#u32 result
        ⦃ p => p.1 = 32#u32 ∧ p.2.items.val = [b,c,d,0#u64] ⦄ :=
    fun result hr => shift_right_loop0_spec a b c d result hr
  have hloop1 : ∀ result : U256, result.items.val = [b,c,d,0#u64] →
      math.u256_math.U256Muldiv.shift_right_loop1
        ⟨0#usize, 3#usize⟩ 32#u32 result
        ⦃ w' => w'.items.val =
          [combine32 b c, combine32 c d, combine32 d 0#u64, 0#u64] ⦄ :=
    fun result hr => shift_right_loop1_spec b c d result hr
  step*
  have hi2 : i2 = 3#usize := by
    apply UScalar.eq_of_val_eq
    simp [i2_post]
  rw [hi2, shift_amount1_post]
  have hstep12_lo_u128_spec := @lo_u128_spec
  have hstep12_hi_u128_spec := @hi_u128_spec
  have hstep12_lo_spec := @lo_spec
  have hstep12_hi_spec := @hi_spec
  have hstep12_hi_lo_spec := @hi_lo_spec
  have hstep12_new_spec := @new_spec
  have hstep12_copy_spec := @copy_spec
  have hstep12_shift_word_right_spec := @shift_word_right_spec
  have hstep12_shift_right_loop0_spec := @shift_right_loop0_spec
  have hstep12_shift_right_loop1_spec := @shift_right_loop1_spec
  step*
  have hi4 : i4 = 0#u64 := by
    apply UScalar.eq_of_val_eq
    simp [i4_post, i3_post, result2_post]
  simp [a_post, result2_post, hi4]

theorem rev_range_next_spec
    (s : core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) s
      ⦃ p => if s.iter.start.val < s.iter.end.val then
          ∃ e : Usize, p.1 = some e ∧ e.val = s.iter.end.val - 1 ∧
            p.2.iter = ⟨s.iter.start, e⟩
        else p.1 = none ∧ p.2.iter = s.iter ⦄ := by
  cases s with
  | mk r =>
    unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
    simp only [core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back]
    by_cases hlt : r.start.val < r.end.val
    · have hlt' : core.iter.range.StepUsize.partialOrdInst.lt r.start r.end = ok true := by
        show ok (decide (r.start.val < r.end.val)) = ok true
        simp [hlt]
      rw [hlt']
      simp only [bind_ok, ↓reduceIte]
      have hstep13_lo_u128_spec := @lo_u128_spec
      have hstep13_hi_u128_spec := @hi_u128_spec
      have hstep13_lo_spec := @lo_spec
      have hstep13_hi_spec := @hi_spec
      have hstep13_hi_lo_spec := @hi_lo_spec
      have hstep13_new_spec := @new_spec
      have hstep13_copy_spec := @copy_spec
      have hstep13_shift_word_right_spec := @shift_word_right_spec
      have hstep13_shift_right_loop0_spec := @shift_right_loop0_spec
      have hstep13_shift_right_loop1_spec := @shift_right_loop1_spec
      have hb : core.iter.range.Step.backward_checked core.iter.range.StepUsize r.end 1#usize =
          ok (some (UScalar.ofNatCore (r.end.val - 1)
            (by have := r.end.hBounds; omega))) := by
        show core.iter.range.UScalarStep.backward_checked r.end 1#usize = _
        unfold core.iter.range.UScalarStep.backward_checked
        rw [dif_pos (show (1#usize).val ≤ r.end.val by simp; omega)]
        simp
      have hb_spec : core.iter.range.Step.backward_checked core.iter.range.StepUsize r.end 1#usize
          ⦃ b => ∃ e : Usize, b = some e ∧ e.val = r.end.val - 1 ⦄ := by
        rw [hb]
        simp
      step*
      simp [x_post, x_post1, hlt]
    · have hlt' : core.iter.range.StepUsize.partialOrdInst.lt r.start r.end = ok false := by
        show ok (decide (r.start.val < r.end.val)) = ok false
        simp [hlt]
      rw [hlt']
      simp [hlt]

theorem num_words_loop_spec (a b : U64) (arr : Std.Array U64 4#usize)
    (harr : arr.val = [a,b,0#u64,0#u64])
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
    (hstart : iter.iter.start.val = 0) (hend : iter.iter.end.val = 4) :
    math.u256_math.U256Muldiv.num_words_loop iter arr ⦃ i => i.val ≤ 2 ⦄ := by
  unfold math.u256_math.U256Muldiv.num_words_loop
  apply Aeneas.Std.loop.spec_decr_nat
    (measure := fun s : core.iter.adapters.rev.Rev (core.ops.range.Range Usize) =>
      s.iter.end.val)
    (inv := fun s => ∃ k ≤ 4, s.iter.start.val = 0 ∧ s.iter.end.val = k)
    (post := fun i : Usize => i.val ≤ 2)
    (body := fun s => math.u256_math.U256Muldiv.num_words_loop.body arr s)
    (x := iter)
  · intro s hinv
    obtain ⟨k, hk4, hs, he⟩ := hinv
    unfold math.u256_math.U256Muldiv.num_words_loop.body
    apply Aeneas.Std.WP.spec_bind (rev_range_next_spec s)
    intro ⟨o, iter1⟩ ho_post
    by_cases hk : 0 < k
    · rw [if_pos (show s.iter.start.val < s.iter.end.val by omega)] at ho_post
      obtain ⟨e, hoe, heval, hiter⟩ := ho_post
      subst hoe
      have hev : e.val ≤ 3 := by omega
      apply Aeneas.Std.WP.spec_bind
        (Array.index_usize_spec arr e (by simp [harr]; omega))
      intro i1 hi1_post
      by_cases hi1 : i1 = 0#u64
      · have hne : ¬ (i1 != 0#u64) = true := by simp [hi1]
        rw [if_neg hne]
        simp only [WP.spec_ok]
        refine ⟨⟨e.val, by omega, by rw [hiter]; exact hs, by rw [hiter]⟩, by
          have : iter1.iter.end.val = e.val := by rw [hiter]
          omega⟩
      · have hne : (i1 != 0#u64) = true := by simp [hi1]
        rw [if_pos hne]
        have hmax : e.val + (1#usize).val ≤ Usize.max := by
          cases System.Platform.numBits_eq with
          | inl hnb => simp [Usize.max, Usize.numBits, hnb]; omega
          | inr hnb => simp [Usize.max, Usize.numBits, hnb]; omega
        apply Aeneas.Std.WP.spec_bind (Usize.add_spec hmax)
        intro i2 hi2_post
        simp only [WP.spec_ok]
        simp at hi2_post
        have hev1 : e.val ≤ 1 := by
          by_contra hgt
          push_neg at hgt
          have : e.val = 2 ∨ e.val = 3 := by omega
          cases this with
          | inl h => simp [hi1_post, harr, h] at hi1
          | inr h => simp [hi1_post, harr, h] at hi1
        omega
    · rw [if_neg (show ¬ s.iter.start.val < s.iter.end.val by omega)] at ho_post
      obtain ⟨ho, hiter⟩ := ho_post
      subst ho
      simp
  · exact ⟨4, by norm_num, hstart, hend⟩

theorem num_words_le_two (a b : U64) (w : U256)
    (hw : w.items.val = [a,b,0#u64,0#u64]) :
    math.u256_math.U256Muldiv.num_words w ⦃ i => i.val ≤ 2 ⦄ := by
  unfold math.u256_math.U256Muldiv.num_words
  have hstep14_lo_u128_spec := @lo_u128_spec
  have hstep14_hi_u128_spec := @hi_u128_spec
  have hstep14_lo_spec := @lo_spec
  have hstep14_hi_spec := @hi_spec
  have hstep14_hi_lo_spec := @hi_lo_spec
  have hstep14_new_spec := @new_spec
  have hstep14_copy_spec := @copy_spec
  have hstep14_shift_word_right_spec := @shift_word_right_spec
  have hstep14_shift_right_loop0_spec := @shift_right_loop0_spec
  have hstep14_shift_right_loop1_spec := @shift_right_loop1_spec
  have hstep14_rev_range_next_spec := @rev_range_next_spec
  step*
  apply num_words_loop_spec a b w.items hw
  · simp [iter_post]
  · simp [iter_post, s_post, hw]

theorem try_into_u128_spec (a b : U64) (w : U256)
    (hw : w.items.val = [a,b,0#u64,0#u64]) :
    math.u256_math.U256Muldiv.try_into_u128 w
      ⦃ r => ∃ u : U128, r = core.result.Result.Ok u ∧
          u.val = b.val * 2^64 + a.val ⦄ := by
  unfold math.u256_math.U256Muldiv.try_into_u128
  have hstep15_lo_u128_spec := @lo_u128_spec
  have hstep15_hi_u128_spec := @hi_u128_spec
  have hstep15_lo_spec := @lo_spec
  have hstep15_hi_spec := @hi_spec
  have hstep15_hi_lo_spec := @hi_lo_spec
  have hstep15_new_spec := @new_spec
  have hstep15_copy_spec := @copy_spec
  have hstep15_shift_word_right_spec := @shift_word_right_spec
  have hstep15_shift_right_loop0_spec := @shift_right_loop0_spec
  have hstep15_shift_right_loop1_spec := @shift_right_loop1_spec
  have hstep15_rev_range_next_spec := @rev_range_next_spec
  have hnum := num_words_le_two a b w hw
  step*
  · simp [math.u256_math.U64_RESOLUTION]
  · refine ⟨i6, rfl, ?_⟩
    have ha : a.val < 2^64 := by scalar_tac
    have hb : b.val < 2^64 := by scalar_tac
    have hi1 : i1 = b := by simp [i1_post, hw]
    have hi4 : i4 = a := by simp [i4_post, hw]
    have hi3 : i3.val = b.val * 2^64 := by
      simp [i3_post, i2_post, hi1, math.u256_math.U64_RESOLUTION,
        Nat.shiftLeft_eq, U128.size, U128.numBits]
      have hlt : b.val * 18446744073709551616 <
          18446744073709551616 * 18446744073709551616 :=
        (Nat.mul_lt_mul_right (by norm_num)).mpr (by norm_num at hb ⊢; omega)
      norm_num at hlt ⊢
      omega
    have hi5 : i5.val = a.val := by simp [i5_post, hi4]
    have hi6 : i6.val = i3.val ||| i5.val := by simp [i6_post]
    rw [hi6, hi3, hi5, mul_comm b.val (2^64)]
    exact (Nat.two_pow_add_eq_or_of_lt ha b.val).symm


lemma combine32_val_eq (x y : U64) :
    (combine32 x y).val = x.val / 2^32 + (y.val % 2^32) * 2^32 := by
  rw [combine32_val]
  have hx : x.val / 2^32 < 2^32 := by
    have : x.val < 2^64 := by scalar_tac
    omega
  have hy : (y.val * 2^32) % 2^64 = (y.val % 2^32) * 2^32 := by omega
  rw [hy, mul_comm ((y.val % 2^32)) (2^32), Nat.or_comm, add_comm]
  exact (Nat.two_pow_add_eq_or_of_lt hx (y.val % 2^32)).symm

theorem mul_shift_96_spec (x y : U128)
    (hbound : (x.val * y.val) / 2^96 < 2^128) :
    math.tick_math.mul_shift_96 x y
      ⦃ z => z.val = (x.val * y.val) / 2^96 ⦄ := by
  unfold math.tick_math.mul_shift_96
  apply Aeneas.Std.WP.spec_bind (mul_u256_spec x y)
  intro w hw
  obtain ⟨a,b,c,d,hwords⟩ := words4 w
  have hval : val256 w = a.val + b.val * 2^64 + c.val * 2^128 + d.val * 2^192 := by
    simp [val256, hwords]
  have hxy : x.val * y.val < 2^224 := by
    have h := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2^96)).mp hbound
    calc x.val * y.val < 2^128 * 2^96 := h
      _ = 2^224 := by norm_num
  have hd : d.val < 2^32 := by
    by_contra hge
    push_neg at hge
    have h1 : d.val * 2^192 ≥ 2^32 * 2^192 :=
      Nat.mul_le_mul_right _ hge
    have h2 : (2:ℕ)^32 * 2^192 = 2^224 := by norm_num
    omega
  apply Aeneas.Std.WP.spec_bind (shift_right_96_spec a b c d w hwords)
  intro w1 hw1
  have hcomb_d : combine32 d 0#u64 = 0#u64 := by
    apply UScalar.eq_of_val_eq
    simp [combine32_val_eq]; omega
  rw [hcomb_d] at hw1
  apply Aeneas.Std.WP.spec_bind
    (try_into_u128_spec (combine32 b c) (combine32 c d) w1 hw1)
  intro r hr
  obtain ⟨u, hr_eq, hu⟩ := hr
  subst hr_eq
  simp only [core.result.Result.unwrap, WP.spec_ok]
  rw [hu, combine32_val_eq, combine32_val_eq]
  have ha : a.val < 2^64 := by scalar_tac
  have hb : b.val < 2^64 := by scalar_tac
  have hc : c.val < 2^64 := by scalar_tac
  have hdecomp : x.val * y.val =
      (b.val / 2^32 + (c.val % 2^32) * 2^32 +
        (c.val / 2^32 + (d.val % 2^32) * 2^32) * 2^64) * 2^96 +
      (a.val + (b.val % 2^32) * 2^64) := by
    have hxy2 : x.val * y.val =
        a.val + b.val * 2^64 + c.val * 2^128 + d.val * 2^192 := by
      rw [← hw, hval]
    rw [hxy2]
    have hdmod : d.val % 2^32 = d.val := Nat.mod_eq_of_lt hd
    rw [hdmod]
    omega
  rw [hdecomp]
  have hrem : a.val + (b.val % 2^32) * 2^64 < 2^96 := by
    have hbmod : b.val % 2^32 < 2^32 := Nat.mod_lt _ (by norm_num)
    omega
  rw [Nat.add_comm ((b.val / 2^32 + (c.val % 2^32) * 2^32 +
        (c.val / 2^32 + (d.val % 2^32) * 2^32) * 2^64) * 2^96),
    mul_comm ((b.val / 2^32 + (c.val % 2^32) * 2^32 +
        (c.val / 2^32 + (d.val % 2^32) * 2^32) * 2^64)) (2^96),
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 2^96),
    Nat.div_eq_of_lt hrem, zero_add]
  ring


lemma bv_toNat_of_val {x : I32} {t : ℕ} (hx : x.val = t) (ht : t < 2^31) :
    x.bv.toNat = t := by
  have h : x.bv.toInt = (t : ℤ) := hx
  by_cases hlt : 2 * x.bv.toNat < 2^32
  · rw [BitVec.toInt_eq_toNat_of_lt hlt] at h
    exact_mod_cast h
  · have hneg : x.bv.toInt < 0 := by
      simp only [BitVec.toInt]
      have := x.bv.isLt
      omega
    omega

lemma bit_test {tick mask : I32} {t i : ℕ} (htick : tick.val = t)
    (hmask : mask.val = 2^i) (hi : i < 31) (ht : t ≤ 443636) :
    (tick &&& mask) ≠ 0#i32 ↔ (t / 2^i) % 2 = 1 := by
  have htbv : tick.bv.toNat = t := bv_toNat_of_val htick (by omega)
  have hmbv : mask.bv.toNat = 2^i := by
    apply bv_toNat_of_val _ (Nat.pow_lt_pow_right (by norm_num) hi)
    exact_mod_cast hmask
  have hand : (tick &&& mask).bv.toNat = t &&& 2^i := by simp [htbv, hmbv]
  constructor
  · intro h
    by_contra hbit
    apply h
    apply IScalar.eq_of_val_eq
    have h0 : (tick &&& mask).bv.toNat = 0 := by
      rw [hand, Nat.and_two_pow]
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hbit]
    have hbv : (tick &&& mask).bv = 0 := by
      apply BitVec.eq_of_toNat_eq
      simp only [h0]
      rfl
    simp [IScalar.val, hbv]
  · intro hbit h
    have h0 : (tick &&& mask).bv.toNat = 0 := by rw [h]; rfl
    rw [hand, Nat.and_two_pow] at h0
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hbit] at h0

lemma run_take_succ {S : ℕ} {cs : List ℕ} {i : ℕ} (hi : i < cs.length)
    (r t : ℕ) :
    run S (cs.take (i+1)) r t =
      if (t / 2^i) % 2 = 1 then run S (cs.take i) r t * cs[i] / S
      else run S (cs.take i) r t := by
  rw [run_split S i (cs.take (i+1)) r t]
  have hdrop : (cs.take (i+1)).drop i = [cs[i]] := by
    rw [List.drop_take, show i + 1 - i = 1 by omega, List.drop_eq_getElem_cons hi]
    rfl
  have htake : (cs.take (i+1)).take i = cs.take i := by simp [List.take_take]
  rw [hdrop, htake]
  simp only [run, run_zero]

lemma abs_spec {tick : I32} {a : ℕ} (htick : tick.val = -(a : ℤ))
    (ha : a ≤ 443636) :
    core.num.I32.abs tick ⦃ z => z.val = a ⦄ := by
  unfold core.num.I32.abs
  simp only [htick, Int.natAbs_neg, Int.natAbs_natCast]
  unfold IScalar.tryMk IScalar.tryMkOpt
  rw [dif_pos]
  · simp only [Result.ofOption, WP.spec_ok, IScalar.ofIntCore, IScalar.val, BitVec.toInt]
    simp
    omega
  · simp [IScalar.check_bounds]
    omega

lemma pos_step {t i : ℕ} (ht : t ≤ 443636) (hi : i < 19)
    {tick mask : I32} (htick : tick.val = t) (hmask : mask.val = 2^i)
    {r d : U128}
    (hr : r.val = run (2^96) (FP.take i) (2^96) t)
    (hd : d.val = FP[i]'(by rw [FP_length]; exact hi)) :
    (if ((tick &&& mask) != 0#i32) = true then math.tick_math.mul_shift_96 r d else ok r)
      ⦃ z => z.val = run (2^96) (FP.take (i+1)) (2^96) t ⦄ := by
  have hnext : run (2^96) (FP.take (i+1)) (2^96) t =
      if (t / 2^i) % 2 = 1 then r.val * d.val / 2^96 else r.val := by
    rw [run_take_succ (by rw [FP_length]; exact hi), hr, hd]
  by_cases hbit : (t / 2^i) % 2 = 1
  · have hne : (tick &&& mask) ≠ 0#i32 := (bit_test htick hmask (by omega) ht).mpr hbit
    rw [if_pos (by simp [hne])]
    apply Aeneas.Std.WP.spec_mono (mul_shift_96_spec r d ?_)
    · intro z hz
      rw [hz, hnext, if_pos hbit]
    · have : (r.val * d.val) / 2^96 =
          run (2^96) (FP.take (i+1)) (2^96) t := by rw [hnext, if_pos hbit]
      rw [this]
      exact run_FP_prefix_lt ht
  · have heq : (tick &&& mask) = 0#i32 := by
      by_contra h
      exact hbit ((bit_test htick hmask (by omega) ht).mp h)
    rw [if_neg (by simp [heq])]
    simp only [WP.spec_ok]
    show r.val = run (2^96) (FP.take (i+1)) (2^96) t
    rw [hnext, if_neg hbit]

lemma neg_step {a i : ℕ} (ha : a ≤ 443636) (hi : i < 19)
    {tick mask : I32} (htick : tick.val = a) (hmask : mask.val = 2^i)
    {r d : U128}
    (hr : r.val = run (2^64) (FN.take i) (2^64) a)
    (hd : d.val = FN[i]'(by rw [FN_length]; exact hi)) :
    (if ((tick &&& mask) != 0#i32) = true then do
        let i2 ← r * d
        i2 >>> 64#i32
      else ok r)
      ⦃ z => z.val = run (2^64) (FN.take (i+1)) (2^64) a ⦄ := by
  have hnext : run (2^64) (FN.take (i+1)) (2^64) a =
      if (a / 2^i) % 2 = 1 then r.val * d.val / 2^64 else r.val := by
    rw [run_take_succ (by rw [FN_length]; exact hi), hr, hd]
  by_cases hbit : (a / 2^i) % 2 = 1
  · have hne : (tick &&& mask) ≠ 0#i32 := (bit_test htick hmask (by omega) ha).mpr hbit
    rw [if_pos (by simp [hne])]
    have hrle : r.val ≤ 2^64 := by rw [hr]; exact run_FN_prefix_le i a
    have hdlt : d.val < 2^64 := by
      rw [hd]
      have hmem : FN[i]'(by rw [FN_length]; exact hi) ∈ FN := List.getElem_mem _
      have hlt : ∀ c ∈ FN, c < 2^64 := by decide
      exact hlt _ hmem
    have hmul : r.val * d.val ≤ U128.max := by
      simp [U128.max, U128.numBits]
      nlinarith [hrle, hdlt]
    apply Aeneas.Std.WP.spec_bind (U128.mul_spec hmul)
    intro i2 hi2
    apply Aeneas.Std.WP.spec_mono
      (U128.ShiftRight_IScalar_spec i2 64#i32 (by decide) (by decide))
    intro z hz
    rw [hz.1, hi2, hnext, if_pos hbit]
    simp [Nat.shiftRight_eq_div_pow]
  · have heq : (tick &&& mask) = 0#i32 := by
      by_contra h
      exact hbit ((bit_test htick hmask (by omega) ha).mp h)
    rw [if_neg (by simp [heq])]
    simp only [WP.spec_ok]
    show r.val = run (2^64) (FN.take (i+1)) (2^64) a
    rw [hnext, if_neg hbit]



lemma pos_first {tick : I32} {t : ℕ} (htick : tick.val = t) (ht : t ≤ 443636) :
    (if ((tick &&& 1#i32) != 0#i32) = true then ok 79232123823359799118286999567#u128
     else ok 79228162514264337593543950336#u128)
      ⦃ z => z.val = run (2^96) (FP.take 1) (2^96) t ⦄ := by
  by_cases hbit : t % 2 = 1
  · have hne : (tick &&& 1#i32) ≠ 0#i32 :=
      (bit_test (i := 0) (mask := 1#i32) htick (by decide) (by norm_num) ht).mpr (by simpa using hbit)
    rw [if_pos (by simp [hne])]
    simp [run, FP, hbit]
  · have heq : (tick &&& 1#i32) = 0#i32 := by
      by_contra h
      apply hbit
      have := (bit_test (i := 0) (mask := 1#i32) htick (by decide) (by norm_num) ht).mp h
      simpa using this
    rw [if_neg (by simp [heq])]
    simp [run, FP, hbit]

lemma neg_first {tick : I32} {a : ℕ} (htick : tick.val = a) (ha : a ≤ 443636) :
    (if ((tick &&& 1#i32) != 0#i32) = true then ok 18445821805675392311#u128
     else ok 18446744073709551616#u128)
      ⦃ z => z.val = run (2^64) (FN.take 1) (2^64) a ⦄ := by
  by_cases hbit : a % 2 = 1
  · have hne : (tick &&& 1#i32) ≠ 0#i32 :=
      (bit_test (i := 0) (mask := 1#i32) htick (by decide) (by norm_num) ha).mpr (by simpa using hbit)
    rw [if_pos (by simp [hne])]
    simp [run, FN, hbit]
  · have heq : (tick &&& 1#i32) = 0#i32 := by
      by_contra h
      apply hbit
      have := (bit_test (i := 0) (mask := 1#i32) htick (by decide) (by norm_num) ha).mp h
      simpa using this
    rw [if_neg (by simp [heq])]
    simp [run, FN, hbit]

theorem pos_spec {tick : I32} {t : ℕ} (htick : tick.val = t) (ht : t ≤ 443636) :
    math.tick_math.get_sqrt_price_positive_tick tick
      ⦃ p => p.val = pricePos t ⦄ := by
  unfold math.tick_math.get_sqrt_price_positive_tick
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (IScalar.and_spec tick 1#i32) ?_
  intro i hi
  have hi_eq : i = tick &&& 1#i32 := IScalar.eq_of_val_eq hi.1
  subst hi_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (pos_first htick ht) ?_
  intro ratio hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (IScalar.and_spec tick 2#i32) ?_
  intro i1 hi1
  have hi1_eq : i1 = tick &&& 2#i32 := IScalar.eq_of_val_eq hi1.1
  subst hi1_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (pos_step (i := 1) (mask := 2#i32) (d := 79236085330515764027303304731#u128) ht (by norm_num) htick (by decide) hratio (by decide)) ?_
  intro ratio1 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (IScalar.and_spec tick 4#i32) ?_
  intro i2 hi2
  have hi2_eq : i2 = tick &&& 4#i32 := IScalar.eq_of_val_eq hi2.1
  subst hi2_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (pos_step (i := 2) (mask := 4#i32) (d := 79244008939048815603706035061#u128) ht (by norm_num) htick (by decide) hratio (by decide)) ?_
  intro ratio2 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (IScalar.and_spec tick 8#i32) ?_
  intro i3 hi3
  have hi3_eq : i3 = tick &&& 8#i32 := IScalar.eq_of_val_eq hi3.1
  subst hi3_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (pos_step (i := 3) (mask := 8#i32) (d := 79259858533276714757314932305#u128) ht (by norm_num) htick (by decide) hratio (by decide)) ?_
  intro ratio3 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (IScalar.and_spec tick 16#i32) ?_
  intro i4 hi4
  have hi4_eq : i4 = tick &&& 16#i32 := IScalar.eq_of_val_eq hi4.1
  subst hi4_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (pos_step (i := 4) (mask := 16#i32) (d := 79291567232598584799939703904#u128) ht (by norm_num) htick (by decide) hratio (by decide)) ?_
  intro ratio4 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (IScalar.and_spec tick 32#i32) ?_
  intro i5 hi5
  have hi5_eq : i5 = tick &&& 32#i32 := IScalar.eq_of_val_eq hi5.1
  subst hi5_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (pos_step (i := 5) (mask := 32#i32) (d := 79355022692464371645785046466#u128) ht (by norm_num) htick (by decide) hratio (by decide)) ?_
  intro ratio5 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (IScalar.and_spec tick 64#i32) ?_
  intro i6 hi6
  have hi6_eq : i6 = tick &&& 64#i32 := IScalar.eq_of_val_eq hi6.1
  subst hi6_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (pos_step (i := 6) (mask := 64#i32) (d := 79482085999252804386437311141#u128) ht (by norm_num) htick (by decide) hratio (by decide)) ?_
  intro ratio6 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (IScalar.and_spec tick 128#i32) ?_
  intro i7 hi7
  have hi7_eq : i7 = tick &&& 128#i32 := IScalar.eq_of_val_eq hi7.1
  subst hi7_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (pos_step (i := 7) (mask := 128#i32) (d := 79736823300114093921829183326#u128) ht (by norm_num) htick (by decide) hratio (by decide)) ?_
  intro ratio7 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (IScalar.and_spec tick 256#i32) ?_
  intro i8 hi8
  have hi8_eq : i8 = tick &&& 256#i32 := IScalar.eq_of_val_eq hi8.1
  subst hi8_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (pos_step (i := 8) (mask := 256#i32) (d := 80248749790819932309965073892#u128) ht (by norm_num) htick (by decide) hratio (by decide)) ?_
  intro ratio8 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (IScalar.and_spec tick 512#i32) ?_
  intro i9 hi9
  have hi9_eq : i9 = tick &&& 512#i32 := IScalar.eq_of_val_eq hi9.1
  subst hi9_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (pos_step (i := 9) (mask := 512#i32) (d := 81282483887344747381513967011#u128) ht (by norm_num) htick (by decide) hratio (by decide)) ?_
  intro ratio9 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (IScalar.and_spec tick 1024#i32) ?_
  intro i10 hi10
  have hi10_eq : i10 = tick &&& 1024#i32 := IScalar.eq_of_val_eq hi10.1
  subst hi10_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (pos_step (i := 10) (mask := 1024#i32) (d := 83390072131320151908154831281#u128) ht (by norm_num) htick (by decide) hratio (by decide)) ?_
  intro ratio10 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (IScalar.and_spec tick 2048#i32) ?_
  intro i11 hi11
  have hi11_eq : i11 = tick &&& 2048#i32 := IScalar.eq_of_val_eq hi11.1
  subst hi11_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (pos_step (i := 11) (mask := 2048#i32) (d := 87770609709833776024991924138#u128) ht (by norm_num) htick (by decide) hratio (by decide)) ?_
  intro ratio11 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (IScalar.and_spec tick 4096#i32) ?_
  intro i12 hi12
  have hi12_eq : i12 = tick &&& 4096#i32 := IScalar.eq_of_val_eq hi12.1
  subst hi12_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (pos_step (i := 12) (mask := 4096#i32) (d := 97234110755111693312479820773#u128) ht (by norm_num) htick (by decide) hratio (by decide)) ?_
  intro ratio12 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (IScalar.and_spec tick 8192#i32) ?_
  intro i13 hi13
  have hi13_eq : i13 = tick &&& 8192#i32 := IScalar.eq_of_val_eq hi13.1
  subst hi13_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (pos_step (i := 13) (mask := 8192#i32) (d := 119332217159966728226237229890#u128) ht (by norm_num) htick (by decide) hratio (by decide)) ?_
  intro ratio13 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (IScalar.and_spec tick 16384#i32) ?_
  intro i14 hi14
  have hi14_eq : i14 = tick &&& 16384#i32 := IScalar.eq_of_val_eq hi14.1
  subst hi14_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (pos_step (i := 14) (mask := 16384#i32) (d := 179736315981702064433883588727#u128) ht (by norm_num) htick (by decide) hratio (by decide)) ?_
  intro ratio14 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (IScalar.and_spec tick 32768#i32) ?_
  intro i15 hi15
  have hi15_eq : i15 = tick &&& 32768#i32 := IScalar.eq_of_val_eq hi15.1
  subst hi15_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (pos_step (i := 15) (mask := 32768#i32) (d := 407748233172238350107850275304#u128) ht (by norm_num) htick (by decide) hratio (by decide)) ?_
  intro ratio15 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (IScalar.and_spec tick 65536#i32) ?_
  intro i16 hi16
  have hi16_eq : i16 = tick &&& 65536#i32 := IScalar.eq_of_val_eq hi16.1
  subst hi16_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (pos_step (i := 16) (mask := 65536#i32) (d := 2098478828474011932436660412517#u128) ht (by norm_num) htick (by decide) hratio (by decide)) ?_
  intro ratio16 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (IScalar.and_spec tick 131072#i32) ?_
  intro i17 hi17
  have hi17_eq : i17 = tick &&& 131072#i32 := IScalar.eq_of_val_eq hi17.1
  subst hi17_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (pos_step (i := 17) (mask := 131072#i32) (d := 55581415166113811149459800483533#u128) ht (by norm_num) htick (by decide) hratio (by decide)) ?_
  intro ratio17 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (IScalar.and_spec tick 262144#i32) ?_
  intro i18 hi18
  have hi18_eq : i18 = tick &&& 262144#i32 := IScalar.eq_of_val_eq hi18.1
  subst hi18_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = pricePos t) (pos_step (i := 18) (mask := 262144#i32) (d := 38992368544603139932233054999993551#u128) ht (by norm_num) htick (by decide) hratio (by decide)) ?_
  intro ratio18 hratio
  show (ratio18 >>> 32#i32) ⦃ p => p.val = pricePos t ⦄
  refine Aeneas.Std.WP.spec_mono (P₁ := fun p : U128 => p.val = pricePos t)
    (U128.ShiftRight_IScalar_spec ratio18 32#i32 (by decide) (by decide)) ?_
  intro p hp
  show p.val = pricePos t
  rw [hp.1, hratio]
  unfold pricePos
  have htake : FP.take 19 = FP := by simp [FP_length]
  rw [← htake]
  simp [Nat.shiftRight_eq_div_pow, htake]

theorem neg_spec {tick : I32} {a : ℕ} (htick : tick.val = -(a : ℤ))
    (ha : a ≤ 443636) :
    math.tick_math.get_sqrt_price_negative_tick tick
      ⦃ p => p.val = priceNeg a ⦄ := by
  unfold math.tick_math.get_sqrt_price_negative_tick
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (abs_spec htick ha) ?_
  intro abs_tick habs
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (IScalar.and_spec abs_tick 1#i32) ?_
  intro i hi
  have hi_eq : i = abs_tick &&& 1#i32 := IScalar.eq_of_val_eq hi.1
  subst hi_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (neg_first habs ha) ?_
  intro ratio hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (IScalar.and_spec abs_tick 2#i32) ?_
  intro i1 hi1
  have hi1_eq : i1 = abs_tick &&& 2#i32 := IScalar.eq_of_val_eq hi1.1
  subst hi1_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (neg_step (i := 1) (mask := 2#i32) (d := 18444899583751176498#u128) ha (by norm_num) habs (by decide) hratio (by decide)) ?_
  intro ratio1 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (IScalar.and_spec abs_tick 4#i32) ?_
  intro i2 hi2
  have hi2_eq : i2 = abs_tick &&& 4#i32 := IScalar.eq_of_val_eq hi2.1
  subst hi2_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (neg_step (i := 2) (mask := 4#i32) (d := 18443055278223354162#u128) ha (by norm_num) habs (by decide) hratio (by decide)) ?_
  intro ratio2 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (IScalar.and_spec abs_tick 8#i32) ?_
  intro i3 hi3
  have hi3_eq : i3 = abs_tick &&& 8#i32 := IScalar.eq_of_val_eq hi3.1
  subst hi3_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (neg_step (i := 3) (mask := 8#i32) (d := 18439367220385604838#u128) ha (by norm_num) habs (by decide) hratio (by decide)) ?_
  intro ratio3 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (IScalar.and_spec abs_tick 16#i32) ?_
  intro i4 hi4
  have hi4_eq : i4 = abs_tick &&& 16#i32 := IScalar.eq_of_val_eq hi4.1
  subst hi4_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (neg_step (i := 4) (mask := 16#i32) (d := 18431993317065449817#u128) ha (by norm_num) habs (by decide) hratio (by decide)) ?_
  intro ratio4 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (IScalar.and_spec abs_tick 32#i32) ?_
  intro i5 hi5
  have hi5_eq : i5 = abs_tick &&& 32#i32 := IScalar.eq_of_val_eq hi5.1
  subst hi5_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (neg_step (i := 5) (mask := 32#i32) (d := 18417254355718160513#u128) ha (by norm_num) habs (by decide) hratio (by decide)) ?_
  intro ratio5 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (IScalar.and_spec abs_tick 64#i32) ?_
  intro i6 hi6
  have hi6_eq : i6 = abs_tick &&& 64#i32 := IScalar.eq_of_val_eq hi6.1
  subst hi6_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (neg_step (i := 6) (mask := 64#i32) (d := 18387811781193591352#u128) ha (by norm_num) habs (by decide) hratio (by decide)) ?_
  intro ratio6 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (IScalar.and_spec abs_tick 128#i32) ?_
  intro i7 hi7
  have hi7_eq : i7 = abs_tick &&& 128#i32 := IScalar.eq_of_val_eq hi7.1
  subst hi7_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (neg_step (i := 7) (mask := 128#i32) (d := 18329067761203520168#u128) ha (by norm_num) habs (by decide) hratio (by decide)) ?_
  intro ratio7 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (IScalar.and_spec abs_tick 256#i32) ?_
  intro i8 hi8
  have hi8_eq : i8 = abs_tick &&& 256#i32 := IScalar.eq_of_val_eq hi8.1
  subst hi8_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (neg_step (i := 8) (mask := 256#i32) (d := 18212142134806087854#u128) ha (by norm_num) habs (by decide) hratio (by decide)) ?_
  intro ratio8 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (IScalar.and_spec abs_tick 512#i32) ?_
  intro i9 hi9
  have hi9_eq : i9 = abs_tick &&& 512#i32 := IScalar.eq_of_val_eq hi9.1
  subst hi9_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (neg_step (i := 9) (mask := 512#i32) (d := 17980523815641551639#u128) ha (by norm_num) habs (by decide) hratio (by decide)) ?_
  intro ratio9 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (IScalar.and_spec abs_tick 1024#i32) ?_
  intro i10 hi10
  have hi10_eq : i10 = abs_tick &&& 1024#i32 := IScalar.eq_of_val_eq hi10.1
  subst hi10_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (neg_step (i := 10) (mask := 1024#i32) (d := 17526086738831147013#u128) ha (by norm_num) habs (by decide) hratio (by decide)) ?_
  intro ratio10 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (IScalar.and_spec abs_tick 2048#i32) ?_
  intro i11 hi11
  have hi11_eq : i11 = abs_tick &&& 2048#i32 := IScalar.eq_of_val_eq hi11.1
  subst hi11_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (neg_step (i := 11) (mask := 2048#i32) (d := 16651378430235024244#u128) ha (by norm_num) habs (by decide) hratio (by decide)) ?_
  intro ratio11 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (IScalar.and_spec abs_tick 4096#i32) ?_
  intro i12 hi12
  have hi12_eq : i12 = abs_tick &&& 4096#i32 := IScalar.eq_of_val_eq hi12.1
  subst hi12_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (neg_step (i := 12) (mask := 4096#i32) (d := 15030750278693429944#u128) ha (by norm_num) habs (by decide) hratio (by decide)) ?_
  intro ratio12 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (IScalar.and_spec abs_tick 8192#i32) ?_
  intro i13 hi13
  have hi13_eq : i13 = abs_tick &&& 8192#i32 := IScalar.eq_of_val_eq hi13.1
  subst hi13_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (neg_step (i := 13) (mask := 8192#i32) (d := 12247334978882834399#u128) ha (by norm_num) habs (by decide) hratio (by decide)) ?_
  intro ratio13 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (IScalar.and_spec abs_tick 16384#i32) ?_
  intro i14 hi14
  have hi14_eq : i14 = abs_tick &&& 16384#i32 := IScalar.eq_of_val_eq hi14.1
  subst hi14_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (neg_step (i := 14) (mask := 16384#i32) (d := 8131365268884726200#u128) ha (by norm_num) habs (by decide) hratio (by decide)) ?_
  intro ratio14 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (IScalar.and_spec abs_tick 32768#i32) ?_
  intro i15 hi15
  have hi15_eq : i15 = abs_tick &&& 32768#i32 := IScalar.eq_of_val_eq hi15.1
  subst hi15_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (neg_step (i := 15) (mask := 32768#i32) (d := 3584323654723342297#u128) ha (by norm_num) habs (by decide) hratio (by decide)) ?_
  intro ratio15 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (IScalar.and_spec abs_tick 65536#i32) ?_
  intro i16 hi16
  have hi16_eq : i16 = abs_tick &&& 65536#i32 := IScalar.eq_of_val_eq hi16.1
  subst hi16_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (neg_step (i := 16) (mask := 65536#i32) (d := 696457651847595233#u128) ha (by norm_num) habs (by decide) hratio (by decide)) ?_
  intro ratio16 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (IScalar.and_spec abs_tick 131072#i32) ?_
  intro i17 hi17
  have hi17_eq : i17 = abs_tick &&& 131072#i32 := IScalar.eq_of_val_eq hi17.1
  subst hi17_eq
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (neg_step (i := 17) (mask := 131072#i32) (d := 26294789957452057#u128) ha (by norm_num) habs (by decide) hratio (by decide)) ?_
  intro ratio17 hratio
  refine Aeneas.Std.WP.spec_bind (Pₖ := fun p : U128 => p.val = priceNeg a) (IScalar.and_spec abs_tick 262144#i32) ?_
  intro i18 hi18
  have hi18_eq : i18 = abs_tick &&& 262144#i32 := IScalar.eq_of_val_eq hi18.1
  subst hi18_eq
  show (if ((abs_tick &&& 262144#i32) != 0#i32) = true then do
      let i2 ← ratio17 * 37481735321082#u128
      i2 >>> 64#i32
    else ok ratio17) ⦃ p => p.val = priceNeg a ⦄
  refine Aeneas.Std.WP.spec_mono (P₁ := fun p : U128 => p.val = priceNeg a) (neg_step (i := 18) (mask := 262144#i32) (d := 37481735321082#u128) ha (by norm_num) habs (by decide) hratio (by decide)) ?_
  intro p hp
  show p.val = priceNeg a
  rw [hp]
  unfold priceNeg
  have htake : FN.take 19 = FN := by simp [FN_length]
  rw [← htake]
  simp [htake]

theorem exists_price {tick : I32} (hlo : -443636 ≤ tick.val)
    (hhi : tick.val ≤ 443636) :
    ∃ p : U128, math.tick_math.sqrt_price_from_tick_index tick = ok p ∧
      p.val = priceOf tick.val := by
  unfold math.tick_math.sqrt_price_from_tick_index
  by_cases hnonneg : 0 ≤ tick.val
  · rw [if_pos (by simp; omega)]
    obtain ⟨p, hp_eq, hp_val⟩ := spec_exists_eq
      (pos_spec (tick := tick) (t := tick.val.toNat) (by omega) (by omega))
    refine ⟨p, hp_eq, ?_⟩
    rw [hp_val]
    simp [priceOf, hnonneg]
  · rw [if_neg (by simp; omega)]
    obtain ⟨p, hp_eq, hp_val⟩ := spec_exists_eq
      (neg_spec (tick := tick) (a := (-tick.val).toNat) (by omega) (by omega))
    refine ⟨p, hp_eq, ?_⟩
    rw [hp_val]
    simp [priceOf, hnonneg]

end B031

open B031
open orca_whirlpool_math

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

namespace B032

/-- Worst (largest) adjacent ratio `E (t+1) / E t`, recursively. -/
def Bhi (S : ℕ) : List ℕ → ℚ
  | [] => 0
  | c :: cs => max ((c : ℚ) / S) (Bhi S cs / ((c : ℚ) / S))

/-- Worst (largest) adjacent ratio `E (a-1) / E a`, recursively. -/
def BdnHi (S : ℕ) : List ℕ → ℚ
  | [] => 0
  | c :: cs => max ((S : ℚ) / c) (((c : ℚ) / S) * BdnHi S cs)

lemma Erec_succ_le {S : ℕ} (hS : 0 < S) :
    ∀ (cs : List ℕ), (∀ c ∈ cs, 0 < c) → ∀ t : ℕ, t + 1 < 2 ^ cs.length →
      Erec S cs (t + 1) ≤ Bhi S cs * Erec S cs t := by
  intro cs
  induction cs with
  | nil => intro _ t ht; simp at ht
  | cons c cs ih =>
    intro hcs t ht
    have hc : 0 < c := hcs c (by simp)
    have hf : (0 : ℚ) < c / S :=
      div_pos (by exact_mod_cast hc) (by exact_mod_cast hS)
    have hA : 0 ≤ Erec S cs (t / 2) := Erec_nonneg S cs (t / 2)
    simp only [Bhi, Erec, List.length_cons] at ht ⊢
    by_cases heven : t % 2 = 0
    · have h1 : (t + 1) % 2 = 1 := by omega
      have h2 : (t + 1) / 2 = t / 2 := by omega
      rw [if_neg (by omega : ¬ t % 2 = 1), if_pos h1, h2, one_mul]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hA
    · have hodd : t % 2 = 1 := by omega
      have h1 : ¬ (t + 1) % 2 = 1 := by omega
      have h2 : (t + 1) / 2 = t / 2 + 1 := by omega
      rw [if_pos hodd, if_neg h1, h2, one_mul]
      have ih' := ih (fun x hx => hcs x (List.mem_cons_of_mem c hx)) (t / 2) (by
        have hpow : (0 : ℕ) < 2 ^ cs.length := by positivity
        simp only [pow_succ] at ht
        omega)
      have hB : Bhi S cs ≤ max ((c : ℚ) / S) (Bhi S cs / ((c : ℚ) / S)) * ((c : ℚ) / S) := by
        calc Bhi S cs = (Bhi S cs / ((c : ℚ) / S)) * ((c : ℚ) / S) := by
              field_simp
          _ ≤ max ((c : ℚ) / S) (Bhi S cs / ((c : ℚ) / S)) * ((c : ℚ) / S) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hf.le
      calc Erec S cs (t / 2 + 1) ≤ Bhi S cs * Erec S cs (t / 2) := ih'
        _ ≤ (max ((c : ℚ) / S) (Bhi S cs / ((c : ℚ) / S)) * ((c : ℚ) / S))
              * Erec S cs (t / 2) := mul_le_mul_of_nonneg_right hB hA
        _ = max ((c : ℚ) / S) (Bhi S cs / ((c : ℚ) / S))
              * (((c : ℚ) / S) * Erec S cs (t / 2)) := by ring

lemma Erec_pred_le {S : ℕ} (hS : 0 < S) :
    ∀ (cs : List ℕ), (∀ c ∈ cs, 0 < c) → ∀ a : ℕ, 1 ≤ a → a < 2 ^ cs.length →
      Erec S cs (a - 1) ≤ BdnHi S cs * Erec S cs a := by
  intro cs
  induction cs with
  | nil => intro _ a ha1 ha2; simp at ha2; omega
  | cons c cs ih =>
    intro hcs a ha1 ha2
    have hc : 0 < c := hcs c (by simp)
    have hf : (0 : ℚ) < c / S :=
      div_pos (by exact_mod_cast hc) (by exact_mod_cast hS)
    have hA : 0 ≤ Erec S cs (a / 2) := Erec_nonneg S cs (a / 2)
    simp only [BdnHi, Erec, List.length_cons] at ha2 ⊢
    by_cases hodd : a % 2 = 1
    · have h1 : ¬ (a - 1) % 2 = 1 := by omega
      have h2 : (a - 1) / 2 = a / 2 := by omega
      rw [if_pos hodd, if_neg h1, h2, one_mul]
      have hB : (1 : ℚ) ≤ max ((S : ℚ) / c) (((c : ℚ) / S) * BdnHi S cs)
          * ((c : ℚ) / S) := by
        have hSc : (S : ℚ) / c * ((c : ℚ) / S) = 1 := by
          have hS' : (S : ℚ) ≠ 0 := by exact_mod_cast hS.ne'
          have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
          field_simp
        calc (1 : ℚ) = ((S : ℚ) / c) * ((c : ℚ) / S) := hSc.symm
          _ ≤ max ((S : ℚ) / c) (((c : ℚ) / S) * BdnHi S cs) * ((c : ℚ) / S) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hf.le
      calc Erec S cs (a / 2) = 1 * Erec S cs (a / 2) := by ring
        _ ≤ (max ((S : ℚ) / c) (((c : ℚ) / S) * BdnHi S cs) * ((c : ℚ) / S))
              * Erec S cs (a / 2) := mul_le_mul_of_nonneg_right hB hA
        _ = max ((S : ℚ) / c) (((c : ℚ) / S) * BdnHi S cs)
              * (((c : ℚ) / S) * Erec S cs (a / 2)) := by ring
    · have heven : a % 2 = 0 := by omega
      have h1 : (a - 1) % 2 = 1 := by omega
      have h2 : (a - 1) / 2 = a / 2 - 1 := by omega
      rw [if_neg (by omega : ¬ a % 2 = 1), if_pos h1, h2, one_mul]
      have ih' := ih (fun x hx => hcs x (List.mem_cons_of_mem c hx)) (a / 2)
        (by omega) (by
          have hpow : (0 : ℕ) < 2 ^ cs.length := by positivity
          simp only [pow_succ] at ha2
          omega)
      calc ((c : ℚ) / S) * Erec S cs (a / 2 - 1)
          ≤ ((c : ℚ) / S) * (BdnHi S cs * Erec S cs (a / 2)) :=
            mul_le_mul_of_nonneg_left ih' hf.le
        _ = (((c : ℚ) / S) * BdnHi S cs) * Erec S cs (a / 2) := by ring
        _ ≤ max ((S : ℚ) / c) (((c : ℚ) / S) * BdnHi S cs) * Erec S cs (a / 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hA

/-- Rational approximation of `sqrt (1.0001)`, the per-tick price factor. -/
def βq : ℚ := 10000499987500625 / 10000000000000000

def βlo : ℚ := βq * (1 - 1 / 10 ^ 13)
def βhi : ℚ := βq * (1 + 1 / 10 ^ 13)

lemma βq_pos : 0 < βq := by norm_num [βq]
lemma βlo_pos : 0 < βlo := by norm_num [βlo, βq]
lemma βhi_pos : 0 < βhi := by norm_num [βhi, βq]

lemma Bhi_le {S c : ℕ} {cs : List ℕ} {m : ℚ} (hc : 0 < c) (hS : 0 < S)
    (h1 : (c : ℚ) / S ≤ m) (h2 : Bhi S cs ≤ m * ((c : ℚ) / S)) :
    Bhi S (c :: cs) ≤ m := by
  have hf : (0 : ℚ) < c / S :=
    div_pos (by exact_mod_cast hc) (by exact_mod_cast hS)
  simp only [Bhi]
  refine max_le h1 ?_
  rw [div_le_iff₀ hf]
  exact h2

lemma BdnHi_le {S c : ℕ} {cs : List ℕ} {m : ℚ} (hc : 0 < c) (hS : 0 < S)
    (h1 : (S : ℚ) / c ≤ m) (h2 : BdnHi S cs ≤ m / ((c : ℚ) / S)) :
    BdnHi S (c :: cs) ≤ m := by
  have hf : (0 : ℚ) < c / S :=
    div_pos (by exact_mod_cast hc) (by exact_mod_cast hS)
  simp only [BdnHi]
  refine max_le h1 ?_
  rw [le_div_iff₀ hf] at h2
  calc ((c : ℚ) / S) * BdnHi S cs = BdnHi S cs * ((c : ℚ) / S) := by ring
    _ ≤ m := h2

lemma Bup_FP_tight : βlo ≤ Bup (2 ^ 96) FP := by
  unfold FP
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bup_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  norm_num [Bup, βlo, βq]

lemma Bhi_FP_tight : Bhi (2 ^ 96) FP ≤ βhi := by
  unfold FP
  refine Bhi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine Bhi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine Bhi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine Bhi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine Bhi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine Bhi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine Bhi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine Bhi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine Bhi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine Bhi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine Bhi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine Bhi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine Bhi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine Bhi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine Bhi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine Bhi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine Bhi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine Bhi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine Bhi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  norm_num [Bhi, βhi, βq]

lemma Bdn_FN_tight : βlo ≤ Bdn (2 ^ 64) FN := by
  unfold FN
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  refine Bdn_ge (by norm_num) (by norm_num) (by norm_num [βlo, βq]) ?_
  norm_num [Bdn, βlo, βq]

lemma BdnHi_FN_tight : BdnHi (2 ^ 64) FN ≤ βhi := by
  unfold FN
  refine BdnHi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine BdnHi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine BdnHi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine BdnHi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine BdnHi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine BdnHi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine BdnHi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine BdnHi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine BdnHi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine BdnHi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine BdnHi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine BdnHi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine BdnHi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine BdnHi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine BdnHi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine BdnHi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine BdnHi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine BdnHi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  refine BdnHi_le (by norm_num) (by norm_num) (by norm_num [βhi, βq]) ?_
  norm_num [BdnHi, βhi, βq]


lemma Erec_zero (S : ℕ) : ∀ cs : List ℕ, Erec S cs 0 = 1 := by
  intro cs
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [Erec, ih]

lemma Erec_FP_bounds : ∀ t : ℕ, t ≤ 443636 →
    βlo ^ t ≤ Erec (2 ^ 96) FP t ∧ Erec (2 ^ 96) FP t ≤ βhi ^ t := by
  intro t
  induction t with
  | zero => intro _; simp [Erec_zero]
  | succ t ih =>
    intro ht
    have ih' := ih (by omega)
    have hlen : t + 1 < 2 ^ FP.length := by
      rw [FP_length]; norm_num; omega
    have hge := Erec_succ_ge (S := 2 ^ 96) (by norm_num) FP FP_pos t hlen
    have hle := Erec_succ_le (S := 2 ^ 96) (by norm_num) FP FP_pos t hlen
    have hEpos : 0 < Erec (2 ^ 96) FP t :=
      Erec_pos (S := 2 ^ 96) (by norm_num) FP FP_pos t
    constructor
    · calc βlo ^ (t + 1) = βlo ^ t * βlo := pow_succ _ _
        _ ≤ Erec (2 ^ 96) FP t * Bup (2 ^ 96) FP :=
            mul_le_mul ih'.1 Bup_FP_tight βlo_pos.le hEpos.le
        _ = Bup (2 ^ 96) FP * Erec (2 ^ 96) FP t := by ring
        _ ≤ Erec (2 ^ 96) FP (t + 1) := hge
    · calc Erec (2 ^ 96) FP (t + 1) ≤ Bhi (2 ^ 96) FP * Erec (2 ^ 96) FP t := hle
        _ ≤ βhi * βhi ^ t :=
            mul_le_mul Bhi_FP_tight ih'.2 hEpos.le βhi_pos.le
        _ = βhi ^ (t + 1) := by rw [pow_succ]; ring

lemma Erec_FN_inv_bounds : ∀ a : ℕ, a ≤ 443636 →
    βlo ^ a ≤ (Erec (2 ^ 64) FN a)⁻¹ ∧ (Erec (2 ^ 64) FN a)⁻¹ ≤ βhi ^ a := by
  intro a
  induction a with
  | zero => intro _; simp [Erec_zero]
  | succ a ih =>
    intro ha
    have ih' := ih (by omega)
    have hlen : a + 1 < 2 ^ FN.length := by
      rw [FN_length]; norm_num; omega
    have hge := Erec_pred_ge (S := 2 ^ 64) (by norm_num) FN FN_pos (a + 1) (by omega) hlen
    have hle := Erec_pred_le (S := 2 ^ 64) (by norm_num) FN FN_pos (a + 1) (by omega) hlen
    simp only [Nat.add_sub_cancel] at hge hle
    have hEpos : 0 < Erec (2 ^ 64) FN a :=
      Erec_pos (S := 2 ^ 64) (by norm_num) FN FN_pos a
    have hEpos' : 0 < Erec (2 ^ 64) FN (a + 1) :=
      Erec_pos (S := 2 ^ 64) (by norm_num) FN FN_pos (a + 1)
    have hratio_lo : βlo ≤ Erec (2 ^ 64) FN a / Erec (2 ^ 64) FN (a + 1) := by
      rw [le_div_iff₀ hEpos']
      calc βlo * Erec (2 ^ 64) FN (a + 1)
          ≤ Bdn (2 ^ 64) FN * Erec (2 ^ 64) FN (a + 1) :=
            mul_le_mul_of_nonneg_right Bdn_FN_tight hEpos'.le
        _ ≤ Erec (2 ^ 64) FN a := hge
    have hratio_hi : Erec (2 ^ 64) FN a / Erec (2 ^ 64) FN (a + 1) ≤ βhi := by
      rw [div_le_iff₀ hEpos']
      calc Erec (2 ^ 64) FN a ≤ BdnHi (2 ^ 64) FN * Erec (2 ^ 64) FN (a + 1) := hle
        _ ≤ βhi * Erec (2 ^ 64) FN (a + 1) :=
            mul_le_mul_of_nonneg_right BdnHi_FN_tight hEpos'.le
    have heq : (Erec (2 ^ 64) FN (a + 1))⁻¹
        = (Erec (2 ^ 64) FN a)⁻¹ * (Erec (2 ^ 64) FN a / Erec (2 ^ 64) FN (a + 1)) := by
      field_simp
    constructor
    · rw [heq]
      calc βlo ^ (a + 1) = βlo ^ a * βlo := pow_succ _ _
        _ ≤ (Erec (2 ^ 64) FN a)⁻¹
              * (Erec (2 ^ 64) FN a / Erec (2 ^ 64) FN (a + 1)) :=
            mul_le_mul ih'.1 hratio_lo βlo_pos.le (inv_nonneg.mpr hEpos.le)
    · rw [heq]
      calc (Erec (2 ^ 64) FN a)⁻¹
            * (Erec (2 ^ 64) FN a / Erec (2 ^ 64) FN (a + 1))
          ≤ βhi ^ a * βhi :=
            mul_le_mul ih'.2 hratio_hi
              (div_nonneg hEpos.le hEpos'.le) (pow_nonneg βhi_pos.le a)
        _ = βhi ^ (a + 1) := (pow_succ _ _).symm

/-- The per-tick factor as a real number. -/
def βr : ℝ := (βq : ℚ)

lemma βr_pos : 0 < βr := by
  unfold βr
  exact_mod_cast βq_pos

lemma βr_eq : βr = 1 + 499987500625 / 10 ^ 16 := by
  norm_num [βr, βq]

lemma logβ_bounds :
    49997500166 / 10 ^ 15 ≤ Real.log βr ∧ Real.log βr ≤ 49997500167 / 10 ^ 15 := by
  set x : ℝ := 499987500625 / 10 ^ 16 with hx_def
  have hx : 0 < x := by norm_num [hx_def]
  have hx1 : x < 1 := by norm_num [hx_def]
  have h := Real.abs_log_sub_add_sum_range_le
    (show |(-x : ℝ)| < 1 by rw [abs_neg, abs_of_pos hx]; exact hx1) 3
  rw [abs_neg, abs_of_pos hx] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.cast_ofNat] at h
  have h2 : |Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3)| ≤ x ^ 4 / (1 - x) := by
    convert h using 2
    ring
  rw [βr_eq]
  have habs := abs_le.mp h2
  constructor <;> linarith [habs.1, habs.2, show
    (49997500166 / 10 ^ 15 : ℝ) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / (1 - x) by
      norm_num [hx_def], show
    x - x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / (1 - x) ≤ 49997500167 / 10 ^ 15 by
      norm_num [hx_def]]

lemma logβ_pos : 0 < Real.log βr := by
  have h := logβ_bounds.1
  norm_num at h ⊢
  linarith

lemma log_βhi_sub : Real.log ((βhi : ℚ) : ℝ) - Real.log βr ≤ 1 / 10 ^ 13 := by
  have heq : ((βhi : ℚ) : ℝ) = βr * (1 + 1 / 10 ^ 13) := by
    simp only [βhi, βr]
    push_cast
    ring
  rw [heq, Real.log_mul βr_pos.ne' (by norm_num)]
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 10 ^ 13 by norm_num)
  linarith

lemma log_βr_sub_βlo : Real.log βr - Real.log ((βlo : ℚ) : ℝ) ≤ 2 / 10 ^ 13 := by
  have heq : ((βlo : ℚ) : ℝ) = βr * (1 - 1 / 10 ^ 13) := by
    simp only [βlo, βr]
    push_cast
    ring
  rw [heq, Real.log_mul βr_pos.ne' (by norm_num)]
  have h := Real.log_le_sub_one_of_pos
    (show (0 : ℝ) < (1 - 1 / 10 ^ 13)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  norm_num at h ⊢
  linarith

lemma log_price_aux {E pr : ℝ} {z : ℤ} (hEpos : 0 < E) (hpr_le : pr ≤ E)
    (hpr_ge : E * (1 - 1 / 10 ^ 8) ≤ pr)
    (hElo : (z : ℝ) * Real.log βr - 443636 * (2 / 10 ^ 13) ≤ Real.log E)
    (hEhi : Real.log E ≤ (z : ℝ) * Real.log βr + 443636 * (2 / 10 ^ 13)) :
    |Real.log pr - (z : ℝ) * Real.log βr| ≤ 2 / 10 ^ 7 := by
  have hpr_pos : 0 < pr := by
    have : 0 < E * (1 - 1 / 10 ^ 8) := by positivity
    linarith
  have h1 : Real.log pr ≤ Real.log E := Real.log_le_log hpr_pos hpr_le
  have h2 : Real.log (E * (1 - 1 / 10 ^ 8)) ≤ Real.log pr :=
    Real.log_le_log (by positivity) hpr_ge
  rw [Real.log_mul hEpos.ne' (by norm_num)] at h2
  have h3 := Real.log_le_sub_one_of_pos
    (show (0 : ℝ) < (1 - 1 / 10 ^ 8)⁻¹ by norm_num)
  rw [Real.log_inv] at h3
  norm_num at h3
  have hnum : (443636 : ℝ) * (2 / 10 ^ 13) + 2 / 10 ^ 8 ≤ 2 / 10 ^ 7 := by norm_num
  rw [abs_le]
  constructor <;> linarith

lemma price_log_bound {z : ℤ} (hzlo : -443636 ≤ z) (hzhi : z ≤ 443636) :
    |Real.log ((priceOf z : ℝ) / 2 ^ 64) - (z : ℝ) * Real.log βr| ≤ 2 / 10 ^ 7 := by
  by_cases hz : 0 ≤ z
  · set t : ℕ := z.toNat with ht_def
    have htz : (t : ℤ) = z := Int.toNat_of_nonneg hz
    have ht : t ≤ 443636 := by omega
    have hprice : priceOf z = pricePos t := by simp [priceOf, hz, ht_def]
    rw [hprice]
    have hb := Erec_FP_bounds t ht
    have hb_lo : ((βlo : ℚ) : ℝ) ^ t ≤ (Erec (2 ^ 96) FP t : ℝ) := by
      have h : ((βlo ^ t : ℚ) : ℝ) ≤ ((Erec (2 ^ 96) FP t : ℚ) : ℝ) := by
        exact_mod_cast hb.1
      push_cast at h
      exact h
    have hb_hi : (Erec (2 ^ 96) FP t : ℝ) ≤ ((βhi : ℚ) : ℝ) ^ t := by
      have h : ((Erec (2 ^ 96) FP t : ℚ) : ℝ) ≤ ((βhi ^ t : ℚ) : ℝ) := by
        exact_mod_cast hb.2
      push_cast at h
      exact h
    have hEpos : (0 : ℝ) < Erec (2 ^ 96) FP t := by
      exact_mod_cast Erec_pos (S := 2 ^ 96) (by norm_num) FP FP_pos t
    have hβlo_pos : (0 : ℝ) < ((βlo : ℚ) : ℝ) := by exact_mod_cast βlo_pos
    have hlog_lo : (t : ℝ) * Real.log ((βlo : ℚ) : ℝ)
        ≤ Real.log (Erec (2 ^ 96) FP t : ℝ) := by
      have h := Real.log_le_log (pow_pos hβlo_pos t) hb_lo
      rwa [Real.log_pow] at h
    have hlog_hi : Real.log (Erec (2 ^ 96) FP t : ℝ)
        ≤ (t : ℝ) * Real.log ((βhi : ℚ) : ℝ) := by
      have h := Real.log_le_log hEpos hb_hi
      rwa [Real.log_pow] at h
    have htR : (t : ℝ) = z := by exact_mod_cast htz
    have ht443 : (t : ℝ) ≤ 443636 := by exact_mod_cast ht
    have ht0 : (0 : ℝ) ≤ t := by positivity
    apply log_price_aux (E := (Erec (2 ^ 96) FP t : ℝ)) hEpos
    · -- pricePos t / 2^64 ≤ Erec
      have h := pricePos_le t
      have h' : ((pricePos t : ℚ) : ℝ) ≤ ((EpricePos t : ℚ) : ℝ) := by
        exact_mod_cast h
      unfold EpricePos at h'
      simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] at h'
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 64)]
      linarith [h']
    · have h := pricePos_ge ht
      have h' : ((EpricePos t : ℚ) : ℝ) - 20 ≤ (pricePos t : ℝ) := by
        have hh : ((EpricePos t - 20 : ℚ) : ℝ) ≤ ((pricePos t : ℚ) : ℝ) := by
          exact_mod_cast h
        push_cast at hh
        linarith [hh]
      have hEge := EpricePos_ge t
      have hEge' : (2 : ℝ) ^ 64 ≤ ((EpricePos t : ℚ) : ℝ) := by
        have hh : (((2 : ℚ) ^ 64 : ℚ) : ℝ) ≤ ((EpricePos t : ℚ) : ℝ) := by
          exact_mod_cast hEge
        push_cast at hh
        exact hh
      unfold EpricePos at h' hEge'
      simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] at h' hEge'
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 64)]
      have hE1 : (1 : ℝ) ≤ (Erec (2 ^ 96) FP t : ℝ) := by
        have hpos : (0 : ℝ) < 2 ^ 64 := by positivity
        have : (2 : ℝ) ^ 64 * 1 ≤ 2 ^ 64 * (Erec (2 ^ 96) FP t : ℝ) := by
          linarith [hEge']
        exact le_of_mul_le_mul_left this hpos
      have h20 : (20 : ℝ) ≤ (2 ^ 64 / 10 ^ 8) * (Erec (2 ^ 96) FP t : ℝ) :=
        le_trans (by norm_num)
          (mul_le_mul_of_nonneg_left hE1 (by positivity))
      calc (Erec (2 ^ 96) FP t : ℝ) * (1 - 1 / 10 ^ 8) * 2 ^ 64
          = 2 ^ 64 * (Erec (2 ^ 96) FP t : ℝ)
              - (2 ^ 64 / 10 ^ 8) * (Erec (2 ^ 96) FP t : ℝ) := by ring
        _ ≤ 2 ^ 64 * (Erec (2 ^ 96) FP t : ℝ) - 20 := by linarith [h20]
        _ ≤ (pricePos t : ℝ) := h'
    · have hdiff := log_βr_sub_βlo
      rw [← htR]
      have h3 : (t : ℝ) * (Real.log βr - Real.log ((βlo : ℚ) : ℝ))
          ≤ 443636 * (2 / 10 ^ 13) :=
        le_trans (mul_le_mul_of_nonneg_left hdiff ht0)
          (mul_le_mul_of_nonneg_right ht443 (by norm_num))
      have h4 : (t : ℝ) * Real.log βr
          ≤ (t : ℝ) * Real.log ((βlo : ℚ) : ℝ) + 443636 * (2 / 10 ^ 13) := by
        ring_nf at h3 ⊢
        linarith [h3]
      calc (t : ℝ) * Real.log βr - 443636 * (2 / 10 ^ 13)
          ≤ ((t : ℝ) * Real.log ((βlo : ℚ) : ℝ) + 443636 * (2 / 10 ^ 13))
              - 443636 * (2 / 10 ^ 13) := sub_le_sub_right h4 _
        _ = (t : ℝ) * Real.log ((βlo : ℚ) : ℝ) := by ring
        _ ≤ Real.log (Erec (2 ^ 96) FP t : ℝ) := hlog_lo
    · have hdiff := log_βhi_sub
      have hdiff2 : Real.log ((βhi : ℚ) : ℝ) - Real.log βr ≤ 2 / 10 ^ 13 := by
        norm_num at hdiff ⊢
        linarith
      rw [← htR]
      have h3 : (t : ℝ) * (Real.log ((βhi : ℚ) : ℝ) - Real.log βr)
          ≤ 443636 * (2 / 10 ^ 13) :=
        le_trans (mul_le_mul_of_nonneg_left hdiff2 ht0)
          (mul_le_mul_of_nonneg_right ht443 (by norm_num))
      have h4 : (t : ℝ) * Real.log ((βhi : ℚ) : ℝ)
          ≤ (t : ℝ) * Real.log βr + 443636 * (2 / 10 ^ 13) := by
        ring_nf at h3 ⊢
        linarith [h3]
      exact le_trans hlog_hi h4
  · set a : ℕ := (-z).toNat with ha_def
    have haz : (a : ℤ) = -z := by omega
    have ha : a ≤ 443636 := by omega
    have hprice : priceOf z = priceNeg a := by simp [priceOf, hz, ha_def]
    rw [hprice]
    have hb := Erec_FN_inv_bounds a ha
    have hb_lo : ((βlo : ℚ) : ℝ) ^ a ≤ ((Erec (2 ^ 64) FN a : ℝ))⁻¹ := by
      have h : ((βlo ^ a : ℚ) : ℝ) ≤ (((Erec (2 ^ 64) FN a)⁻¹ : ℚ) : ℝ) := by
        exact_mod_cast hb.1
      push_cast at h
      exact h
    have hb_hi : ((Erec (2 ^ 64) FN a : ℝ))⁻¹ ≤ ((βhi : ℚ) : ℝ) ^ a := by
      have h : (((Erec (2 ^ 64) FN a)⁻¹ : ℚ) : ℝ) ≤ ((βhi ^ a : ℚ) : ℝ) := by
        exact_mod_cast hb.2
      push_cast at h
      exact h
    have hEpos : (0 : ℝ) < Erec (2 ^ 64) FN a := by
      exact_mod_cast Erec_pos (S := 2 ^ 64) (by norm_num) FN FN_pos a
    have hβlo_pos : (0 : ℝ) < ((βlo : ℚ) : ℝ) := by exact_mod_cast βlo_pos
    have hβhi_pos : (0 : ℝ) < ((βhi : ℚ) : ℝ) := by exact_mod_cast βhi_pos
    have hlog1 : (a : ℝ) * Real.log ((βlo : ℚ) : ℝ)
        ≤ -Real.log (Erec (2 ^ 64) FN a : ℝ) := by
      have h := Real.log_le_log (pow_pos hβlo_pos a) hb_lo
      rw [Real.log_pow, Real.log_inv] at h
      exact h
    have hlog2 : -Real.log (Erec (2 ^ 64) FN a : ℝ)
        ≤ (a : ℝ) * Real.log ((βhi : ℚ) : ℝ) := by
      have h := Real.log_le_log (inv_pos.mpr hEpos) hb_hi
      rw [Real.log_pow, Real.log_inv] at h
      exact h
    have haR : (a : ℝ) = -(z : ℝ) := by
      have : ((a : ℤ) : ℝ) = ((-z : ℤ) : ℝ) := by exact_mod_cast haz
      push_cast at this
      linarith [this]
    have ha443 : (a : ℝ) ≤ 443636 := by exact_mod_cast ha
    have ha0 : (0 : ℝ) ≤ a := by positivity
    apply log_price_aux (E := (Erec (2 ^ 64) FN a : ℝ)) hEpos
    · have h := priceNeg_le a
      have h' : ((priceNeg a : ℚ) : ℝ) ≤ ((EpriceNeg a : ℚ) : ℝ) := by
        exact_mod_cast h
      unfold EpriceNeg at h'
      simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] at h'
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 64)]
      linarith [h']
    · have h := priceNeg_ge a
      have h' : ((EpriceNeg a : ℚ) : ℝ) - 20 ≤ (priceNeg a : ℝ) := by
        have hh : ((EpriceNeg a - 20 : ℚ) : ℝ) ≤ ((priceNeg a : ℚ) : ℝ) := by
          exact_mod_cast h
        push_cast at hh
        linarith [hh]
      have hEge := EpriceNeg_ge ha
      have hEge' : (4000000000 : ℝ) ≤ ((EpriceNeg a : ℚ) : ℝ) := by
        have hh : (((4000000000 : ℚ) : ℚ) : ℝ) ≤ ((EpriceNeg a : ℚ) : ℝ) := by
          exact_mod_cast hEge
        push_cast at hh
        exact hh
      unfold EpriceNeg at h' hEge'
      simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] at h' hEge'
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 64)]
      have h20 : (20 : ℝ) ≤ (2 ^ 64 / 10 ^ 8) * (Erec (2 ^ 64) FN a : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 8)]
        exact le_trans (by norm_num) hEge'
      calc (Erec (2 ^ 64) FN a : ℝ) * (1 - 1 / 10 ^ 8) * 2 ^ 64
          = 2 ^ 64 * (Erec (2 ^ 64) FN a : ℝ)
              - (2 ^ 64 / 10 ^ 8) * (Erec (2 ^ 64) FN a : ℝ) := by ring
        _ ≤ 2 ^ 64 * (Erec (2 ^ 64) FN a : ℝ) - 20 := by linarith [h20]
        _ ≤ (priceNeg a : ℝ) := h'
    · have hdiff := log_βhi_sub
      have hdiff2 : Real.log ((βhi : ℚ) : ℝ) - Real.log βr ≤ 2 / 10 ^ 13 := by
        norm_num at hdiff ⊢
        linarith
      have h3 : (a : ℝ) * (Real.log ((βhi : ℚ) : ℝ) - Real.log βr)
          ≤ 443636 * (2 / 10 ^ 13) :=
        le_trans (mul_le_mul_of_nonneg_left hdiff2 ha0)
          (mul_le_mul_of_nonneg_right ha443 (by norm_num))
      have h4 : (a : ℝ) * Real.log ((βhi : ℚ) : ℝ)
          ≤ (a : ℝ) * Real.log βr + 443636 * (2 / 10 ^ 13) := by
        ring_nf at h3 ⊢
        linarith [h3]
      have hzR : (z : ℝ) = -(a : ℝ) := by linarith [haR]
      rw [hzR]
      calc -(a : ℝ) * Real.log βr - 443636 * (2 / 10 ^ 13)
          = -((a : ℝ) * Real.log βr + 443636 * (2 / 10 ^ 13)) := by ring
        _ ≤ -(-Real.log (Erec (2 ^ 64) FN a : ℝ)) :=
            neg_le_neg (le_trans hlog2 h4)
        _ = Real.log (Erec (2 ^ 64) FN a : ℝ) := by ring
    · have hdiff := log_βr_sub_βlo
      have h3 : (a : ℝ) * (Real.log βr - Real.log ((βlo : ℚ) : ℝ))
          ≤ 443636 * (2 / 10 ^ 13) :=
        le_trans (mul_le_mul_of_nonneg_left hdiff ha0)
          (mul_le_mul_of_nonneg_right ha443 (by norm_num))
      have h4 : (a : ℝ) * Real.log βr
          ≤ (a : ℝ) * Real.log ((βlo : ℚ) : ℝ) + 443636 * (2 / 10 ^ 13) := by
        ring_nf at h3 ⊢
        linarith [h3]
      have hzR : (z : ℝ) = -(a : ℝ) := by linarith [haR]
      rw [hzR]
      calc Real.log (Erec (2 ^ 64) FN a : ℝ)
          ≤ -((a : ℝ) * Real.log ((βlo : ℚ) : ℝ)) := by linarith [hlog1]
        _ ≤ -((a : ℝ) * Real.log βr - 443636 * (2 / 10 ^ 13)) :=
            neg_le_neg (by linarith [h4])
        _ = -(a : ℝ) * Real.log βr + 443636 * (2 / 10 ^ 13) := by ring


/-- Invariant of the 14-step log2 loop: after `k` steps, `frac / 2^64` is the
extracted fraction bits and `r / 2^63` the remaining mantissa, with
`log μ ≈ (frac / 2^64) * log 2 + log (r / 2^63) / 2^k`. -/
def LoopInv (μ : ℝ) (s : I128 × U32 × I128 × U128) : Prop :=
  ∃ k : ℕ, k ≤ 14 ∧ s.2.1.val = k ∧ s.1.val = 2 ^ (63 - k) ∧
    0 ≤ s.2.2.1.val ∧ s.2.2.1.val + 2 ^ (64 - k) ≤ 2 ^ 64 ∧ s.2.2.1.val % 2 ^ 50 = 0 ∧
    2 ^ 63 ≤ s.2.2.2.val ∧ s.2.2.2.val < 2 ^ 64 ∧
    (s.2.2.1.val : ℝ) / 2 ^ 64 * Real.log 2
        + Real.log ((s.2.2.2.val : ℝ) / 2 ^ 63) / 2 ^ k ≤ Real.log μ ∧
    Real.log μ ≤ (s.2.2.1.val : ℝ) / 2 ^ 64 * Real.log 2
        + Real.log ((s.2.2.2.val : ℝ) / 2 ^ 63) / 2 ^ k + (k + 1 : ℝ) / 2 ^ 62

def LoopPost (μ : ℝ) (frac : I128) : Prop :=
  0 ≤ frac.val ∧ frac.val < 2 ^ 64 ∧ frac.val % 2 ^ 50 = 0 ∧
    (frac.val : ℝ) / 2 ^ 64 * Real.log 2 ≤ Real.log μ ∧
    Real.log μ ≤ (frac.val : ℝ) / 2 ^ 64 * Real.log 2
      + Real.log 2 / 16384 + 1 / 2 ^ 58


lemma cast_div_gt_real {S : ℕ} (hS : 0 < S) (x : ℕ) :
    (x : ℝ) / S - 1 < ((x / S : ℕ) : ℝ) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have h2 : (S : ℝ) * ((x / S : ℕ) : ℝ) + ((x % S : ℕ) : ℝ) = x := by
    exact_mod_cast Nat.div_add_mod x S
  have hm : ((x % S : ℕ) : ℝ) < S := by exact_mod_cast Nat.mod_lt x hS
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hS']
  nlinarith

lemma loop_body_spec {μ : ℝ} (s : I128 × U32 × I128 × U128)
    (hinv : LoopInv μ s) :
    math.tick_math.tick_index_from_sqrt_price_loop.body s.1 s.2.1 s.2.2.1 s.2.2.2
      ⦃ r => match r with
        | .done y => LoopPost μ y
        | .cont s' => LoopInv μ s' ∧ 14 - s'.2.1.val < 14 - s.2.1.val ⦄ := by
  obtain ⟨k, hk14, hprec, hbit, hfrac0, hfrac64, hfracmod, hr63, hr64,
    hloglo, hloghi⟩ := hinv
  have hstep_hcast : ∀ x : U128, x.val ≤ 1 →
      lift (UScalar.hcast .I128 x) ⦃ y => y.val = x.val ∧ y.val ≤ 1 ⦄ := by
    intro x hx
    refine Aeneas.Std.WP.spec_mono (UScalar.hcast_inBounds_spec .I128 x ?_) ?_
    · simp only [IScalar.max, IScalarTy.numBits]
      omega
    · intro y hy
      exact ⟨hy, by omega⟩
  have hbit_le : s.1.val ≤ 2 ^ 63 := by
    rw [hbit]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hbit_pos : 0 < s.1.val := by
    rw [hbit]
    positivity
  unfold math.tick_math.tick_index_from_sqrt_price_loop.body
  simp only [math.tick_math.BIT_PRECISION]
  step*
  · -- I128.min ≤ bit * more
    simp only [I128.min, IScalar.min, IScalarTy.numBits]
    have hi1_le : i1.val ≤ 1 := by
      rw [i1_post]
      have hr1_lt : r1.val < 2 ^ 128 := by
        rw [r1_post]
        calc s.2.2.2.val * s.2.2.2.val < 2 ^ 64 * 2 ^ 64 :=
              Nat.mul_lt_mul'' hr64 hr64
          _ = 2 ^ 128 := by ring
      have hmore_le : is_r_more_than_two.val ≤ 1 := by
        rw [is_r_more_than_two_post, Nat.shiftRight_eq_div_pow,
          Nat.div_le_iff_le_mul_add_pred (by positivity)]
        have hpow : (2 : ℕ) ^ 128 = 2 * 2 ^ 127 := by ring
        omega
      exact_mod_cast hmore_le
    have h1 : 0 ≤ s.1.val * i1.val :=
      mul_nonneg hbit_pos.le (by omega)
    scalar_tac
  · -- bit * more ≤ I128.max
    simp only [I128.max, IScalar.max, IScalarTy.numBits]
    have hi1_le : i1.val ≤ 1 := by
      rw [i1_post]
      have hr1_lt : r1.val < 2 ^ 128 := by
        rw [r1_post]
        calc s.2.2.2.val * s.2.2.2.val < 2 ^ 64 * 2 ^ 64 :=
              Nat.mul_lt_mul'' hr64 hr64
          _ = 2 ^ 128 := by ring
      have hmore_le : is_r_more_than_two.val ≤ 1 := by
        rw [is_r_more_than_two_post, Nat.shiftRight_eq_div_pow,
          Nat.div_le_iff_le_mul_add_pred (by positivity)]
        have hpow : (2 : ℕ) ^ 128 = 2 * 2 ^ 127 := by ring
        omega
      exact_mod_cast hmore_le
    have h1 : s.1.val * i1.val ≤ 2 ^ 63 * 1 :=
      mul_le_mul hbit_le hi1_le (by omega) (by positivity)
    scalar_tac
  · -- frac + bit * more ≤ I128.max
    simp only [I128.max, IScalar.max, IScalarTy.numBits]
    have hi1_le : i1.val ≤ 1 := by
      rw [i1_post]
      have hr1_lt : r1.val < 2 ^ 128 := by
        rw [r1_post]
        calc s.2.2.2.val * s.2.2.2.val < 2 ^ 64 * 2 ^ 64 :=
              Nat.mul_lt_mul'' hr64 hr64
          _ = 2 ^ 128 := by ring
      have hmore_le : is_r_more_than_two.val ≤ 1 := by
        rw [is_r_more_than_two_post, Nat.shiftRight_eq_div_pow,
          Nat.div_le_iff_le_mul_add_pred (by positivity)]
        have hpow : (2 : ℕ) ^ 128 = 2 * 2 ^ 127 := by ring
        omega
      exact_mod_cast hmore_le
    have h1 : i2.val ≤ 2 ^ 63 := by
      rw [i2_post]
      calc s.1.val * i1.val ≤ 2 ^ 63 * 1 :=
            mul_le_mul hbit_le hi1_le (by omega) (by positivity)
        _ = 2 ^ 63 := by ring
    have hfrac_le : s.2.2.1.val ≤ 2 ^ 64 := by
      have hpos : (0 : ℤ) < 2 ^ (64 - k) := by positivity
      omega
    exact le_trans (add_le_add hfrac_le h1) (by simp only [I128.numBits, IScalarTy.numBits]; norm_num)
  · -- continuing: invariant for k + 1
    rename_i hprec_lt
    have hk13 : k < 14 := by
      have : s.2.1.val < 14 := by scalar_tac
      omega
    -- the extracted bit
    set more : ℕ := is_r_more_than_two.val with hmore_def
    have hr1_lt : r1.val < 2 ^ 128 := by
      rw [r1_post]
      calc s.2.2.2.val * s.2.2.2.val < 2 ^ 64 * 2 ^ 64 :=
            Nat.mul_lt_mul'' hr64 hr64
        _ = 2 ^ 128 := by ring
    have hmore_eq : more = r1.val / 2 ^ 127 := by
      rw [is_r_more_than_two_post, Nat.shiftRight_eq_div_pow]
    have hmore_le : more ≤ 1 := by
      rw [hmore_eq]
      rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
      omega
    have hr2_eq : r2.val = s.2.2.2.val ^ 2 / 2 ^ (63 + more) := by
      rw [r2_post, Nat.shiftRight_eq_div_pow, i_post, r1_post]
      ring_nf
    have hr1_ge_or_lt : (more = 0 ∧ r1.val < 2 ^ 127)
        ∨ (more = 1 ∧ 2 ^ 127 ≤ r1.val) := by
      by_cases hm : more = 0
      · left
        refine ⟨hm, ?_⟩
        rw [hmore_eq] at hm
        exact Nat.div_eq_zero_iff.mp hm |>.resolve_left (by positivity)
      · right
        have hm1 : more = 1 := by omega
        refine ⟨hm1, ?_⟩
        rw [hmore_eq] at hm1
        by_contra hlt
        push_neg at hlt
        have h0 : r1.val / 2 ^ 127 = 0 := Nat.div_eq_of_lt hlt
        omega
    have hr2_bounds : 2 ^ 63 ≤ r2.val ∧ r2.val < 2 ^ 64 := by
      rw [hr2_eq]
      have hr2sq : s.2.2.2.val ^ 2 = r1.val := by rw [r1_post]; ring
      cases hr1_ge_or_lt with
      | inl h =>
        rw [h.1]
        constructor
        · rw [Nat.le_div_iff_mul_le (by positivity)]
          have hge : (2 ^ 63) ^ 2 ≤ s.2.2.2.val ^ 2 :=
            Nat.pow_le_pow_left hr63 2
          omega
        · rw [Nat.div_lt_iff_lt_mul (by positivity)]
          omega
      | inr h =>
        rw [h.1]
        constructor
        · rw [Nat.le_div_iff_mul_le (by positivity)]
          omega
        · rw [Nat.div_lt_iff_lt_mul (by positivity)]
          omega
    have hfrac'_eq : log2p_fraction_x641.val
        = s.2.2.1.val + 2 ^ (63 - k) * more := by
      rw [log2p_fraction_x641_post, i2_post, i1_post, hbit]
    have hbit1_eq : bit1.val = 2 ^ (63 - (k + 1)) := by
      rw [bit1_post, hbit]
      have h1 : (2 : ℤ) ^ (63 - k) >>> 1 = 2 ^ (62 - k) := by
        rw [show (2 : ℤ) ^ (63 - k) = 2 ^ (62 - k) * 2 by
          rw [← pow_succ]
          congr 1
          omega]
        rw [Int.shiftRight_eq_div_pow]
        norm_num
      rw [h1]
      congr 1
      omega
    have hprec1_eq : precision1.val = k + 1 := by
      rw [precision1_post, hprec]
    -- real-number step
    set x : ℝ := (s.2.2.2.val : ℝ) / 2 ^ 63 with hx_def
    set x' : ℝ := (r2.val : ℝ) / 2 ^ 63 with hx'_def
    have hx1 : 1 ≤ x := by
      rw [hx_def, le_div_iff₀ (by positivity)]
      have : ((2 ^ 63 : ℕ) : ℝ) ≤ (s.2.2.2.val : ℝ) := by exact_mod_cast hr63
      push_cast at this
      linarith [this]
    have hx2 : x < 2 := by
      rw [hx_def, div_lt_iff₀ (by positivity)]
      have : (s.2.2.2.val : ℝ) < ((2 ^ 64 : ℕ) : ℝ) := by exact_mod_cast hr64
      push_cast at this
      linarith [this]
    have hx'1 : 1 ≤ x' := by
      rw [hx'_def, le_div_iff₀ (by positivity)]
      have : ((2 ^ 63 : ℕ) : ℝ) ≤ (r2.val : ℝ) := by exact_mod_cast hr2_bounds.1
      push_cast at this
      linarith [this]
    have hx'2 : x' < 2 := by
      rw [hx'_def, div_lt_iff₀ (by positivity)]
      have : (r2.val : ℝ) < ((2 ^ 64 : ℕ) : ℝ) := by exact_mod_cast hr2_bounds.2
      push_cast at this
      linarith [this]
    have hx2ge : (1 : ℝ) ≤ x ^ 2 / 2 ^ more := by
      cases hr1_ge_or_lt with
      | inl h =>
        rw [h.1]
        simp only [pow_zero, div_one]
        nlinarith [hx1]
      | inr h =>
        rw [h.1]
        have hr1ge : (2 : ℝ) ^ 127 ≤ (s.2.2.2.val : ℝ) ^ 2 := by
          have hh : ((2 ^ 127 : ℕ) : ℝ) ≤ (r1.val : ℝ) := by exact_mod_cast h.2
          rw [r1_post] at hh
          push_cast at hh
          nlinarith [hh]
        rw [hx_def]
        rw [le_div_iff₀ (by positivity)]
        rw [div_pow]
        rw [le_div_iff₀ (by positivity)]
        nlinarith [hr1ge]
    have hx'_le : x' ≤ x ^ 2 / 2 ^ more := by
      have hcast : (r2.val : ℝ) ≤ (s.2.2.2.val : ℝ) ^ 2 / 2 ^ (63 + more) := by
        rw [hr2_eq]
        have h := Nat.cast_div_le (α := ℝ) (m := s.2.2.2.val ^ 2)
          (n := 2 ^ (63 + more))
        push_cast at h
        exact h
      rw [hx'_def, hx_def, div_pow]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 63)]
      calc (r2.val : ℝ) ≤ (s.2.2.2.val : ℝ) ^ 2 / 2 ^ (63 + more) := hcast
        _ = (s.2.2.2.val : ℝ) ^ 2 / (2 ^ 63) ^ 2 / 2 ^ more * 2 ^ 63 := by
            rw [pow_add]
            field_simp <;> ring
    have hx'_ge : (x ^ 2 / 2 ^ more) * (1 - 1 / 2 ^ 63) ≤ x' := by
      have hcast : (s.2.2.2.val : ℝ) ^ 2 / 2 ^ (63 + more) - 1 < (r2.val : ℝ) := by
        rw [hr2_eq]
        have h := cast_div_gt_real (S := 2 ^ (63 + more)) (by positivity)
          (s.2.2.2.val ^ 2)
        push_cast at h
        exact h
      have hstep : x ^ 2 / 2 ^ more - 1 / 2 ^ 63 ≤ x' := by
        rw [hx'_def, hx_def, div_pow]
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 63)]
        have heq : ((s.2.2.2.val : ℝ) ^ 2 / (2 ^ 63) ^ 2 / 2 ^ more
            - 1 / 2 ^ 63) * 2 ^ 63
            = (s.2.2.2.val : ℝ) ^ 2 / 2 ^ (63 + more) - 1 := by
          rw [pow_add]
          field_simp <;> ring
        rw [heq]
        exact hcast.le
      nlinarith [hstep, hx2ge]
    have hlogx'_le : Real.log x' ≤ 2 * Real.log x - more * Real.log 2 := by
      have hx_pos : (0 : ℝ) < x := by linarith [hx1]
      have h := Real.log_le_log (by linarith [hx'1] : (0 : ℝ) < x') hx'_le
      rw [Real.log_div (pow_ne_zero 2 hx_pos.ne') (by positivity), Real.log_pow,
        Real.log_pow] at h
      push_cast at h
      linarith [h]
    have hlogx'_ge : 2 * Real.log x - more * Real.log 2 - 1 / 2 ^ 62
        ≤ Real.log x' := by
      have hpos : (0 : ℝ) < (x ^ 2 / 2 ^ more) * (1 - 1 / 2 ^ 63) := by
        positivity
      have h := Real.log_le_log hpos hx'_ge
      have hx_pos : (0 : ℝ) < x := by linarith [hx1]
      rw [Real.log_mul (by positivity) (by norm_num),
        Real.log_div (pow_ne_zero 2 hx_pos.ne') (by positivity), Real.log_pow,
        Real.log_pow] at h
      have hsmall : -1 / 2 ^ 62 ≤ Real.log (1 - 1 / 2 ^ 63 : ℝ) := by
        have hh := Real.log_le_sub_one_of_pos
          (show (0 : ℝ) < (1 - 1 / 2 ^ 63)⁻¹ by norm_num)
        rw [Real.log_inv] at hh
        norm_num at hh ⊢
        linarith [hh]
      push_cast at h
      linarith [h, hsmall]
    have hφ' : (log2p_fraction_x641.val : ℝ) / 2 ^ 64
        = (s.2.2.1.val : ℝ) / 2 ^ 64 + more / 2 ^ (k + 1) := by
      rw [hfrac'_eq]
      push_cast
      have hpow : (2 : ℝ) ^ (63 - k) * 2 ^ (k + 1) = 2 ^ 64 := by
        rw [← pow_add]
        congr 1
        omega
      field_simp
      nlinarith [hpow]
    refine ⟨⟨k + 1, by omega, hprec1_eq, hbit1_eq, ?_, ?_, ?_,
      hr2_bounds.1, hr2_bounds.2, ?_, ?_⟩, by omega⟩
    · rw [hfrac'_eq]
      positivity
    · rw [hfrac'_eq]
      have hpow : (2 : ℤ) ^ (64 - (k + 1)) = 2 ^ (63 - k) := by
        congr 1
        omega
      rw [hpow]
      have hpow2 : (2 : ℤ) ^ (64 - k) = 2 * 2 ^ (63 - k) := by
        rw [show (64 - k) = (63 - k) + 1 by omega, pow_succ]
        ring
      have hmore1 : (more : ℤ) ≤ 1 := by exact_mod_cast hmore_le
      have hbitpos : (0 : ℤ) < 2 ^ (63 - k) := by positivity
      rw [hpow2] at hfrac64
      have h2 : (2 : ℤ) ^ (63 - k) * more ≤ 2 ^ (63 - k) :=
        mul_le_of_le_one_right hbitpos.le hmore1
      omega
    · rw [hfrac'_eq]
      have h1 : (2 : ℤ) ^ (63 - k) % 2 ^ 50 = 0 := by
        apply Int.emod_eq_zero_of_dvd
        use 2 ^ (13 - k)
        rw [← pow_add]
        congr 1
        omega
      rw [Int.add_emod, hfracmod, Int.mul_emod, h1]
      simp only [zero_mul, Int.zero_emod, zero_add]
    · -- lower log bound
      have h2k : (0 : ℝ) < 2 ^ (k + 1) := by positivity
      rw [hφ']
      have heq : ((s.2.2.1.val : ℝ) / 2 ^ 64 + more / 2 ^ (k + 1))
            * Real.log 2 + Real.log x' / 2 ^ (k + 1)
          = (s.2.2.1.val : ℝ) / 2 ^ 64 * Real.log 2
            + (more * Real.log 2 + Real.log x') / 2 ^ (k + 1) := by
        field_simp <;> ring
      rw [heq]
      have h3 : (more * Real.log 2 + Real.log x') / 2 ^ (k + 1)
          ≤ Real.log x / 2 ^ k := by
        rw [div_le_iff₀ h2k]
        have h4 : Real.log x / 2 ^ k * 2 ^ (k + 1) = 2 * Real.log x := by
          rw [pow_succ]
          field_simp <;> ring
        rw [h4]
        linarith [hlogx'_le]
      linarith [hloglo, h3]
    · -- upper log bound
      have h2k : (0 : ℝ) < 2 ^ (k + 1) := by positivity
      rw [hφ']
      have heq : ((s.2.2.1.val : ℝ) / 2 ^ 64 + more / 2 ^ (k + 1))
            * Real.log 2 + Real.log x' / 2 ^ (k + 1)
            + ((k + 1 : ℕ) + 1 : ℝ) / 2 ^ 62
          = (s.2.2.1.val : ℝ) / 2 ^ 64 * Real.log 2
            + (more * Real.log 2 + Real.log x') / 2 ^ (k + 1)
            + ((k : ℝ) + 1) / 2 ^ 62 + 1 / 2 ^ 62 := by
        push_cast
        field_simp <;> ring
      rw [heq]
      have h3 : Real.log x / 2 ^ k
          ≤ (more * Real.log 2 + Real.log x') / 2 ^ (k + 1) + 1 / 2 ^ 62 := by
        have h5 : (2 * Real.log x - 1 / 2 ^ 62) / 2 ^ (k + 1)
            ≤ (more * Real.log 2 + Real.log x') / 2 ^ (k + 1) :=
          div_le_div_of_nonneg_right (by linarith [hlogx'_ge]) h2k.le
        have h6 : (2 * Real.log x - 1 / 2 ^ 62) / 2 ^ (k + 1)
            = Real.log x / 2 ^ k - (1 / 2 ^ 62) / 2 ^ (k + 1) := by
          rw [pow_succ]
          field_simp <;> ring
        have h7 : (1 / 2 ^ 62 : ℝ) / 2 ^ (k + 1) ≤ 1 / 2 ^ 62 :=
          div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
        linarith [h5, h6, h7]
      linarith [hloghi, h3]
  · -- done: k = 14
    rename_i hprec_not_lt
    have hk : k = 14 := by
      have : ¬ s.2.1.val < 14 := by scalar_tac
      omega
    subst hk
    refine ⟨hfrac0, by omega, hfracmod, ?_, ?_⟩
    · have hx1 : (1 : ℝ) ≤ (s.2.2.2.val : ℝ) / 2 ^ 63 := by
        rw [le_div_iff₀ (by positivity)]
        have : ((2 ^ 63 : ℕ) : ℝ) ≤ (s.2.2.2.val : ℝ) := by exact_mod_cast hr63
        push_cast at this
        linarith [this]
      have hlog_nonneg : 0 ≤ Real.log ((s.2.2.2.val : ℝ) / 2 ^ 63) :=
        Real.log_nonneg hx1
      have : (0 : ℝ) ≤ Real.log ((s.2.2.2.val : ℝ) / 2 ^ 63) / 2 ^ 14 := by
        positivity
      linarith [hloglo, this]
    · have hx2 : (s.2.2.2.val : ℝ) / 2 ^ 63 < 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have : (s.2.2.2.val : ℝ) < ((2 ^ 64 : ℕ) : ℝ) := by exact_mod_cast hr64
        push_cast at this
        linarith [this]
      have hxpos : (0 : ℝ) < (s.2.2.2.val : ℝ) / 2 ^ 63 := by positivity
      have hlog_lt : Real.log ((s.2.2.2.val : ℝ) / 2 ^ 63) < Real.log 2 :=
        Real.log_lt_log hxpos hx2
      have h1 : Real.log ((s.2.2.2.val : ℝ) / 2 ^ 63) / 2 ^ 14
          ≤ Real.log 2 / 16384 := by
        have h16384 : (16384 : ℝ) = 2 ^ 14 := by norm_num
        rw [h16384]
        exact div_le_div_of_nonneg_right hlog_lt.le (by positivity)
      have hnum : ((14 : ℝ) + 1) / 2 ^ 62 ≤ 1 / 2 ^ 58 := by norm_num
      linarith [hloghi, h1, hnum]


lemma logβ_ge : (49997 : ℝ) / 10 ^ 9 ≤ Real.log βr :=
  le_trans (by norm_num) logβ_bounds.1

lemma logβ_le : Real.log βr ≤ 5 / 10 ^ 5 :=
  le_trans logβ_bounds.2 (by norm_num)

lemma C_logβ :
    |(59543866431248 / 2 ^ 32 : ℝ) * Real.log βr - Real.log 2| ≤ 1 / 10 ^ 9 := by
  have hClo : (0.6931471808 : ℝ) - 1 / 10 ^ 9
      ≤ (59543866431248 / 2 ^ 32) * (49997500166 / 10 ^ 15) := by norm_num
  have hChi : (59543866431248 / 2 ^ 32) * (49997500167 / 10 ^ 15)
      ≤ (0.6931471803 : ℝ) + 1 / 10 ^ 9 := by norm_num
  have hCpos : (0 : ℝ) ≤ 59543866431248 / 2 ^ 32 := by norm_num
  have h1 := mul_le_mul_of_nonneg_left logβ_bounds.1 hCpos
  have h2 := mul_le_mul_of_nonneg_left logβ_bounds.2 hCpos
  rw [abs_le]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, h1, h2, hClo, hChi]

lemma priceOf_neg_max : priceOf (-443636) = 4295048016 := by decide
lemma priceOf_pos_max : priceOf 443636 = 79226673515401279992447579055 := by decide

lemma priceOf_pos {z : ℤ} (hzlo : -443636 ≤ z) (hzhi : z ≤ 443636) :
    0 < priceOf z := by
  by_cases hz : z = -443636
  · rw [hz, priceOf_neg_max]
    norm_num
  · have h := priceOf_strict (z := -443636) (w := z) le_rfl (by omega) hzhi
    rw [priceOf_neg_max] at h
    omega

lemma loop_spec {μ : ℝ} {r0 : U128} (hr63 : 2 ^ 63 ≤ r0.val)
    (hr64 : r0.val < 2 ^ 64)
    (hloglo : Real.log ((r0.val : ℝ) / 2 ^ 63) ≤ Real.log μ)
    (hloghi : Real.log μ ≤ Real.log ((r0.val : ℝ) / 2 ^ 63) + 1 / 2 ^ 62) :
    math.tick_math.tick_index_from_sqrt_price_loop
        9223372036854775808#i128 0#u32 0#i128 r0
      ⦃ frac => LoopPost μ frac ⦄ := by
  unfold math.tick_math.tick_index_from_sqrt_price_loop
  refine loop.spec_decr_nat (fun s => 14 - s.2.1.val) (LoopInv μ)
    (LoopPost μ) _ _ ?_ ?_
  · intro s hinv
    obtain ⟨bit, prec, frac, r⟩ := s
    dsimp only
    refine Aeneas.Std.WP.spec_mono (loop_body_spec (bit, prec, frac, r) hinv) ?_
    intro r' hr'
    cases r' with
    | done y => exact hr'
    | cont s' => exact hr'
  · refine ⟨0, by norm_num, rfl, ?_, ?_, ?_, ?_, hr63, hr64, ?_, ?_⟩
    · show (9223372036854775808#i128).val = 2 ^ (63 - 0)
      decide
    · show 0 ≤ (0#i128).val
      decide
    · show (0#i128).val + 2 ^ (64 - 0) ≤ 2 ^ 64
      decide
    · show (0#i128).val % 2 ^ 50 = 0
      decide
    · simpa using hloglo
    · simpa using hloghi

lemma r0_shr {P m r : ℕ} (hm : 64 ≤ m) (hPlo : 2 ^ m ≤ P)
    (hPhi : P < 2 ^ (m + 1)) (hr : r = P >>> (m - 63)) :
    2 ^ 63 ≤ r ∧ r < 2 ^ 64 ∧
      Real.log ((r : ℝ) / 2 ^ 63) ≤ Real.log ((P : ℝ) / 2 ^ m) ∧
      Real.log ((P : ℝ) / 2 ^ m) ≤ Real.log ((r : ℝ) / 2 ^ 63) + 1 / 2 ^ 62 := by
  rw [hr, Nat.shiftRight_eq_div_pow]
  have hpow1 : (2 : ℕ) ^ m = 2 ^ (m - 63) * 2 ^ 63 := by
    rw [← pow_add]
    congr 1
    omega
  have hpow2 : (2 : ℕ) ^ (m + 1) = 2 ^ (m - 63) * 2 ^ 64 := by
    rw [← pow_add]
    congr 1
    omega
  have hr63 : 2 ^ 63 ≤ P / 2 ^ (m - 63) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    omega
  have hr64 : P / 2 ^ (m - 63) < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    omega
  refine ⟨hr63, hr64, ?_, ?_⟩
  · apply Real.log_le_log (by positivity)
    have hcast : ((P / 2 ^ (m - 63) : ℕ) : ℝ) ≤ (P : ℝ) / 2 ^ (m - 63) := by
      have h := Nat.cast_div_le (α := ℝ) (m := P) (n := 2 ^ (m - 63))
      push_cast at h
      exact h
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 63)]
    calc ((P / 2 ^ (m - 63) : ℕ) : ℝ) ≤ (P : ℝ) / 2 ^ (m - 63) := hcast
      _ = (P : ℝ) / 2 ^ m * 2 ^ 63 := by
          rw [show m = (m - 63) + 63 by omega, pow_add]
          field_simp <;> ring_nf <;> congr 2 <;> omega
  · have hx1 : (1 : ℝ) ≤ ((P / 2 ^ (m - 63) : ℕ) : ℝ) / 2 ^ 63 := by
      rw [le_div_iff₀ (by positivity)]
      have : ((2 ^ 63 : ℕ) : ℝ) ≤ ((P / 2 ^ (m - 63) : ℕ) : ℝ) := by
        exact_mod_cast hr63
      push_cast at this
      linarith [this]
    have hμ_lt : (P : ℝ) / 2 ^ m
        < ((P / 2 ^ (m - 63) : ℕ) : ℝ) / 2 ^ 63 + 1 / 2 ^ 63 := by
      have hcast := cast_div_gt_real (S := 2 ^ (m - 63)) (by positivity) P
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ m)]
      have heq : (((P / 2 ^ (m - 63) : ℕ) : ℝ) / 2 ^ 63 + 1 / 2 ^ 63) * 2 ^ m
          = (((P / 2 ^ (m - 63) : ℕ) : ℝ) + 1) * 2 ^ (m - 63) := by
        rw [show m = (m - 63) + 63 by omega, pow_add]
        field_simp <;> ring_nf <;> congr 2 <;> omega
      rw [heq]
      have hS : (0 : ℝ) < 2 ^ (m - 63) := by positivity
      have h2 : (P : ℝ) / 2 ^ (m - 63) - 1
          < ((P / 2 ^ (m - 63) : ℕ) : ℝ) := by
        push_cast at hcast
        exact hcast
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hS] at h2
      nlinarith [h2, hS]
    have hlogμ : Real.log ((P : ℝ) / 2 ^ m)
        ≤ Real.log (((P / 2 ^ (m - 63) : ℕ) : ℝ) / 2 ^ 63 + 1 / 2 ^ 63) :=
      Real.log_le_log (div_pos (by
        have hPpos : 0 < P :=
          lt_of_lt_of_le (pow_pos (show (0 : ℕ) < 2 by norm_num) m) hPlo
        exact_mod_cast hPpos) (by positivity)) hμ_lt.le
    have hdiff : Real.log (((P / 2 ^ (m - 63) : ℕ) : ℝ) / 2 ^ 63 + 1 / 2 ^ 63)
        - Real.log (((P / 2 ^ (m - 63) : ℕ) : ℝ) / 2 ^ 63) ≤ 1 / 2 ^ 63 := by
      set x : ℝ := ((P / 2 ^ (m - 63) : ℕ) : ℝ) / 2 ^ 63 with hx_def
      have hxpos : (0 : ℝ) < x := by linarith [hx1]
      have h1 : Real.log (x + 1 / 2 ^ 63) - Real.log x
          = Real.log ((x + 1 / 2 ^ 63) / x) := by
        rw [Real.log_div (by positivity) hxpos.ne']
      have h2 := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < (x + 1 / 2 ^ 63) / x by positivity)
      rw [h1]
      have h3 : (x + 1 / 2 ^ 63) / x - 1 ≤ 1 / 2 ^ 63 := by
        have heq : (x + 1 / 2 ^ 63) / x - 1 = (1 / 2 ^ 63) / x := by
          field_simp
          ring
        rw [heq]
        exact div_le_self (by positivity) hx1
      linarith [h2, h3]
    norm_num at hdiff ⊢
    linarith [hlogμ, hdiff]

lemma r0_shl {P m r : ℕ} (hm : m < 64) (hPlo : 2 ^ m ≤ P)
    (hPhi : P < 2 ^ (m + 1)) (hr : r = (P <<< (63 - m)) % 2 ^ 128) :
    2 ^ 63 ≤ r ∧ r < 2 ^ 64 ∧
      Real.log ((r : ℝ) / 2 ^ 63) ≤ Real.log ((P : ℝ) / 2 ^ m) ∧
      Real.log ((P : ℝ) / 2 ^ m) ≤ Real.log ((r : ℝ) / 2 ^ 63) + 1 / 2 ^ 62 := by
  have hr_eq : r = P * 2 ^ (63 - m) := by
    rw [hr, Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    calc P * 2 ^ (63 - m) < 2 ^ (m + 1) * 2 ^ (63 - m) :=
          Nat.mul_lt_mul_of_pos_right hPhi (by positivity)
      _ = 2 ^ 64 := by
          rw [← pow_add]
          congr 1
          omega
      _ < 2 ^ 128 := by norm_num
  have hr63 : 2 ^ 63 ≤ r := by
    rw [hr_eq]
    calc (2 : ℕ) ^ 63 = 2 ^ m * 2 ^ (63 - m) := by
          rw [← pow_add]
          congr 1
          omega
      _ ≤ P * 2 ^ (63 - m) :=
          Nat.mul_le_mul_right _ hPlo
  have hr64 : r < 2 ^ 64 := by
    rw [hr_eq]
    calc P * 2 ^ (63 - m) < 2 ^ (m + 1) * 2 ^ (63 - m) :=
          Nat.mul_lt_mul_of_pos_right hPhi (by positivity)
      _ = 2 ^ 64 := by
          rw [← pow_add]
          congr 1
          omega
  have hx_eq : (r : ℝ) / 2 ^ 63 = (P : ℝ) / 2 ^ m := by
    rw [hr_eq]
    push_cast
    rw [show (63 : ℕ) = m + (63 - m) by omega, pow_add]
    field_simp <;> ring_nf <;> congr 2 <;> omega
  refine ⟨hr63, hr64, by rw [hx_eq], by
    rw [hx_eq]
    have : (0 : ℝ) ≤ 1 / 2 ^ 62 := by positivity
    linarith [this]⟩


/-- The analytic core: with `A` the algorithm's approximate tick, the two
candidate ticks `tl = ⌊A - margin⌋`, `th = ⌊A + margin⌋` bracket the true
tick, in the sense that `priceOf tl < P < priceOf (th + 1)` away from the
ends of the range. -/
lemma analysis {P m : ℕ} {F : ℤ} {A : ℝ} {tl th : ℤ}
    (hPlo : 4295048016 ≤ P) (hPhi : P ≤ 79226673515401279992447579055)
    (hm : m = Nat.log2 P)
    (hF0 : 0 ≤ F) (hF64 : F < 2 ^ 64)
    (hFloglo : (F : ℝ) / 2 ^ 64 * Real.log 2 ≤ Real.log ((P : ℝ) / 2 ^ m))
    (hFloghi : Real.log ((P : ℝ) / 2 ^ m)
      ≤ (F : ℝ) / 2 ^ 64 * Real.log 2 + Real.log 2 / 16384 + 1 / 2 ^ 58)
    (hA : A = ((m : ℝ) - 64 + (F : ℝ) / 2 ^ 64) * (59543866431248 / 2 ^ 32))
    (htl : tl = ⌊A - 184467440737095516 / 2 ^ 64⌋)
    (hth : th = ⌊A + 15793534762490258745 / 2 ^ 64⌋) :
    -443637 ≤ tl ∧ tl ≤ 443636 ∧ -443636 ≤ th ∧ th ≤ 443636 ∧
      tl ≤ th ∧ th ≤ tl + 1 ∧
      (tl = -443637 ∨ priceOf tl < P) ∧
      (th = 443636 ∨ P < priceOf (th + 1)) := by
  have hPpos : 0 < P := by omega
  have hm_lo : 32 ≤ m := by
    have h : 32 ≤ Nat.log2 P := by
      rw [Nat.le_log2 (by omega : P ≠ 0)]
      omega
    omega
  have hm_hi : m ≤ 95 := by
    have h95 : Nat.log2 P ≤ 95 := by
      by_contra h
      push_neg at h
      have h1 : 2 ^ 96 ≤ P := by
        calc (2 : ℕ) ^ 96 ≤ 2 ^ Nat.log2 P :=
              Nat.pow_le_pow_right (by norm_num) h
          _ ≤ P := (Nat.le_log2 (by omega : P ≠ 0)).mp le_rfl
      omega
    omega
  set L2 : ℝ := (m : ℝ) - 64 + (F : ℝ) / 2 ^ 64 with hL2_def
  have hFfrac0 : (0 : ℝ) ≤ (F : ℝ) / 2 ^ 64 := by positivity
  have hFfrac1 : (F : ℝ) / 2 ^ 64 < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast hF64
  have hmR_lo : (32 : ℝ) ≤ m := by exact_mod_cast hm_lo
  have hmR_hi : (m : ℝ) ≤ 95 := by exact_mod_cast hm_hi
  have hL2_abs : |L2| ≤ 32 := by
    rw [abs_le]
    constructor <;> linarith [hFfrac0, hFfrac1, hmR_lo, hmR_hi]
  have hlogP_eq : Real.log ((P : ℝ) / 2 ^ 64)
      = ((m : ℝ) - 64) * Real.log 2 + Real.log ((P : ℝ) / 2 ^ m) := by
    rw [Real.log_div (by exact_mod_cast hPpos.ne') (by positivity),
      Real.log_div (by exact_mod_cast hPpos.ne') (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hL2log_lo : L2 * Real.log 2 ≤ Real.log ((P : ℝ) / 2 ^ 64) := by
    rw [hlogP_eq, hL2_def]
    have heq : ((m : ℝ) - 64 + (F : ℝ) / 2 ^ 64) * Real.log 2
        = ((m : ℝ) - 64) * Real.log 2 + (F : ℝ) / 2 ^ 64 * Real.log 2 := by ring
    rw [heq]
    linarith [hFloglo]
  have hL2log_hi : Real.log ((P : ℝ) / 2 ^ 64)
      ≤ L2 * Real.log 2 + Real.log 2 / 16384 + 1 / 2 ^ 58 := by
    rw [hlogP_eq, hL2_def]
    have heq : ((m : ℝ) - 64 + (F : ℝ) / 2 ^ 64) * Real.log 2
        = ((m : ℝ) - 64) * Real.log 2 + (F : ℝ) / 2 ^ 64 * Real.log 2 := by ring
    rw [heq]
    linarith [hFloghi]
  have hAlog_eq : A * Real.log βr
      = L2 * Real.log 2 + L2 * ((59543866431248 / 2 ^ 32 : ℝ) * Real.log βr
          - Real.log 2) := by
    rw [hA]
    ring
  have hδ : |L2 * ((59543866431248 / 2 ^ 32 : ℝ) * Real.log βr - Real.log 2)|
      ≤ 32 / 10 ^ 9 := by
    calc |L2 * ((59543866431248 / 2 ^ 32 : ℝ) * Real.log βr - Real.log 2)|
        = |L2| * |(59543866431248 / 2 ^ 32 : ℝ) * Real.log βr - Real.log 2| :=
          abs_mul _ _
      _ ≤ 32 * (1 / 10 ^ 9) :=
          mul_le_mul hL2_abs C_logβ (abs_nonneg _) (by norm_num)
      _ = 32 / 10 ^ 9 := by ring
  have hEq_lo : Real.log ((P : ℝ) / 2 ^ 64) - Real.log 2 / 16384 - 4 / 10 ^ 8
      ≤ A * Real.log βr := by
    have h1 := (abs_le.mp hδ).1
    have hnum : (1 : ℝ) / 2 ^ 58 + 32 / 10 ^ 9 ≤ 4 / 10 ^ 8 := by norm_num
    linarith [hAlog_eq, hL2log_hi, h1, hnum]
  have hEq_hi : A * Real.log βr ≤ Real.log ((P : ℝ) / 2 ^ 64) + 32 / 10 ^ 9 := by
    have h1 := (abs_le.mp hδ).2
    linarith [hAlog_eq, hL2log_lo, h1]
  have hlogP_lo : -443636 * Real.log βr - 2 / 10 ^ 7
      ≤ Real.log ((P : ℝ) / 2 ^ 64) := by
    have h := price_log_bound (z := -443636) le_rfl (by norm_num)
    rw [priceOf_neg_max] at h
    have hle : Real.log ((4295048016 : ℝ) / 2 ^ 64)
        ≤ Real.log ((P : ℝ) / 2 ^ 64) := by
      apply Real.log_le_log (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hPlo
    have h1 := (abs_le.mp h).1
    push_cast at h1
    linarith [hle, h1]
  have hlogP_hi : Real.log ((P : ℝ) / 2 ^ 64)
      ≤ 443636 * Real.log βr + 2 / 10 ^ 7 := by
    have h := price_log_bound (z := 443636) (by norm_num) le_rfl
    rw [priceOf_pos_max] at h
    have hle : Real.log ((P : ℝ) / 2 ^ 64)
        ≤ Real.log ((79226673515401279992447579055 : ℝ) / 2 ^ 64) := by
      apply Real.log_le_log (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hPhi
    have h1 := (abs_le.mp h).2
    push_cast at h1
    linarith [hle, h1]
  have hA_lo : -443636 - 852 / 1000 ≤ A := by
    apply le_of_mul_le_mul_right _ logβ_pos
    have hlog2div : Real.log 2 / 16384 ≤ (0.6931471808 : ℝ) / 16384 :=
      div_le_div_of_nonneg_right Real.log_two_lt_d9.le (by norm_num)
    have hnum : (0.6931471808 : ℝ) / 16384 + 24 / 10 ^ 8
        ≤ 852 / 1000 * (49997 / 10 ^ 9) := by norm_num
    have hmul := mul_le_mul_of_nonneg_left logβ_ge
      (show (0 : ℝ) ≤ 852 / 1000 by norm_num)
    have heq : (-443636 - 852 / 1000 : ℝ) * Real.log βr
        = -443636 * Real.log βr - 852 / 1000 * Real.log βr := by ring
    rw [heq]
    linarith [hEq_lo, hlogP_lo, hlog2div, hnum, hmul]
  have hA_hi : A ≤ 443636 + 5 / 1000 := by
    apply le_of_mul_le_mul_right _ logβ_pos
    have hnum : (2 : ℝ) / 10 ^ 7 + 32 / 10 ^ 9
        ≤ 5 / 1000 * (49997 / 10 ^ 9) := by norm_num
    have hmul := mul_le_mul_of_nonneg_left logβ_ge
      (show (0 : ℝ) ≤ 5 / 1000 by norm_num)
    have heq : (443636 + 5 / 1000 : ℝ) * Real.log βr
        = 443636 * Real.log βr + 5 / 1000 * Real.log βr := by ring
    rw [heq]
    linarith [hEq_hi, hlogP_hi, hnum, hmul]
  have hLO_lo : (99999999 : ℝ) / 10 ^ 10 ≤ 184467440737095516 / 2 ^ 64 := by
    norm_num
  have hLO_hi : (184467440737095516 : ℝ) / 2 ^ 64 ≤ 1 / 100 := by norm_num
  have hU_lo : (8561692 : ℝ) / 10 ^ 7 ≤ 15793534762490258745 / 2 ^ 64 := by
    norm_num
  have hU_hi : (15793534762490258745 : ℝ) / 2 ^ 64 ≤ 857 / 1000 := by norm_num
  have htl_le : (tl : ℝ) ≤ A - 184467440737095516 / 2 ^ 64 := by
    rw [htl]
    exact Int.floor_le _
  have htl_gt : A - 184467440737095516 / 2 ^ 64 < tl + 1 := by
    rw [htl]
    exact Int.lt_floor_add_one _
  have hth_le : (th : ℝ) ≤ A + 15793534762490258745 / 2 ^ 64 := by
    rw [hth]
    exact Int.floor_le _
  have hth_gt : A + 15793534762490258745 / 2 ^ 64 < th + 1 := by
    rw [hth]
    exact Int.lt_floor_add_one _
  have htl_lo : -443637 ≤ tl := by
    by_contra h
    push_neg at h
    have h1 : (tl : ℝ) ≤ -443638 := by
      have h2 : tl ≤ -443638 := by omega
      exact_mod_cast h2
    linarith [htl_gt, hA_lo, hLO_hi, h1]
  have htl_hi : tl ≤ 443636 := by
    by_contra h
    push_neg at h
    have h1 : (443637 : ℝ) ≤ tl := by exact_mod_cast h
    linarith [htl_le, hA_hi, hLO_lo, h1]
  have hth_lo : -443636 ≤ th := by
    by_contra h
    push_neg at h
    have h1 : (th : ℝ) ≤ -443637 := by
      have h2 : th ≤ -443637 := by omega
      exact_mod_cast h2
    linarith [hth_gt, hA_lo, hU_lo, h1]
  have hth_hi : th ≤ 443636 := by
    by_contra h
    push_neg at h
    have h1 : (443637 : ℝ) ≤ th := by exact_mod_cast h
    linarith [hth_le, hA_hi, hU_hi, h1]
  have htl_th : tl ≤ th := by
    have h1 : (tl : ℝ) < th + 1 := by
      push_cast
      linarith [htl_le, hth_gt, hLO_lo, hU_lo]
    have h2 : tl < th + 1 := by exact_mod_cast h1
    omega
  have hth_tl : th ≤ tl + 1 := by
    have h1 : (th : ℝ) < tl + 2 := by
      push_cast
      linarith [hth_le, htl_gt, hLO_hi, hU_hi]
    have h2 : th < tl + 2 := by exact_mod_cast h1
    omega
  refine ⟨htl_lo, htl_hi, hth_lo, hth_hi, htl_th, hth_tl, ?_, ?_⟩
  · by_cases htl_eq : tl = -443637
    · exact Or.inl htl_eq
    · right
      have htl_range : -443636 ≤ tl := by omega
      have h := price_log_bound htl_range htl_hi
      have h1 := (abs_le.mp h).2
      have hmul : (tl : ℝ) * Real.log βr
          ≤ A * Real.log βr
            - (99999999 / 10 ^ 10) * (49997 / 10 ^ 9) := by
        have h2 := mul_le_mul_of_nonneg_right htl_le logβ_pos.le
        have h3 : (99999999 / 10 ^ 10 : ℝ) * (49997 / 10 ^ 9)
            ≤ (184467440737095516 / 2 ^ 64) * Real.log βr :=
          mul_le_mul hLO_lo logβ_ge (by norm_num) (by positivity)
        have heq : (A - 184467440737095516 / 2 ^ 64) * Real.log βr
            = A * Real.log βr
              - (184467440737095516 / 2 ^ 64) * Real.log βr := by ring
        linarith [h2, h3, heq]
      have hlog_lt : Real.log ((priceOf tl : ℝ) / 2 ^ 64)
          < Real.log ((P : ℝ) / 2 ^ 64) := by
        have hnum : (2 : ℝ) / 10 ^ 7 + 32 / 10 ^ 9
            - (99999999 / 10 ^ 10) * (49997 / 10 ^ 9) < 0 := by norm_num
        linarith [h1, hmul, hEq_hi, hnum]
      by_contra hle
      push_neg at hle
      have hle_log : Real.log ((P : ℝ) / 2 ^ 64)
          ≤ Real.log ((priceOf tl : ℝ) / 2 ^ 64) := by
        apply Real.log_le_log (div_pos (by exact_mod_cast hPpos) (by positivity))
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast hle
      linarith [hlog_lt, hle_log]
  · by_cases hth_eq : th = 443636
    · exact Or.inl hth_eq
    · right
      have hth_range : th + 1 ≤ 443636 := by omega
      have h := price_log_bound (z := th + 1) (by omega) hth_range
      have h1 := (abs_le.mp h).1
      have hmul : A * Real.log βr
            + (8561692 / 10 ^ 7) * (49997 / 10 ^ 9)
          < ((th : ℝ) + 1) * Real.log βr := by
        have h2 := mul_lt_mul_of_pos_right hth_gt logβ_pos
        have h3 : (8561692 / 10 ^ 7 : ℝ) * (49997 / 10 ^ 9)
            ≤ (15793534762490258745 / 2 ^ 64) * Real.log βr :=
          mul_le_mul hU_lo logβ_ge (by norm_num) (by positivity)
        have heq : (A + 15793534762490258745 / 2 ^ 64) * Real.log βr
            = A * Real.log βr
              + (15793534762490258745 / 2 ^ 64) * Real.log βr := by ring
        push_cast at h2
        linarith [h2, h3, heq]
      have hlog_lt : Real.log ((P : ℝ) / 2 ^ 64)
          < Real.log ((priceOf (th + 1) : ℝ) / 2 ^ 64) := by
        have hlog2div : Real.log 2 / 16384 ≤ (0.6931471808 : ℝ) / 16384 :=
          div_le_div_of_nonneg_right Real.log_two_lt_d9.le (by norm_num)
        have hnum : (0.6931471808 : ℝ) / 16384 + 4 / 10 ^ 8 + 2 / 10 ^ 7
            < (8561692 / 10 ^ 7) * (49997 / 10 ^ 9) := by norm_num
        push_cast at h1
        linarith [h1, hmul, hEq_lo, hlog2div, hnum]
      by_contra hle
      push_neg at hle
      have hle_log : Real.log ((priceOf (th + 1) : ℝ) / 2 ^ 64)
          ≤ Real.log ((P : ℝ) / 2 ^ 64) := by
        apply Real.log_le_log (div_pos (by
          exact_mod_cast priceOf_pos (by omega) hth_range) (by positivity))
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast hle
      linarith [hlog_lt, hle_log]


/-- Integer division by `2 ^ 64` is the real floor. -/
lemma ediv64_eq_floor (a : ℤ) : a / 2 ^ 64 = ⌊(a : ℝ) / 2 ^ 64⌋ := by
  rw [eq_comm, Int.floor_eq_iff]
  have h := Int.mul_ediv_add_emod a (2 ^ 64 : ℤ)
  have hm : 0 ≤ a % (2 ^ 64 : ℤ) :=
    Int.emod_nonneg a (by norm_num)
  have hm2 : a % (2 ^ 64 : ℤ) < 2 ^ 64 :=
    Int.emod_lt a (by norm_num)
  have hcast : ((2 ^ 64 * (a / 2 ^ 64) + a % 2 ^ 64 : ℤ) : ℝ) = a := by
    exact_mod_cast h
  push_cast at hcast
  norm_num at hm hm2
  have hm' : (0 : ℝ) ≤ ((a % 18446744073709551616 : ℤ) : ℝ) := by
    exact_mod_cast hm
  have hm2' : ((a % 18446744073709551616 : ℤ) : ℝ)
      < 18446744073709551616 := by exact_mod_cast hm2
  constructor
  · rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 64)]
    norm_num at hcast ⊢
    linarith [hcast, hm']
  · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ 64)]
    norm_num at hcast ⊢
    linarith [hcast, hm2']

/-- Bounds for the integer and fraction parts separately. -/
lemma integer_frac_bounds {m : ℕ} {i3 log2p_integer_x32 log2p_fraction_x64
      log2p_fraction_x32 : I128} {μ : ℝ}
    (hm_lo : 32 ≤ m) (hm_hi : m ≤ 95)
    (hi3 : i3.val = (m : ℤ) - 64)
    (hint : log2p_integer_x32.val = (i3.val <<< 32).bmod I128.size)
    (hfrac : LoopPost μ log2p_fraction_x64)
    (hfrac32 : log2p_fraction_x32.val = log2p_fraction_x64.val >>> 32) :
    log2p_integer_x32.val = ((m : ℤ) - 64) * 2 ^ 32 ∧
      log2p_fraction_x32.val = log2p_fraction_x64.val / 2 ^ 32 ∧
      -2 ^ 37 ≤ log2p_integer_x32.val + log2p_fraction_x32.val ∧
      log2p_integer_x32.val + log2p_fraction_x32.val ≤ 2 ^ 37 := by
  obtain ⟨hF0, hF64, hFmod, -, -⟩ := hfrac
  have hint_eq : log2p_integer_x32.val = ((m : ℤ) - 64) * 2 ^ 32 := by
    rw [hint, hi3, Int.shiftLeft_eq]
    have hsize : I128.size = 2 ^ 128 := by
      norm_num [I128.size, I128.numBits, IScalarTy.numBits]
    rw [hsize]
    apply Int.bmod_eq_of_le
    · have h1 : (-32 : ℤ) ≤ (m : ℤ) - 64 := by
        have : (32 : ℤ) ≤ m := by exact_mod_cast hm_lo
        omega
      have h2 := mul_le_mul_of_nonneg_right h1
        (show (0 : ℤ) ≤ 2 ^ 32 by norm_num)
      norm_num at h2 ⊢
      linarith [h2]
    · have h1 : (m : ℤ) - 64 ≤ 31 := by
        have : (m : ℤ) ≤ 95 := by exact_mod_cast hm_hi
        omega
      have h2 := mul_le_mul_of_nonneg_right h1
        (show (0 : ℤ) ≤ 2 ^ 32 by norm_num)
      norm_num at h2 ⊢
      linarith [h2]
  have hfrac32_eq : log2p_fraction_x32.val
      = log2p_fraction_x64.val / 2 ^ 32 := by
    rw [hfrac32, Int.shiftRight_eq_div_pow]
    norm_num
  refine ⟨hint_eq, hfrac32_eq, ?_, ?_⟩ <;>
    · rw [hint_eq, hfrac32_eq]
      have hdiv0 : 0 ≤ log2p_fraction_x64.val / 2 ^ 32 :=
        Int.ediv_nonneg hF0 (by norm_num)
      have hdiv1 : log2p_fraction_x64.val / 2 ^ 32 < 2 ^ 32 := by
        rw [Int.ediv_lt_iff_lt_mul (by norm_num : (0 : ℤ) < 2 ^ 32)]
        nlinarith [hF64]
      have hm1 : (-32 : ℤ) ≤ (m : ℤ) - 64 := by
        have : (32 : ℤ) ≤ m := by exact_mod_cast hm_lo
        omega
      have hm2 : (m : ℤ) - 64 ≤ 31 := by
        have : (m : ℤ) ≤ 95 := by exact_mod_cast hm_hi
        omega
      nlinarith [hdiv0, hdiv1, hm1, hm2]

/-- The value and size of `log2p_x32` from the execution posts. -/
lemma log2p_bounds {m : ℕ} {i3 log2p_integer_x32 log2p_fraction_x64
      log2p_fraction_x32 log2p_x32 : I128} {μ : ℝ}
    (hm_lo : 32 ≤ m) (hm_hi : m ≤ 95)
    (hi3 : i3.val = (m : ℤ) - 64)
    (hint : log2p_integer_x32.val = (i3.val <<< 32).bmod I128.size)
    (hfrac : LoopPost μ log2p_fraction_x64)
    (hfrac32 : log2p_fraction_x32.val = log2p_fraction_x64.val >>> 32)
    (hx32 : log2p_x32.val
      = log2p_integer_x32.val + log2p_fraction_x32.val) :
    log2p_x32.val = ((m : ℤ) - 64) * 2 ^ 32
        + log2p_fraction_x64.val / 2 ^ 32 ∧
      -2 ^ 37 ≤ log2p_x32.val ∧ log2p_x32.val ≤ 2 ^ 37 := by
  obtain ⟨hint_eq, hfrac32_eq, hbound_lo, hbound_hi⟩ :=
    integer_frac_bounds hm_lo hm_hi hi3 hint hfrac hfrac32
  refine ⟨by rw [hx32, hint_eq, hfrac32_eq], ?_, ?_⟩ <;>
    · rw [hx32]
      assumption

/-- The real value `A` of the algorithm, from the execution posts. -/
lemma logbp_real_of_posts {m : ℕ}
    {log2p_fraction_x64 log2p_x32 logbp_x64 : I128}
    (hFmod : log2p_fraction_x64.val % 2 ^ 50 = 0)
    (hx32 : log2p_x32.val = ((m : ℤ) - 64) * 2 ^ 32
      + log2p_fraction_x64.val / 2 ^ 32)
    (hlogbp : logbp_x64.val = log2p_x32.val * 59543866431248) :
    (logbp_x64.val : ℝ) / 2 ^ 64
      = ((m : ℝ) - 64 + (log2p_fraction_x64.val : ℝ) / 2 ^ 64)
        * (59543866431248 / 2 ^ 32) := by
  have hfrac_div_real : ((log2p_fraction_x64.val / 4294967296 : ℤ) : ℝ)
      = (log2p_fraction_x64.val : ℝ) / 4294967296 := by
    have hdvd : (2 ^ 32 : ℤ) ∣ log2p_fraction_x64.val := by
      have h : (2 ^ 50 : ℤ) ∣ log2p_fraction_x64.val :=
        Int.dvd_of_emod_eq_zero hFmod
      exact dvd_trans (by norm_num) h
    obtain ⟨k, hk⟩ := hdvd
    have h429 : (4294967296 : ℤ) = 2 ^ 32 := by norm_num
    rw [h429, hk]
    simp
  rw [hlogbp, hx32]
  push_cast
  rw [hfrac_div_real]
  field_simp
  ring

/-- `i5.val` is the floor of `A - margin`, from the execution posts. -/
lemma floor_low_eq {m : ℕ}
    {log2p_fraction_x64 log2p_x32 logbp_x64 i4 i5 : I128} {μ : ℝ}
    (hfrac : LoopPost μ log2p_fraction_x64)
    (hx32 : log2p_x32.val = ((m : ℤ) - 64) * 2 ^ 32
      + log2p_fraction_x64.val / 2 ^ 32)
    (hlogbp : logbp_x64.val = log2p_x32.val * 59543866431248)
    (hi4 : i4.val = logbp_x64.val - 184467440737095516)
    (hi5 : i5.val = i4.val >>> 64) :
    i5.val = ⌊((m : ℝ) - 64 + (log2p_fraction_x64.val : ℝ) / 2 ^ 64)
        * (59543866431248 / 2 ^ 32) - 184467440737095516 / 2 ^ 64⌋ := by
  have hlogbp_real := logbp_real_of_posts hfrac.2.2.1 hx32 hlogbp
  rw [hi5, Int.shiftRight_eq_div_pow]
  have hcast : ((2 ^ 64 : ℕ) : ℤ) = 2 ^ 64 := by norm_num
  rw [hcast, ediv64_eq_floor, hi4]
  congr 1
  push_cast
  rw [sub_div, hlogbp_real]

/-- `i7.val` is the floor of `A + margin`, from the execution posts. -/
lemma floor_high_eq {m : ℕ}
    {log2p_fraction_x64 log2p_x32 logbp_x64 i6 i7 : I128} {μ : ℝ}
    (hfrac : LoopPost μ log2p_fraction_x64)
    (hx32 : log2p_x32.val = ((m : ℤ) - 64) * 2 ^ 32
      + log2p_fraction_x64.val / 2 ^ 32)
    (hlogbp : logbp_x64.val = log2p_x32.val * 59543866431248)
    (hi6 : i6.val = logbp_x64.val + 15793534762490258745)
    (hi7 : i7.val = i6.val >>> 64) :
    i7.val = ⌊((m : ℝ) - 64 + (log2p_fraction_x64.val : ℝ) / 2 ^ 64)
        * (59543866431248 / 2 ^ 32) + 15793534762490258745 / 2 ^ 64⌋ := by
  have hlogbp_real := logbp_real_of_posts hfrac.2.2.1 hx32 hlogbp
  rw [hi7, Int.shiftRight_eq_div_pow]
  have hcast : ((2 ^ 64 : ℕ) : ℤ) = 2 ^ 64 := by norm_num
  rw [hcast, ediv64_eq_floor, hi6]
  congr 1
  push_cast
  rw [add_div, hlogbp_real]

/-- The analysis conclusions for the two candidate ticks, from the
execution posts and the two floor identities. -/
lemma analysis_of_posts {p : U128} {m : ℕ}
    {log2p_fraction_x64 : I128} {tl th : ℤ}
    (hlo : 4295048016 ≤ p.val)
    (hhi : p.val ≤ 79226673515401279992447579055)
    (hm : m = Nat.log2 p.val)
    (hfrac : LoopPost ((p.val : ℝ) / 2 ^ m) log2p_fraction_x64)
    (htl : tl = ⌊((m : ℝ) - 64 + (log2p_fraction_x64.val : ℝ) / 2 ^ 64)
        * (59543866431248 / 2 ^ 32) - 184467440737095516 / 2 ^ 64⌋)
    (hth : th = ⌊((m : ℝ) - 64 + (log2p_fraction_x64.val : ℝ) / 2 ^ 64)
        * (59543866431248 / 2 ^ 32) + 15793534762490258745 / 2 ^ 64⌋) :
    -443637 ≤ tl ∧ tl ≤ 443636 ∧ -443636 ≤ th ∧
      th ≤ 443636 ∧ tl ≤ th ∧ th ≤ tl + 1 ∧
      (tl = -443637 ∨ priceOf tl < p.val) ∧
      (th = 443636 ∨ p.val < priceOf (th + 1)) := by
  obtain ⟨hF0, hF64, hFmod, hFloglo, hFloghi⟩ := hfrac
  exact analysis hlo hhi hm hF0 hF64 hFloglo hFloghi rfl htl hth

/-- From a candidate tick in range whose price is at most `p` and whose
successor price exceeds `p`, the full conclusion. -/
lemma conclude {p : U128} {t : I32}
    (htlo : -443636 ≤ t.val) (hthi : t.val ≤ 443636)
    (hprice : priceOf t.val ≤ p.val)
    (hupper : t.val = 443636 ∨ p.val < priceOf (t.val + 1)) :
    -443636 ≤ t.val ∧ t.val ≤ 443636 ∧
      (∃ q : U128,
        math.tick_math.sqrt_price_from_tick_index t = ok q ∧ q.val ≤ p.val) ∧
      ∀ (t' : I32) (q' : U128), t.val < t'.val → t'.val ≤ 443636 →
        math.tick_math.sqrt_price_from_tick_index t' = ok q' →
        p.val < q'.val := by
  obtain ⟨q, hq_eq, hq_val⟩ := exists_price htlo hthi
  refine ⟨htlo, hthi, ⟨q, hq_eq, by rw [hq_val]; exact hprice⟩, ?_⟩
  intro t' q' hlt ht'hi hq'
  have ht'lo : -443636 ≤ t'.val := by omega
  obtain ⟨q'', hq''_eq, hq''_val⟩ := exists_price ht'lo ht'hi
  have hq'_val : q'.val = priceOf t'.val := by
    rw [hq'] at hq''_eq
    have : q' = q'' := by simpa using hq''_eq
    rw [this, hq''_val]
  rw [hq'_val]
  rcases hupper with ht_eq | hup
  · omega
  · rcases eq_or_lt_of_le (show t.val + 1 ≤ t'.val by omega) with h | h
    · rw [← h]
      exact hup
    · exact lt_trans hup
        (priceOf_strict (z := t.val + 1) (w := t'.val) (by omega) h ht'hi)

theorem main_spec (p : U128)
    (hlo : 4295048016 ≤ p.val)
    (hhi : p.val ≤ 79226673515401279992447579055) :
    math.tick_math.tick_index_from_sqrt_price p
      ⦃ t => -443636 ≤ t.val ∧ t.val ≤ 443636 ∧
        (∃ q : U128,
          math.tick_math.sqrt_price_from_tick_index t = ok q ∧ q.val ≤ p.val) ∧
        ∀ (t' : I32) (q' : U128), t.val < t'.val → t'.val ≤ 443636 →
          math.tick_math.sqrt_price_from_tick_index t' = ok q' →
          p.val < q'.val ⦄ := by
  have hp0 : p.val ≠ 0 := by omega
  have hm_lo : 32 ≤ Nat.log2 p.val := by
    rw [Nat.le_log2 hp0]; omega
  have hm_hi : Nat.log2 p.val ≤ 95 := by
    by_contra h
    push_neg at h
    have h1 : 2 ^ 96 ≤ p.val := by
      calc (2 : ℕ) ^ 96 ≤ 2 ^ Nat.log2 p.val :=
            Nat.pow_le_pow_right (by norm_num) h
        _ ≤ p.val := (Nat.le_log2 hp0).mp le_rfl
    omega
  have hstep_lz : ∀ x : U128, x.val ≠ 0 →
      lift (core.num.U128.leading_zeros x)
        ⦃ y => y.val = 128 - Nat.log2 x.val - 1 ⦄ := by
    intro x hx
    unfold core.num.U128.leading_zeros
    simp only [lift, WP.spec_ok]
    have hbv : x.bv ≠ 0 := by
      intro h
      apply hx
      have : x.bv.toNat = 0 := by rw [h]; rfl
      exact this
    show (BitVec.ofNat 32 (BitVec.leadingZeros x.bv)).toNat
        = 128 - Nat.log2 x.val - 1
    rw [BitVec.toNat_ofNat]
    unfold BitVec.leadingZeros
    rw [if_neg hbv]
    have hlt : 128 - Nat.log 2 x.bv.toNat - 1 < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    congr 2
    exact Nat.log2_eq_log_two.symm
  have hstep_hcast : ∀ x : U32,
      lift (UScalar.hcast .I128 x) ⦃ y => y.val = x.val ⦄ := by
    intro x
    refine Aeneas.Std.WP.spec_mono (UScalar.hcast_inBounds_spec .I128 x ?_) ?_
    · simp only [IScalar.max, IScalarTy.numBits]
      have : x.val < 2 ^ 32 := x.hmax
      omega
    · intro y hy
      exact hy
  have hstep_shl : ∀ (x : U128) (s : U32), s.val < 128 →
      Shared0U128.Insts.CoreOpsBitShlU32U128.shl x s
        ⦃ y => y.val = (x.val <<< s.val) % 2 ^ 128 ⦄ := by
    intro x s hs
    unfold Shared0U128.Insts.CoreOpsBitShlU32U128.shl
    refine Aeneas.Std.WP.spec_mono (U128.ShiftLeft_spec x s ?_) ?_
    · exact hs
    · intro y hy
      rw [hy.1]
      congr 2
      simp [U128.size, U128.numBits]
  have hstep_shr : ∀ (x : U128) (s : U32), s.val < 128 →
      Shared0U128.Insts.CoreOpsBitShrU32U128.shr x s
        ⦃ y => y.val = x.val >>> s.val ⦄ := by
    intro x s hs
    unfold Shared0U128.Insts.CoreOpsBitShrU32U128.shr
    refine Aeneas.Std.WP.spec_mono (U128.ShiftRight_spec x s ?_) ?_
    · exact hs
    · intro y hy
      exact hy.1
  have hstep_loop : ∀ (r0 : U128),
      2 ^ 63 ≤ r0.val → r0.val < 2 ^ 64 →
      Real.log ((r0.val : ℝ) / 2 ^ 63)
        ≤ Real.log ((p.val : ℝ) / 2 ^ Nat.log2 p.val) →
      Real.log ((p.val : ℝ) / 2 ^ Nat.log2 p.val)
        ≤ Real.log ((r0.val : ℝ) / 2 ^ 63) + 1 / 2 ^ 62 →
      math.tick_math.tick_index_from_sqrt_price_loop
          9223372036854775808#i128 0#u32 0#i128 r0
        ⦃ frac => LoopPost ((p.val : ℝ) / 2 ^ Nat.log2 p.val) frac ⦄ := by
    intro r0 h1 h2 h3 h4
    exact loop_spec h1 h2 h3 h4
  have hstep_try : ∀ x : I128,
      I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from x
        ⦃ r => (∃ y : I32, r = core.result.Result.Ok y ∧ y.val = x.val)
          ∨ (r = core.result.Result.Err ()
            ∧ (x.val < -2147483648 ∨ 2147483647 < x.val)) ⦄ := by
    intro x
    unfold I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from
    cases h : IScalar.tryMkOpt .I32 x.val with
    | some y =>
      have hspec := IScalar.tryMkOpt_eq .I32 x.val
      rw [h] at hspec
      exact (Aeneas.Std.WP.spec_ok _).mpr (Or.inl ⟨y, rfl, hspec.1⟩)
    | none =>
      have hspec := IScalar.tryMkOpt_eq .I32 x.val
      rw [h] at hspec
      refine (Aeneas.Std.WP.spec_ok _).mpr (Or.inr ⟨rfl, ?_⟩)
      simp only [IScalar.inBounds, IScalarTy.numBits] at hspec
      omega
  have hstep_sqrt : ∀ t : I32, -443636 ≤ t.val → t.val ≤ 443636 →
      math.tick_math.sqrt_price_from_tick_index t
        ⦃ q => q.val = priceOf t.val ⦄ := by
    intro t h1 h2
    obtain ⟨q, hq_eq, hq_val⟩ := exists_price h1 h2
    rw [hq_eq]
    exact (Aeneas.Std.WP.spec_ok _).mpr hq_val
  have h2m_le : 2 ^ Nat.log2 p.val ≤ p.val := (Nat.le_log2 hp0).mp le_rfl
  have hp_lt : p.val < 2 ^ (Nat.log2 p.val + 1) := by
    by_contra h
    push_neg at h
    have : Nat.log2 p.val + 1 ≤ Nat.log2 p.val :=
      (Nat.le_log2 hp0).mpr h
    omega
  unfold math.tick_math.tick_index_from_sqrt_price
  simp only [math.tick_math.LOG_B_2_X32,
    math.tick_math.LOG_B_P_ERR_MARGIN_LOWER_X64,
    math.tick_math.LOG_B_P_ERR_MARGIN_UPPER_X64]
  step*
  have hmsb_val : msb.val = Nat.log2 p.val := by omega
  by_cases hmsb : 64 ≤ Nat.log2 p.val
  · rw [if_pos (by show (64 : ℕ) ≤ msb.val; omega : msb ≥ 64#u32)]
    step*
    · have hr0 := r0_shr (P := p.val) (m := Nat.log2 p.val) (r := r.val)
        hmsb h2m_le hp_lt (by rw [r_post, x_post, hmsb_val])
      exact hr0.1
    · -- r < 2^64
      have hr0 := r0_shr (P := p.val) (m := Nat.log2 p.val) (r := r.val) hmsb h2m_le hp_lt (by
        rw [r_post, x_post, hmsb_val])
      exact hr0.2.1
    · have hr0 := r0_shr (P := p.val) (m := Nat.log2 p.val) (r := r.val) hmsb h2m_le hp_lt (by
        rw [r_post, x_post, hmsb_val])
      exact hr0.2.2.1
    · have hr0 := r0_shr (P := p.val) (m := Nat.log2 p.val) (r := r.val) hmsb h2m_le hp_lt (by
        rw [r_post, x_post, hmsb_val])
      exact hr0.2.2.2
    · -- I128.min ≤ log2p_x32 * C
      have hb := log2p_bounds hm_lo hm_hi (by omega)
        log2p_integer_x32_post log2p_fraction_x64_post
        log2p_fraction_x32_post log2p_x32_post
      simp only [I128.min, IScalar.min, IScalarTy.numBits]
      have hC : ((59543866431248#i128 : I128).val : ℤ) = 59543866431248 := by
        decide
      rw [hC]
      norm_num [I128.numBits, IScalarTy.numBits] at *
      nlinarith [hb.2.1, hb.2.2,
        mul_le_mul_of_nonneg_right hb.2.1
          (show (0 : ℤ) ≤ 59543866431248 by norm_num)]
    · -- I128.min ≤ logbp_x64 - LO
      have hb := log2p_bounds hm_lo hm_hi (by omega)
        log2p_integer_x32_post log2p_fraction_x64_post
        log2p_fraction_x32_post log2p_x32_post
      simp only [I128.min, IScalar.min, IScalarTy.numBits]
      have hLO : ((184467440737095516#i128 : I128).val : ℤ)
          = 184467440737095516 := by decide
      rw [hLO, logbp_x64_post]
      norm_num [I128.numBits, IScalarTy.numBits] at *
      nlinarith [hb.2.1, hb.2.2,
        mul_le_mul_of_nonneg_right hb.2.1
          (show (0 : ℤ) ≤ 59543866431248 by norm_num)]
    · -- ∃ v, r1 = Ok v
      have hb := log2p_bounds hm_lo hm_hi (by omega)
        log2p_integer_x32_post log2p_fraction_x64_post
        log2p_fraction_x32_post log2p_x32_post
      have ha := analysis_of_posts hlo hhi rfl log2p_fraction_x64_post
        (floor_low_eq log2p_fraction_x64_post hb.1 logbp_x64_post
          i4_post i5_post) rfl
      rcases r1_post with ⟨y, hy, -⟩ | ⟨-, herr⟩
      · exact ⟨y, hy⟩
      · omega
    · -- ∃ v, r2 = Ok v
      have hb := log2p_bounds hm_lo hm_hi (by omega)
        log2p_integer_x32_post log2p_fraction_x64_post
        log2p_fraction_x32_post log2p_x32_post
      have ha := analysis_of_posts hlo hhi rfl log2p_fraction_x64_post
        (floor_low_eq log2p_fraction_x64_post hb.1 logbp_x64_post
          i4_post i5_post)
        (floor_high_eq log2p_fraction_x64_post hb.1 logbp_x64_post
          i6_post i7_post)
      rcases r2_post with ⟨y, hy, -⟩ | ⟨-, herr⟩
      · exact ⟨y, hy⟩
      · omega
    · -- tick_low = tick_high case
      have hb := log2p_bounds hm_lo hm_hi (by omega)
        log2p_integer_x32_post log2p_fraction_x64_post
        log2p_fraction_x32_post log2p_x32_post
      have ha := analysis_of_posts hlo hhi rfl log2p_fraction_x64_post
        (floor_low_eq log2p_fraction_x64_post hb.1 logbp_x64_post
          i4_post i5_post)
        (floor_high_eq log2p_fraction_x64_post hb.1 logbp_x64_post
          i6_post i7_post)
      have hr1_try : (∃ y, r1 = core.result.Result.Ok y ∧ y.val = i5.val)
          ∨ (r1 = core.result.Result.Err ()
            ∧ (i5.val < -2147483648 ∨ 2147483647 < i5.val)) := by assumption
      have hr2_try : (∃ y, r2 = core.result.Result.Ok y ∧ y.val = i7.val)
          ∨ (r2 = core.result.Result.Err ()
            ∧ (i7.val < -2147483648 ∨ 2147483647 < i7.val)) := by assumption
      have htl_val : tick_low.val = i5.val := by
        rcases hr1_try with ⟨y, hy, hyv⟩ | ⟨herr, -⟩
        · rw [hy] at r1_post
          injection r1_post with h
          rw [← h, hyv]
        · rw [herr] at r1_post
          injection r1_post
      have hth_val : tick_high.val = i7.val := by
        rcases hr2_try with ⟨y, hy, hyv⟩ | ⟨herr, -⟩
        · rw [hy] at r2_post
          injection r2_post with h
          rw [← h, hyv]
        · rw [herr] at r2_post
          injection r2_post
      have heq : tick_low = tick_high := by assumption
      have hval_eq : i5.val = i7.val := by
        rw [← htl_val, ← hth_val, heq]
      apply conclude (by rw [hth_val]; exact ha.2.2.1) (by rw [hth_val]; exact ha.2.2.2.1)
      · rcases ha.2.2.2.2.2.2.1 with h | h
        · omega
        · rw [hth_val, ← hval_eq]
          exact h.le
      · rcases ha.2.2.2.2.2.2.2 with h | h
        · left
          rw [hth_val, h]
        · right
          rw [hth_val]
          exact h
    · -- sqrt precondition
      have hb := log2p_bounds hm_lo hm_hi (by omega)
        log2p_integer_x32_post log2p_fraction_x64_post
        log2p_fraction_x32_post log2p_x32_post
      have ha := analysis_of_posts hlo hhi rfl log2p_fraction_x64_post
        (floor_low_eq log2p_fraction_x64_post hb.1 logbp_x64_post
          i4_post i5_post)
        (floor_high_eq log2p_fraction_x64_post hb.1 logbp_x64_post
          i6_post i7_post)
      have hr2_try : (∃ y, r2 = core.result.Result.Ok y ∧ y.val = i7.val)
          ∨ (r2 = core.result.Result.Err ()
            ∧ (i7.val < -2147483648 ∨ 2147483647 < i7.val)) := by assumption
      have hth_val : tick_high.val = i7.val := by
        rcases hr2_try with ⟨y, hy, hyv⟩ | ⟨herr, -⟩
        · rw [hy] at r2_post
          injection r2_post with h
          rw [← h, hyv]
        · rw [herr] at r2_post
          injection r2_post
      rw [hth_val]
      exact ha.2.2.1
    · -- actual price ≤ p case
      have hb := log2p_bounds hm_lo hm_hi (by omega)
        log2p_integer_x32_post log2p_fraction_x64_post
        log2p_fraction_x32_post log2p_x32_post
      have ha := analysis_of_posts hlo hhi rfl log2p_fraction_x64_post
        (floor_low_eq log2p_fraction_x64_post hb.1 logbp_x64_post
          i4_post i5_post)
        (floor_high_eq log2p_fraction_x64_post hb.1 logbp_x64_post
          i6_post i7_post)
      have hr1_try : (∃ y, r1 = core.result.Result.Ok y ∧ y.val = i5.val)
          ∨ (r1 = core.result.Result.Err ()
            ∧ (i5.val < -2147483648 ∨ 2147483647 < i5.val)) := by assumption
      have hr2_try : (∃ y, r2 = core.result.Result.Ok y ∧ y.val = i7.val)
          ∨ (r2 = core.result.Result.Err ()
            ∧ (i7.val < -2147483648 ∨ 2147483647 < i7.val)) := by assumption
      have htl_val : tick_low.val = i5.val := by
        rcases hr1_try with ⟨y, hy, hyv⟩ | ⟨herr, -⟩
        · rw [hy] at r1_post
          injection r1_post with h
          rw [← h, hyv]
        · rw [herr] at r1_post
          injection r1_post
      have hth_val : tick_high.val = i7.val := by
        rcases hr2_try with ⟨y, hy, hyv⟩ | ⟨herr, -⟩
        · rw [hy] at r2_post
          injection r2_post with h
          rw [← h, hyv]
        · rw [herr] at r2_post
          injection r2_post
      have hle : actual_tick_high_sqrt_price_x64.val ≤ p.val := by
        have h : actual_tick_high_sqrt_price_x64 ≤ p := by assumption
        exact h
      apply conclude (by rw [hth_val]; exact ha.2.2.1)
        (by rw [hth_val]; exact ha.2.2.2.1)
      · rw [actual_tick_high_sqrt_price_x64_post] at hle
        exact hle
      · rcases ha.2.2.2.2.2.2.2 with h | h
        · left
          rw [hth_val, h]
        · right
          rw [hth_val]
          exact h
    · -- actual price > p case
      have hb := log2p_bounds hm_lo hm_hi (by omega)
        log2p_integer_x32_post log2p_fraction_x64_post
        log2p_fraction_x32_post log2p_x32_post
      have ha := analysis_of_posts hlo hhi rfl log2p_fraction_x64_post
        (floor_low_eq log2p_fraction_x64_post hb.1 logbp_x64_post
          i4_post i5_post)
        (floor_high_eq log2p_fraction_x64_post hb.1 logbp_x64_post
          i6_post i7_post)
      have hr1_try : (∃ y, r1 = core.result.Result.Ok y ∧ y.val = i5.val)
          ∨ (r1 = core.result.Result.Err ()
            ∧ (i5.val < -2147483648 ∨ 2147483647 < i5.val)) := by assumption
      have hr2_try : (∃ y, r2 = core.result.Result.Ok y ∧ y.val = i7.val)
          ∨ (r2 = core.result.Result.Err ()
            ∧ (i7.val < -2147483648 ∨ 2147483647 < i7.val)) := by assumption
      have htl_val : tick_low.val = i5.val := by
        rcases hr1_try with ⟨y, hy, hyv⟩ | ⟨herr, -⟩
        · rw [hy] at r1_post
          injection r1_post with h
          rw [← h, hyv]
        · rw [herr] at r1_post
          injection r1_post
      have hth_val : tick_high.val = i7.val := by
        rcases hr2_try with ⟨y, hy, hyv⟩ | ⟨herr, -⟩
        · rw [hy] at r2_post
          injection r2_post with h
          rw [← h, hyv]
        · rw [herr] at r2_post
          injection r2_post
      have hne : tick_low ≠ tick_high := by assumption
      have hgt : p.val < actual_tick_high_sqrt_price_x64.val := by
        have h : ¬ actual_tick_high_sqrt_price_x64 ≤ p := by assumption
        have h' : ¬ actual_tick_high_sqrt_price_x64.val ≤ p.val := h
        omega
      rw [actual_tick_high_sqrt_price_x64_post, hth_val] at hgt
      have hval_ne : i5.val ≠ i7.val := by
        intro h
        apply hne
        apply IScalar.eq_of_val_eq
        rw [htl_val, hth_val, h]
      have hth_eq : i7.val = i5.val + 1 := by omega
      have htl_lo : -443636 ≤ i5.val := by
        by_contra hlt
        push_neg at hlt
        have hi5 : i5.val = -443637 := by omega
        have hi7 : i7.val = -443636 := by omega
        rw [hi7, priceOf_neg_max] at hgt
        omega
      apply conclude (by rw [htl_val]; exact htl_lo)
        (by rw [htl_val]; exact ha.2.1)
      · rcases ha.2.2.2.2.2.2.1 with h | h
        · omega
        · rw [htl_val]
          exact h.le
      · right
        rw [htl_val, ← hth_eq]
        exact hgt
  · rw [if_neg (by
      show ¬ (64 : ℕ) ≤ msb.val
      omega : ¬ msb ≥ 64#u32)]
    step*
    · have hr0 := r0_shl (P := p.val) (m := Nat.log2 p.val) (r := r.val)
        (by omega) h2m_le hp_lt (by rw [r_post, x_post, hmsb_val])
      exact hr0.1
    · have hr0 := r0_shl (P := p.val) (m := Nat.log2 p.val) (r := r.val)
        (by omega) h2m_le hp_lt (by rw [r_post, x_post, hmsb_val])
      exact hr0.2.1
    · have hr0 := r0_shl (P := p.val) (m := Nat.log2 p.val) (r := r.val)
        (by omega) h2m_le hp_lt (by rw [r_post, x_post, hmsb_val])
      exact hr0.2.2.1
    · have hr0 := r0_shl (P := p.val) (m := Nat.log2 p.val) (r := r.val)
        (by omega) h2m_le hp_lt (by rw [r_post, x_post, hmsb_val])
      exact hr0.2.2.2
    · -- integer + fraction ≤ I128.max
      have hb := integer_frac_bounds hm_lo hm_hi (by omega)
        log2p_integer_x32_post log2p_fraction_x64_post
        log2p_fraction_x32_post
      simp only [I128.max, IScalar.max, IScalarTy.numBits]
      norm_num [I128.numBits, IScalarTy.numBits] at *
      linarith [hb.2.2.2]
    · -- I128.min ≤ log2p_x32 * C
      have hb := log2p_bounds hm_lo hm_hi (by omega)
        log2p_integer_x32_post log2p_fraction_x64_post
        log2p_fraction_x32_post log2p_x32_post
      simp only [I128.min, IScalar.min, IScalarTy.numBits]
      have hC : ((59543866431248#i128 : I128).val : ℤ) = 59543866431248 := by
        decide
      rw [hC]
      norm_num [I128.numBits, IScalarTy.numBits] at *
      nlinarith [hb.2.1, hb.2.2,
        mul_le_mul_of_nonneg_right hb.2.1
          (show (0 : ℤ) ≤ 59543866431248 by norm_num)]
    · -- log2p_x32 * C ≤ I128.max
      have hb := log2p_bounds hm_lo hm_hi (by omega)
        log2p_integer_x32_post log2p_fraction_x64_post
        log2p_fraction_x32_post log2p_x32_post
      simp only [I128.max, IScalar.max, IScalarTy.numBits]
      have hC : ((59543866431248#i128 : I128).val : ℤ) = 59543866431248 := by
        decide
      rw [hC]
      norm_num [I128.numBits, IScalarTy.numBits] at *
      nlinarith [hb.2.1, hb.2.2,
        mul_le_mul_of_nonneg_right hb.2.2
          (show (0 : ℤ) ≤ 59543866431248 by norm_num)]
    · -- I128.min ≤ logbp_x64 - LO
      have hb := log2p_bounds hm_lo hm_hi (by omega)
        log2p_integer_x32_post log2p_fraction_x64_post
        log2p_fraction_x32_post log2p_x32_post
      simp only [I128.min, IScalar.min, IScalarTy.numBits]
      have hLO : ((184467440737095516#i128 : I128).val : ℤ)
          = 184467440737095516 := by decide
      rw [hLO, logbp_x64_post]
      norm_num [I128.numBits, IScalarTy.numBits] at *
      nlinarith [hb.2.1, hb.2.2,
        mul_le_mul_of_nonneg_right hb.2.1
          (show (0 : ℤ) ≤ 59543866431248 by norm_num)]
    · -- ∃ v, r1 = Ok v
      have hb := log2p_bounds hm_lo hm_hi (by omega)
        log2p_integer_x32_post log2p_fraction_x64_post
        log2p_fraction_x32_post log2p_x32_post
      have ha := analysis_of_posts hlo hhi rfl log2p_fraction_x64_post
        (floor_low_eq log2p_fraction_x64_post hb.1 logbp_x64_post
          i4_post i5_post) rfl
      rcases r1_post with ⟨y, hy, -⟩ | ⟨-, herr⟩
      · exact ⟨y, hy⟩
      · omega
    · -- ∃ v, r2 = Ok v
      have hb := log2p_bounds hm_lo hm_hi (by omega)
        log2p_integer_x32_post log2p_fraction_x64_post
        log2p_fraction_x32_post log2p_x32_post
      have ha := analysis_of_posts hlo hhi rfl log2p_fraction_x64_post
        (floor_low_eq log2p_fraction_x64_post hb.1 logbp_x64_post
          i4_post i5_post)
        (floor_high_eq log2p_fraction_x64_post hb.1 logbp_x64_post
          i6_post i7_post)
      rcases r2_post with ⟨y, hy, -⟩ | ⟨-, herr⟩
      · exact ⟨y, hy⟩
      · omega
    · -- tick_low = tick_high case
      have hb := log2p_bounds hm_lo hm_hi (by omega)
        log2p_integer_x32_post log2p_fraction_x64_post
        log2p_fraction_x32_post log2p_x32_post
      have ha := analysis_of_posts hlo hhi rfl log2p_fraction_x64_post
        (floor_low_eq log2p_fraction_x64_post hb.1 logbp_x64_post
          i4_post i5_post)
        (floor_high_eq log2p_fraction_x64_post hb.1 logbp_x64_post
          i6_post i7_post)
      have hr1_try : (∃ y, r1 = core.result.Result.Ok y ∧ y.val = i5.val)
          ∨ (r1 = core.result.Result.Err ()
            ∧ (i5.val < -2147483648 ∨ 2147483647 < i5.val)) := by assumption
      have hr2_try : (∃ y, r2 = core.result.Result.Ok y ∧ y.val = i7.val)
          ∨ (r2 = core.result.Result.Err ()
            ∧ (i7.val < -2147483648 ∨ 2147483647 < i7.val)) := by assumption
      have htl_val : tick_low.val = i5.val := by
        rcases hr1_try with ⟨y, hy, hyv⟩ | ⟨herr, -⟩
        · rw [hy] at r1_post
          injection r1_post with h
          rw [← h, hyv]
        · rw [herr] at r1_post
          injection r1_post
      have hth_val : tick_high.val = i7.val := by
        rcases hr2_try with ⟨y, hy, hyv⟩ | ⟨herr, -⟩
        · rw [hy] at r2_post
          injection r2_post with h
          rw [← h, hyv]
        · rw [herr] at r2_post
          injection r2_post
      have heq : tick_low = tick_high := by assumption
      have hval_eq : i5.val = i7.val := by
        rw [← htl_val, ← hth_val, heq]
      apply conclude (by rw [hth_val]; exact ha.2.2.1) (by rw [hth_val]; exact ha.2.2.2.1)
      · rcases ha.2.2.2.2.2.2.1 with h | h
        · omega
        · rw [hth_val, ← hval_eq]
          exact h.le
      · rcases ha.2.2.2.2.2.2.2 with h | h
        · left
          rw [hth_val, h]
        · right
          rw [hth_val]
          exact h
    · -- sqrt precondition
      have hb := log2p_bounds hm_lo hm_hi (by omega)
        log2p_integer_x32_post log2p_fraction_x64_post
        log2p_fraction_x32_post log2p_x32_post
      have ha := analysis_of_posts hlo hhi rfl log2p_fraction_x64_post
        (floor_low_eq log2p_fraction_x64_post hb.1 logbp_x64_post
          i4_post i5_post)
        (floor_high_eq log2p_fraction_x64_post hb.1 logbp_x64_post
          i6_post i7_post)
      have hr2_try : (∃ y, r2 = core.result.Result.Ok y ∧ y.val = i7.val)
          ∨ (r2 = core.result.Result.Err ()
            ∧ (i7.val < -2147483648 ∨ 2147483647 < i7.val)) := by assumption
      have hth_val : tick_high.val = i7.val := by
        rcases hr2_try with ⟨y, hy, hyv⟩ | ⟨herr, -⟩
        · rw [hy] at r2_post
          injection r2_post with h
          rw [← h, hyv]
        · rw [herr] at r2_post
          injection r2_post
      rw [hth_val]
      exact ha.2.2.1
    · -- sqrt precondition upper
      have hb := log2p_bounds hm_lo hm_hi (by omega)
        log2p_integer_x32_post log2p_fraction_x64_post
        log2p_fraction_x32_post log2p_x32_post
      have ha := analysis_of_posts hlo hhi rfl log2p_fraction_x64_post
        (floor_low_eq log2p_fraction_x64_post hb.1 logbp_x64_post
          i4_post i5_post)
        (floor_high_eq log2p_fraction_x64_post hb.1 logbp_x64_post
          i6_post i7_post)
      have hr2_try : (∃ y, r2 = core.result.Result.Ok y ∧ y.val = i7.val)
          ∨ (r2 = core.result.Result.Err ()
            ∧ (i7.val < -2147483648 ∨ 2147483647 < i7.val)) := by assumption
      have hth_val : tick_high.val = i7.val := by
        rcases hr2_try with ⟨y, hy, hyv⟩ | ⟨herr, -⟩
        · rw [hy] at r2_post
          injection r2_post with h
          rw [← h, hyv]
        · rw [herr] at r2_post
          injection r2_post
      rw [hth_val]
      exact ha.2.2.2.1
    · -- actual price ≤ p case
      have hb := log2p_bounds hm_lo hm_hi (by omega)
        log2p_integer_x32_post log2p_fraction_x64_post
        log2p_fraction_x32_post log2p_x32_post
      have ha := analysis_of_posts hlo hhi rfl log2p_fraction_x64_post
        (floor_low_eq log2p_fraction_x64_post hb.1 logbp_x64_post
          i4_post i5_post)
        (floor_high_eq log2p_fraction_x64_post hb.1 logbp_x64_post
          i6_post i7_post)
      have hr1_try : (∃ y, r1 = core.result.Result.Ok y ∧ y.val = i5.val)
          ∨ (r1 = core.result.Result.Err ()
            ∧ (i5.val < -2147483648 ∨ 2147483647 < i5.val)) := by assumption
      have hr2_try : (∃ y, r2 = core.result.Result.Ok y ∧ y.val = i7.val)
          ∨ (r2 = core.result.Result.Err ()
            ∧ (i7.val < -2147483648 ∨ 2147483647 < i7.val)) := by assumption
      have htl_val : tick_low.val = i5.val := by
        rcases hr1_try with ⟨y, hy, hyv⟩ | ⟨herr, -⟩
        · rw [hy] at r1_post
          injection r1_post with h
          rw [← h, hyv]
        · rw [herr] at r1_post
          injection r1_post
      have hth_val : tick_high.val = i7.val := by
        rcases hr2_try with ⟨y, hy, hyv⟩ | ⟨herr, -⟩
        · rw [hy] at r2_post
          injection r2_post with h
          rw [← h, hyv]
        · rw [herr] at r2_post
          injection r2_post
      have hle : actual_tick_high_sqrt_price_x64.val ≤ p.val := by
        have h : actual_tick_high_sqrt_price_x64 ≤ p := by assumption
        exact h
      apply conclude (by rw [hth_val]; exact ha.2.2.1)
        (by rw [hth_val]; exact ha.2.2.2.1)
      · rw [actual_tick_high_sqrt_price_x64_post] at hle
        exact hle
      · rcases ha.2.2.2.2.2.2.2 with h | h
        · left
          rw [hth_val, h]
        · right
          rw [hth_val]
          exact h
    · -- actual price > p case
      have hb := log2p_bounds hm_lo hm_hi (by omega)
        log2p_integer_x32_post log2p_fraction_x64_post
        log2p_fraction_x32_post log2p_x32_post
      have ha := analysis_of_posts hlo hhi rfl log2p_fraction_x64_post
        (floor_low_eq log2p_fraction_x64_post hb.1 logbp_x64_post
          i4_post i5_post)
        (floor_high_eq log2p_fraction_x64_post hb.1 logbp_x64_post
          i6_post i7_post)
      have hr1_try : (∃ y, r1 = core.result.Result.Ok y ∧ y.val = i5.val)
          ∨ (r1 = core.result.Result.Err ()
            ∧ (i5.val < -2147483648 ∨ 2147483647 < i5.val)) := by assumption
      have hr2_try : (∃ y, r2 = core.result.Result.Ok y ∧ y.val = i7.val)
          ∨ (r2 = core.result.Result.Err ()
            ∧ (i7.val < -2147483648 ∨ 2147483647 < i7.val)) := by assumption
      have htl_val : tick_low.val = i5.val := by
        rcases hr1_try with ⟨y, hy, hyv⟩ | ⟨herr, -⟩
        · rw [hy] at r1_post
          injection r1_post with h
          rw [← h, hyv]
        · rw [herr] at r1_post
          injection r1_post
      have hth_val : tick_high.val = i7.val := by
        rcases hr2_try with ⟨y, hy, hyv⟩ | ⟨herr, -⟩
        · rw [hy] at r2_post
          injection r2_post with h
          rw [← h, hyv]
        · rw [herr] at r2_post
          injection r2_post
      have hne : tick_low ≠ tick_high := by assumption
      have hgt : p.val < actual_tick_high_sqrt_price_x64.val := by
        have h : ¬ actual_tick_high_sqrt_price_x64 ≤ p := by assumption
        have h' : ¬ actual_tick_high_sqrt_price_x64.val ≤ p.val := h
        omega
      rw [actual_tick_high_sqrt_price_x64_post, hth_val] at hgt
      have hval_ne : i5.val ≠ i7.val := by
        intro h
        apply hne
        apply IScalar.eq_of_val_eq
        rw [htl_val, hth_val, h]
      have hth_eq : i7.val = i5.val + 1 := by omega
      have htl_lo : -443636 ≤ i5.val := by
        by_contra hlt
        push_neg at hlt
        have hi5 : i5.val = -443637 := by omega
        have hi7 : i7.val = -443636 := by omega
        rw [hi7, priceOf_neg_max] at hgt
        omega
      apply conclude (by rw [htl_val]; exact htl_lo)
        (by rw [htl_val]; exact ha.2.1)
      · rcases ha.2.2.2.2.2.2.1 with h | h
        · omega
        · rw [htl_val]
          exact h.le
      · right
        rw [htl_val, ← hth_eq]
        exact hgt

end B032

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
  obtain ⟨t, ht_eq, ht⟩ := B031.spec_exists_eq (B032.main_spec p hlo hhi)
  exact ⟨t, ht_eq, ht⟩
