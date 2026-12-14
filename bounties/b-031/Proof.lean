import OrcaWhirlpoolMath
import Mathlib.Tactic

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

theorem orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index_strictMono
    (t t' : Aeneas.Std.I32) (hlo : -443636 ≤ t.val) (hlt : t.val < t'.val)
    (hhi : t'.val ≤ 443636) :
    ∃ p p' : Aeneas.Std.U128,
      orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t =
        Aeneas.Std.Result.ok p ∧
      orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t' =
        Aeneas.Std.Result.ok p' ∧
      p.val < p'.val := by
  obtain ⟨p, hp_eq, hp_val⟩ := B031.exists_price hlo (by omega)
  obtain ⟨p', hp'_eq, hp'_val⟩ := B031.exists_price (by omega) hhi
  refine ⟨p, p', hp_eq, hp'_eq, ?_⟩
  rw [hp_val, hp'_val]
  exact B031.priceOf_strict hlo hlt hhi
