import Foundra.AuraRehearsal

namespace B011
open Foundra.AuraRehearsal

def zc (ts : List Nat) (os : List Offer) : Nat := (List.zipWith (fun t o => t * o.price) ts os).sum

theorem zc_cons (t : Nat) (ts : List Nat) (o : Offer) (os : List Offer) :
    zc (t :: ts) (o :: os) = t * o.price + zc ts os := by
  simp [zc, List.zipWith_cons_cons, List.sum_cons]

def Fits (ts : List Nat) (os : List Offer) : Prop := ts.length = os.length ∧ ∀ p ∈ ts.zip os, p.1 ≤ p.2.available

theorem fits_cons {t : Nat} {ts : List Nat} {o : Offer} {os : List Offer} :
    Fits (t :: ts) (o :: os) ↔ t ≤ o.available ∧ Fits ts os := by
  simp [Fits, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
  constructor
  · rintro ⟨hl, h1, h2⟩; exact ⟨h1, hl, h2⟩
  · rintro ⟨h1, hl, h2⟩; exact ⟨hl, h1, h2⟩

theorem reduce : ∀ (rest : List Offer) (ts : List Nat), Fits ts rest →
    ∀ (d p : Nat), (∀ o ∈ rest, p ≤ o.price) → d ≤ ts.sum →
    ∃ ts', Fits ts' rest ∧ ts'.sum + d = ts.sum ∧ zc ts' rest + d * p ≤ zc ts rest := by
  intro rest
  induction rest with
  | nil =>
    intro ts hf d p _ hd
    have : ts = [] := List.eq_nil_of_length_eq_zero hf.1
    subst this
    have hd0 : d = 0 := by simp at hd; omega
    subst hd0
    exact ⟨[], ⟨rfl, by simp⟩, by simp, by simp [zc]⟩
  | cons o rest ih =>
    intro ts hf d p hp hd
    cases ts with
    | nil => exact absurd hf.1 (by simp)
    | cons t ts =>
    obtain ⟨ht, hfs⟩ := fits_cons.mp hf
    simp only [List.sum_cons] at hd
    have hpo : p ≤ o.price := hp o (List.mem_cons_self ..)
    obtain ⟨ts'', hf'', hs'', hc''⟩ := ih ts hfs (d - min d t) p (fun x hx => hp x (List.mem_cons_of_mem _ hx)) (by omega)
    refine ⟨(t - min d t) :: ts'', fits_cons.mpr ⟨by omega, hf''⟩, ?_, ?_⟩
    · simp only [List.sum_cons]; omega
    · rw [zc_cons, zc_cons]
      have e1 : (t - min d t) * o.price + min d t * o.price = t * o.price := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.min_le_right _ _)]
      have e2 : (d - min d t) * p + min d t * p = d * p := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.min_le_left _ _)]
      have e3 : min d t * p ≤ min d t * o.price := Nat.mul_le_mul_left _ hpo
      omega

theorem core (book : List Offer) : ∀ (quantity : Nat) (fill : List Nat),
    book.Pairwise (fun a b => a.price ≤ b.price) → Fits fill book →
    fill.sum = quantity - (sweep book quantity).1 → (sweep book quantity).2 ≤ zc fill book := by
  induction book with
  | nil => intro q fill _ _ _; simp [sweep]
  | cons o rest ih =>
    intro quantity fill sorted hf same
    cases fill with
    | nil => exact absurd hf.1 (by simp)
    | cons t ts =>
    obtain ⟨ht, hts⟩ := fits_cons.mp hf
    rw [List.pairwise_cons] at sorted
    obtain ⟨hhead, hrest⟩ := sorted
    have hsw : sweep (o :: rest) quantity =
        ((sweep rest (quantity - min quantity o.available)).1,
         min quantity o.available * o.price + (sweep rest (quantity - min quantity o.available)).2) := by
      simp only [sweep]
    rw [hsw] at same ⊢
    simp only [List.sum_cons] at same
    have hu : (sweep rest (quantity - min quantity o.available)).1 ≤ quantity - min quantity o.available := by
      rw [sweepUnfilled]; exact Nat.sub_le _ _
    have hta : t ≤ min quantity o.available := Nat.le_min.mpr ⟨by omega, ht⟩
    obtain ⟨ts', hf', hs', hc'⟩ := reduce rest ts hts (min quantity o.available - t) o.price hhead (by omega)
    have hih := ih (quantity - min quantity o.available) ts' hrest hf' (by omega)
    rw [zc_cons]
    have e : t * o.price + (min quantity o.available - t) * o.price = min quantity o.available * o.price := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hta]
    dsimp only
    omega

theorem main (book : List Offer) (quantity : Nat) (fill : List Nat)
    (sorted : book.Pairwise (fun a b => a.price ≤ b.price))
    (sameLength : fill.length = book.length)
    (fits : ∀ p ∈ fill.zip book, p.1 ≤ p.2.available)
    (same : fill.sum = quantity - (sweep book quantity).1) :
    (sweep book quantity).2 ≤ (List.zipWith (fun t o => t * o.price) fill book).sum :=
  core book quantity fill sorted ⟨sameLength, fits⟩ same

end B011

open Foundra.AuraRehearsal in
theorem Foundra.AuraRehearsal.sweepCostsNoMoreThanAnyFill (book : List Offer) (quantity : Nat) (fill : List Nat)
    (sorted : book.Pairwise (fun a b => a.price ≤ b.price))
    (sameLength : fill.length = book.length)
    (fits : ∀ p ∈ fill.zip book, p.1 ≤ p.2.available)
    (same : fill.sum = quantity - (sweep book quantity).1) :
    (sweep book quantity).2 ≤ (List.zipWith (fun t o => t * o.price) fill book).sum := by
  first
    | exact B011.main ..
    | (apply B011.main <;> assumption)
    | (intros; apply B011.main <;> assumption)
    | (intros; apply B011.main <;> first | assumption | omega | simp_all)
