import LeanMultisig.Model.StateMachine

namespace LeanMultisig.Model

theorem sl_step (sl s1 : SpendingLimit) (a now : Nat)
    (h : spendingLimitUse sl a now = .ok s1) :
    s1.amount = sl.amount ∧ s1.periodSeconds = sl.periodSeconds ∧
    sl.lastReset ≤ s1.lastReset ∧
    (s1.lastReset = sl.lastReset →
      a ≤ sl.remainingAmount ∧ s1.remainingAmount = sl.remainingAmount - a) := by
  unfold spendingLimitUse at h
  dsimp only at h
  by_cases hreset : (sl.periodSeconds > 0 && now > sl.lastReset && now - sl.lastReset > sl.periodSeconds) = true
  · simp only [hreset, ↓reduceIte] at h
    have hc : sl.periodSeconds > 0 ∧ now > sl.lastReset ∧ now - sl.lastReset > sl.periodSeconds := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hreset
    by_cases hgt : a > sl.amount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      obtain ⟨hp, _, hgap⟩ := hc
      have hdiv : 1 ≤ (now - sl.lastReset) / sl.periodSeconds :=
        (Nat.le_div_iff_mul_le hp).2 (by omega)
      have hmul : sl.periodSeconds ≤ (now - sl.lastReset) / sl.periodSeconds * sl.periodSeconds := by
        calc sl.periodSeconds = 1 * sl.periodSeconds := (Nat.one_mul _).symm
          _ ≤ _ := Nat.mul_le_mul_right _ hdiv
      refine ⟨rfl, rfl, ?_, ?_⟩
      · simp only; omega
      · intro heq
        simp only at heq
        omega
  · simp only [hreset, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hgt : a > sl.remainingAmount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      refine ⟨rfl, rfl, Nat.le_refl _, ?_⟩
      intro _
      exact ⟨Nat.not_lt.mp hgt, rfl⟩

theorem fold_aux (uses : List (Nat × Nat)) :
    ∀ (sl sl' : SpendingLimit),
    uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl' →
    sl.lastReset ≤ sl'.lastReset ∧
    (sl'.lastReset = sl.lastReset →
      (uses.map Prod.fst).sum ≤ sl.remainingAmount ∧
      sl'.remainingAmount = sl.remainingAmount - (uses.map Prod.fst).sum) := by
  induction uses with
  | nil =>
    intro sl sl' h
    simp only [List.foldlM] at h
    injection h with h'
    subst h'
    simp
  | cons u us ih =>
    intro sl sl' h
    simp only [List.foldlM] at h
    cases hs : spendingLimitUse sl u.1 u.2 with
    | error e => rw [hs] at h; cases h
    | ok s1 =>
      simp [hs] at h
      obtain ⟨_, _, hle1, hstep⟩ := sl_step sl s1 u.1 u.2 hs
      obtain ⟨hle2, hrest⟩ := ih s1 sl' h
      refine ⟨Nat.le_trans hle1 hle2, ?_⟩
      intro heq
      have h1 : s1.lastReset = sl.lastReset := by omega
      have h2 : sl'.lastReset = s1.lastReset := by omega
      obtain ⟨hu, hrem⟩ := hstep h1
      obtain ⟨hsum, hrem'⟩ := hrest h2
      simp only [List.map_cons, List.sum_cons]
      constructor
      · omega
      · omega

end LeanMultisig.Model

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  exact ((LeanMultisig.Model.fold_aux uses sl sl' h).2 hsame).1
