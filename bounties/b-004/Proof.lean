import LeanMultisig.Model.StateMachine

open LeanMultisig.Model

/-- One `spendingLimitUse` step never moves `lastReset` backwards. -/
theorem slu_lastReset_mono {sl sl' : SpendingLimit} {a n : Nat}
    (h : spendingLimitUse sl a n = .ok sl') :
    sl.lastReset ≤ sl'.lastReset := by
  unfold spendingLimitUse at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · cases h
      exact Nat.le_add_right _ _
  · split at h
    · cases h
    · cases h
      exact Nat.le_refl _

/-- If `lastReset` is unchanged by a step, the step took the non-reset branch and so the
used amount is exactly the drop in `remainingAmount`. -/
theorem slu_noreset {sl sl' : SpendingLimit} {a n : Nat}
    (h : spendingLimitUse sl a n = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    sl'.remainingAmount + a = sl.remainingAmount := by
  unfold spendingLimitUse at h
  dsimp only at h
  by_cases hreset :
      (sl.periodSeconds > 0 && n > sl.lastReset && n - sl.lastReset > sl.periodSeconds) = true
  · exfalso
    have hc : 0 < sl.periodSeconds ∧ sl.lastReset < n ∧ sl.periodSeconds < n - sl.lastReset := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hreset
    have hone : 1 ≤ (n - sl.lastReset) / sl.periodSeconds :=
      (Nat.one_le_div_iff hc.1).mpr (Nat.le_of_lt hc.2.2)
    have hpos : 0 < (n - sl.lastReset) / sl.periodSeconds * sl.periodSeconds :=
      Nat.mul_pos hone hc.1
    simp only [hreset, ↓reduceIte] at h
    split at h
    · cases h
    · cases h
      simp only at hsame
      omega
  · simp only [hreset, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · cases h
      rename_i hle
      simp only at hsame ⊢
      omega

/-- `lastReset` is monotone along a successful fold. -/
theorem slu_fold_lastReset_mono :
    ∀ (uses : List (Nat × Nat)) (sl sl' : SpendingLimit),
      uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl' →
      sl.lastReset ≤ sl'.lastReset := by
  intro uses
  induction uses with
  | nil =>
    intro sl sl' h
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact Nat.le_refl _
  | cons u us ih =>
    intro sl sl' h
    simp only [List.foldlM_cons] at h
    cases hs : spendingLimitUse sl u.1 u.2 with
    | error e =>
      rw [hs] at h
      simp only [bind, Except.bind] at h
      cases h
    | ok s1 =>
      rw [hs] at h
      simp only [bind, Except.bind] at h
      exact Nat.le_trans (slu_lastReset_mono hs) (ih s1 sl' h)

/-- Exact accounting: with no reset along the way, uses sum to the drop in budget. -/
theorem slu_fold_exact :
    ∀ (uses : List (Nat × Nat)) (sl sl' : SpendingLimit),
      uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl' →
      sl'.lastReset = sl.lastReset →
      (uses.map Prod.fst).sum + sl'.remainingAmount = sl.remainingAmount := by
  intro uses
  induction uses with
  | nil =>
    intro sl sl' h _
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp
  | cons u us ih =>
    intro sl sl' h hsame
    simp only [List.foldlM_cons] at h
    cases hs : spendingLimitUse sl u.1 u.2 with
    | error e =>
      rw [hs] at h
      simp only [bind, Except.bind] at h
      cases h
    | ok s1 =>
      rw [hs] at h
      simp only [bind, Except.bind] at h
      have h1 : sl.lastReset ≤ s1.lastReset := slu_lastReset_mono hs
      have h2 : s1.lastReset ≤ sl'.lastReset := slu_fold_lastReset_mono us s1 sl' h
      have e1 : s1.lastReset = sl.lastReset := by omega
      have e2 : sl'.lastReset = s1.lastReset := by omega
      have hstep : s1.remainingAmount + u.1 = sl.remainingAmount := slu_noreset hs e1
      have htail := ih s1 sl' h e2
      simp only [List.map_cons, List.sum_cons]
      omega

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  have := slu_fold_exact uses sl sl' h hsame
  omega
