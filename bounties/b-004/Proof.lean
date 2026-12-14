import LeanMultisig.Model.StateMachine

namespace LeanMultisig.Model

private theorem spendingLimitUse_step (sl sl' : SpendingLimit) (useAmount now : Nat)
    (h : spendingLimitUse sl useAmount now = .ok sl') :
    sl.lastReset ≤ sl'.lastReset ∧
    (sl'.lastReset = sl.lastReset →
      useAmount + sl'.remainingAmount = sl.remainingAmount) := by
  unfold spendingLimitUse at h
  dsimp only at h
  by_cases hreset :
      (sl.periodSeconds > 0 && now > sl.lastReset &&
        now - sl.lastReset > sl.periodSeconds) = true
  · simp only [hreset, ↓reduceIte] at h
    have hc : sl.periodSeconds > 0 ∧ now > sl.lastReset ∧
        now - sl.lastReset > sl.periodSeconds := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hreset
    by_cases hgt : useAmount > sl.amount
    · simp [hgt] at h
    · simp only [hgt, ↓reduceIte] at h
      cases h
      simp only
      constructor
      · omega
      · intro heq
        have hper : 1 ≤ (now - sl.lastReset) / sl.periodSeconds := by
          rw [Nat.one_le_div_iff hc.1]
          omega
        have : sl.lastReset + (now - sl.lastReset) / sl.periodSeconds *
            sl.periodSeconds > sl.lastReset := by
          have hmul : 1 * sl.periodSeconds ≤
              (now - sl.lastReset) / sl.periodSeconds * sl.periodSeconds :=
            Nat.mul_le_mul_right _ hper
          omega
        omega
  · simp only [hreset, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hgt : useAmount > sl.remainingAmount
    · simp [hgt] at h
    · simp only [hgt, ↓reduceIte] at h
      cases h
      simp only
      constructor
      · omega
      · intro _
        omega

private theorem spendingLimitUse_fold (uses : List (Nat × Nat))
    (sl sl' : SpendingLimit)
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl') :
    sl.lastReset ≤ sl'.lastReset ∧
    (sl'.lastReset = sl.lastReset →
      (uses.map Prod.fst).sum ≤ sl.remainingAmount) := by
  induction uses generalizing sl with
  | nil =>
    simp only [List.foldlM_nil] at h
    cases h
    simp
  | cons u rest ih =>
    obtain ⟨a, t⟩ := u
    simp only [List.foldlM_cons] at h
    cases hstep : spendingLimitUse sl a t with
    | error e =>
      rw [hstep] at h
      cases h
    | ok s =>
      rw [hstep] at h
      obtain ⟨hmono, hsum⟩ := ih s h
      obtain ⟨hmono1, hstep'⟩ := spendingLimitUse_step sl s a t hstep
      constructor
      · omega
      · intro heq
        have hs : s.lastReset = sl.lastReset := by omega
        have hrest := hsum (by omega)
        have hone := hstep' hs
        simp only [List.map_cons, List.sum_cons]
        omega

theorem spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount :=
  (spendingLimitUse_fold uses sl sl' h).2 hsame

end LeanMultisig.Model
