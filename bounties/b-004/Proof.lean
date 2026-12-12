import LeanMultisig.Model.StateMachine

open LeanMultisig.Model

/-- One successful use never moves `lastReset` backwards, and if `lastReset` is unchanged
then no period reset happened, so the use was charged against the remaining amount. -/
private theorem spendingLimitUse_step_facts (sl sl' : SpendingLimit) (useAmount now : Nat)
    (h : spendingLimitUse sl useAmount now = .ok sl') :
    sl.lastReset ≤ sl'.lastReset ∧
      (sl'.lastReset = sl.lastReset →
        useAmount ≤ sl.remainingAmount ∧
          sl'.remainingAmount = sl.remainingAmount - useAmount) := by
  unfold spendingLimitUse at h
  dsimp only at h
  split at h
  · -- period reset branch: lastReset strictly increases
    rename_i hreset
    have hc : sl.periodSeconds > 0 ∧ now > sl.lastReset ∧
        now - sl.lastReset > sl.periodSeconds := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hreset
    split at h
    · cases h
    · cases h
      simp only
      have hperiods : 1 ≤ (now - sl.lastReset) / sl.periodSeconds :=
        (Nat.one_le_div_iff hc.1).2 (by omega)
      constructor
      · have : sl.periodSeconds ≤
            (now - sl.lastReset) / sl.periodSeconds * sl.periodSeconds :=
          Nat.le_mul_of_pos_left _ hperiods
        omega
      · intro heq
        have : sl.periodSeconds ≤
            (now - sl.lastReset) / sl.periodSeconds * sl.periodSeconds :=
          Nat.le_mul_of_pos_left _ hperiods
        omega
  · -- no reset branch
    split at h
    · cases h
    · rename_i hgt
      cases h
      simp only
      constructor
      · exact Nat.le_refl _
      · intro _
        exact ⟨by omega, trivial⟩

/-- Fold version: `lastReset` is monotone over a successful sequence of uses, and if it ends
where it started, the total used is bounded by the initial remaining amount. -/
private theorem spendingLimitUse_fold_facts :
    ∀ (uses : List (Nat × Nat)) (sl sl' : SpendingLimit),
      uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl' →
      sl.lastReset ≤ sl'.lastReset ∧
        (sl'.lastReset = sl.lastReset → (uses.map Prod.fst).sum ≤ sl.remainingAmount)
  | [], sl, sl', h => by
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨Nat.le_refl _, fun _ => Nat.zero_le _⟩
  | u :: uses, sl, sl', h => by
      rw [List.foldlM_cons] at h
      cases hstep : spendingLimitUse sl u.1 u.2 with
      | error e =>
          rw [hstep] at h
          cases h
      | ok sl₁ =>
          rw [hstep] at h
          simp only [bind, Except.bind] at h
          have h₁ := spendingLimitUse_step_facts sl sl₁ u.1 u.2 hstep
          have h₂ := spendingLimitUse_fold_facts uses sl₁ sl' h
          refine ⟨Nat.le_trans h₁.1 h₂.1, fun hsame => ?_⟩
          have hmid : sl₁.lastReset = sl.lastReset := by omega
          have huse := h₁.2 hmid
          have htail := h₂.2 (by omega)
          simp only [List.map_cons, List.sum_cons]
          omega

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount :=
  (spendingLimitUse_fold_facts uses sl sl' h).2 hsame
