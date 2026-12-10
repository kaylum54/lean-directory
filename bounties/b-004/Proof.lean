import LeanMultisig.Model.StateMachine

section Helpers

private theorem LeanMultisig.Model.except_bind_eq_ok {ε α β : Type} (x : Except ε α)
    (f : α → Except ε β) (b : β) :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

private theorem LeanMultisig.Model.spendingLimitUse_step (sl sl' : SpendingLimit)
    (useAmount now : Nat) (h : spendingLimitUse sl useAmount now = .ok sl') :
    sl.lastReset ≤ sl'.lastReset ∧
      (sl'.lastReset = sl.lastReset →
        useAmount ≤ sl.remainingAmount ∧ sl'.remainingAmount = sl.remainingAmount - useAmount) := by
  unfold spendingLimitUse at h
  dsimp only at h
  by_cases hreset :
      (sl.periodSeconds > 0 && now > sl.lastReset && now - sl.lastReset > sl.periodSeconds) = true
  · simp only [hreset, ↓reduceIte] at h
    have hc : sl.periodSeconds > 0 ∧ now > sl.lastReset ∧ now - sl.lastReset > sl.periodSeconds := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hreset
    by_cases hgt : useAmount > sl.amount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      have hdiv : 1 ≤ (now - sl.lastReset) / sl.periodSeconds :=
        Nat.div_pos (Nat.le_of_lt hc.2.2) hc.1
      have hp1 : 1 ≤ sl.periodSeconds := by omega
      have hprod : 1 ≤ ((now - sl.lastReset) / sl.periodSeconds) * sl.periodSeconds := by
        calc 1 = 1 * 1 := rfl
          _ ≤ ((now - sl.lastReset) / sl.periodSeconds) * sl.periodSeconds :=
            Nat.mul_le_mul hdiv hp1
      constructor
      · dsimp only; omega
      · intro heq; dsimp only at heq; omega
  · simp only [hreset, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hgt : useAmount > sl.remainingAmount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      exact ⟨Nat.le_refl _, fun _ => ⟨Nat.le_of_not_lt hgt, rfl⟩⟩

private theorem LeanMultisig.Model.foldlM_lastReset_le (uses : List (Nat × Nat))
    (sl sl' : SpendingLimit)
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl') :
    sl.lastReset ≤ sl'.lastReset := by
  induction uses generalizing sl with
  | nil =>
    simp only [List.foldlM, pure, Except.pure] at h
    cases h
    exact Nat.le_refl _
  | cons u rest ih =>
    simp only [List.foldlM] at h
    rw [LeanMultisig.Model.except_bind_eq_ok] at h
    obtain ⟨mid, h1, h2⟩ := h
    exact Nat.le_trans (LeanMultisig.Model.spendingLimitUse_step sl mid u.1 u.2 h1).1 (ih mid h2)

end Helpers

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  induction uses generalizing sl with
  | nil => simp
  | cons u rest ih =>
    simp only [List.foldlM] at h
    rw [LeanMultisig.Model.except_bind_eq_ok] at h
    obtain ⟨mid, h1, h2⟩ := h
    obtain ⟨hle1, hnoreset⟩ := LeanMultisig.Model.spendingLimitUse_step sl mid u.1 u.2 h1
    have hle2 := LeanMultisig.Model.foldlM_lastReset_le rest mid sl' h2
    have hmid_reset : mid.lastReset = sl.lastReset := by omega
    have hrem := hnoreset hmid_reset
    have ih_rest := ih mid h2 (hsame.trans hmid_reset.symm)
    simp
    omega
