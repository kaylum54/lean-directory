import LeanMultisig.Model.StateMachine

namespace LeanMultisig.Model

private theorem spendingLimitUse_lastReset_and_remaining
    (sl sl' : SpendingLimit) (useAmount now : Nat)
    (h : spendingLimitUse sl useAmount now = .ok sl') :
    sl.lastReset ≤ sl'.lastReset ∧
      (sl.lastReset < sl'.lastReset ∨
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
    · simp [hgt] at h
      cases h
      simp only
      have hperiods : 1 ≤ (now - sl.lastReset) / sl.periodSeconds :=
        Nat.div_pos (by omega) hc.1
      have hmul : 0 < (now - sl.lastReset) / sl.periodSeconds * sl.periodSeconds :=
        Nat.mul_pos hperiods hc.1
      omega
  · simp only [hreset, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hgt : useAmount > sl.remainingAmount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      simp only
      omega

private theorem spendingLimitUses_lastReset_and_remaining :
    ∀ (uses : List (Nat × Nat)) (sl sl' : SpendingLimit),
      uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl' →
      sl.lastReset ≤ sl'.lastReset ∧
        (sl.lastReset < sl'.lastReset ∨
          (uses.map Prod.fst).sum + sl'.remainingAmount = sl.remainingAmount)
  | [], sl, sl', h => by
      have heq : sl = sl' := Except.ok.inj h
      subst heq
      simp
  | u :: uses, sl, sl', h => by
      cases hstep : spendingLimitUse sl u.1 u.2 with
      | error e =>
          rw [List.foldlM_cons, hstep] at h
          cases h
      | ok sl₁ =>
          rw [List.foldlM_cons, hstep] at h
          have hone := spendingLimitUse_lastReset_and_remaining sl sl₁ u.1 u.2 hstep
          have hrest := spendingLimitUses_lastReset_and_remaining uses sl₁ sl' h
          constructor
          · omega
          · cases hone.2 with
            | inl hlt => exact Or.inl (by omega)
            | inr heq =>
                cases hrest.2 with
                | inl hlt => exact Or.inl (by omega)
                | inr heq' =>
                    refine Or.inr ?_
                    simp only [List.map_cons, List.sum_cons]
                    omega

end LeanMultisig.Model

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  have hmain := LeanMultisig.Model.spendingLimitUses_lastReset_and_remaining uses sl sl' h
  cases hmain.2 with
  | inl hlt => omega
  | inr heq => omega
