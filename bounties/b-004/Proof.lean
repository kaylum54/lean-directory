import LeanMultisig.Model.StateMachine

open LeanMultisig.Model

namespace LeanMultisig.Model

/-- One successful use never moves `lastReset` backwards. -/
theorem step_lastReset_le (sl sl' : SpendingLimit) (a n : Nat)
    (h : spendingLimitUse sl a n = .ok sl') : sl.lastReset ≤ sl'.lastReset := by
  unfold spendingLimitUse at h
  dsimp only at h
  by_cases hreset : (sl.periodSeconds > 0 && n > sl.lastReset && n - sl.lastReset > sl.periodSeconds) = true
  · simp only [hreset, ↓reduceIte] at h
    split at h
    · cases h
    · cases h
      simp only
      omega
  · simp only [hreset, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · cases h
      simp only
      omega

/-- A successful use that leaves `lastReset` unchanged spends at most the remaining
amount and subtracts exactly that amount. -/
theorem step_no_reset (sl sl' : SpendingLimit) (a n : Nat)
    (h : spendingLimitUse sl a n = .ok sl')
    (heq : sl'.lastReset = sl.lastReset) :
    a ≤ sl.remainingAmount ∧ sl'.remainingAmount = sl.remainingAmount - a := by
  unfold spendingLimitUse at h
  dsimp only at h
  by_cases hreset : (sl.periodSeconds > 0 && n > sl.lastReset && n - sl.lastReset > sl.periodSeconds) = true
  · simp only [hreset, ↓reduceIte] at h
    have hc : sl.periodSeconds > 0 ∧ n > sl.lastReset ∧ n - sl.lastReset > sl.periodSeconds := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hreset
    split at h
    · cases h
    · cases h
      have hp : 0 < sl.periodSeconds := hc.1
      have hlt : sl.periodSeconds < n - sl.lastReset := hc.2.2
      have hdiv : 0 < (n - sl.lastReset) / sl.periodSeconds := Nat.div_pos (by omega) hp
      have hmul : 0 < (n - sl.lastReset) / sl.periodSeconds * sl.periodSeconds :=
        Nat.mul_pos hdiv hp
      simp only at heq
      omega
  · simp only [hreset, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · cases h
      constructor
      · omega
      · rfl

/-- Folding successful uses keeps `lastReset` from going backwards, and when it ends
where it started, the spent total fits in the starting remaining amount. -/
theorem fold_aux : ∀ (uses : List (Nat × Nat)) (sl sl' : SpendingLimit),
    uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl' →
    (sl.lastReset ≤ sl'.lastReset) ∧
    (sl'.lastReset = sl.lastReset → (uses.map Prod.fst).sum ≤ sl.remainingAmount) := by
  intro uses
  induction uses with
  | nil =>
      intro sl sl' h
      simp only [List.foldlM_nil] at h
      have hh : Except.ok sl = Except.ok sl' := h
      cases hh
      exact ⟨Nat.le_refl _, by intro _; simp⟩
  | cons u us ih =>
      intro sl sl' h
      simp only [List.foldlM_cons] at h
      cases hstep : spendingLimitUse sl u.1 u.2 with
      | error e =>
          simp only [hstep] at h
          cases h
      | ok sl1 =>
          rw [hstep] at h
          obtain ⟨hmono, hbound⟩ := ih sl1 sl' h
          refine ⟨Nat.le_trans (step_lastReset_le sl sl1 u.1 u.2 hstep) hmono, ?_⟩
          intro heq
          have hmono1 := step_lastReset_le sl sl1 u.1 u.2 hstep
          have heq1 : sl1.lastReset = sl.lastReset := by omega
          obtain ⟨hle, hrem⟩ := step_no_reset sl sl1 u.1 u.2 hstep heq1
          have hsum := hbound (by omega)
          simp only [List.map_cons, List.sum_cons]
          omega

end LeanMultisig.Model

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  have := (LeanMultisig.Model.fold_aux uses sl sl' h).2 hsame
  exact this

#print axioms LeanMultisig.Model.spendingLimitUse_total_within_period
