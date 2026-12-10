import LeanMultisig.Model.StateMachine

open LeanMultisig.Model

namespace BountyB004

theorem step_lastReset_ge (sl sl' : SpendingLimit) (a now : Nat)
    (h : spendingLimitUse sl a now = .ok sl') : sl.lastReset ≤ sl'.lastReset := by
  unfold spendingLimitUse at h
  dsimp only at h
  split at h
  · split at h
    · cases h <;> (try simp only) <;> (try omega)
    · cases h <;> (try simp only) <;> (try omega)
  · split at h
    · cases h <;> (try simp only) <;> (try omega)
    · cases h <;> (try simp only) <;> (try omega)

theorem step_sum (sl sl' : SpendingLimit) (a now : Nat)
    (h : spendingLimitUse sl a now = .ok sl')
    (hs : sl'.lastReset = sl.lastReset) :
    sl'.remainingAmount + a = sl.remainingAmount := by
  unfold spendingLimitUse at h
  dsimp only at h
  by_cases hreset : (sl.periodSeconds > 0 && now > sl.lastReset && now - sl.lastReset > sl.periodSeconds) = true
  · simp only [hreset, ↓reduceIte] at h
    have hc : sl.periodSeconds > 0 ∧ now > sl.lastReset ∧ now - sl.lastReset > sl.periodSeconds := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hreset
    obtain ⟨hper, -, hge⟩ := hc
    have hpos : 0 < ((now - sl.lastReset) / sl.periodSeconds) * sl.periodSeconds :=
      Nat.mul_pos (Nat.div_pos (by omega) hper) hper
    split at h
    · cases h <;> (try simp only at hs ⊢) <;> (try omega)
    · cases h <;> (try simp only at hs ⊢) <;> (try omega)
  · simp only [hreset, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h <;> (try simp only at hs ⊢) <;> (try omega)
    · cases h <;> (try simp only at hs ⊢) <;> (try omega)

theorem fold_lastReset_ge :
    ∀ (uses : List (Nat × Nat)) (sl sl' : SpendingLimit),
      uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl' →
      sl.lastReset ≤ sl'.lastReset := by
  intro uses
  induction uses with
  | nil =>
    intro sl sl' h
    simp only [List.foldlM_nil, pure, Except.pure] at h
    cases h
    omega
  | cons u rest ih =>
    intro sl sl' h
    rw [List.foldlM_cons] at h
    cases h1 : spendingLimitUse sl u.1 u.2 with
    | error e => rw [h1] at h; cases h
    | ok sl1 =>
      rw [h1] at h
      have h1ge := step_lastReset_ge sl sl1 u.1 u.2 h1
      have h2ge := ih sl1 sl' h
      omega

theorem fold_sum :
    ∀ (uses : List (Nat × Nat)) (sl sl' : SpendingLimit),
      uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl' →
      sl'.lastReset = sl.lastReset →
      (uses.map Prod.fst).sum + sl'.remainingAmount = sl.remainingAmount := by
  intro uses
  induction uses with
  | nil =>
    intro sl sl' h hs
    simp only [List.foldlM_nil, pure, Except.pure] at h
    cases h
    simp
  | cons u rest ih =>
    intro sl sl' h hs
    rw [List.foldlM_cons] at h
    cases h1 : spendingLimitUse sl u.1 u.2 with
    | error e => rw [h1] at h; cases h
    | ok sl1 =>
      rw [h1] at h
      have h1ge := step_lastReset_ge sl sl1 u.1 u.2 h1
      have h2ge := fold_lastReset_ge rest sl1 sl' h
      have hs1 : sl1.lastReset = sl.lastReset := by omega
      have hs' : sl'.lastReset = sl1.lastReset := by omega
      have hstep := step_sum sl sl1 u.1 u.2 h1 hs1
      have ih' := ih sl1 sl' h hs'
      simp only [List.map_cons, List.sum_cons]
      omega

end BountyB004

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  have hsum := BountyB004.fold_sum uses sl sl' h hsame
  omega
