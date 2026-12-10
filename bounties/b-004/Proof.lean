import LeanMultisig.Model.StateMachine

open LeanMultisig.Model

/-- Reducing an `Except` bind whose input is `ok`. -/
private theorem except_bind_ok {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

/-- Reducing an `Except` bind whose input is `error`. -/
private theorem except_bind_error {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

/-- A single spending-limit use never moves `lastReset` backwards. -/
private theorem spendingLimitUse_lastReset_le
    (sl sl' : SpendingLimit) (useAmount now : Nat)
    (h : spendingLimitUse sl useAmount now = .ok sl') :
    sl.lastReset ≤ sl'.lastReset := by
  unfold spendingLimitUse at h
  dsimp only at h
  by_cases hreset :
      (sl.periodSeconds > 0 && now > sl.lastReset && now - sl.lastReset > sl.periodSeconds) = true
  · simp only [hreset, ↓reduceIte] at h
    by_cases hgt : useAmount > sl.amount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      dsimp only
      exact Nat.le_add_right _ _
  · simp only [hreset, ↓reduceIte] at h
    by_cases hgt : useAmount > sl.remainingAmount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      dsimp only
      omega

/-- If the period clock did not move, the use was charged against the stored
remaining allowance, and it did not exceed that allowance. -/
private theorem spendingLimitUse_of_lastReset_eq
    (sl sl' : SpendingLimit) (useAmount now : Nat)
    (h : spendingLimitUse sl useAmount now = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    useAmount ≤ sl.remainingAmount ∧ sl'.remainingAmount + useAmount = sl.remainingAmount := by
  unfold spendingLimitUse at h
  dsimp only at h
  by_cases hreset :
      (sl.periodSeconds > 0 && now > sl.lastReset && now - sl.lastReset > sl.periodSeconds) = true
  · simp only [hreset, ↓reduceIte] at h
    by_cases hgt : useAmount > sl.amount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      dsimp only at hsame ⊢
      have hc : sl.periodSeconds > 0 ∧ now > sl.lastReset ∧
          now - sl.lastReset > sl.periodSeconds := by
        simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hreset
      have hle : sl.periodSeconds ≤ now - sl.lastReset := by omega
      have hmul : 0 < (now - sl.lastReset) / sl.periodSeconds * sl.periodSeconds :=
        Nat.mul_pos (Nat.div_pos hle hc.1) hc.1
      omega
  · simp only [hreset, ↓reduceIte] at h
    by_cases hgt : useAmount > sl.remainingAmount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      dsimp only
      constructor <;> omega

/-- Folding successful uses never moves `lastReset` backwards. -/
private theorem spendingLimit_fold_lastReset_le
    (uses : List (Nat × Nat)) (sl sl' : SpendingLimit)
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl') :
    sl.lastReset ≤ sl'.lastReset := by
  induction uses generalizing sl with
  | nil =>
    simp only [List.foldlM_nil] at h
    cases h
    omega
  | cons u us ih =>
    simp only [List.foldlM_cons] at h
    cases hu : spendingLimitUse sl u.1 u.2 with
    | error e =>
      simp only [hu, except_bind_error] at h
      cases h
    | ok sl1 =>
      simp only [hu, except_bind_ok] at h
      have hstep : sl.lastReset ≤ sl1.lastReset :=
        spendingLimitUse_lastReset_le sl sl1 u.1 u.2 hu
      have hrest : sl1.lastReset ≤ sl'.lastReset := ih sl1 h
      omega

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  induction uses generalizing sl with
  | nil => simp
  | cons u us ih =>
    simp only [List.foldlM_cons] at h
    cases hu : spendingLimitUse sl u.1 u.2 with
    | error e =>
      simp only [hu, except_bind_error] at h
      cases h
    | ok sl1 =>
      simp only [hu, except_bind_ok] at h
      have hstep : sl.lastReset ≤ sl1.lastReset :=
        spendingLimitUse_lastReset_le sl sl1 u.1 u.2 hu
      have hrest : sl1.lastReset ≤ sl'.lastReset :=
        spendingLimit_fold_lastReset_le us sl1 sl' h
      have h1 : sl1.lastReset = sl.lastReset := by omega
      have h2 : sl'.lastReset = sl1.lastReset := by omega
      have hsum : (us.map Prod.fst).sum ≤ sl1.remainingAmount := ih sl1 h h2
      obtain ⟨huse, hbal⟩ := spendingLimitUse_of_lastReset_eq sl sl1 u.1 u.2 hu h1
      simp only [List.map_cons, List.sum_cons]
      omega
