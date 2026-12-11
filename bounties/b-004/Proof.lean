import LeanMultisig.Model.StateMachine

open LeanMultisig.Model

theorem b004_step (sl sl' : SpendingLimit) (a now : Nat)
    (h : spendingLimitUse sl a now = .ok sl') :
    sl.lastReset ≤ sl'.lastReset ∧
    (sl'.lastReset = sl.lastReset →
      a ≤ sl.remainingAmount ∧ sl'.remainingAmount = sl.remainingAmount - a) := by
  unfold spendingLimitUse at h
  dsimp only at h
  by_cases hreset : (sl.periodSeconds > 0 && now > sl.lastReset &&
      now - sl.lastReset > sl.periodSeconds) = true
  · simp only [hreset, ↓reduceIte] at h
    have hc : sl.periodSeconds > 0 ∧ now > sl.lastReset ∧
        now - sl.lastReset > sl.periodSeconds := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hreset
    by_cases hgt : a > sl.amount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      have hperiods : 1 ≤ (now - sl.lastReset) / sl.periodSeconds :=
        Nat.div_pos (by omega) hc.1
      constructor
      · simp only
        have : sl.periodSeconds ≤
            (now - sl.lastReset) / sl.periodSeconds * sl.periodSeconds :=
          Nat.le_mul_of_pos_left _ hperiods
        omega
      · intro hsame
        simp only at hsame
        have : sl.periodSeconds ≤
            (now - sl.lastReset) / sl.periodSeconds * sl.periodSeconds :=
          Nat.le_mul_of_pos_left _ hperiods
        omega
  · simp only [hreset, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hgt : a > sl.remainingAmount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      constructor
      · exact Nat.le_refl _
      · intro _
        exact ⟨by omega, rfl⟩

theorem b004_aux (uses : List (Nat × Nat)) (sl sl' : SpendingLimit)
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl') :
    sl.lastReset ≤ sl'.lastReset ∧
    (sl'.lastReset = sl.lastReset →
      (uses.map Prod.fst).sum ≤ sl.remainingAmount) := by
  induction uses generalizing sl with
  | nil =>
    simp at h
    cases h
    exact ⟨Nat.le_refl _, fun _ => Nat.zero_le _⟩
  | cons u uses ih =>
    simp only [List.foldlM_cons] at h
    cases h1 : spendingLimitUse sl u.1 u.2 with
    | error e =>
      rw [h1] at h
      cases h
    | ok s1 =>
      rw [h1] at h
      simp only [bind, Except.bind] at h
      obtain ⟨hmono1, hstep⟩ := b004_step sl s1 u.1 u.2 h1
      obtain ⟨hmono2, hrest⟩ := ih s1 h
      constructor
      · omega
      · intro hsame
        have hs1 : s1.lastReset = sl.lastReset := by omega
        have hs2 : sl'.lastReset = s1.lastReset := by omega
        obtain ⟨ha, hrem⟩ := hstep hs1
        have hsum := hrest hs2
        simp only [List.map_cons, List.sum_cons]
        omega

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  exact (b004_aux uses sl sl' h).2 hsame
