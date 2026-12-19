import LeanMultisig.Model.StateMachine

open LeanMultisig.Model

/-- One use never moves `lastReset` backwards, and if it does not move it
    at all then no period reset happened, so the amount used plus the new
    remaining allowance is exactly the old remaining allowance. -/
theorem b004_spendingLimitUse_step {sl sl' : SpendingLimit} {a now : Nat}
    (h : spendingLimitUse sl a now = .ok sl') :
    sl.lastReset ≤ sl'.lastReset ∧
    (sl'.lastReset = sl.lastReset →
      a + sl'.remainingAmount = sl.remainingAmount) := by
  unfold spendingLimitUse at h
  dsimp only at h
  by_cases hreset :
      (sl.periodSeconds > 0 && now > sl.lastReset &&
        now - sl.lastReset > sl.periodSeconds) = true
  · simp only [hreset, ↓reduceIte] at h
    have hc : sl.periodSeconds > 0 ∧ now > sl.lastReset ∧
        now - sl.lastReset > sl.periodSeconds := by
      simpa [Bool.and_eq_true, and_assoc] using hreset
    obtain ⟨hper, _hnow, hdiff⟩ := hc
    by_cases hgt : a > sl.amount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      have hperiods : 0 < (now - sl.lastReset) / sl.periodSeconds :=
        Nat.div_pos (by omega) hper
      have hprod : 0 <
          ((now - sl.lastReset) / sl.periodSeconds) * sl.periodSeconds :=
        Nat.mul_pos hperiods hper
      constructor
      · simp only
        omega
      · intro heq
        simp only at heq
        omega
  · simp only [hreset, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hgt : a > sl.remainingAmount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      constructor
      · simp only
        omega
      · intro _heq
        simp only
        omega

/-- Iterating uses: `lastReset` is monotone, and if it ends where it
    started then no reset can have occurred at any step, so the total
    used plus the final remaining allowance is the initial allowance. -/
theorem b004_foldlM_spendingLimitUse :
    ∀ (uses : List (Nat × Nat)) (sl sl' : SpendingLimit),
      uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl' →
      sl.lastReset ≤ sl'.lastReset ∧
      (sl'.lastReset = sl.lastReset →
        (uses.map Prod.fst).sum + sl'.remainingAmount =
          sl.remainingAmount)
  | [], sl, sl', h => by
      simp only [List.foldlM_nil, pure, Except.pure] at h
      cases h
      exact ⟨Nat.le_refl _, fun _ => by simp⟩
  | u :: uses, sl, sl', h => by
      rw [List.foldlM_cons] at h
      cases hstep : spendingLimitUse sl u.1 u.2 with
      | error e =>
          rw [hstep] at h
          cases h
      | ok s1 =>
          rw [hstep] at h
          -- `h` is definitionally the fold over the remaining uses from `s1`.
          have h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) s1 =
              .ok sl' := h
          obtain ⟨hmono₁, hstep_eq⟩ := b004_spendingLimitUse_step hstep
          obtain ⟨hmono₂, hfold_eq⟩ := b004_foldlM_spendingLimitUse uses s1 sl' h
          refine ⟨Nat.le_trans hmono₁ hmono₂, fun hsame => ?_⟩
          have hs1 : s1.lastReset = sl.lastReset := by omega
          have hfin : sl'.lastReset = s1.lastReset := by omega
          have h1 := hstep_eq hs1
          have h2 := hfold_eq hfin
          simp only [List.map_cons, List.sum_cons]
          omega

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  have htotal := (b004_foldlM_spendingLimitUse uses sl sl' h).2 hsame
  omega
