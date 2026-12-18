import LeanMultisig.Model.StateMachine

open LeanMultisig.Model

private theorem spendingLimitUse_step (sl sl' : SpendingLimit) (a now : Nat)
    (h : spendingLimitUse sl a now = .ok sl') :
    sl.lastReset ≤ sl'.lastReset ∧
      (sl'.lastReset = sl.lastReset → a + sl'.remainingAmount = sl.remainingAmount) := by
  unfold spendingLimitUse at h
  dsimp only at h
  split at h
  · -- reset branch: lastReset strictly increases
    rename_i hcond
    have hc : sl.periodSeconds > 0 ∧ now > sl.lastReset ∧
        now - sl.lastReset > sl.periodSeconds := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hcond
    split at h
    · cases h
    · cases h
      have hperiods : 0 < (now - sl.lastReset) / sl.periodSeconds :=
        Nat.div_pos (by omega) hc.1
      have hmul : 0 < (now - sl.lastReset) / sl.periodSeconds * sl.periodSeconds :=
        Nat.mul_pos hperiods hc.1
      simp only
      constructor
      · omega
      · intro hsame
        omega
  · -- no reset: remaining decreases by exactly a
    split at h
    · cases h
    · cases h
      simp only
      constructor
      · exact Nat.le_refl _
      · intro _
        omega

private theorem spendingLimitUse_run :
    ∀ (uses : List (Nat × Nat)) (sl sl' : SpendingLimit),
      uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl' →
      sl.lastReset ≤ sl'.lastReset ∧
        (sl'.lastReset = sl.lastReset →
          (uses.map Prod.fst).sum + sl'.remainingAmount = sl.remainingAmount)
  | [], sl, sl', h => by
      simp only [List.foldlM, pure, Except.pure] at h
      cases h
      exact ⟨Nat.le_refl _, fun _ => by simp⟩
  | u :: uses, sl, sl', h => by
      obtain ⟨a, now⟩ := u
      rw [List.foldlM_cons] at h
      dsimp only at h
      cases hstep : spendingLimitUse sl a now with
      | error e =>
          rw [hstep] at h
          cases h
      | ok sl1 =>
          rw [hstep] at h
          dsimp only [bind, Except.bind] at h
          obtain ⟨hmono1, hstepEq⟩ := spendingLimitUse_step sl sl1 a now hstep
          obtain ⟨hmono2, hrunEq⟩ := spendingLimitUse_run uses sl1 sl' h
          refine ⟨Nat.le_trans hmono1 hmono2, fun hsame => ?_⟩
          have hsame1 : sl1.lastReset = sl.lastReset := by omega
          have hsame2 : sl'.lastReset = sl1.lastReset := by omega
          have e1 := hstepEq hsame1
          have e2 := hrunEq hsame2
          simp only [List.map_cons, List.sum_cons]
          omega

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  have e := (spendingLimitUse_run uses sl sl' h).2 hsame
  omega
