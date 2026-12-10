import LeanMultisig.Model.StateMachine

open LeanMultisig.Model

/-!
# Spending limit uses within one period never exceed the remaining allowance

Proof for Lean Directory bounty b-004. A single `spendingLimitUse` either
resets the period (strictly increasing `lastReset`) or spends from the
current `remainingAmount` without touching `lastReset`. Since `lastReset`
never decreases along a fold of uses, the hypothesis that it ends where it
started rules out any reset, so every use is charged against the initial
remaining allowance and the total cannot exceed it.
-/

/-- One use either spends from the current remaining amount with `lastReset`
    unchanged, or resets the period and strictly increases `lastReset`. -/
private theorem spendingLimitUse_cases (sl sl' : SpendingLimit)
    (useAmount now : Nat)
    (h : spendingLimitUse sl useAmount now = .ok sl') :
    (sl'.lastReset = sl.lastReset ∧ useAmount ≤ sl.remainingAmount ∧
      sl'.remainingAmount = sl.remainingAmount - useAmount) ∨
    sl.lastReset < sl'.lastReset := by
  unfold spendingLimitUse at h
  dsimp only at h
  split at h
  · rename_i hcond
    split at h
    · cases h
    · cases h
      right
      have hc : sl.periodSeconds > 0 ∧ now > sl.lastReset ∧
          now - sl.lastReset > sl.periodSeconds := by
        simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hcond
      have hdiv : 0 < (now - sl.lastReset) / sl.periodSeconds :=
        Nat.div_pos (by omega) hc.1
      have hmul : 0 < (now - sl.lastReset) / sl.periodSeconds *
          sl.periodSeconds :=
        Nat.mul_pos hdiv hc.1
      simp only
      omega
  · split at h
    · cases h
    · rename_i hle
      cases h
      left
      refine ⟨rfl, by omega, rfl⟩

/-- `lastReset` never decreases along a successful fold of uses. -/
private theorem foldlM_lastReset_ge :
    ∀ (uses : List (Nat × Nat)) (sl sl' : SpendingLimit),
      uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl' →
      sl.lastReset ≤ sl'.lastReset := by
  intro uses
  induction uses with
  | nil =>
    intro sl sl' h
    simp only [List.foldlM_nil] at h
    have h2 : sl = sl' := Except.ok.inj h
    rw [h2]
    exact Nat.le_refl _
  | cons u us ih =>
    intro sl sl' h
    simp only [List.foldlM_cons] at h
    cases hstep : spendingLimitUse sl u.1 u.2 with
    | error e =>
      rw [hstep] at h
      cases h
    | ok s1 =>
      rw [hstep] at h
      have hrest : us.foldlM (fun s u => spendingLimitUse s u.1 u.2) s1 =
          .ok sl' := h
      have hge := ih s1 sl' hrest
      rcases spendingLimitUse_cases sl s1 u.1 u.2 hstep with
        ⟨hlast, -, -⟩ | hlt
      · omega
      · omega

/-- If `lastReset` ends where it started, no use reset the period, so the
    total spent is bounded by the initial remaining amount. -/
private theorem total_within_period_aux :
    ∀ (uses : List (Nat × Nat)) (sl sl' : SpendingLimit),
      uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl' →
      sl'.lastReset = sl.lastReset →
      (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  intro uses
  induction uses with
  | nil =>
    intro sl sl' _ _
    simp
  | cons u us ih =>
    intro sl sl' h hsame
    simp only [List.foldlM_cons] at h
    cases hstep : spendingLimitUse sl u.1 u.2 with
    | error e =>
      rw [hstep] at h
      cases h
    | ok s1 =>
      rw [hstep] at h
      have h : us.foldlM (fun s u => spendingLimitUse s u.1 u.2) s1 =
          .ok sl' := h
      rcases spendingLimitUse_cases sl s1 u.1 u.2 hstep with
        ⟨hlast, hu, hrem⟩ | hlt
      · have hrest := ih s1 sl' h (by rw [hsame, hlast])
        simp only [List.map_cons, List.sum_cons]
        omega
      · have hge := foldlM_lastReset_ge us s1 sl' h
        omega

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  exact total_within_period_aux uses sl sl' h hsame
