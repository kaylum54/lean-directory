import LeanMultisig.Model.StateMachine

namespace LeanMultisig.Model.B004

open LeanMultisig.Model

/-- One use never moves `lastReset` backwards; if it does not move it, the use is paid out of
`remainingAmount` exactly. -/
theorem use_step (sl sl1 : SpendingLimit) (amt now : Nat)
    (h : spendingLimitUse sl amt now = .ok sl1) :
    sl.lastReset ≤ sl1.lastReset ∧
      (sl1.lastReset = sl.lastReset → amt + sl1.remainingAmount = sl.remainingAmount) := by
  unfold spendingLimitUse at h
  by_cases hr : (sl.periodSeconds > 0 && now > sl.lastReset &&
      now - sl.lastReset > sl.periodSeconds) = true
  · simp only [hr, ↓reduceIte] at h
    split at h
    · cases h
    · cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨hp, -⟩, hgt⟩ := hr
      have hdiv : 1 ≤ (now - sl.lastReset) / sl.periodSeconds :=
        (Nat.le_div_iff_mul_le hp).mpr (by omega)
      have hmul : sl.periodSeconds ≤ (now - sl.lastReset) / sl.periodSeconds * sl.periodSeconds := by
        calc sl.periodSeconds = 1 * sl.periodSeconds := (Nat.one_mul _).symm
          _ ≤ _ := Nat.mul_le_mul_right _ hdiv
      refine ⟨Nat.le_add_right _ _, fun he => ?_⟩
      dsimp only at he
      omega
  · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i hle
      cases h
      refine ⟨Nat.le_refl _, fun _ => ?_⟩
      dsimp only
      omega

theorem fold_uses (uses : List (Nat × Nat)) :
    ∀ (sl sl' : SpendingLimit),
      uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl' →
      sl.lastReset ≤ sl'.lastReset ∧
        (sl'.lastReset = sl.lastReset → (uses.map Prod.fst).sum + sl'.remainingAmount = sl.remainingAmount) := by
  induction uses with
  | nil =>
    intro sl sl' h
    cases h
    exact ⟨Nat.le_refl _, fun _ => by simp⟩
  | cons x xs ih =>
    intro sl sl' h
    rw [List.foldlM_cons] at h
    cases h1 : spendingLimitUse sl x.1 x.2 with
    | error e => rw [h1] at h; cases h
    | ok sl1 =>
      rw [h1] at h
      have h' : xs.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl1 = .ok sl' := h
      obtain ⟨a1, b1⟩ := use_step sl sl1 x.1 x.2 h1
      obtain ⟨a2, b2⟩ := ih sl1 sl' h'
      refine ⟨Nat.le_trans a1 a2, fun he => ?_⟩
      have e1 : sl1.lastReset = sl.lastReset := by omega
      have e2 : sl'.lastReset = sl1.lastReset := by omega
      have := b1 e1
      have := b2 e2
      simp only [List.map_cons, List.sum_cons]
      omega

end LeanMultisig.Model.B004

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  have := (LeanMultisig.Model.B004.fold_uses uses sl sl' h).2 hsame
  omega
