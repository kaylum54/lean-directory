import LeanMultisig.Model.StateMachine

open LeanMultisig.Model

namespace PeriodAccount

-- A successful reset advances by at least one whole period.
theorem delta {s t : SpendingLimit} {a now : Nat}
    (h : spendingLimitUse s a now = .ok t) :
    s.lastReset < t.lastReset ∨
      (s.lastReset = t.lastReset ∧ a + t.remainingAmount = s.remainingAmount) := by
  unfold spendingLimitUse at h
  split at h
  rename_i rem reset he
  split at he <;> cases he
  · rename_i jump
    simp only [Bool.and_eq_true, decide_eq_true_eq] at jump
    have periods : 0 < (now - s.lastReset) / s.periodSeconds :=
      Nat.div_pos (Nat.le_of_lt jump.2) jump.1.1
    split at h
    · contradiction
    cases h
    exact Or.inl (Nat.lt_add_of_pos_right (Nat.mul_pos periods jump.1.1))
  · split at h
    · contradiction
    cases h
    exact Or.inr ⟨rfl, by dsimp; omega⟩

-- A reset anywhere makes the final timestamp strictly greater. Otherwise
-- each debit contributes exactly its amount to the loss of allowance.
theorem chain (xs : List (Nat × Nat)) (s t : SpendingLimit)
    (h : xs.foldlM (fun z u => spendingLimitUse z u.1 u.2) s = .ok t) :
    s.lastReset < t.lastReset ∨
      (s.lastReset = t.lastReset ∧ (xs.map Prod.fst).sum + t.remainingAmount = s.remainingAmount) := by
  induction xs generalizing s with
  | nil =>
    change Except.ok s = Except.ok t at h
    cases h
    exact Or.inr ⟨rfl, by simp⟩
  | cons u rest ih =>
    rw [List.foldlM_cons] at h
    cases he : spendingLimitUse s u.1 u.2 with
    | error err => rw [he] at h; cases h
    | ok mid =>
      rw [he] at h
      have tail := ih mid h
      have first := delta he
      rw [List.map_cons, List.sum_cons]
      omega

end PeriodAccount

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  have bound := PeriodAccount.chain uses sl sl' h
  omega
