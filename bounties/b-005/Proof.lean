import Postbasis.Policy

namespace Postbasis.Policy.B005

theorem ite_eq_zero {c : Prop} [Decidable c] {x y : UInt64} :
    (if c then x else y) = 0 ↔ (c ∧ x = 0) ∨ (¬ c ∧ y = 0) := by
  by_cases h : c <;> simp [h]

theorem step_ok_check (s : State) (a : Action) (f : Facts) (h : (step s a f).code = 0) :
    check s a f = 0 := by
  by_cases hc : check s a f = 0
  · exact hc
  · simp [step, hc] at h

/-- Withdrawal (op 1) succeeds only with `amount ≤ balance`. -/
theorem withdraw_le (s : State) (a : Action) (f : Facts) (op : a.op = 1) (hc : check s a f = 0) :
    a.amount ≤ s.balance := by
  refine Classical.byContradiction fun hgt => ?_
  have hgt' : a.amount > s.balance := UInt64.not_le.mp hgt
  revert hc
  simp only [check, checkAuthorized, checkCompletion, op]
  simp [hgt', ite_eq_zero]

/-- One step: new balance plus the accepted withdrawal amount equals the old balance. -/
theorem step_balance (s : State) (a : Action) (f : Facts) :
    (step s a f).state.balance.toNat +
      (if (step s a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0) = s.balance.toNat := by
  by_cases hc : check s a f = 0
  · have hcode : (step s a f).code = 0 := by simp [step, hc, commit]
    have hst : (step s a f).state = (commit s a).state := by simp [step, hc]
    rw [hst]
    by_cases op : a.op = 1
    · have hle := withdraw_le s a f op hc
      simp only [hcode, op, and_self, ↓reduceIte]
      simp only [commit, op, beq_self_eq_true, ↓reduceIte]
      rw [UInt64.toNat_sub_of_le _ _ hle]
      have := UInt64.le_iff_toNat_le.mp hle
      omega
    · simp [commit, op]
  · have hcode : (step s a f).code ≠ 0 := by simp [step, hc]
    have hst : (step s a f).state = s := by simp [step, hc]
    simp [hst, hcode]

theorem fold_balance (tr : List (Action × Facts)) (acc : State × Nat) :
    (tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) acc).1.balance.toNat +
    (tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) acc).2 =
    acc.1.balance.toNat + acc.2 := by
  induction tr generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    have := step_balance acc.1 x.1 x.2
    dsimp only
    omega

theorem pending_only_cancel_or_complete (t : State) (a : Action) (f : Facts)
    (hp : t.pending = 1) (h : (step t a f).code = 0) : a.op = 4 ∨ a.op = 6 := by
  have hc := step_ok_check t a f h
  refine Classical.byContradiction fun hn => ?_
  have h4 : a.op ≠ 4 := fun e => hn (Or.inl e)
  have h6 : a.op ≠ 6 := fun e => hn (Or.inr e)
  revert hc
  simp only [check, checkAuthorized, checkCompletion]
  simp [hp, h4, h6, ite_eq_zero]

end Postbasis.Policy.B005

theorem Postbasis.Policy.withdrawals_paused_and_balance_accounted (s : State)
    (tr : List (Action × Facts)) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, 0)
    r.1.balance.toNat + r.2 = s.balance.toNat ∧
      ∀ (t : State) (a : Action) (f : Facts), t.pending = 1 → (step t a f).code = 0 →
        a.op = 4 ∨ a.op = 6 := by
  intro r
  exact ⟨Postbasis.Policy.B005.fold_balance tr (s, 0),
    fun t a f hp h => Postbasis.Policy.B005.pending_only_cancel_or_complete t a f hp h⟩
