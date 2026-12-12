import Postbasis.Policy

namespace B005Proof

open Postbasis.Policy

/-- A step succeeds exactly when its check passes. -/
theorem proof_success_iff_check (s : State) (a : Action) (f : Facts) :
    (step s a f).code = 0 ↔ check s a f = 0 := by
  by_cases h : check s a f = 0 <;> simp [step, commit, h]

/-- A successful step whose opcode is not completion passes the authorized check. -/
theorem proof_authorized_of_check (s : State) (a : Action) (f : Facts) (op : a.op ≠ 6)
    (h : check s a f = 0) : checkAuthorized s a f = 0 := by
  have hb : (a.op == 6) = false := by simp [op]
  simp only [check, hb, Bool.false_eq_true, ite_false] at h
  split at h
  · simp_all
  split at h
  · simp_all
  split at h
  · simp_all
  · assumption

/-- A withdrawal accepted by the authorized check never exceeds the spendable balance. -/
theorem proof_withdrawal_le_balance (s : State) (a : Action) (f : Facts) (op : a.op = 1)
    (h : checkAuthorized s a f = 0) : a.amount ≤ s.balance := by
  simp only [checkAuthorized, op] at h
  by_cases c1 : f.domain = false
  · simp [c1] at h
  by_cases c2 : a.version = s.version
  · by_cases c3 : a.nonce = s.nonce
    · by_cases c4 : a.expires < a.slot ∨ expiryLimit a.slot < a.expires
      · simp [c1, c2, c3, c4] at h
      by_cases c5 : f.signature = false
      · simp [c1, c2, c3, c4, c5] at h
      by_cases c6 : s.pending = 1
      · simp [c1, c2, c3, c4, c5, c6] at h
      by_cases c7 : f.fields = false
      · simp [c1, c2, c3, c4, c5, c6, c7] at h
      by_cases c8 : f.destination = false
      · simp [c1, c2, c3, c4, c5, c6, c7, c8] at h
      by_cases c9 : a.amount = 0 ∨ s.balance < a.amount
      · simp [c1, c2, c3, c4, c5, c6, c7, c8, c9] at h
      · exact UInt64.not_lt.mp (fun hh => c9 (Or.inr hh))
    · simp [c1, c2, c3] at h
  · simp [c1, c2] at h

/-- One step keeps the accounted balance: spendable balance plus withdrawals so far
equals the balance it started from. -/
theorem proof_step_balance (s : State) (a : Action) (f : Facts) :
    (step s a f).state.balance.toNat +
      (if (step s a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0) = s.balance.toNat := by
  by_cases hc : check s a f = 0
  · have hcode : (step s a f).code = 0 := (proof_success_iff_check s a f).mpr hc
    by_cases h1 : a.op = 1
    · have hop : a.op ≠ 6 := by rw [h1]; decide
      have hauth : checkAuthorized s a f = 0 := proof_authorized_of_check s a f hop hc
      have hle : a.amount ≤ s.balance := proof_withdrawal_le_balance s a f h1 hauth
      have hle' : a.amount.toNat ≤ s.balance.toNat := UInt64.le_iff_toNat_le.mp hle
      have hbal : (step s a f).state.balance = s.balance - a.amount := by
        simp [step, commit, hc, h1]
      rw [hbal, if_pos ⟨hcode, h1⟩, UInt64.toNat_sub_of_le _ _ hle]
      omega
    · have hif : ¬ ((step s a f).code = 0 ∧ a.op = 1) := fun hh => h1 hh.2
      simp [step, commit, hc, h1, hif]
  · have hcode : (step s a f).code ≠ 0 := fun h0 => hc ((proof_success_iff_check s a f).mp h0)
    have hif : ¬ ((step s a f).code = 0 ∧ a.op = 1) := fun hh => hcode hh.1
    simp [step, hc, hif]

/-- One step of the accounted fold, as a function. -/
def proofStepAcc (acc : State × Nat) (af : Action × Facts) : State × Nat :=
  let res := step acc.1 af.1 af.2
  (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))

theorem proofStepAcc_balance (s : State) (acc : State × Nat) (af : Action × Facts)
    (hacc : acc.1.balance.toNat + acc.2 = s.balance.toNat) :
    (proofStepAcc acc af).1.balance.toNat + (proofStepAcc acc af).2 = s.balance.toNat := by
  obtain ⟨a, f⟩ := af
  have hstep := proof_step_balance acc.1 a f
  simp only [proofStepAcc]
  omega

/-- The accounted balance is invariant along any trace. -/
theorem proof_fold_balance (s : State) (tr : List (Action × Facts)) :
    ∀ acc : State × Nat, acc.1.balance.toNat + acc.2 = s.balance.toNat →
      (tr.foldl proofStepAcc acc).1.balance.toNat + (tr.foldl proofStepAcc acc).2 = s.balance.toNat := by
  induction tr with
  | nil => intro acc h; simpa using h
  | cons af tl ih => intro acc h; exact ih _ (proofStepAcc_balance s acc af h)

/-- While a recovery is pending, only cancel or completion can succeed. -/
theorem proof_pending_step (t : State) (a : Action) (f : Facts)
    (hp : t.pending = 1) (h : (step t a f).code = 0) : a.op = 4 ∨ a.op = 6 := by
  by_cases h6 : a.op = 6
  · exact Or.inr h6
  left
  have hc : check t a f = 0 := (proof_success_iff_check t a f).mp h
  have hauth : checkAuthorized t a f = 0 := proof_authorized_of_check t a f h6 hc
  have hb : (t.pending == 1) = true := by simp [hp]
  by_cases h4 : a.op = 4
  · exact h4
  have hne : (a.op != 4) = true := by simp [h4]
  simp only [checkAuthorized, hb, hne, Bool.true_and] at hauth
  by_cases c1 : f.domain = false
  · simp [c1] at hauth
  by_cases c2 : a.version = t.version
  · by_cases c3 : a.nonce = t.nonce
    · by_cases c4 : a.expires < a.slot ∨ expiryLimit a.slot < a.expires
      · simp [c1, c2, c3, c4] at hauth
      by_cases c5 : f.signature = false
      · simp [c1, c2, c3, c4, c5] at hauth
      · simp [c1, c2, c3, c4, c5] at hauth
    · simp [c1, c2, c3] at hauth
  · simp [c1, c2] at hauth

end B005Proof

open Postbasis.Policy

theorem Postbasis.Policy.withdrawals_paused_and_balance_accounted (s : State)
    (tr : List (Action × Facts)) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, 0)
    r.1.balance.toNat + r.2 = s.balance.toNat ∧
      ∀ (t : State) (a : Action) (f : Facts), t.pending = 1 → (step t a f).code = 0 →
        a.op = 4 ∨ a.op = 6 := by
  constructor
  · have h := B005Proof.proof_fold_balance s tr (s, 0) (by simp)
    dsimp only
    exact h
  · intro t a f hp h
    exact B005Proof.proof_pending_step t a f hp h
