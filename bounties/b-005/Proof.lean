import Postbasis.Policy
import Postbasis.Proofs

namespace Postbasis.Policy

/-! ## Facts about the check that an accepted withdrawal needs -/

/-- An accepted `op = 1` withdrawal never exceeds the vault balance (`checkAuthorized` rejects it
    with code 12 otherwise), so the `balance - amount` in `commit` does not wrap. -/
theorem accepted_withdrawal_within_balance (s : State) (a : Action) (f : Facts)
    (op : a.op = 1) (h : (step s a f).code = 0) : a.amount ≤ s.balance := by
  have hc := accepted_authorization_checked s a f (by rw [op]; decide) h
  simp only [checkAuthorized, op, beq_self_eq_true, ↓reduceIte] at hc
  by_cases hle : a.amount ≤ s.balance
  · exact hle
  exfalso
  have hltNat : s.balance.toNat < a.amount.toNat := by
    have h' : ¬ (a.amount.toNat ≤ s.balance.toNat) :=
      fun hh => hle (UInt64.le_iff_toNat_le.mpr hh)
    omega
  have hlt : s.balance < a.amount := UInt64.lt_iff_toNat_lt.mpr hltNat
  have hgt : (a.amount > s.balance) = true := by simpa using hlt
  have hguard : (a.amount == 0 || a.amount > s.balance) = true := by simp [hgt]
  simp only [hguard, ↓reduceIte] at hc
  try (split at hc <;> try simp_all)
  try (split at hc <;> try simp_all)
  try (split at hc <;> try simp_all)
  try (split at hc <;> try simp_all)
  try (split at hc <;> try simp_all)
  try (split at hc <;> try simp_all)
  try (split at hc <;> try simp_all)
  try (split at hc <;> try simp_all)
  try (split at hc <;> try simp_all)
  try (split at hc <;> try simp_all)
  try (split at hc <;> try simp_all)
  try (split at hc <;> try simp_all)

/-- `checkAuthorized` fails with 8 whenever a recovery is pending and the action is not the
    cancel opcode 4, so an accepted action with a pending recovery is op 4 (or the
    permissionless completion 6, which never reaches `checkAuthorized`). -/
theorem pending_only_cancel_or_complete (t : State) (a : Action) (f : Facts)
    (hp : t.pending = 1) (h : (step t a f).code = 0) : a.op = 4 ∨ a.op = 6 := by
  by_cases h6 : a.op = 6
  · exact Or.inr h6
  by_cases h4 : a.op = 4
  · exact Or.inl h4
  exfalso
  have hc := accepted_authorization_checked t a f h6 h
  have hguard : (t.pending == 1 && a.op != 4) = true := by
    simp [hp, h4]
  simp only [checkAuthorized, hguard, ↓reduceIte] at hc
  try (split at hc <;> try simp_all)
  try (split at hc <;> try simp_all)
  try (split at hc <;> try simp_all)
  try (split at hc <;> try simp_all)
  try (split at hc <;> try simp_all)
  try (split at hc <;> try simp_all)
  try (split at hc <;> try simp_all)
  try (split at hc <;> try simp_all)
  try (split at hc <;> try simp_all)
  try (split at hc <;> try simp_all)
  try (split at hc <;> try simp_all)
  try (split at hc <;> try simp_all)

/-- One step accounts for its lamports: the resulting balance plus the amount recorded for an
    accepted withdrawal is the balance before the step. -/
theorem step_balance_accounted (s : State) (a : Action) (f : Facts) :
    (step s a f).state.balance.toNat +
        (if (step s a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0) =
      s.balance.toNat := by
  by_cases hc : check s a f = 0
  · have hcode : (step s a f).code = 0 := (success_iff_check s a f).mpr hc
    by_cases h1 : a.op = 1
    · have hle := accepted_withdrawal_within_balance s a f h1 hcode
      have hbal : (step s a f).state.balance = s.balance - a.amount := by
        simp [step, commit, hc, h1]
      have hif : (if (step s a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0) =
          a.amount.toNat := by
        simp [hcode, h1]
      rw [hbal, hif, UInt64.toNat_sub_of_le _ _ hle]
      rw [Nat.sub_add_cancel (UInt64.le_iff_toNat_le.mp hle)]
    · have hbal : (step s a f).state.balance = s.balance := by
        simp [step, commit, hc, h1]
      have hif : (if (step s a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0) = 0 := by
        simp [h1]
      rw [hbal, hif]
      simp
  · have hstate := (rejection_preserves_state s a f hc).1
    have hcode : (step s a f).code ≠ 0 := by
      intro h0
      exact hc ((success_iff_check s a f).mp h0)
    have hif : (if (step s a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0) = 0 := by
      simp [hcode]
    rw [hstate, hif]
    simp

/-! ## The accounting fold -/

/-- One transaction of the accounting fold, exactly the function in the statement. -/
def accountedStep (acc : State × Nat) (af : Action × Facts) : State × Nat :=
  let res := step acc.1 af.1 af.2
  (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))

/-- The fold preserves the invariant `balance + credited = balance at the start`. -/
theorem accountedStep_fold (s : State) :
    ∀ (l : List (Action × Facts)) (st : State) (acc : Nat),
      st.balance.toNat + acc = s.balance.toNat →
      (l.foldl accountedStep (st, acc)).1.balance.toNat +
        (l.foldl accountedStep (st, acc)).2 = s.balance.toNat := by
  intro l
  induction l with
  | nil =>
    intro st acc h
    simpa [accountedStep, List.foldl] using h
  | cons x xs ih =>
    intro st acc h
    have hstep := step_balance_accounted st x.1 x.2
    have hpair : (accountedStep (st, acc) x).1.balance.toNat +
        (accountedStep (st, acc) x).2 = s.balance.toNat := by
      simp only [accountedStep]
      omega
    exact ih (accountedStep (st, acc) x).1 (accountedStep (st, acc) x).2 hpair

end Postbasis.Policy

open Postbasis.Policy

/-- **Main statement.** Over any trace, the vault's spendable balance plus the accepted `op = 1`
    withdrawal amounts equals the balance it started with, and while a recovery is pending no
    step is accepted but the cancel (op 4) and the permissionless completion (op 6). -/
theorem Postbasis.Policy.withdrawals_paused_and_balance_accounted (s : State)
    (tr : List (Action × Facts)) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, 0)
    r.1.balance.toNat + r.2 = s.balance.toNat ∧
      ∀ (t : State) (a : Action) (f : Facts), t.pending = 1 → (step t a f).code = 0 →
        a.op = 4 ∨ a.op = 6 := by
  refine ⟨?_, ?_⟩
  · change (tr.foldl accountedStep (s, 0)).1.balance.toNat +
      (tr.foldl accountedStep (s, 0)).2 = s.balance.toNat
    exact accountedStep_fold s tr s 0 (by simp)
  · intro t a f hp h
    exact pending_only_cancel_or_complete t a f hp h
