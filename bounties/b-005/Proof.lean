import Postbasis.Policy

namespace B005Proof

open Postbasis.Policy

/-- A successful step means the full check passed. -/
theorem check_eq_zero_of_step_code_eq_zero (s : State) (a : Action)
    (f : Facts) (h : (step s a f).code = 0) : check s a f = 0 := by
  by_cases hc : check s a f = 0
  · exact hc
  · exfalso
    apply hc
    have : (step s a f).code = check s a f := by simp [step, hc]
    rw [h] at this
    exact this.symm

/-- For non-completion ops, a successful step means the authorized check passed. -/
theorem checkAuthorized_eq_zero_of_step (s : State) (a : Action)
    (f : Facts) (hop : a.op ≠ 6) (h : (step s a f).code = 0) :
    checkAuthorized s a f = 0 := by
  have hc := check_eq_zero_of_step_code_eq_zero s a f h
  simp only [check, hop, beq_iff_eq, ↓reduceIte] at hc
  split at hc <;> try simp_all
  split at hc <;> try simp_all
  split at hc <;> try simp_all

/-- A successful withdrawal (op 1) never exceeds the spendable balance:
    `checkAuthorized` rejects `amount > balance` with code 12 (and every
    earlier failing branch also returns a nonzero code). -/
theorem amount_le_balance_of_step_op_one (s : State) (a : Action)
    (f : Facts) (hop : a.op = 1) (h : (step s a f).code = 0) :
    a.amount ≤ s.balance := by
  have hc := checkAuthorized_eq_zero_of_step s a f (by rw [hop]; decide) h
  by_cases hle : a.amount ≤ s.balance
  · exact hle
  exfalso
  have hgt : s.balance < a.amount := by
    rw [UInt64.lt_iff_toNat_lt]
    have hleNat : ¬ a.amount.toNat ≤ s.balance.toNat := by
      simpa [UInt64.le_iff_toNat_le] using hle
    omega
  have hcond : (a.amount == 0 || a.amount > s.balance) = true := by
    simp [hgt]
  simp only [checkAuthorized, hop, beq_self_eq_true, hcond, ↓reduceIte] at hc
  repeat' split at hc
  all_goals simp_all

/-- While recovery is pending, `checkAuthorized` rejects every op other
    than cancel (op 4) with code 8, and every earlier failing branch also
    returns a nonzero code. -/
theorem op_eq_four_of_pending_step (t : State) (a : Action)
    (f : Facts) (hpend : t.pending = 1) (hop : a.op ≠ 6)
    (h : (step t a f).code = 0) : a.op = 4 := by
  by_cases hop4 : a.op = 4
  · exact hop4
  exfalso
  have hc := checkAuthorized_eq_zero_of_step t a f hop h
  have hcond : (t.pending == 1 && a.op != 4) = true := by
    simp [hpend, hop4]
  simp only [checkAuthorized, hcond, ↓reduceIte] at hc
  repeat' split at hc
  all_goals simp_all

/-- One step conserves balance: the new balance plus the accepted
    withdrawal amount (if any) equals the old balance. -/
theorem step_balance_add (s : State) (a : Action) (f : Facts) :
    (step s a f).state.balance.toNat +
        (if (step s a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0) =
      s.balance.toNat := by
  by_cases hc : check s a f = 0
  · have hcode : (step s a f).code = 0 := by simp [step, hc, commit]
    by_cases hop : a.op = 1
    · have hle := amount_le_balance_of_step_op_one s a f hop hcode
      have hbal : (step s a f).state.balance = s.balance - a.amount := by
        simp [step, hc, commit, hop]
      rw [hbal, UInt64.toNat_sub_of_le _ _ hle]
      have hleNat : a.amount.toNat ≤ s.balance.toNat :=
        UInt64.le_iff_toNat_le.mp hle
      simp [hcode, hop]
      omega
    · have hbal : (step s a f).state.balance = s.balance := by
        simp [step, hc, commit, hop]
      rw [hbal]
      simp [hop]
  · have hstate : (step s a f).state = s := by simp [step, hc]
    have hcode : (step s a f).code ≠ 0 := by simp [step, hc]
    rw [hstate]
    simp [hcode]

/-- Folding steps over a trace conserves balance plus total accepted
    withdrawals, for any starting state and accumulator. -/
theorem foldl_balance_add (t : State) (n : Nat)
    (tr : List (Action × Facts)) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (t, n)
    r.1.balance.toNat + r.2 = t.balance.toNat + n := by
  induction tr generalizing t n with
  | nil => simp
  | cons af tr ih =>
    simp only [List.foldl_cons]
    have hstep := step_balance_add t af.1 af.2
    have hih := ih (t := (step t af.1 af.2).state)
      (n := n + (if (step t af.1 af.2).code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))
    dsimp only at hih ⊢
    omega

end B005Proof

theorem Postbasis.Policy.withdrawals_paused_and_balance_accounted (s : State)
    (tr : List (Action × Facts)) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, 0)
    r.1.balance.toNat + r.2 = s.balance.toNat ∧
      ∀ (t : State) (a : Action) (f : Facts), t.pending = 1 → (step t a f).code = 0 →
        a.op = 4 ∨ a.op = 6 := by
  refine ⟨?_, ?_⟩
  · have h := B005Proof.foldl_balance_add s 0 tr
    simpa using h
  · intro t a f hpend hcode
    by_cases hop6 : a.op = 6
    · exact Or.inr hop6
    · exact Or.inl (B005Proof.op_eq_four_of_pending_step t a f hpend hop6 hcode)
