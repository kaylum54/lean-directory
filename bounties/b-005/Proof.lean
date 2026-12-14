import Postbasis.Policy

open Postbasis.Policy

private theorem amount_le_of_success (t : State) (a : Action) (f : Facts)
    (hcode : (step t a f).code = 0) (hop : a.op = 1) : a.amount ≤ t.balance := by
  by_cases hle : a.amount ≤ t.balance
  · exact hle
  · exfalso
    have hgt : t.balance < a.amount := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at *
      omega
    have hcheck : check t a f ≠ 0 := by
      simp [check, checkAuthorized, hop, hgt]
      split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
        (try split) <;> (try split) <;> (try split) <;> (try split) <;>
        (try split) <;> (try split) <;> (try split) <;> decide
    simp [step, hcheck] at hcode

private theorem pending_only_cancel_or_complete (t : State) (a : Action) (f : Facts)
    (hpending : t.pending = 1) (hcode : (step t a f).code = 0) :
    a.op = 4 ∨ a.op = 6 := by
  by_cases hop6 : a.op = 6
  · exact Or.inr hop6
  · by_cases hop4 : a.op = 4
    · exact Or.inl hop4
    · exfalso
      have hcheck : check t a f ≠ 0 := by
        simp [check, checkAuthorized, hpending, hop4, hop6]
        split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
          (try split) <;> (try split) <;> (try split) <;> (try split) <;>
          (try split) <;> (try split) <;> (try split) <;> decide
      simp [step, hcheck] at hcode

private theorem step_balance_accounted (t : State) (a : Action) (f : Facts) :
    (step t a f).state.balance.toNat +
        (if (step t a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0) =
      t.balance.toNat := by
  by_cases hc : check t a f = 0
  · have hcode : (step t a f).code = 0 := by simp [step, hc, commit]
    by_cases hop : a.op = 1
    · have hle : a.amount ≤ t.balance := amount_le_of_success t a f hcode hop
      have hbal : (step t a f).state.balance = t.balance - a.amount := by
        simp [step, hc, commit, hop]
      rw [hbal, UInt64.toNat_sub_of_le _ _ hle]
      have hleNat : a.amount.toNat ≤ t.balance.toNat := UInt64.le_iff_toNat_le.mp hle
      simp [hcode, hop]
      omega
    · have hbal : (step t a f).state.balance = t.balance := by
        simp [step, hc, commit, hop]
      simp [hbal, hop]
  · have hcode : (step t a f).code ≠ 0 := by simp [step, hc]
    have hstate : (step t a f).state = t := by simp [step, hc]
    simp [hstate, hcode]

private theorem foldl_balance_accounted (tr : List (Action × Facts)) (acc : State × Nat) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) acc
    r.1.balance.toNat + r.2 = acc.1.balance.toNat + acc.2 := by
  induction tr generalizing acc with
  | nil => simp
  | cons af tr ih =>
    simp only [List.foldl_cons]
    have hih := ih (acc := ((step acc.1 af.1 af.2).state,
      acc.2 + (if (step acc.1 af.1 af.2).code = 0 ∧ af.1.op = 1
        then af.1.amount.toNat else 0)))
    dsimp only [] at hih
    have hstep := step_balance_accounted acc.1 af.1 af.2
    omega

theorem Postbasis.Policy.withdrawals_paused_and_balance_accounted (s : State)
    (tr : List (Action × Facts)) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, 0)
    r.1.balance.toNat + r.2 = s.balance.toNat ∧
      ∀ (t : State) (a : Action) (f : Facts), t.pending = 1 → (step t a f).code = 0 →
        a.op = 4 ∨ a.op = 6 := by
  constructor
  · have h := foldl_balance_accounted tr (s, 0)
    simpa using h
  · intro t a f hpending hcode
    exact pending_only_cancel_or_complete t a f hpending hcode
