import Postbasis.Policy

open Postbasis.Policy
namespace PolicyBalance

theorem authorized {s : State} {a : Action} {f : Facts}
    (h : check s a f = 0) (notSix : a.op ≠ 6) : checkAuthorized s a f = 0 := by
  unfold check at h
  simp only [beq_iff_eq, notSix, ↓reduceIte] at h
  repeat' split at h
  all_goals first | exact h | contradiction

theorem funded {s : State} {a : Action} {f : Facts}
    (h : check s a f = 0) (pay : a.op = 1) : a.amount ≤ s.balance := by
  have g := authorized h (by rw [pay]; decide)
  unfold checkAuthorized at g
  by_cases gt : a.amount > s.balance
  · simp [pay, gt] at g
    repeat' split at g
    all_goals contradiction
  simp only [GT.gt, UInt64.lt_iff_toNat_lt] at gt
  exact UInt64.le_iff_toNat_le.mpr (by omega)

theorem pause (s : State) (a : Action) (f : Facts)
    (hp : s.pending = 1) (hs : (step s a f).code = 0) : a.op = 4 ∨ a.op = 6 := by
  by_cases done : a.op = 6
  · exact Or.inr done
  by_cases cancel : a.op = 4
  · exact Or.inl cancel
  have h : check s a f = 0 := by
    simp only [step, beq_iff_eq] at hs
    split at hs
    · assumption
    · exact hs
  have g := authorized h done
  unfold checkAuthorized at g
  simp [hp, cancel] at g
  repeat' split at g
  all_goals contradiction

def advance (p : State × Nat) (af : Action × Facts) : State × Nat :=
  let r := step p.1 af.1 af.2
  (r.state, p.2 + if r.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0)

def total (p : State × Nat) := p.1.balance.toNat + p.2

theorem one (p : State × Nat) (af : Action × Facts) : total (advance p af) = total p := by
  obtain ⟨s,n⟩ := p
  obtain ⟨a,f⟩ := af
  by_cases h : check s a f = 0
  · by_cases pay : a.op = 1
    · have le := funded h pay
      have hn := UInt64.le_iff_toNat_le.mp le
      simp [total, advance, step, h, commit, pay, UInt64.toNat_sub_of_le _ _ le]
      omega
    · simp [total, advance, step, h, commit, pay]
  · simp [total, advance, step, h]

theorem many (xs : List (Action × Facts)) (p : State × Nat) :
    total (xs.foldl advance p) = total p := by
  induction xs generalizing p with
  | nil => rfl
  | cons af xs ih => exact (ih (advance p af)).trans (one p af)

end PolicyBalance

theorem Postbasis.Policy.withdrawals_paused_and_balance_accounted (s : State)
    (tr : List (Action × Facts)) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, 0)
    r.1.balance.toNat + r.2 = s.balance.toNat ∧
      ∀ (t : State) (a : Action) (f : Facts), t.pending = 1 → (step t a f).code = 0 →
        a.op = 4 ∨ a.op = 6 := by
  exact ⟨PolicyBalance.many tr (s,0), PolicyBalance.pause⟩
