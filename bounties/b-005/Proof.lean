import Postbasis.Policy

namespace Postbasis.Policy

/-- `step` reports exactly the code computed by `check`. -/
theorem step_code (s : State) (a : Action) (f : Facts) :
    (step s a f).code = check s a f := by
  simp only [step]
  split <;> simp_all [commit]

/-- While a rotation is pending, only discarding a candidate (op 4) or
permissionless completion (op 6) can be accepted. -/
theorem check_pending (t : State) (a : Action) (f : Facts)
    (hp : t.pending = 1) (h4 : a.op ≠ 4) (h6 : a.op ≠ 6) : check t a f ≠ 0 := by
  intro h
  unfold check checkAuthorized at h
  by_cases c1 : validState t = false <;>
    by_cases c2 : a.op = 0 ∨ 6 < a.op <;>
      by_cases c3 : t.nonce = maxNonce <;>
        by_cases c4 : f.domain = false <;>
          by_cases c5 : a.version = t.version <;>
            by_cases c6 : a.nonce = t.nonce <;>
              by_cases c7 : a.expires < a.slot ∨ expiryLimit a.slot < a.expires <;>
                by_cases c8 : f.signature = false <;>
                  simp [hp, h4, h6, c1, c2, c3, c4, c5, c6, c7, c8] at h

/-- An accepted withdrawal never exceeds the balance. -/
theorem check_op1_le (s : State) (a : Action) (f : Facts)
    (hc : check s a f = 0) (ho : a.op = 1) : a.amount ≤ s.balance := by
  rcases Decidable.em (a.amount ≤ s.balance) with hle | hnle
  · exact hle
  exfalso
  have hgt : s.balance < a.amount := UInt64.not_le.mp hnle
  unfold check checkAuthorized at hc
  by_cases c1 : validState s = false <;>
    by_cases c3 : s.nonce = maxNonce <;>
      by_cases c4 : f.domain = false <;>
        by_cases c5 : a.version = s.version <;>
          by_cases c6 : a.nonce = s.nonce <;>
            by_cases c7 : a.expires < a.slot ∨ expiryLimit a.slot < a.expires <;>
              by_cases c8 : f.signature = false <;>
                by_cases c9 : s.pending = 1 <;>
                  by_cases c10 : f.fields = false <;>
                    by_cases c11 : f.destination = false <;>
                      simp [ho, hgt, c1, c3, c4, c5, c6, c7, c8, c9, c10, c11] at hc

/-- One step preserves the sum of the balance and the amount withdrawn. -/
theorem step_balance (s : State) (a : Action) (f : Facts) :
    (step s a f).state.balance.toNat
      + (if (step s a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0)
      = s.balance.toNat := by
  by_cases hc : check s a f = 0
  · have hstep : step s a f = commit s a := by
      simp only [step, hc]
      rfl
    have hcode : (step s a f).code = 0 := by rw [step_code]; exact hc
    by_cases ho : a.op = 1
    · have hle := check_op1_le s a f hc ho
      have hb : (step s a f).state.balance = s.balance - a.amount := by
        rw [hstep]
        simp only [commit, ho]
        simp
      rw [hb, ite_eq_left ⟨hcode, ho⟩, UInt64.toNat_sub_of_le _ _ hle]
      have := UInt64.le_iff_toNat_le.mp hle
      omega
    · have hb : (step s a f).state.balance = s.balance := by
        rw [hstep]
        simp only [commit]
        simp [ho]
      rw [hb, ite_eq_right (fun h => ho h.2), Nat.add_zero]
  · have hstep : step s a f = { code := check s a f, effect := 0, state := s } := by
      simp only [step]
      rw [ite_eq_right (by simp [hc])]
    have hcode : (step s a f).code = check s a f := step_code s a f
    have hb : (step s a f).state = s := by rw [hstep]
    rw [hb, ite_eq_right (fun h => hc (hcode ▸ h.1)), Nat.add_zero]

/-- The fold invariant: balance plus accumulated withdrawals stays constant. -/
theorem fold_balance (tr : List (Action × Facts)) : ∀ (s : State) (n : Nat),
    (tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0)))
      (s, n)).1.balance.toNat
    + (tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0)))
      (s, n)).2
    = s.balance.toNat + n := by
  induction tr with
  | nil => intro s n; simp
  | cons af rest ih =>
    intro s n
    rw [List.foldl_cons]
    have h := ih (step s af.1 af.2).state
      (n + (if (step s af.1 af.2).code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))
    have hb := step_balance s af.1 af.2
    simp only at h ⊢
    omega

end Postbasis.Policy

open Postbasis.Policy in
theorem Postbasis.Policy.withdrawals_paused_and_balance_accounted (s : State)
    (tr : List (Action × Facts)) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, 0)
    r.1.balance.toNat + r.2 = s.balance.toNat ∧
      ∀ (t : State) (a : Action) (f : Facts), t.pending = 1 → (step t a f).code = 0 →
        a.op = 4 ∨ a.op = 6 := by
  refine ⟨?_, ?_⟩
  · have h := fold_balance tr s 0
    simpa using h
  · intro t a f hp hc
    rcases Decidable.em (a.op = 4) with h4 | h4
    · exact Or.inl h4
    rcases Decidable.em (a.op = 6) with h6 | h6
    · exact Or.inr h6
    exact absurd (by rw [← step_code]; exact hc) (check_pending t a f hp h4 h6)
