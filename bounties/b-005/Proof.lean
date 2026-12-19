import Postbasis.Policy

open Postbasis.Policy

/-- A step succeeds exactly when `check` accepts (cf. `Postbasis.Proofs`). -/
private theorem b005_success_iff_check (s : State) (a : Action) (f : Facts) :
    (step s a f).code = 0 ↔ check s a f = 0 := by
  by_cases h : check s a f = 0 <;> simp [step, commit, h]

/-- A successful non-completion step passed `checkAuthorized`
    (cf. `Postbasis.Proofs`). -/
private theorem b005_accepted_authorization_checked (s : State) (a : Action)
    (f : Facts) (op : a.op ≠ 6) (h : (step s a f).code = 0) :
    checkAuthorized s a f = 0 := by
  have hc := (b005_success_iff_check s a f).mp h
  simp only [check, op, beq_iff_eq, ↓reduceIte] at hc
  split at hc <;> try simp_all
  split at hc <;> try simp_all
  split at hc <;> try simp_all

/-- While a recovery is pending, `checkAuthorized` rejects every op other
    than cancel (op 4): earlier guards reject with their own codes, and
    otherwise the pending guard itself returns 8. -/
private theorem b005_checkAuthorized_ne_zero_of_pending (s : State)
    (a : Action) (f : Facts) (hpend : s.pending = 1) (hop : a.op ≠ 4) :
    checkAuthorized s a f ≠ 0 := by
  cases hd : f.domain with
  | false => simp [checkAuthorized, hd]
  | true =>
  by_cases hv : a.version = s.version
  · by_cases hn : a.nonce = s.nonce
    · by_cases he : a.expires < a.slot ∨ a.expires > expiryLimit a.slot
      · simp [checkAuthorized, hd, hv, hn, he]
      · cases hs : f.signature with
        | false => simp [checkAuthorized, hd, hv, hn, he, hs]
        | true => simp [checkAuthorized, hd, hv, hn, he, hs, hpend, hop]
    · simp [checkAuthorized, hd, hv, hn]
  · simp [checkAuthorized, hd, hv]

/-- A withdrawal (op 1) exceeding the balance is rejected by
    `checkAuthorized`: earlier guards reject with their own codes, and
    otherwise the amount guard returns 12. -/
private theorem b005_checkAuthorized_ne_zero_of_amount_gt (s : State)
    (a : Action) (f : Facts) (hop : a.op = 1) (hamt : s.balance < a.amount) :
    checkAuthorized s a f ≠ 0 := by
  cases hd : f.domain with
  | false => simp [checkAuthorized, hd]
  | true =>
  by_cases hv : a.version = s.version
  · by_cases hn : a.nonce = s.nonce
    · by_cases he : a.expires < a.slot ∨ a.expires > expiryLimit a.slot
      · simp [checkAuthorized, hd, hv, hn, he]
      · cases hs : f.signature with
        | false => simp [checkAuthorized, hd, hv, hn, he, hs]
        | true =>
        by_cases hp : s.pending = 1
        · have hop4 : a.op ≠ 4 := by rw [hop]; decide
          simp [checkAuthorized, hd, hv, hn, he, hs, hp, hop4]
        · cases hf : f.fields with
          | false => simp [checkAuthorized, hd, hv, hn, he, hs, hp, hf]
          | true =>
          cases hdest : f.destination with
          | false =>
            simp [checkAuthorized, hd, hv, hn, he, hs, hp, hf, hop, hdest]
          | true =>
            simp [checkAuthorized, hd, hv, hn, he, hs, hp, hf, hop, hdest,
              hamt]
    · simp [checkAuthorized, hd, hv, hn]
  · simp [checkAuthorized, hd, hv]

/-- One step accounts for the balance exactly: the resulting balance plus
    the amount of an accepted withdrawal (op 1) equals the initial balance.
    Rejections keep the state, accepted non-withdrawals keep the balance,
    and an accepted withdrawal passed the amount guard, so the UInt64
    subtraction in `commit` does not wrap. -/
private theorem b005_step_balance (s : State) (a : Action) (f : Facts) :
    (step s a f).state.balance.toNat +
        (if (step s a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0) =
      s.balance.toNat := by
  by_cases hc : check s a f = 0
  · have hcode : (step s a f).code = 0 :=
      (b005_success_iff_check s a f).mpr hc
    by_cases hop : a.op = 1
    · have hle : a.amount ≤ s.balance := by
        by_cases h : a.amount ≤ s.balance
        · exact h
        · exfalso
          have hgt : s.balance < a.amount := by
            apply UInt64.lt_iff_toNat_lt.mpr
            by_cases hnat : s.balance.toNat < a.amount.toNat
            · exact hnat
            · exact absurd (UInt64.le_iff_toNat_le.mpr (by omega)) h
          have hne6 : a.op ≠ 6 := by rw [hop]; decide
          have hauth :=
            b005_accepted_authorization_checked s a f hne6 hcode
          exact b005_checkAuthorized_ne_zero_of_amount_gt s a f hop hgt hauth
      have hbal : (step s a f).state.balance = s.balance - a.amount := by
        simp [step, hc, commit, hop]
      rw [hbal, ite_eq_left ⟨hcode, hop⟩, UInt64.toNat_sub_of_le _ _ hle]
      have hleNat := UInt64.le_iff_toNat_le.mp hle
      omega
    · have hbal : (step s a f).state.balance = s.balance := by
        simp [step, hc, commit, hop]
      rw [hbal]
      simp [hop]
  · have hcode : (step s a f).code ≠ 0 := fun h =>
      hc ((b005_success_iff_check s a f).mp h)
    have hstate : (step s a f).state = s := by simp [step, hc]
    rw [hstate]
    simp [hcode]

/-- Folding the one-step accounting over a trace, with a general starting
    accumulator so the induction goes through. -/
private theorem b005_fold_balance (tr : List (Action × Facts)) (s : State)
    (n : Nat) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state,
        acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat
          else 0))) (s, n)
    r.1.balance.toNat + r.2 = s.balance.toNat + n := by
  induction tr generalizing s n with
  | nil => simp
  | cons af tr ih =>
    have hstep := b005_step_balance s af.1 af.2
    have hih := ih (s := (step s af.1 af.2).state)
      (n := n + (if (step s af.1 af.2).code = 0 ∧ af.1.op = 1
        then af.1.amount.toNat else 0))
    rw [List.foldl_cons]
    dsimp only at hih ⊢
    omega

theorem Postbasis.Policy.withdrawals_paused_and_balance_accounted (s : State)
    (tr : List (Action × Facts)) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, 0)
    r.1.balance.toNat + r.2 = s.balance.toNat ∧
      ∀ (t : State) (a : Action) (f : Facts), t.pending = 1 → (step t a f).code = 0 →
        a.op = 4 ∨ a.op = 6 := by
  refine ⟨?_, ?_⟩
  · have h := b005_fold_balance tr s 0
    simpa using h
  · intro t a f hpend hcode
    by_cases h6 : a.op = 6
    · exact Or.inr h6
    · by_cases h4 : a.op = 4
      · exact Or.inl h4
      · exfalso
        have hauth := b005_accepted_authorization_checked t a f h6 hcode
        exact b005_checkAuthorized_ne_zero_of_pending t a f hpend h4 hauth
