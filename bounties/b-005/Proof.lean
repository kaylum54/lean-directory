import Postbasis.Policy

theorem Postbasis.Policy.withdrawals_paused_and_balance_accounted (s : State)
    (tr : List (Action × Facts)) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, 0)
    r.1.balance.toNat + r.2 = s.balance.toNat ∧
      ∀ (t : State) (a : Action) (f : Facts), t.pending = 1 → (step t a f).code = 0 →
        a.op = 4 ∨ a.op = 6 := by
  have h_check_of_step : ∀ (st : State) (a : Action) (f : Facts),
      (step st a f).code = 0 → check st a f = 0 := by
    intro st a f h
    by_cases hc : check st a f = 0
    · exact hc
    · exfalso
      simp [step, hc] at h
  have h_auth_of_check : ∀ (st : State) (a : Action) (f : Facts),
      a.op ≠ 6 → check st a f = 0 → checkAuthorized st a f = 0 := by
    intro st a f hop6 hc
    have h6 : (a.op == 6) = false := beq_false_of_ne hop6
    cases h1 : validState st
    · simp only [check, h1, Bool.not_false, ↓reduceIte] at hc
      exact absurd hc (by decide)
    · cases h2 : (a.op < 1 || a.op > 6)
      · cases h3 : (st.nonce == maxNonce)
        · simp only [check, h1, h2, h3, h6, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
          exact hc
        · simp only [check, h1, h2, h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
          exact absurd hc (by decide)
      · simp only [check, h1, h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
        exact absurd hc (by decide)
  have h_auth_prefix : ∀ (st : State) (a : Action) (f : Facts),
      checkAuthorized st a f = 0 →
      f.domain = true ∧
        (a.version != st.version) = false ∧
        (a.nonce != st.nonce) = false ∧
        (a.expires < a.slot || a.expires > expiryLimit a.slot) = false ∧
        f.signature = true ∧
        (st.pending == 1 && a.op != 4) = false := by
    intro st a f hauth
    cases h1 : f.domain
    · simp [checkAuthorized, h1] at hauth
    cases h2 : (a.version != st.version)
    case true => simp [checkAuthorized, h1, h2] at hauth
    case false =>
    cases h3 : (a.nonce != st.nonce)
    case true => simp [checkAuthorized, h1, h2, h3] at hauth
    case false =>
    cases h4 : (a.expires < a.slot || a.expires > expiryLimit a.slot)
    case true => simp [checkAuthorized, h1, h2, h3, h4] at hauth
    case false =>
    cases h5 : f.signature
    case false => simp [checkAuthorized, h1, h2, h3, h4, h5] at hauth
    case true =>
    cases h6 : (st.pending == 1 && a.op != 4)
    case true => simp [checkAuthorized, h1, h2, h3, h4, h5, h6] at hauth
    case false => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h_step : ∀ (st : State) (n : Nat) (a : Action) (f : Facts),
      let res := step st a f
      res.state.balance.toNat + (n + (if res.code = 0 ∧ a.op = 1 then a.amount.toNat else 0)) =
        st.balance.toNat + n := by
    intro st n a f
    dsimp only
    by_cases hc : check st a f = 0
    · by_cases hop : a.op = 1
      · have hop6 : a.op ≠ 6 := by
          intro h6
          rw [hop] at h6
          exact absurd h6 (by decide)
        have hauth := h_auth_of_check st a f hop6 hc
        rcases h_auth_prefix st a f hauth with ⟨h1, h2, h3, h4, h5, h6⟩
        have hle : a.amount ≤ st.balance := by
          by_cases hle' : a.amount ≤ st.balance
          · exact hle'
          · exfalso
            have hgt : st.balance < a.amount := by
              simp only [UInt64.le_iff_toNat_le] at hle'
              exact UInt64.lt_iff_toNat_lt.mpr (by omega)
            have hgtb : (a.amount == 0 || a.amount > st.balance) = true := by simp [hgt]
            have hop1 : (a.op == 1) = true := beq_iff_eq.mpr hop
            cases h7 : f.fields
            case false => simp [checkAuthorized, h1, h2, h3, h4, h5, h6, h7] at hauth
            case true =>
            cases h8 : f.destination
            case false => simp [checkAuthorized, h1, h2, h3, h4, h5, h6, h7, hop1, h8] at hauth
            case true => simp [checkAuthorized, h1, h2, h3, h4, h5, h6, h7, hop1, h8, hgtb] at hauth
        have hsub : (st.balance - a.amount).toNat = st.balance.toNat - a.amount.toNat :=
          UInt64.toNat_sub_of_le st.balance a.amount hle
        have hleNat : a.amount.toNat ≤ st.balance.toNat := UInt64.le_iff_toNat_le.mp hle
        simp only [step, hc, beq_self_eq_true, ↓reduceIte, commit, hop, and_self, hsub]
        omega
      · have hbeq : (a.op == 1) = false := beq_false_of_ne hop
        simp [step, hc, commit, hop, hbeq]
    · have hbeq : (check st a f == 0) = false := beq_false_of_ne hc
      simp [step, hc, hbeq]
  have h_fold : ∀ (acc : State × Nat),
      (tr.foldl (fun (acc : State × Nat) af =>
        let res := step acc.1 af.1 af.2
        (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) acc).1.balance.toNat +
      (tr.foldl (fun (acc : State × Nat) af =>
        let res := step acc.1 af.1 af.2
        (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) acc).2 =
        acc.1.balance.toNat + acc.2 := by
    induction tr with
    | nil =>
      intro acc
      rfl
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih]
      exact h_step acc.1 acc.2 hd.1 hd.2
  refine ⟨?_, ?_⟩
  · simpa using h_fold (s, 0)
  · intro t a f hpend hcode
    have hc := h_check_of_step t a f hcode
    by_cases hop6 : a.op = 6
    · exact Or.inr hop6
    · refine Or.inl ?_
      have hauth := h_auth_of_check t a f hop6 hc
      have h6 := (h_auth_prefix t a f hauth).2.2.2.2.2
      by_cases hop4 : a.op = 4
      · exact hop4
      · simp [hpend, hop4] at h6
