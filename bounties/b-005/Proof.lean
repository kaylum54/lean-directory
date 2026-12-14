import Postbasis.Policy

namespace Postbasis.Policy

private theorem check_eq_zero_of_step_code_eq_zero (s : State) (a : Action) (f : Facts)
    (h : (step s a f).code = 0) : check s a f = 0 := by
  by_cases hc : check s a f = 0
  · exact hc
  · simp [step, hc] at h

private theorem checkAuthorized_eq_zero_of_check_eq_zero (s : State) (a : Action)
    (f : Facts) (hop6 : a.op ≠ 6) (hc : check s a f = 0) :
    checkAuthorized s a f = 0 := by
  unfold check at hc
  by_cases h1 : (!validState s) = true
  · simp only [h1, ↓reduceIte] at hc; cases hc
  · simp only [h1, ↓reduceIte] at hc
    by_cases h2 : (decide (a.op < 1) || decide (a.op > 6)) = true
    · simp only [h2, ↓reduceIte] at hc; cases hc
    · simp only [h2, ↓reduceIte] at hc
      by_cases h3 : (s.nonce == maxNonce) = true
      · simp only [h3, ↓reduceIte] at hc; cases hc
      · simp only [h3, ↓reduceIte] at hc
        have h4 : ¬(a.op == 6) = true := by simp [hop6]
        simp only [h4, ↓reduceIte] at hc
        exact hc

private theorem amount_le_balance_of_accepted_withdrawal (s : State) (a : Action)
    (f : Facts) (hop : a.op = 1) (h : (step s a f).code = 0) :
    a.amount ≤ s.balance := by
  have hc := checkAuthorized_eq_zero_of_check_eq_zero s a f
    (by rw [hop]; decide) (check_eq_zero_of_step_code_eq_zero s a f h)
  unfold checkAuthorized at hc
  by_cases h1 : (!f.domain) = true
  · simp only [h1, ↓reduceIte] at hc; cases hc
  · simp only [h1, ↓reduceIte] at hc
    by_cases h2 : (a.version != s.version) = true
    · simp only [h2, ↓reduceIte] at hc; cases hc
    · simp only [h2, ↓reduceIte] at hc
      by_cases h3 : (a.nonce != s.nonce) = true
      · simp only [h3, ↓reduceIte] at hc; cases hc
      · simp only [h3, ↓reduceIte] at hc
        by_cases h4 : (decide (a.expires < a.slot) ||
            decide (a.expires > expiryLimit a.slot)) = true
        · simp only [h4, ↓reduceIte] at hc; cases hc
        · simp only [h4, ↓reduceIte] at hc
          by_cases h5 : (!f.signature) = true
          · simp only [h5, ↓reduceIte] at hc; cases hc
          · simp only [h5, ↓reduceIte] at hc
            by_cases h6 : (s.pending == 1 && a.op != 4) = true
            · simp only [h6, ↓reduceIte] at hc; cases hc
            · simp only [h6, ↓reduceIte] at hc
              by_cases h7 : (!f.fields) = true
              · simp only [h7, ↓reduceIte] at hc; cases hc
              · simp only [h7, ↓reduceIte] at hc
                have h8 : (a.op == 1) = true := by simp [hop]
                simp only [h8, ↓reduceIte] at hc
                by_cases h9 : (!f.destination) = true
                · simp only [h9, ↓reduceIte] at hc; cases hc
                · simp only [h9, ↓reduceIte] at hc
                  by_cases h10 : (a.amount == 0 ||
                      decide (a.amount > s.balance)) = true
                  · simp only [h10, ↓reduceIte] at hc; cases hc
                  · by_cases hle : a.amount ≤ s.balance
                    · exact hle
                    · exfalso
                      apply h10
                      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
                      right
                      exact UInt64.lt_iff_toNat_lt.mpr (by
                        have hnot : ¬ a.amount.toNat ≤ s.balance.toNat := by
                          intro hleNat
                          exact hle (UInt64.le_iff_toNat_le.mpr hleNat)
                        omega)

private theorem step_balance_accounted (s : State) (a : Action) (f : Facts) :
    (step s a f).state.balance.toNat +
        (if (step s a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0) =
      s.balance.toNat := by
  by_cases h : (step s a f).code = 0 ∧ a.op = 1
  · rw [if_pos h]
    obtain ⟨hcode, hop⟩ := h
    have hc := check_eq_zero_of_step_code_eq_zero s a f hcode
    have hle := amount_le_balance_of_accepted_withdrawal s a f hop hcode
    have hbal : (step s a f).state.balance = s.balance - a.amount := by
      simp [step, hc, commit, hop]
    rw [hbal, UInt64.toNat_sub_of_le _ _ hle]
    have hleNat : a.amount.toNat ≤ s.balance.toNat :=
      UInt64.le_iff_toNat_le.mp hle
    omega
  · rw [if_neg h, Nat.add_zero]
    by_cases hcode : (step s a f).code = 0
    · have hop : a.op ≠ 1 := fun ho => h ⟨hcode, ho⟩
      have hc := check_eq_zero_of_step_code_eq_zero s a f hcode
      have hbal : (step s a f).state.balance = s.balance := by
        simp [step, hc, commit, hop]
      rw [hbal]
    · have hc : check s a f ≠ 0 := fun hc0 => hcode (by simp [step, hc0, commit])
      have hstate : (step s a f).state = s := by simp [step, hc]
      rw [hstate]

private theorem pending_accepted_op (t : State) (a : Action) (f : Facts)
    (hp : t.pending = 1) (h : (step t a f).code = 0) :
    a.op = 4 ∨ a.op = 6 := by
  by_cases hop6 : a.op = 6
  · exact Or.inr hop6
  · left
    have hc := checkAuthorized_eq_zero_of_check_eq_zero t a f hop6
      (check_eq_zero_of_step_code_eq_zero t a f h)
    unfold checkAuthorized at hc
    by_cases h1 : (!f.domain) = true
    · simp only [h1, ↓reduceIte] at hc; cases hc
    · simp only [h1, ↓reduceIte] at hc
      by_cases h2 : (a.version != t.version) = true
      · simp only [h2, ↓reduceIte] at hc; cases hc
      · simp only [h2, ↓reduceIte] at hc
        by_cases h3 : (a.nonce != t.nonce) = true
        · simp only [h3, ↓reduceIte] at hc; cases hc
        · simp only [h3, ↓reduceIte] at hc
          by_cases h4 : (decide (a.expires < a.slot) ||
              decide (a.expires > expiryLimit a.slot)) = true
          · simp only [h4, ↓reduceIte] at hc; cases hc
          · simp only [h4, ↓reduceIte] at hc
            by_cases h5 : (!f.signature) = true
            · simp only [h5, ↓reduceIte] at hc; cases hc
            · simp only [h5, ↓reduceIte] at hc
              by_cases h6 : (t.pending == 1 && a.op != 4) = true
              · simp only [h6, ↓reduceIte] at hc; cases hc
              · by_cases hop4 : a.op = 4
                · exact hop4
                · exfalso
                  apply h6
                  simp [hp, hop4]

private theorem fold_balance_accounted (tr : List (Action × Facts))
    (s : State) (n : Nat) :
    (tr.foldl (fun (acc : State × Nat) af =>
      ((step acc.1 af.1 af.2).state,
        acc.2 + (if (step acc.1 af.1 af.2).code = 0 ∧ af.1.op = 1
          then af.1.amount.toNat else 0)))
      (s, n)).1.balance.toNat +
    (tr.foldl (fun (acc : State × Nat) af =>
      ((step acc.1 af.1 af.2).state,
        acc.2 + (if (step acc.1 af.1 af.2).code = 0 ∧ af.1.op = 1
          then af.1.amount.toNat else 0)))
      (s, n)).2 =
      s.balance.toNat + n := by
  induction tr generalizing s n with
  | nil => simp
  | cons af rest ih =>
    obtain ⟨a, f⟩ := af
    simp only [List.foldl_cons]
    have hstep := step_balance_accounted s a f
    have hrest := ih (step s a f).state
      (n + (if (step s a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0))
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
  constructor
  · have h := Postbasis.Policy.fold_balance_accounted tr s 0
    simpa using h
  · intro t a f hp h
    exact Postbasis.Policy.pending_accepted_op t a f hp h
