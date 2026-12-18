import LeanMultisig.Model.StateMachine

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  -- One step: `lastReset` never decreases, and if it is unchanged then no
  -- period reset happened, so the use is deducted from `remainingAmount`.
  have step : ∀ (a b : LeanMultisig.Model.SpendingLimit) (amt now : Nat),
      LeanMultisig.Model.spendingLimitUse a amt now = .ok b →
      a.lastReset ≤ b.lastReset ∧
      (b.lastReset = a.lastReset →
        amt ≤ a.remainingAmount ∧ b.remainingAmount = a.remainingAmount - amt) := by
    intro a b amt now hab
    unfold LeanMultisig.Model.spendingLimitUse at hab
    dsimp only at hab
    by_cases hcond : (a.periodSeconds > 0 && now > a.lastReset &&
        now - a.lastReset > a.periodSeconds) = true
    · simp only [hcond, ↓reduceIte] at hab
      by_cases hgt : amt > a.amount
      · simp only [hgt, ↓reduceIte] at hab
        simp at hab
      · simp only [hgt, ↓reduceIte] at hab
        have hb := Except.ok.inj hab
        subst hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hper : a.periodSeconds > 0 := by omega
        have hdiff : a.periodSeconds ≤ now - a.lastReset := by omega
        constructor
        · dsimp only
          omega
        · intro heq
          dsimp only at heq
          have hdiv : 1 ≤ (now - a.lastReset) / a.periodSeconds :=
            (Nat.one_le_div_iff hper).2 hdiff
          have h1 : 1 * a.periodSeconds ≤
              (now - a.lastReset) / a.periodSeconds * a.periodSeconds :=
            Nat.mul_le_mul_right _ hdiv
          omega
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hab
      by_cases hgt : amt > a.remainingAmount
      · simp only [hgt, ↓reduceIte] at hab
        simp at hab
      · simp only [hgt, ↓reduceIte] at hab
        have hb := Except.ok.inj hab
        subst hb
        constructor
        · dsimp only
          omega
        · intro _
          dsimp only
          omega
  -- Folding uses never decreases `lastReset`.
  have mono : ∀ (us : List (Nat × Nat)) (a b : LeanMultisig.Model.SpendingLimit),
      us.foldlM (fun s u => LeanMultisig.Model.spendingLimitUse s u.1 u.2) a = .ok b →
      a.lastReset ≤ b.lastReset := by
    intro us
    induction us with
    | nil =>
      intro a b hab
      simp only [List.foldlM_nil] at hab
      have hab' : a = b := Except.ok.inj hab
      subst hab'
      omega
    | cons u us ih =>
      intro a b hab
      simp only [List.foldlM_cons] at hab
      cases h1 : LeanMultisig.Model.spendingLimitUse a u.1 u.2 with
      | error e => rw [h1] at hab; cases hab
      | ok a1 =>
        rw [h1] at hab
        dsimp only [bind, Except.bind] at hab
        have hs1 := (step a a1 u.1 u.2 h1).1
        have hs2 := ih a1 b hab
        omega
  -- Telescoping: with no net change of `lastReset`, every step deducts from
  -- the remaining allowance, so total spent + final remaining = initial.
  have tele : ∀ (us : List (Nat × Nat)) (a b : LeanMultisig.Model.SpendingLimit),
      us.foldlM (fun s u => LeanMultisig.Model.spendingLimitUse s u.1 u.2) a = .ok b →
      b.lastReset = a.lastReset →
      (us.map Prod.fst).sum + b.remainingAmount = a.remainingAmount := by
    intro us
    induction us with
    | nil =>
      intro a b hab _
      simp only [List.foldlM_nil] at hab
      have hab' : a = b := Except.ok.inj hab
      subst hab'
      simp
    | cons u us ih =>
      intro a b hab hsame
      simp only [List.foldlM_cons] at hab
      cases h1 : LeanMultisig.Model.spendingLimitUse a u.1 u.2 with
      | error e => rw [h1] at hab; cases hab
      | ok a1 =>
        rw [h1] at hab
        dsimp only [bind, Except.bind] at hab
        have hstep := step a a1 u.1 u.2 h1
        have hmono := mono us a1 b hab
        -- a.lastReset ≤ a1.lastReset ≤ b.lastReset = a.lastReset, so all equal
        have heq1 : a1.lastReset = a.lastReset := by omega
        have heq2 : b.lastReset = a1.lastReset := by omega
        obtain ⟨hle, hrem⟩ := hstep.2 heq1
        have hih := ih a1 b hab heq2
        simp only [List.map_cons, List.sum_cons]
        omega
  have htele := tele uses sl sl' h hsame
  omega
