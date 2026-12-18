import LeanBunker.Action

open LeanSVM

theorem takeOpt_ok {p len off size : UInt64} {b : Bool} {vo no : UInt64} {s s' : SvmState}
    (h : LeanBunker.Action.takeOpt p len off size s = .ok (b, vo, no) s') :
    s' = s ∧ s.readU8 (p + off) = (if b then 1 else 0) ∧
    no = off + (if b then 1 + size else 1) ∧
    (b = true → off + 1 + size ≤ len) ∧ off < len := by
  unfold LeanBunker.Action.takeOpt at h
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail,
    LeanSVM.loadU8, LeanSVM.rawLoadU8] at h
  by_cases hl : off < len
  · have hl' : decide (off < len) = true := decide_eq_true hl
    simp only [hl', ↓reduceIte, SolanaM.pure] at h
    by_cases hz : s.readU8 (p + off) = 0
    · have hc : (s.readU8 (p + off) == 0) = true := by simp [hz]
      simp only [hc, ↓reduceIte, SolanaM.pure] at h
      cases h
      refine ⟨rfl, ?_, ?_, ?_, hl⟩
      · simp [hz]
      · simp
      · intro hb; cases hb
    · have hc : (s.readU8 (p + off) == 0) = false := by
        simp [beq_eq_false_iff_ne, hz]
      simp only [hc, Bool.false_eq_true, ↓reduceIte, SolanaM.bind] at h
      by_cases h1 : s.readU8 (p + off) = 1 ∧ off + 1 + size ≤ len
      · have hc1 : (s.readU8 (p + off) == 1 && decide (off + 1 + size ≤ len)) = true := by
          simp [h1.1, h1.2]
        simp only [hc1, ↓reduceIte, SolanaM.pure, SolanaM.bind] at h
        cases h
        refine ⟨rfl, ?_, ?_, ?_, hl⟩
        · simp [h1.1]
        · simp only [↓reduceIte]; exact UInt64.add_assoc off 1 size
        · intro _; exact h1.2
      · have hc1 : (s.readU8 (p + off) == 1 && decide (off + 1 + size ≤ len)) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
          rcases Classical.em (s.readU8 (p + off) = 1) with h | h
          · right; intro hle; exact h1 ⟨h, hle⟩
          · left; exact h
        simp only [hc1, Bool.false_eq_true, ↓reduceIte, SolanaM.fail, SolanaM.bind] at h
        cases h
  · have hl' : decide (off < len) = false := decide_eq_false hl
    simp only [hl', Bool.false_eq_true, ↓reduceIte, SolanaM.fail, SolanaM.bind] at h
    cases h

open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  unfold LeanBunker.Action.decode at h
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail,
    LeanSVM.loadU8, LeanSVM.rawLoadU8, LeanSVM.loadU64, LeanSVM.rawLoadU64] at h
  split at h
  · rename_i u st heq
    by_cases hl : len ≥ 1
    · have hl' : decide (len ≥ 1) = true := decide_eq_true hl
      simp only [hl', ↓reduceIte, SolanaM.require, SolanaM.pure, SolanaM.fail] at heq
      cases heq
      split at h
      · rename_i htag
        have htag' : s.readU8 p = 0 := by
          simp only [LeanBunker.Action.TAG_WITHDRAW] at htag
          simpa [UInt64.add_zero] using htag
        by_cases hlw : len = 73
        · have hcl : (len == LeanBunker.Action.WITHDRAW_LEN) = true := by
            simp [LeanBunker.Action.WITHDRAW_LEN, hlw]
          simp only [hcl, ↓reduceIte, SolanaM.pure, SolanaM.bind, LeanSVM.loadU64,
            LeanSVM.rawLoadU64] at h
          cases h
          exact Or.inl ⟨by simpa using htag', hlw⟩
        · have hcl : (len == LeanBunker.Action.WITHDRAW_LEN) = false := by
            simp [LeanBunker.Action.WITHDRAW_LEN, beq_eq_false_iff_ne, hlw]
          simp only [hcl, Bool.false_eq_true, ↓reduceIte, SolanaM.fail, SolanaM.bind] at h
          cases h
      · split at h
        · rename_i htag
          have htag' : s.readU8 p = 1 := by
            simp only [LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER] at htag
            simpa [UInt64.add_zero] using htag
          by_cases hl1 : len = 65
          · have hcl : (len == LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN) = true := by
              simp [LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, hl1]
            simp only [hcl, ↓reduceIte, SolanaM.pure, SolanaM.bind] at h
            cases h
            exact Or.inr (Or.inl ⟨by simpa using htag', hl1⟩)
          · have hcl : (len == LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN) = false := by
              simp [LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, beq_eq_false_iff_ne, hl1]
            simp only [hcl, Bool.false_eq_true, ↓reduceIte, SolanaM.fail, SolanaM.bind] at h
            cases h
        · split at h
          · rename_i htag
            have htag' : s.readU8 p = 2 := by
              simp only [LeanBunker.Action.TAG_SET_LOCKUP] at htag
              simpa [UInt64.add_zero] using htag
            cases hx1 : LeanBunker.Action.takeOpt p len 33 8 s with
            | err c st =>
              simp only [SolanaM.bind, hx1] at h
              cases h
            | ok x1 st1 =>
              rcases x1 with ⟨b1, vo1, no1⟩
              obtain ⟨hst1, hf1, hn1, hb1, _⟩ := takeOpt_ok hx1
              subst hst1
              simp only [SolanaM.bind, hx1] at h
              cases hx2 : LeanBunker.Action.takeOpt p len no1 8 st1 with
              | err c st =>
                simp only [SolanaM.bind, hx2] at h
                cases h
              | ok x2 st2 =>
                rcases x2 with ⟨b2, vo2, no2⟩
                obtain ⟨hst2, hf2, hn2, hb2, _⟩ := takeOpt_ok hx2
                subst hst2
                simp only [SolanaM.bind, hx2] at h
                cases hx3 : LeanBunker.Action.takeOpt p len no2 32 st2 with
                | err c st =>
                  simp only [SolanaM.bind, hx3] at h
                  cases h
                | ok x3 st3 =>
                  rcases x3 with ⟨b3, vo3, no3⟩
                  obtain ⟨hst3, hf3, hn3, hb3, _⟩ := takeOpt_ok hx3
                  subst hst3
                  simp only [SolanaM.bind, hx3] at h
                  by_cases hlen_eq : no3 = len
                  · have hce : (no3 == len) = true := by simp [hlen_eq]
                    simp only [hce, ↓reduceIte, SolanaM.bind, SolanaM.pure] at h
                    cases b1 <;> cases b2 <;> cases b3
                    all_goals
                      simp only [Bool.false_eq_true, ↓reduceIte, SolanaM.bind, SolanaM.pure,
                        LeanSVM.loadU64, LeanSVM.rawLoadU64] at h
                      cases h
                      simp only [Bool.false_eq_true, ↓reduceIte, UInt64.add_zero] at hf1 hf2 hf3 hn1 hn2 hn3 ⊢
                      refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩))
                      · exact htag'
                      · exact hf1
                      · rw [hn1] at hf2
                        try simp only [UInt64.add_assoc] at hf2 ⊢
                        exact hf2
                      · rw [hn2, hn1] at hf3
                        try simp only [UInt64.add_assoc] at hf3 ⊢
                        exact hf3
                      · rw [← hlen_eq, hn3, hn2, hn1]
                        decide
                  · have hce : (no3 == len) = false := by
                      simp [beq_eq_false_iff_ne, hlen_eq]
                    simp only [hce, Bool.false_eq_true, ↓reduceIte, SolanaM.fail, SolanaM.bind] at h
                    cases h
          · split at h
            · rename_i htag
              have htag' : s.readU8 p = 3 := by
                simp only [LeanBunker.Action.TAG_REPLACE_KEY] at htag
                simpa [UInt64.add_zero] using htag
              by_cases hl3 : len = 899
              · have hcl : (len == LeanBunker.Action.REPLACE_KEY_LEN) = true := by
                  simp [LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.RAW_PUBKEY_LEN, hl3]
                simp only [hcl, ↓reduceIte, SolanaM.pure, SolanaM.bind, LeanSVM.loadU8,
                  LeanSVM.rawLoadU8] at h
                cases h
                exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simpa using htag', hl3⟩)))
              · have hcl : (len == LeanBunker.Action.REPLACE_KEY_LEN) = false := by
                  simp [LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.RAW_PUBKEY_LEN, beq_eq_false_iff_ne, hl3]
                simp only [hcl, Bool.false_eq_true, ↓reduceIte, SolanaM.fail, SolanaM.bind] at h
                cases h
            · split at h
              · rename_i htag
                have htag' : s.readU8 p = 4 := by
                  simp only [LeanBunker.Action.TAG_SET_THRESHOLD] at htag
                  simpa [UInt64.add_zero] using htag
                by_cases hl4 : len = 2
                · have hcl : (len == LeanBunker.Action.SET_THRESHOLD_LEN) = true := by
                    simp [LeanBunker.Action.SET_THRESHOLD_LEN, hl4]
                  simp only [hcl, ↓reduceIte, SolanaM.pure, SolanaM.bind, LeanSVM.loadU8,
                    LeanSVM.rawLoadU8] at h
                  cases h
                  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by simpa using htag', hl4⟩)))
                · have hcl : (len == LeanBunker.Action.SET_THRESHOLD_LEN) = false := by
                    simp [LeanBunker.Action.SET_THRESHOLD_LEN, beq_eq_false_iff_ne, hl4]
                  simp only [hcl, Bool.false_eq_true, ↓reduceIte, SolanaM.fail, SolanaM.bind] at h
                  cases h
              · cases h
    · have hl' : decide (len ≥ 1) = false := decide_eq_false hl
      simp only [hl', Bool.false_eq_true, ↓reduceIte, SolanaM.require, SolanaM.pure, SolanaM.fail] at heq
      cases heq
  · cases h
