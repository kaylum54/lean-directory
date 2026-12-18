import LeanBunker.Action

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
  have hreq : ∀ {α : Type} (c : Bool) (e : UInt64) (f : Unit → SolanaM α) (st : SvmState)
      (v : α) (st' : SvmState),
      SolanaM.bind (SolanaM.require c e) f st = .ok v st' → c = true ∧ f () st = .ok v st' := by
    intro α c e f st v st' hm
    cases c with
    | false => cases hm
    | true => exact ⟨rfl, hm⟩
  have hbind : ∀ {α β : Type} (m : SolanaM α) (f : α → SolanaM β) (st : SvmState)
      (v : β) (st' : SvmState),
      SolanaM.bind m f st = .ok v st' → ∃ x s1, m st = .ok x s1 ∧ f x s1 = .ok v st' := by
    intro α β m f st v st' hm
    unfold SolanaM.bind at hm
    cases hms : m st with
    | err _ _ => rw [hms] at hm; cases hm
    | ok x s1 => rw [hms] at hm; exact ⟨x, s1, rfl, hm⟩
  have htake : ∀ (off size : UInt64) (r : Bool × UInt64 × UInt64) (s1 : SvmState),
      LeanBunker.Action.takeOpt p len off size s = .ok r s1 →
      s1 = s ∧ s.readU8 (p + off) = (if r.1 then 1 else 0) ∧
        r.2.2 = off + 1 + (if r.1 then size else 0) := by
    intro off size r s1 ht
    unfold LeanBunker.Action.takeOpt at ht
    obtain ⟨_, ht⟩ := hreq _ _ _ _ _ _ ht
    dsimp only [Bind.bind, SolanaM.bind, loadU8, rawLoadU8] at ht
    by_cases h0 : (s.readU8 (p + off) == 0) = true
    · simp only [h0, ↓reduceIte] at ht
      cases ht
      exact ⟨rfl, by simpa [beq_iff_eq] using h0, by simp⟩
    · simp only [h0] at ht
      obtain ⟨h1, ht⟩ := hreq _ _ _ _ _ _ ht
      cases ht
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      exact ⟨rfl, by simpa using h1.1, by simp⟩
  unfold LeanBunker.Action.decode at h
  obtain ⟨_, h⟩ := hreq _ _ _ _ _ _ h
  dsimp only [Bind.bind, SolanaM.bind, loadU8, rawLoadU8,
    LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
    LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
    LeanBunker.Action.TAG_SET_THRESHOLD] at h
  by_cases htag0 : (s.readU8 (p + 0) == 0) = true
  · simp only [htag0, ↓reduceIte] at h
    obtain ⟨hlen, h⟩ := hreq _ _ _ _ _ _ h
    cases h
    exact Or.inl ⟨by simpa [beq_iff_eq] using htag0,
      by simpa [LeanBunker.Action.WITHDRAW_LEN, beq_iff_eq] using hlen⟩
  · simp only [htag0] at h
    by_cases htag1 : (s.readU8 (p + 0) == 1) = true
    · simp only [htag1, ↓reduceIte] at h
      obtain ⟨hlen, h⟩ := hreq _ _ _ _ _ _ h
      cases h
      exact Or.inr (Or.inl ⟨by simpa [beq_iff_eq] using htag1,
        by simpa [LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, beq_iff_eq] using hlen⟩)
    · simp only [htag1] at h
      by_cases htag2 : (s.readU8 (p + 0) == 2) = true
      · simp only [htag2, ↓reduceIte] at h
        have htag2' : s.readU8 (p + 0) = 2 := by simpa [beq_iff_eq] using htag2
        obtain ⟨r1, s1, h1, h⟩ := hbind _ _ _ _ _ h
        obtain ⟨hs1, hf1, ho1⟩ := htake 33 8 r1 s1 h1
        subst hs1
        obtain ⟨r2, s2, h2, h⟩ := hbind _ _ _ _ _ h
        obtain ⟨hs2, hf2, ho2⟩ := htake r1.2.2 8 r2 s2 h2
        subst hs2
        obtain ⟨r3, s3, h3, h⟩ := hbind _ _ _ _ _ h
        obtain ⟨hs3, hf3, ho3⟩ := htake r2.2.2 32 r3 s3 h3
        subst hs3
        obtain ⟨hlen, h⟩ := hreq _ _ _ _ _ _ h
        have hlen' : r3.2.2 = len := by simpa [beq_iff_eq] using hlen
        cases h1b : r1.1 <;> cases h2b : r2.1 <;> cases h3b : r3.1 <;>
          simp only [h1b, h2b, h3b, ↓reduceIte, SolanaM.bind, Pure.pure, SolanaM.pure,
            loadU64, rawLoadU64] at h hf1 hf2 hf3 ho1 ho2 ho3 <;>
          cases h <;>
          refine Or.inr (Or.inr (Or.inl ⟨htag2', hf1, ?_, ?_, ?_⟩)) <;>
          simp only [ho1, ho2, ho3, UInt64.add_assoc] at hf2 hf3 hlen' ⊢ <;>
          first | exact hf2 | exact hf3 | exact hlen'.symm
      · simp only [htag2] at h
        by_cases htag3 : (s.readU8 (p + 0) == 3) = true
        · simp only [htag3, ↓reduceIte] at h
          obtain ⟨hlen, h⟩ := hreq _ _ _ _ _ _ h
          cases h
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simpa [beq_iff_eq] using htag3,
            by simpa [LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.RAW_PUBKEY_LEN, beq_iff_eq] using hlen⟩)))
        · simp only [htag3] at h
          by_cases htag4 : (s.readU8 (p + 0) == 4) = true
          · simp only [htag4, ↓reduceIte] at h
            obtain ⟨hlen, h⟩ := hreq _ _ _ _ _ _ h
            cases h
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by simpa [beq_iff_eq] using htag4,
              by simpa [LeanBunker.Action.SET_THRESHOLD_LEN, beq_iff_eq] using hlen⟩)))
          · simp only [htag4] at h
            cases h
