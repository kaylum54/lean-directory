import LeanBunker.Action

open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧ s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  -- Specification of one `Option` read: the state is unchanged, the flag byte at `p + off`
  -- is `0`/`1` according as the option is absent/present, and the offset after it advances
  -- by `1` or by `1 + size`.
  have htake : ∀ (off size : UInt64) (t t' : SvmState) (r : Bool × UInt64 × UInt64),
      LeanBunker.Action.takeOpt p len off size t = .ok r t' →
      t' = t ∧ ((r.1 = false ∧ r.2.2 = off + 1 ∧ t.readU8 (p + off) = 0) ∨
        (r.1 = true ∧ r.2.2 = off + 1 + size ∧ t.readU8 (p + off) = 1)) := by
    intro off size t t' r hr
    unfold LeanBunker.Action.takeOpt at hr
    simp only [LeanSVM.Verify.bind_ok_iff] at hr
    obtain ⟨_, t1, h1, flag, t2, h2, hr⟩ := hr
    obtain ⟨-, ht1⟩ := (LeanSVM.Verify.require_ok_iff _ _ _ _ _).mp h1
    obtain ⟨hflag, ht2⟩ := (LeanSVM.Verify.loadU8_ok_iff _ _ _ _ _).mp h2
    rw [ht1] at hflag
    rw [ht2, ht1] at hr
    subst hflag
    by_cases hf : t.readU8 (p + off) == 0
    · rw [ite_eq_left hf] at hr
      simp only [LeanSVM.Verify.pure_ok_iff] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨rfl, Or.inl ⟨rfl, rfl, beq_iff_eq.mp hf⟩⟩
    · rw [ite_eq_right hf] at hr
      simp only [LeanSVM.Verify.bind_ok_iff] at hr
      obtain ⟨_, t3, h3, hr⟩ := hr
      obtain ⟨hcond, rfl⟩ := (LeanSVM.Verify.require_ok_iff _ _ _ _ _).mp h3
      simp only [LeanSVM.Verify.pure_ok_iff] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine ⟨rfl, Or.inr ⟨rfl, rfl, ?_⟩⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact hcond.1
  unfold LeanBunker.Action.decode at h
  simp only [LeanSVM.Verify.bind_ok_iff] at h
  obtain ⟨_, s1, h1, tag, s2, h2, h⟩ := h
  obtain ⟨-, hs1⟩ := (LeanSVM.Verify.require_ok_iff _ _ _ _ _).mp h1
  obtain ⟨-, hs2⟩ := (LeanSVM.Verify.loadU8_ok_iff _ _ _ _ _).mp h2
  rw [hs2, hs1] at h
  by_cases ht : tag == LeanBunker.Action.TAG_WITHDRAW
  · rw [ite_eq_left ht] at h
    simp only [LeanSVM.Verify.bind_ok_iff] at h
    obtain ⟨_, s3, h3, _, s4, h4, h⟩ := h
    obtain ⟨hlen, rfl⟩ := (LeanSVM.Verify.require_ok_iff _ _ _ _ _).mp h3
    obtain ⟨-, rfl⟩ := (LeanSVM.Verify.loadU64_ok_iff _ _ _ _ _).mp h4
    simp only [LeanSVM.Verify.pure_ok_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨beq_iff_eq.mp ht, beq_iff_eq.mp hlen⟩
  · rw [ite_eq_right ht] at h
    by_cases ht : tag == LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER
    · rw [ite_eq_left ht] at h
      simp only [LeanSVM.Verify.bind_ok_iff] at h
      obtain ⟨_, s3, h3, h⟩ := h
      obtain ⟨hlen, rfl⟩ := (LeanSVM.Verify.require_ok_iff _ _ _ _ _).mp h3
      simp only [LeanSVM.Verify.pure_ok_iff] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Or.inl ⟨beq_iff_eq.mp ht, beq_iff_eq.mp hlen⟩)
    · rw [ite_eq_right ht] at h
      by_cases ht : tag == LeanBunker.Action.TAG_SET_LOCKUP
      · rw [ite_eq_left ht] at h
        simp only [LeanSVM.Verify.bind_ok_iff] at h
        obtain ⟨⟨hasUnixTs, tsOff, o1⟩, s3, h3, ⟨hasEpoch, epOff, o2⟩, s4, h4,
          ⟨hasCustodian, cuOff, o3⟩, s5, h5, _, s6, h6, h⟩ := h
        obtain ⟨hs3, hts⟩ := htake 33 8 s s3 _ h3
        rw [hs3] at h4
        obtain ⟨hs4, hep⟩ := htake o1 8 s s4 _ h4
        rw [hs4] at h5
        obtain ⟨hs5, hcu⟩ := htake o2 32 s s5 _ h5
        rw [hs5] at h6
        obtain ⟨hlen, -⟩ := (LeanSVM.Verify.require_ok_iff _ _ _ _ _).mp h6
        dsimp only at h hts hep hcu
        -- The remaining tail only loads `unixTs`/`epoch` (or defaults them) and returns the
        -- view; whichever way the two presence flags go, `a` has this shape.
        have ha : ∃ u e, a = { tag := tag, stake := p + 1, hasUnixTs := hasUnixTs, unixTs := u, hasEpoch := hasEpoch, epoch := e, hasCustodian := hasCustodian, custodian := (if hasCustodian then p + cuOff else 0) } := by
          by_cases hu : hasUnixTs = true <;> by_cases he : hasEpoch = true <;>
            simp only [hu, he, ↓reduceIte] at h
          all_goals
            obtain ⟨u, s7, -, h⟩ := (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h
            try dsimp only at h
            obtain ⟨e, s8, -, h⟩ := (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h
            try dsimp only at h
            obtain ⟨rfl, -⟩ := (LeanSVM.Verify.pure_ok_iff _ _ _ _).mp h
            exact ⟨u, e, by simp [hu, he]⟩
        obtain ⟨-, -, rfl⟩ := ha
        have e1 : o1 = 34 + (if hasUnixTs then (8 : UInt64) else 0) := by
          rcases hts with ⟨hb, ho, -⟩ | ⟨hb, ho, -⟩ <;> rw [hb, ho] <;> decide
        have e2 : o2 = 35 + (if hasUnixTs then (8 : UInt64) else 0) +
            (if hasEpoch then 8 else 0) := by
          rcases hts with ⟨hb1, -, -⟩ | ⟨hb1, -, -⟩ <;>
            rcases hep with ⟨hb2, ho2, -⟩ | ⟨hb2, ho2, -⟩ <;>
            rw [hb1, hb2, ho2, e1, hb1] <;> decide
        have e3 : o3 = 36 + (if hasUnixTs then (8 : UInt64) else 0) +
            (if hasEpoch then 8 else 0) + (if hasCustodian then 32 else 0) := by
          rcases hts with ⟨hb1, -, -⟩ | ⟨hb1, -, -⟩ <;>
            rcases hep with ⟨hb2, -, -⟩ | ⟨hb2, -, -⟩ <;>
            rcases hcu with ⟨hb3, ho3, -⟩ | ⟨hb3, ho3, -⟩ <;>
            rw [hb1, hb2, hb3, ho3, e2, hb1, hb2] <;> decide
        have hf1 : s.readU8 (p + 33) = (if hasUnixTs then 1 else 0) := by
          rcases hts with ⟨hb, -, hf⟩ | ⟨hb, -, hf⟩ <;> rw [hb] <;> exact hf
        have hf2 : s.readU8 (p + 34 + (if hasUnixTs then (8 : UInt64) else 0)) =
            (if hasEpoch then 1 else 0) := by
          have he : p + 34 + (if hasUnixTs then (8 : UInt64) else 0) = p + o1 := by
            rw [e1]; exact UInt64.add_assoc _ _ _
          rw [he]
          rcases hep with ⟨hb, -, hf⟩ | ⟨hb, -, hf⟩ <;> rw [hb] <;> exact hf
        have hf3 : s.readU8 (p + 35 + (if hasUnixTs then (8 : UInt64) else 0) +
            (if hasEpoch then 8 else 0)) = (if hasCustodian then 1 else 0) := by
          have he : p + 35 + (if hasUnixTs then (8 : UInt64) else 0) +
              (if hasEpoch then 8 else 0) = p + o2 := by
            rw [e2]; simp only [UInt64.add_assoc]
          rw [he]
          rcases hcu with ⟨hb, -, hf⟩ | ⟨hb, -, hf⟩ <;> rw [hb] <;> exact hf
        have hlen' : len = 36 + (if hasUnixTs then (8 : UInt64) else 0) +
            (if hasEpoch then 8 else 0) + (if hasCustodian then 32 else 0) := by
          rw [← beq_iff_eq.mp hlen, e3]
        exact Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp ht, hf1, hf2, hf3, hlen'⟩))
      · rw [ite_eq_right ht] at h
        by_cases ht : tag == LeanBunker.Action.TAG_REPLACE_KEY
        · rw [ite_eq_left ht] at h
          simp only [LeanSVM.Verify.bind_ok_iff] at h
          obtain ⟨_, s3, h3, _, s4, h4, h⟩ := h
          obtain ⟨hlen, rfl⟩ := (LeanSVM.Verify.require_ok_iff _ _ _ _ _).mp h3
          obtain ⟨-, rfl⟩ := (LeanSVM.Verify.loadU8_ok_iff _ _ _ _ _).mp h4
          simp only [LeanSVM.Verify.pure_ok_iff] at h
          obtain ⟨rfl, rfl⟩ := h
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp ht, ?_⟩)))
          rw [beq_iff_eq.mp hlen]
          decide
        · rw [ite_eq_right ht] at h
          by_cases ht : tag == LeanBunker.Action.TAG_SET_THRESHOLD
          · rw [ite_eq_left ht] at h
            simp only [LeanSVM.Verify.bind_ok_iff] at h
            obtain ⟨_, s3, h3, _, s4, h4, h⟩ := h
            obtain ⟨hlen, rfl⟩ := (LeanSVM.Verify.require_ok_iff _ _ _ _ _).mp h3
            obtain ⟨-, rfl⟩ := (LeanSVM.Verify.loadU8_ok_iff _ _ _ _ _).mp h4
            simp only [LeanSVM.Verify.pure_ok_iff] at h
            obtain ⟨rfl, rfl⟩ := h
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨beq_iff_eq.mp ht, beq_iff_eq.mp hlen⟩)))
          · rw [ite_eq_right ht] at h
            simp only [LeanSVM.Verify.fail_ok_iff] at h

