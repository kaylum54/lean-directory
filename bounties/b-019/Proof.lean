import LeanBunker.Action

/-- One `takeOpt` step: it never changes state, and either the flag is 0 (absent,
next offset `off + 1`) or the flag is 1 (present, value at `off + 1`, next offset
`off + 1 + size`, with the value fitting in `len`). -/
theorem B019.takeOpt_ok {p len off size : UInt64} {r : Bool × UInt64 × UInt64}
    {s s' : LeanSVM.SvmState}
    (h : LeanBunker.Action.takeOpt p len off size s = .ok r s') :
    s' = s ∧
    ((r = (false, 0, off + 1) ∧ s.readU8 (p + off) = 0) ∨
     (r = (true, off + 1, off + 1 + size) ∧ s.readU8 (p + off) = 1 ∧
       off + 1 + size ≤ len)) := by
  unfold LeanBunker.Action.takeOpt at h
  simp only [LeanSVM.Verify.bind_ok_iff, LeanSVM.Verify.require_ok_iff,
    LeanSVM.Verify.loadU8_ok_iff, LeanSVM.Verify.pure_ok_iff] at h
  obtain ⟨-, s1, ⟨-, rfl⟩, flag, s2, ⟨hflag, rfl⟩, h⟩ := h
  by_cases hf0 : flag = 0
  · rw [hf0] at h
    simp only [beq_self_eq_true, ↓reduceIte, LeanSVM.Verify.pure_ok_iff] at h
    obtain ⟨hr, hs⟩ := h
    exact ⟨hs, Or.inl ⟨hr, by rw [← hflag, hf0]⟩⟩
  · have hf0f : (flag == 0) = false := by simp [hf0]
    rw [hf0f] at h
    simp only [Bool.false_eq_true, ↓reduceIte, LeanSVM.Verify.bind_ok_iff,
      LeanSVM.Verify.require_ok_iff, LeanSVM.Verify.pure_ok_iff] at h
    obtain ⟨-, s1, ⟨hreq, rfl⟩, hr, rfl⟩ := h
    have hf1 : flag = 1 := by
      have h2 := hreq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact (beq_iff_eq ..).mp h2.1
    have hle : off + 1 + size ≤ len := by
      have h2 := hreq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact h2.2
    exact ⟨rfl, Or.inr ⟨hr, by rw [← hflag, hf1], hle⟩⟩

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
  unfold LeanBunker.Action.decode LeanBunker.Action.takeOpt at h
  simp only [LeanSVM.Verify.bind_ok_iff, LeanSVM.Verify.require_ok_iff,
    LeanSVM.Verify.loadU8_ok_iff, LeanSVM.Verify.loadU64_ok_iff,
    LeanSVM.Verify.pure_ok_iff] at h
  obtain ⟨-, s1, ⟨-, rfl⟩, tag, s2, ⟨htag, rfl⟩, h⟩ := h
  by_cases h0 : tag = 0
  · rw [h0] at h
    simp only [beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨u, s1, hreq, hrest⟩ :=
      (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h
    simp only [LeanSVM.Verify.require_ok_iff] at hreq
    obtain ⟨hlen73, rfl⟩ := hreq
    obtain ⟨lamports, s3, hload, hrest2⟩ :=
      (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp hrest
    simp only [LeanSVM.Verify.loadU64_ok_iff] at hload
    obtain ⟨-, rfl⟩ := hload
    simp only [LeanSVM.Verify.pure_ok_iff] at hrest2
    obtain ⟨ha, rfl⟩ := hrest2
    left
    exact ⟨by rw [ha], by simpa using hlen73⟩
  · by_cases h1 : tag = 1
    · rw [h1] at h
      simp only [show ((1:UInt8) == 0) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, beq_self_eq_true] at h
      obtain ⟨u, s1, hreq, hrest⟩ :=
        (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h
      simp only [LeanSVM.Verify.require_ok_iff] at hreq
      obtain ⟨hlen65, rfl⟩ := hreq
      simp only [LeanSVM.Verify.pure_ok_iff] at hrest
      obtain ⟨ha, rfl⟩ := hrest
      right; left
      exact ⟨by rw [ha], by simpa using hlen65⟩
    · by_cases h2 : tag = 2
      · rw [h2] at h
        simp only [show ((2:UInt8) == 0) = false from rfl,
          show ((2:UInt8) == 1) = false from rfl, Bool.false_eq_true,
          ↓reduceIte, beq_self_eq_true] at h
        obtain ⟨x1, s3, htake1, hrest⟩ :=
          (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h
        obtain ⟨hs3, ht1⟩ := B019.takeOpt_ok htake1
        obtain ⟨x2, s4, htake2, hrest⟩ :=
          (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp hrest
        obtain ⟨hs4, ht2⟩ := B019.takeOpt_ok htake2
        obtain ⟨x3, s5, htake3, hrest⟩ :=
          (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp hrest
        obtain ⟨hs5, ht3⟩ := B019.takeOpt_ok htake3
        obtain ⟨u, s6, hreq, hrest⟩ :=
          (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp hrest
        simp only [LeanSVM.Verify.require_ok_iff] at hreq
        obtain ⟨hlen_eq, rfl⟩ := hreq
        -- Now peel the unixTs / epoch ifs and the final pure.
        -- Case split on the three takeOpt outcomes.
        rcases ht1 with ⟨hx1, hf1⟩ | ⟨hx1, hf1, -⟩ <;>
        rcases ht2 with ⟨hx2, hf2⟩ | ⟨hx2, hf2, -⟩ <;>
        rcases ht3 with ⟨hx3, hf3⟩ | ⟨hx3, hf3, -⟩
        all_goals
          subst hx1; subst hx2; subst hx3
          dsimp only at hrest
          simp only [Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at hrest
          simp only [LeanSVM.Verify.bind_ok_iff, LeanSVM.Verify.loadU64_ok_iff,
            LeanSVM.Verify.pure_ok_iff, LeanSVM.Verify.require_ok_iff] at hrest
          obtain ⟨u, s7, ⟨hlen36, rfl⟩, a2, s8, ⟨rfl, rfl⟩, a3, s9, ⟨rfl, rfl⟩, ha, rfl⟩ := hrest
          right; right; left
          refine ⟨by rw [ha], ?_, ?_, ?_, ?_⟩
          · simpa [ha] using hf1
          · rw [hs3] at hf2; dsimp only at hf2; rw [ha]; simp only [Bool.false_eq_true, ↓reduceIte, UInt64.add_assoc] at hf2 ⊢; exact hf2
          · rw [hs4, hs3] at hf3; dsimp only at hf3; rw [ha]; simp only [Bool.false_eq_true, ↓reduceIte, UInt64.add_assoc] at hf3 ⊢; exact hf3
          · rw [ha]; simp only [↓reduceIte]; exact ((beq_iff_eq ..).mp hlen36).symm
      · by_cases h3 : tag = 3
        · rw [h3] at h
          simp only [show ((3:UInt8) == 0) = false from rfl,
            show ((3:UInt8) == 1) = false from rfl,
            show ((3:UInt8) == 2) = false from rfl, Bool.false_eq_true,
            ↓reduceIte, beq_self_eq_true] at h
          obtain ⟨u, s1, hreq, hrest⟩ :=
            (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h
          simp only [LeanSVM.Verify.require_ok_iff] at hreq
          obtain ⟨hlen899, rfl⟩ := hreq
          obtain ⟨idx, s3, hload, hrest2⟩ :=
            (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp hrest
          simp only [LeanSVM.Verify.loadU8_ok_iff] at hload
          obtain ⟨-, rfl⟩ := hload
          simp only [LeanSVM.Verify.pure_ok_iff] at hrest2
          obtain ⟨ha, rfl⟩ := hrest2
          right; right; right; left
          exact ⟨by rw [ha],
            by have e : len = LeanBunker.Action.REPLACE_KEY_LEN := by simpa using hlen899
               rw [e]; rfl⟩
        · by_cases h4 : tag = 4
          · rw [h4] at h
            simp only [show ((4:UInt8) == 0) = false from rfl,
              show ((4:UInt8) == 1) = false from rfl,
              show ((4:UInt8) == 2) = false from rfl,
              show ((4:UInt8) == 3) = false from rfl, Bool.false_eq_true,
              ↓reduceIte, beq_self_eq_true] at h
            obtain ⟨u, s1, hreq, hrest⟩ :=
              (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h
            simp only [LeanSVM.Verify.require_ok_iff] at hreq
            obtain ⟨hlen2, rfl⟩ := hreq
            obtain ⟨thr, s3, hload, hrest2⟩ :=
              (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp hrest
            simp only [LeanSVM.Verify.loadU8_ok_iff] at hload
            obtain ⟨-, rfl⟩ := hload
            simp only [LeanSVM.Verify.pure_ok_iff] at hrest2
            obtain ⟨ha, rfl⟩ := hrest2
            right; right; right; right
            exact ⟨by rw [ha], by simpa using hlen2⟩
          · have e0 : (tag == 0) = false := by simp [h0]
            have e1 : (tag == 1) = false := by simp [h1]
            have e2 : (tag == 2) = false := by simp [h2]
            have e3 : (tag == 3) = false := by simp [h3]
            have e4 : (tag == 4) = false := by simp [h4]
            rw [e0, e1, e2, e3, e4] at h
            simp only [Bool.false_eq_true, ↓reduceIte, LeanSVM.Verify.fail_ok_iff] at h
