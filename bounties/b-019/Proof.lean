import LeanBunker.Action

private theorem takeOpt_spec {p len off size : UInt64} {s s' : LeanSVM.SvmState}
    {b : Bool} {vo no : UInt64}
    (h : LeanBunker.Action.takeOpt p len off size s = .ok (b, vo, no) s') :
    s' = s ∧ s.readU8 (p + off) = (if b then 1 else 0) ∧
      no = off + 1 + (if b then size else 0) := by
  unfold LeanBunker.Action.takeOpt at h
  simp only [LeanSVM.Verify.bind_ok_iff, LeanSVM.Verify.require_ok_iff,
    LeanSVM.Verify.loadU8_ok_iff] at h
  rcases h with ⟨_, s1, ⟨-, hs1⟩, flag, s2, ⟨hflag, hs2⟩, h⟩
  subst s1; subst s2; subst flag
  by_cases hf : (s.readU8 (p + off) == 0) = true
  · simp only [hf, ite_true, LeanSVM.Verify.pure_ok_iff] at h
    rcases h with ⟨h1, rfl⟩
    simp at hf h1
    rcases h1 with ⟨rfl, -, rfl⟩
    exact ⟨rfl, by simp [hf], by simp⟩
  · rw [ite_eq_right hf] at h
    simp only [LeanSVM.Verify.bind_ok_iff, LeanSVM.Verify.require_ok_iff,
      LeanSVM.Verify.pure_ok_iff] at h
    rcases h with ⟨_, s3, ⟨hreq, hs3⟩, h1, hs'⟩
    simp at hreq
    simp at h1
    rcases h1 with ⟨rfl, -, rfl⟩
    exact ⟨hs'.trans hs3, by simp [hreq.1], by simp⟩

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
  simp only [LeanSVM.Verify.bind_ok_iff, LeanSVM.Verify.require_ok_iff,
    LeanSVM.Verify.loadU8_ok_iff] at h
  rcases h with ⟨_, s1, ⟨-, hs1⟩, tag, s2, ⟨-, hs2⟩, h⟩
  subst s1; subst s2
  by_cases h0 : tag = 0
  · subst h0
    rw [ite_eq_left (show ((0:UInt8) == LeanBunker.Action.TAG_WITHDRAW) = true from rfl)] at h
    simp only [LeanSVM.Verify.bind_ok_iff, LeanSVM.Verify.require_ok_iff,
      LeanSVM.Verify.loadU64_ok_iff, LeanSVM.Verify.pure_ok_iff] at h
    rcases h with ⟨_, s1, ⟨hlen, hs1⟩, _, s2, ⟨-, hs2⟩, ha, -⟩
    subst s1; subst s2
    subst ha
    exact Or.inl ⟨rfl, by simpa using hlen⟩
  by_cases h1 : tag = 1
  · subst h1
    rw [ite_eq_right (show ¬((1:UInt8) == LeanBunker.Action.TAG_WITHDRAW) = true by decide), ite_eq_left (show ((1:UInt8) == LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER) = true from rfl)] at h
    simp only [LeanSVM.Verify.bind_ok_iff, LeanSVM.Verify.require_ok_iff,
      LeanSVM.Verify.pure_ok_iff] at h
    rcases h with ⟨_, s1, ⟨hlen, hs1⟩, ha, -⟩
    subst s1
    subst ha
    exact Or.inr (Or.inl ⟨rfl, by simpa using hlen⟩)
  by_cases h2 : tag = 2
  · subst h2
    rw [ite_eq_right (show ¬((2:UInt8) == LeanBunker.Action.TAG_WITHDRAW) = true by decide), ite_eq_right (show ¬((2:UInt8) == LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER) = true by decide), ite_eq_left (show ((2:UInt8) == LeanBunker.Action.TAG_SET_LOCKUP) = true from rfl)] at h
    simp only [LeanSVM.Verify.bind_ok_iff] at h
    rcases h with ⟨⟨b1, vo1, o1⟩, s1, hx, h⟩
    obtain ⟨hsx, hflag1, ho1⟩ := takeOpt_spec hx
    subst s1
    simp only [LeanSVM.Verify.bind_ok_iff] at h
    rcases h with ⟨⟨b2, vo2, o2⟩, s2, hy, h⟩
    obtain ⟨hsy, hflag2, ho2⟩ := takeOpt_spec hy
    subst s2
    simp only [LeanSVM.Verify.bind_ok_iff] at h
    rcases h with ⟨⟨b3, vo3, o3⟩, s3, hz, h⟩
    obtain ⟨hsz, hflag3, ho3⟩ := takeOpt_spec hz
    subst s3
    simp only [LeanSVM.Verify.bind_ok_iff, LeanSVM.Verify.require_ok_iff,
      LeanSVM.Verify.loadU64_ok_iff, LeanSVM.Verify.pure_ok_iff] at h
    rcases h with ⟨_, s4, ⟨hlen, hs4⟩, h⟩
    subst s4
    cases b1 <;> cases b2 <;> cases b3 <;>
      simp only [Bool.false_eq_true, eq_self_iff_true, ite_false, ite_true,
        LeanSVM.Verify.bind_ok_iff, LeanSVM.Verify.loadU64_ok_iff,
        LeanSVM.Verify.pure_ok_iff] at h ⊢ <;>
      rcases h with ⟨_, s5, ⟨-, hs5⟩, _, s6, ⟨-, hs6⟩, ha, -⟩ <;>
      subst ha <;>
      simp_all [UInt64.add_assoc]
  by_cases h3 : tag = 3
  · subst h3
    rw [ite_eq_right (show ¬((3:UInt8) == LeanBunker.Action.TAG_WITHDRAW) = true by decide), ite_eq_right (show ¬((3:UInt8) == LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER) = true by decide), ite_eq_right (show ¬((3:UInt8) == LeanBunker.Action.TAG_SET_LOCKUP) = true by decide), ite_eq_left (show ((3:UInt8) == LeanBunker.Action.TAG_REPLACE_KEY) = true from rfl)] at h
    simp only [LeanSVM.Verify.bind_ok_iff, LeanSVM.Verify.require_ok_iff,
      LeanSVM.Verify.loadU8_ok_iff, LeanSVM.Verify.pure_ok_iff] at h
    rcases h with ⟨_, s1, ⟨hlen, hs1⟩, _, s2, ⟨-, hs2⟩, ha, -⟩
    subst s1; subst s2
    subst ha
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)))
    simpa [LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.RAW_PUBKEY_LEN] using hlen
  by_cases h4 : tag = 4
  · subst h4
    rw [ite_eq_right (show ¬((4:UInt8) == LeanBunker.Action.TAG_WITHDRAW) = true by decide), ite_eq_right (show ¬((4:UInt8) == LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER) = true by decide), ite_eq_right (show ¬((4:UInt8) == LeanBunker.Action.TAG_SET_LOCKUP) = true by decide), ite_eq_right (show ¬((4:UInt8) == LeanBunker.Action.TAG_REPLACE_KEY) = true by decide), ite_eq_left (show ((4:UInt8) == LeanBunker.Action.TAG_SET_THRESHOLD) = true from rfl)] at h
    simp only [LeanSVM.Verify.bind_ok_iff, LeanSVM.Verify.require_ok_iff,
      LeanSVM.Verify.loadU8_ok_iff, LeanSVM.Verify.pure_ok_iff] at h
    rcases h with ⟨_, s1, ⟨hlen, hs1⟩, _, s2, ⟨-, hs2⟩, ha, -⟩
    subst s1; subst s2
    subst ha
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by simpa using hlen⟩)))
  rw [ite_eq_right (by simp [h0]), ite_eq_right (by simp [h1]), ite_eq_right (by simp [h2]),
    ite_eq_right (by simp [h3]), ite_eq_right (by simp [h4])] at h
  simp at h
