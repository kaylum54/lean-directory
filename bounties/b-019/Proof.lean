import LeanBunker.Action
import LeanSVM.Verify.Specs

set_option linter.unusedSimpArgs false

open LeanSVM.Verify

private theorem takeOpt_ok {p len off size : UInt64} {s s' : LeanSVM.SvmState}
    {r : Bool × UInt64 × UInt64}
    (h : LeanBunker.Action.takeOpt p len off size s = .ok r s') :
    s' = s ∧ s.readU8 (p + off) = (if r.1 then 1 else 0) ∧
      r.2.2 = off + 1 + (if r.1 then size else 0) := by
  unfold LeanBunker.Action.takeOpt at h
  simp only [bind_ok_iff] at h
  obtain ⟨_, s1, h1, flag, s2, h2, h⟩ := h
  obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h1
  obtain ⟨hflag, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp h2
  by_cases hf : flag == 0
  · rw [ite_eq_left hf] at h
    obtain ⟨hr, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    have : flag = 0 := beq_iff_eq.mp hf
    subst hr
    simp [← hflag, this]
  · rw [ite_eq_right hf] at h
    simp only [bind_ok_iff] at h
    obtain ⟨_, s3, h3, h⟩ := h
    obtain ⟨hreq, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h3
    obtain ⟨hr, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    have h1 : flag == 1 := by
      have := hreq
      simp only [Bool.and_eq_true] at this
      exact this.1
    have : flag = 1 := beq_iff_eq.mp h1
    subst hr
    simp [← hflag, this]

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
  simp only [bind_ok_iff] at h
  obtain ⟨_, s1, h1, tag, s2, h2, h⟩ := h
  obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h1
  obtain ⟨htag, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp h2
  by_cases h0 : tag == 0
  · rw [ite_eq_left h0] at h
    simp only [bind_ok_iff] at h
    obtain ⟨_, s3, h3, _, s4, h4, h⟩ := h
    obtain ⟨hlen, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h3
    obtain ⟨-, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp h4
    obtain ⟨ha, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    have htag0 : tag = 0 := beq_iff_eq.mp h0
    have hlen' : len = 73 := beq_iff_eq.mp hlen
    exact Or.inl ⟨by simp [ha, htag0], hlen'⟩
  · rw [ite_eq_right h0] at h
    by_cases h1' : tag == 1
    · rw [ite_eq_left h1'] at h
      simp only [bind_ok_iff] at h
      obtain ⟨_, s3, h3, h⟩ := h
      obtain ⟨hlen, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h3
      obtain ⟨ha, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      have htag1 : tag = 1 := beq_iff_eq.mp h1'
      have hlen' : len = 65 := beq_iff_eq.mp hlen
      exact Or.inr (Or.inl ⟨by simp [ha, htag1], hlen'⟩)
    · rw [ite_eq_right h1'] at h
      by_cases h2' : tag == 2
      · rw [ite_eq_left h2'] at h
        simp only [bind_ok_iff] at h
        obtain ⟨⟨b1, tsOff, o1⟩, s3, h3, h⟩ := h
        obtain ⟨⟨b2, epOff, o2⟩, s4, h4, h⟩ := h
        obtain ⟨⟨b3, cuOff, o3⟩, s5, h5, h⟩ := h
        obtain ⟨u, s6, h6, h⟩ := h
        obtain ⟨rfl, hflag1, ho1⟩ := takeOpt_ok h3
        obtain ⟨rfl, hflag2, ho2⟩ := takeOpt_ok h4
        obtain ⟨rfl, hflag3, ho3⟩ := takeOpt_ok h5
        obtain ⟨hlen, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h6
        have htag2 : tag = 2 := beq_iff_eq.mp h2'
        have hlen' : len = o3 := (beq_iff_eq.mp hlen).symm
        clear h3 h4 h5 h6 htag h0 h1' h2'
        dsimp only [] at hflag1 hflag2 hflag3 ho1 ho2 ho3
        cases b1 <;> cases b2 <;> cases b3 <;>
          simp only [bind_ok_iff, pure_ok_iff] at h
        all_goals
          obtain ⟨unixTs, s7, h7, epoch, s8, h8, ha, rfl⟩ := h
        all_goals
          refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩)) <;> simp_all [UInt64.add_assoc]
      · rw [ite_eq_right h2'] at h
        by_cases h3' : tag == 3
        · rw [ite_eq_left h3'] at h
          simp only [bind_ok_iff] at h
          obtain ⟨_, s3, h3, _, s4, h4, h⟩ := h
          obtain ⟨hlen, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h3
          obtain ⟨-, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp h4
          obtain ⟨ha, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
          have htag3 : tag = 3 := beq_iff_eq.mp h3'
          have hlen' : len = 899 := beq_iff_eq.mp hlen
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [ha, htag3], hlen'⟩)))
        · rw [ite_eq_right h3'] at h
          by_cases h4' : tag == 4
          · rw [ite_eq_left h4'] at h
            simp only [bind_ok_iff] at h
            obtain ⟨_, s3, h3, _, s4, h4, h⟩ := h
            obtain ⟨hlen, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h3
            obtain ⟨-, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp h4
            obtain ⟨ha, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
            have htag4 : tag = 4 := beq_iff_eq.mp h4'
            have hlen' : len = 2 := beq_iff_eq.mp hlen
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [ha, htag4], hlen'⟩)))
          · rw [ite_eq_right h4'] at h
            exact ((fail_ok_iff _ _ _ _).mp h).elim
