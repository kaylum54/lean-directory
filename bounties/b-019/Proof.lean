import LeanBunker.Action

open LeanSVM

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s s' : SvmState} {b : β} (h : (m >>= f) s = .ok b s') :
    ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' := by
  change SolanaM.bind m f s = .ok b s' at h
  unfold SolanaM.bind at h
  cases hm : m s with
  | err c st => rw [hm] at h; cases h
  | ok a s1 => rw [hm] at h; exact ⟨a, s1, rfl, h⟩

private theorem require_ok {c : Bool} {e : UInt64} {s s' : SvmState} {a : Unit}
    (h : SolanaM.require c e s = .ok a s') : c = true ∧ s' = s := by
  unfold SolanaM.require SolanaM.pure SolanaM.fail at h
  cases c
  · simp at h
  · simp at h; exact ⟨rfl, h.symm⟩

private theorem pure_ok {α : Type} {x a : α} {s s' : SvmState}
    (h : (Pure.pure x : SolanaM α) s = .ok a s') : a = x ∧ s' = s := by
  cases h; exact ⟨rfl, rfl⟩

private theorem fail_ne_ok {α : Type} {e : UInt64} {s s' : SvmState} {a : α}
    (h : SolanaM.fail e s = .ok a s') : False := by
  unfold SolanaM.fail at h; cases h

private theorem loadU8_ok {p off : UInt64} {s s' : SvmState} {a : UInt8}
    (h : LeanSVM.loadU8 p off s = .ok a s') : a = s.readU8 (p + off) ∧ s' = s := by
  unfold LeanSVM.loadU8 LeanSVM.rawLoadU8 at h
  cases h; exact ⟨rfl, rfl⟩

private theorem loadU64_ok {p off : UInt64} {s s' : SvmState} {a : UInt64}
    (h : LeanSVM.loadU64 p off s = .ok a s') : s' = s := by
  unfold LeanSVM.loadU64 LeanSVM.rawLoadU64 at h
  cases h; rfl

private theorem takeOpt_spec {p len off size : UInt64} {s s' : SvmState}
    {r : Bool × UInt64 × UInt64}
    (h : LeanBunker.Action.takeOpt p len off size s = .ok r s') :
    s.readU8 (p + off) = (if r.1 then 1 else 0) ∧
    r.2.2 = off + 1 + (if r.1 then size else 0) ∧ s' = s := by
  unfold LeanBunker.Action.takeOpt at h
  obtain ⟨_, s1, hreq, h1⟩ := bind_ok h
  obtain ⟨_, hs1⟩ := require_ok hreq; subst hs1
  obtain ⟨flag, s2, hload, h2⟩ := bind_ok h1
  obtain ⟨hflag, hs2⟩ := loadU8_ok hload; subst hs2
  by_cases hf : (flag == 0) = true
  · simp only [hf] at h2
    obtain ⟨hr, hs'⟩ := pure_ok h2
    have hflag0 : flag = 0 := beq_iff_eq.mp hf
    subst hr
    refine ⟨?_, by simp, hs'⟩
    rw [← hflag, hflag0]; simp
  · simp only [hf] at h2
    obtain ⟨_, s3, hreq2, h3⟩ := bind_ok h2
    obtain ⟨hcond, hs3⟩ := require_ok hreq2; subst hs3
    obtain ⟨hr, hs'⟩ := pure_ok h3
    have hflag1 : flag = 1 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hcond).1
    subst hr
    refine ⟨?_, by simp, hs'⟩
    rw [← hflag, hflag1]; simp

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
  obtain ⟨_, s1, hreq, h1⟩ := bind_ok h
  obtain ⟨_, hs1⟩ := require_ok hreq; subst hs1
  obtain ⟨tag, s2, hload, h2⟩ := bind_ok h1
  obtain ⟨htagv, hs2⟩ := loadU8_ok hload; subst hs2
  by_cases h0 : (tag == LeanBunker.Action.TAG_WITHDRAW) = true
  · simp only [h0] at h2
    obtain ⟨_, s3, hreq2, h3⟩ := bind_ok h2
    obtain ⟨hlen, hs3⟩ := require_ok hreq2; subst hs3
    obtain ⟨lamports, s4, hload2, h4⟩ := bind_ok h3
    have hs4 := loadU64_ok hload2; subst hs4
    obtain ⟨ha, _⟩ := pure_ok h4
    refine Or.inl ⟨?_, beq_iff_eq.mp hlen⟩
    rw [ha]; exact beq_iff_eq.mp h0
  simp only [h0] at h2
  by_cases h1b : (tag == LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER) = true
  · simp only [h1b] at h2
    obtain ⟨_, s3, hreq2, h3⟩ := bind_ok h2
    obtain ⟨hlen, hs3⟩ := require_ok hreq2; subst hs3
    obtain ⟨ha, _⟩ := pure_ok h3
    refine Or.inr (Or.inl ⟨?_, beq_iff_eq.mp hlen⟩)
    rw [ha]; exact beq_iff_eq.mp h1b
  simp only [h1b] at h2
  by_cases h2b : (tag == LeanBunker.Action.TAG_SET_LOCKUP) = true
  · simp only [h2b] at h2
    obtain ⟨x1, s3, hx1, h3⟩ := bind_ok h2
    obtain ⟨hf1, ho1, hs3⟩ := takeOpt_spec hx1; subst hs3
    obtain ⟨b1, tsOff, o1⟩ := x1
    obtain ⟨x2, s4, hx2, h4⟩ := bind_ok h3
    obtain ⟨hf2, ho2, hs4⟩ := takeOpt_spec hx2; subst hs4
    obtain ⟨b2, epOff, o2⟩ := x2
    obtain ⟨x3, s5, hx3, h5⟩ := bind_ok h4
    obtain ⟨hf3, ho3, hs5⟩ := takeOpt_spec hx3; subst hs5
    obtain ⟨b3, cuOff, o3⟩ := x3
    obtain ⟨_, s6, hreq2, h6⟩ := bind_ok h5
    obtain ⟨hlen, hs6⟩ := require_ok hreq2; subst hs6
    dsimp only at h6 hf1 hf2 hf3 ho1 ho2 ho3
    obtain ⟨unixTs, epoch, ha⟩ : ∃ unixTs epoch,
        a = { tag, stake := p + 1, hasUnixTs := b1, unixTs, hasEpoch := b2, epoch,
              hasCustodian := b3, custodian := if b3 then p + cuOff else 0 } := by
      by_cases hb1 : b1 = true <;> simp only [hb1, ↓reduceIte] at h6 <;>
        obtain ⟨unixTs, s7, hload2, h7⟩ := bind_ok h6 <;>
        by_cases hb2 : b2 = true <;> simp only [hb2, ↓reduceIte] at h7 <;>
        obtain ⟨epoch, s8, hload3, h8⟩ := bind_ok h7 <;>
        obtain ⟨ha, _⟩ := pure_ok h8 <;>
        (first | subst hb1 | (have hb1f : b1 = false := Bool.eq_false_iff.mpr hb1; subst hb1f)) <;>
        (first | subst hb2 | (have hb2f : b2 = false := Bool.eq_false_iff.mpr hb2; subst hb2f)) <;>
        exact ⟨unixTs, epoch, ha⟩
    have htag : tag = 2 := beq_iff_eq.mp h2b
    have hlen' : o3 = len := beq_iff_eq.mp hlen
    refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩))
    · rw [ha]; exact htag
    · rw [ha]; exact hf1
    · rw [ha, ← hf2, ho1]
      cases b1 <;> repeat rw [UInt64.add_assoc] <;> congr 1
    · rw [ha, ← hf3, ho2, ho1]
      cases b1 <;> cases b2 <;> repeat rw [UInt64.add_assoc] <;> congr 1
    · rw [ha, ← hlen', ho3, ho2, ho1]
      cases b1 <;> cases b2 <;> cases b3 <;> simp
  simp only [h2b] at h2
  by_cases h3b : (tag == LeanBunker.Action.TAG_REPLACE_KEY) = true
  · simp only [h3b] at h2
    obtain ⟨_, s3, hreq2, h3⟩ := bind_ok h2
    obtain ⟨hlen, hs3⟩ := require_ok hreq2; subst hs3
    obtain ⟨index, s4, hload2, h4⟩ := bind_ok h3
    obtain ⟨_, hs4⟩ := loadU8_ok hload2; subst hs4
    obtain ⟨ha, _⟩ := pure_ok h4
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)))
    · rw [ha]; exact beq_iff_eq.mp h3b
    · exact beq_iff_eq.mp hlen
  simp only [h3b] at h2
  by_cases h4b : (tag == LeanBunker.Action.TAG_SET_THRESHOLD) = true
  · simp only [h4b] at h2
    obtain ⟨_, s3, hreq2, h3⟩ := bind_ok h2
    obtain ⟨hlen, hs3⟩ := require_ok hreq2; subst hs3
    obtain ⟨threshold, s4, hload2, h4⟩ := bind_ok h3
    obtain ⟨_, hs4⟩ := loadU8_ok hload2; subst hs4
    obtain ⟨ha, _⟩ := pure_ok h4
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, beq_iff_eq.mp hlen⟩)))
    rw [ha]; exact beq_iff_eq.mp h4b
  simp only [h4b] at h2
  exact (fail_ne_ok h2).elim
