import LeanBunker.Action

open LeanSVM LeanBunker LeanBunker.Action

namespace ActionLayout

theorem opt {p len off size : UInt64} {s r : SvmState} {present : Bool} {v next : UInt64}
    (h : takeOpt p len off size s = .ok (present,v,next) r) :
    r = s ∧ s.readU8 (p + off) = (if present then 1 else 0) ∧
    next = off + 1 + (if present then size else 0) := by
  by_cases fits : off < len
  case neg =>
    simp [takeOpt,SolanaM.require,fits,Bind.bind,SolanaM.bind,SolanaM.fail] at h
  by_cases zero : s.readU8 (p + off) = 0
  · simp [takeOpt,SolanaM.require,fits,Bind.bind,SolanaM.bind,SolanaM.pure,
      loadU8,rawLoadU8,zero,Pure.pure] at h
    rcases h with ⟨⟨rfl,rfl,rfl⟩,rfl⟩
    simp [zero]
  simp [takeOpt,SolanaM.require,fits,Bind.bind,SolanaM.bind,SolanaM.pure,
    loadU8,rawLoadU8,zero,Pure.pure] at h
  by_cases yes : s.readU8 (p + off) = 1 ∧ off + 1 + size ≤ len
  · rw [ite_eq_left yes] at h
    simp [SolanaM.pure] at h
    rcases h with ⟨⟨rfl,rfl,rfl⟩,rfl⟩
    exact ⟨rfl,yes.1,rfl⟩
  · rw [ite_eq_right yes] at h
    cases h
end ActionLayout

set_option maxHeartbeats 1800000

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
  by_cases fits : len ≥ 1
  case neg =>
    simp [decode,SolanaM.require,fits,Bind.bind,SolanaM.bind,SolanaM.fail] at h
  simp only [decode,SolanaM.require,Bind.bind,SolanaM.bind,fits,decide_true,
    ite_true,SolanaM.pure,loadU8,rawLoadU8,UInt64.add_zero] at h
  by_cases t0 : s.readU8 p = TAG_WITHDRAW
  · rw [ite_eq_left (beq_iff_eq.mpr t0)] at h
    by_cases l : len = WITHDRAW_LEN
    · rw [ite_eq_left (beq_iff_eq.mpr l)] at h
      dsimp only [SolanaM.pure,Pure.pure,loadU64,rawLoadU64] at h
      cases h
      exact Or.inl ⟨t0,l⟩
    · rw [ite_eq_right (mt beq_iff_eq.mp l)] at h
      cases h
  rw [ite_eq_right (mt beq_iff_eq.mp t0)] at h
  by_cases t1 : s.readU8 p = TAG_AUTHORIZE_WITHDRAWER
  · rw [ite_eq_left (beq_iff_eq.mpr t1)] at h
    by_cases l : len = AUTHORIZE_WITHDRAWER_LEN
    · rw [ite_eq_left (beq_iff_eq.mpr l)] at h
      dsimp only [SolanaM.pure,Pure.pure] at h
      cases h
      exact Or.inr (Or.inl ⟨t1,l⟩)
    · rw [ite_eq_right (mt beq_iff_eq.mp l)] at h
      cases h
  rw [ite_eq_right (mt beq_iff_eq.mp t1)] at h
  by_cases t2 : s.readU8 p = TAG_SET_LOCKUP
  · rw [ite_eq_left (beq_iff_eq.mpr t2)] at h
    dsimp only [SolanaM.bind] at h
    cases u0 : takeOpt p len 33 8 s with
    | err _ _ => rw [u0] at h; cases h
    | ok v r =>
      obtain ⟨f0,d0,o0⟩ := v
      obtain ⟨hr,g0,e0⟩ := ActionLayout.opt u0
      subst r
      rw [u0] at h
      dsimp only at h
      cases u1 : takeOpt p len o0 8 s with
      | err _ _ => rw [u1] at h; cases h
      | ok v r =>
        obtain ⟨f1,d1,o1⟩ := v
        obtain ⟨hr,g1,e1⟩ := ActionLayout.opt u1
        subst r
        rw [u1] at h
        dsimp only at h
        cases u2 : takeOpt p len o1 32 s with
        | err _ _ => rw [u2] at h; cases h
        | ok v r =>
          obtain ⟨f2,d2,o2⟩ := v
          obtain ⟨hr,g2,e2⟩ := ActionLayout.opt u2
          subst r
          rw [u2] at h
          dsimp only at h
          by_cases l : o2 = len
          · rw [ite_eq_left (beq_iff_eq.mpr l)] at h
            refine Or.inr (Or.inr (Or.inl ?_))
            cases f0 <;> cases f1 <;> cases f2 <;>
              dsimp only [SolanaM.pure,Pure.pure,loadU64,rawLoadU64,ite_true,Bool.false_eq_true,ite_false] at h <;>
              cases h <;> subst len <;> subst o0 <;> subst o1 <;> subst o2 <;>
              exact ⟨t2,g0,by simpa [UInt64.add_assoc] using g1,
                by simpa [UInt64.add_assoc] using g2, rfl⟩
          · rw [ite_eq_right (mt beq_iff_eq.mp l)] at h
            cases h
  rw [ite_eq_right (mt beq_iff_eq.mp t2)] at h
  by_cases t3 : s.readU8 p = TAG_REPLACE_KEY
  · rw [ite_eq_left (beq_iff_eq.mpr t3)] at h
    by_cases l : len = REPLACE_KEY_LEN
    · rw [ite_eq_left (beq_iff_eq.mpr l)] at h
      dsimp only [SolanaM.pure,Pure.pure] at h
      cases h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t3,l⟩)))
    · rw [ite_eq_right (mt beq_iff_eq.mp l)] at h
      cases h
  rw [ite_eq_right (mt beq_iff_eq.mp t3)] at h
  by_cases t4 : s.readU8 p = TAG_SET_THRESHOLD
  · rw [ite_eq_left (beq_iff_eq.mpr t4)] at h
    by_cases l : len = SET_THRESHOLD_LEN
    · rw [ite_eq_left (beq_iff_eq.mpr l)] at h
      dsimp only [SolanaM.pure,Pure.pure] at h
      cases h
      exact Or.inr (Or.inr (Or.inr (Or.inr (⟨t4,l⟩))))
    · rw [ite_eq_right (mt beq_iff_eq.mp l)] at h
      cases h
  rw [ite_eq_right (mt beq_iff_eq.mp t4)] at h
  cases h
