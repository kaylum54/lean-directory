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
  have bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {b : β}
      {s s' : SvmState} (h : (m >>= f) s = .ok b s') :
      ∃ x s1, m s = .ok x s1 ∧ f x s1 = .ok b s' :=
    (LeanSVM.Verify.bind_ok_iff m f b s s').mp h
  have require_spec {c : Bool} {e : UInt64} {u : Unit} {s s' : SvmState}
      (h : SolanaM.require c e s = .ok u s') : c = true ∧ s = s' := by
    cases c <;> simp [SolanaM.require, SolanaM.pure, SolanaM.fail] at h
    exact ⟨rfl, h⟩
  have loadU8_spec {off : UInt64} {v : UInt8} {s s' : SvmState}
      (h : loadU8 p off s = .ok v s') : v = s.readU8 (p + off) ∧ s = s' := by
    cases h; exact ⟨rfl, rfl⟩
  have takeOpt_spec {off size : UInt64} {r : Bool × UInt64 × UInt64} {s s' : SvmState}
      (h : LeanBunker.Action.takeOpt p len off size s = .ok r s') :
      s = s' ∧ ((r = (false, 0, off + 1) ∧ s.readU8 (p + off) = 0) ∨
        (r = (true, off + 1, off + 1 + size) ∧ s.readU8 (p + off) = 1)) := by
    unfold LeanBunker.Action.takeOpt at h
    rcases bind_ok h with ⟨u, s1, h1, h2⟩
    rcases require_spec h1 with ⟨-, rfl⟩
    rcases bind_ok h2 with ⟨flag, s2, h3, h4⟩
    rcases loadU8_spec h3 with ⟨rfl, rfl⟩
    by_cases hf : (s.readU8 (p + off) == 0) = true
    · rw [ite_eq_left hf] at h4
      cases h4
      exact ⟨rfl, Or.inl ⟨rfl, by simpa using hf⟩⟩
    · rw [ite_eq_right hf] at h4
      rcases bind_ok h4 with ⟨u, s3, h5, h6⟩
      rcases require_spec h5 with ⟨hc, rfl⟩
      cases h6
      refine ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact hc.1
  unfold LeanBunker.Action.decode at h
  rcases bind_ok h with ⟨u, s1, h1, h2⟩
  rcases require_spec h1 with ⟨-, rfl⟩
  rcases bind_ok h2 with ⟨tag, s2, h3, h4⟩
  rcases loadU8_spec h3 with ⟨-, rfl⟩
  by_cases t0 : (tag == LeanBunker.Action.TAG_WITHDRAW) = true
  · rw [ite_eq_left t0] at h4
    rcases bind_ok h4 with ⟨u, s1, h5, h6⟩
    rcases require_spec h5 with ⟨hlen, rfl⟩
    rcases bind_ok h6 with ⟨lam, s1, h7, h8⟩
    cases h7
    cases h8
    exact Or.inl ⟨by simpa using t0, by simpa using hlen⟩
  · rw [ite_eq_right t0] at h4
    by_cases t1 : (tag == LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER) = true
    · rw [ite_eq_left t1] at h4
      rcases bind_ok h4 with ⟨u, s1, h5, h6⟩
      rcases require_spec h5 with ⟨hlen, rfl⟩
      cases h6
      exact Or.inr (Or.inl ⟨by simpa using t1, by simpa using hlen⟩)
    · rw [ite_eq_right t1] at h4
      by_cases t2 : (tag == LeanBunker.Action.TAG_SET_LOCKUP) = true
      · rw [ite_eq_left t2] at h4
        rcases bind_ok h4 with ⟨x, s1, hx, h5⟩
        rcases takeOpt_spec hx with ⟨rfl, hx'⟩
        rcases x with ⟨hu, tsOff, o1⟩
        dsimp only at h5
        rcases bind_ok h5 with ⟨y, s1, hy, h6⟩
        rcases takeOpt_spec hy with ⟨rfl, hy'⟩
        rcases y with ⟨he, epOff, o2⟩
        dsimp only at h6
        rcases bind_ok h6 with ⟨z, s1, hz, h7⟩
        rcases takeOpt_spec hz with ⟨rfl, hz'⟩
        rcases z with ⟨hc, cuOff, o3⟩
        dsimp only at h7
        rcases bind_ok h7 with ⟨u, s1, h8, h9⟩
        rcases require_spec h8 with ⟨hlen, rfl⟩
        rcases hx' with ⟨hxeq, hf1⟩ | ⟨hxeq, hf1⟩ <;>
          rcases hy' with ⟨hyeq, hf2⟩ | ⟨hyeq, hf2⟩ <;>
          rcases hz' with ⟨hzeq, hf3⟩ | ⟨hzeq, hf3⟩ <;>
          simp only [Prod.mk.injEq] at hxeq hyeq hzeq <;>
          rcases hxeq with ⟨rfl, rfl, rfl⟩ <;>
          rcases hyeq with ⟨rfl, rfl, rfl⟩ <;>
          rcases hzeq with ⟨rfl, rfl, rfl⟩ <;>
          · rcases bind_ok h9 with ⟨unixTs, s1, h10, h11⟩
            cases h10
            rcases bind_ok h11 with ⟨epoch, s1, h12, h13⟩
            cases h12
            cases h13
            refine Or.inr (Or.inr (Or.inl ⟨by simpa using t2, ?_, ?_, ?_, ?_⟩))
            · simpa using hf1
            · simpa [UInt64.add_assoc] using hf2
            · simpa [UInt64.add_assoc] using hf3
            · simp only [beq_iff_eq] at hlen
              simpa using hlen.symm
      · rw [ite_eq_right t2] at h4
        by_cases t3 : (tag == LeanBunker.Action.TAG_REPLACE_KEY) = true
        · rw [ite_eq_left t3] at h4
          rcases bind_ok h4 with ⟨u, s1, h5, h6⟩
          rcases require_spec h5 with ⟨hlen, rfl⟩
          rcases bind_ok h6 with ⟨idx, s1, h7, h8⟩
          cases h7
          cases h8
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simpa using t3, by simpa [LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.RAW_PUBKEY_LEN] using hlen⟩)))
        · rw [ite_eq_right t3] at h4
          by_cases t4 : (tag == LeanBunker.Action.TAG_SET_THRESHOLD) = true
          · rw [ite_eq_left t4] at h4
            rcases bind_ok h4 with ⟨u, s1, h5, h6⟩
            rcases require_spec h5 with ⟨hlen, rfl⟩
            rcases bind_ok h6 with ⟨thr, s1, h7, h8⟩
            cases h7
            cases h8
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by simpa using t4, by simpa using hlen⟩)))
          · rw [ite_eq_right t4] at h4
            cases h4
