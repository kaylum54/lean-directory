import LeanBunker.Action
open LeanSVM

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s' : SvmState} {b : β}
    (h : (m >>= f) s = .ok b s') : ∃ a s'', m s = .ok a s'' ∧ f a s'' = .ok b s' := by
  cases hm : m s with
  | ok a s'' => exact ⟨a, s'', rfl, by simpa [Bind.bind, SolanaM.bind, hm] using h⟩
  | err c s'' => simp [Bind.bind, SolanaM.bind, hm] at h

private theorem require_ok {cond : Bool} {code : UInt64} {s s' : SvmState}
    (h : SolanaM.require cond code s = .ok () s') : cond = true ∧ s' = s := by
  unfold SolanaM.require at h
  split at h
  · simp [SolanaM.pure] at h
    exact ⟨by assumption, h.symm⟩
  · simp [SolanaM.fail] at h

private theorem takeOpt_ok {p len off size : UInt64} {s s' : SvmState} {r : Bool × UInt64 × UInt64}
    (h : LeanBunker.Action.takeOpt p len off size s = .ok r s') :
    s' = s ∧ ((r = (false, 0, off + 1) ∧ s.readU8 (p + off) = 0) ∨
      (r = (true, off + 1, off + 1 + size) ∧ s.readU8 (p + off) = 1)) := by
  unfold LeanBunker.Action.takeOpt at h
  obtain ⟨_, s1, hreq, h1⟩ := bind_ok h
  obtain ⟨_, rfl⟩ := require_ok hreq
  obtain ⟨flag, s2, hload, h2⟩ := bind_ok h1
  simp only [loadU8, rawLoadU8] at hload
  injection hload with hflag hs2
  subst hs2; subst hflag
  by_cases hf : s1.readU8 (p + off) = 0
  · simp [hf] at h2
    exact ⟨h2.2, Or.inl ⟨h2.1, hf⟩⟩
  · simp [hf] at h2
    obtain ⟨_, s3, hreq2, h3⟩ := bind_ok h2
    obtain ⟨hcond, rfl⟩ := require_ok hreq2
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    simp [SolanaM.pure] at h3
    exact ⟨h3.2.symm, Or.inr ⟨h3.1.symm, hcond.1⟩⟩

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
  obtain ⟨_, rfl⟩ := require_ok hreq
  obtain ⟨tag, s2, hload, h2⟩ := bind_ok h1
  simp only [loadU8, rawLoadU8] at hload
  injection hload with htag hs2
  subst hs2
  by_cases ht0 : tag = 0
  · rw [ite_eq_left (beq_iff_eq.mpr ht0)] at h2
    obtain ⟨_, s3, hreq, h3⟩ := bind_ok h2
    obtain ⟨hlen, rfl⟩ := require_ok hreq
    simp only [beq_iff_eq] at hlen
    obtain ⟨lamports, s4, hload, h4⟩ := bind_ok h3
    injection h4 with ha _
    subst ha
    exact Or.inl ⟨ht0, hlen⟩
  · by_cases ht1 : tag = 1
    · rw [ite_eq_right (fun hc => ht0 (beq_iff_eq.mp hc)), ite_eq_left (beq_iff_eq.mpr ht1)] at h2
      obtain ⟨_, s3, hreq, h3⟩ := bind_ok h2
      obtain ⟨hlen, rfl⟩ := require_ok hreq
      simp only [beq_iff_eq] at hlen
      injection h3 with ha _
      subst ha
      exact Or.inr (Or.inl ⟨ht1, hlen⟩)
    · by_cases ht2 : tag = 2
      · rw [ite_eq_right (fun hc => ht0 (beq_iff_eq.mp hc)), ite_eq_right (fun hc => ht1 (beq_iff_eq.mp hc)), ite_eq_left (beq_iff_eq.mpr ht2)] at h2
        obtain ⟨x, s3, htake1, h3⟩ := bind_ok h2
        obtain ⟨rfl, hx⟩ := takeOpt_ok htake1
        obtain ⟨x1, s4, htake2, h4⟩ := bind_ok h3
        obtain ⟨rfl, hx1⟩ := takeOpt_ok htake2
        obtain ⟨x2, s5, htake3, h5⟩ := bind_ok h4
        obtain ⟨rfl, hx2⟩ := takeOpt_ok htake3
        obtain ⟨_, s6, hreq, h6⟩ := bind_ok h5
        obtain ⟨hlen, rfl⟩ := require_ok hreq
        simp only [beq_iff_eq] at hlen
        rcases hx with ⟨rfl, hf1⟩ | ⟨rfl, hf1⟩ <;>
          rcases hx1 with ⟨rfl, hf2⟩ | ⟨rfl, hf2⟩ <;>
          rcases hx2 with ⟨rfl, hf3⟩ | ⟨rfl, hf3⟩ <;>
          (dsimp only [Pure.pure] at h6
           dsimp only at hf2 hf3 hlen
           injection h6 with ha _
           subst ha
           refine Or.inr (Or.inr (Or.inl ⟨ht2, hf1, ?_, ?_, ?_⟩)) <;>
             first
               | exact hf2
               | exact hf3
               | exact hlen.symm
               | (rw [UInt64.add_assoc]; first | exact hf2 | exact hf3)
               | (rw [UInt64.add_assoc, UInt64.add_assoc]; first | exact hf2 | exact hf3))
      · by_cases ht3 : tag = 3
        · rw [ite_eq_right (fun hc => ht0 (beq_iff_eq.mp hc)), ite_eq_right (fun hc => ht1 (beq_iff_eq.mp hc)), ite_eq_right (fun hc => ht2 (beq_iff_eq.mp hc)), ite_eq_left (beq_iff_eq.mpr ht3)] at h2
          obtain ⟨_, s3, hreq, h3⟩ := bind_ok h2
          obtain ⟨hlen, rfl⟩ := require_ok hreq
          simp only [beq_iff_eq] at hlen
          obtain ⟨index, s4, hload, h4⟩ := bind_ok h3
          injection h4 with ha _
          subst ha
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨ht3, ?_⟩)))
          rw [hlen]
          decide
        · by_cases ht4 : tag = 4
          · rw [ite_eq_right (fun hc => ht0 (beq_iff_eq.mp hc)), ite_eq_right (fun hc => ht1 (beq_iff_eq.mp hc)), ite_eq_right (fun hc => ht2 (beq_iff_eq.mp hc)), ite_eq_right (fun hc => ht3 (beq_iff_eq.mp hc)), ite_eq_left (beq_iff_eq.mpr ht4)] at h2
            obtain ⟨_, s3, hreq, h3⟩ := bind_ok h2
            obtain ⟨hlen, rfl⟩ := require_ok hreq
            simp only [beq_iff_eq] at hlen
            obtain ⟨threshold, s4, hload, h4⟩ := bind_ok h3
            injection h4 with ha _
            subst ha
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ht4, hlen⟩)))
          · rw [ite_eq_right (fun hc => ht0 (beq_iff_eq.mp hc)), ite_eq_right (fun hc => ht1 (beq_iff_eq.mp hc)), ite_eq_right (fun hc => ht2 (beq_iff_eq.mp hc)), ite_eq_right (fun hc => ht3 (beq_iff_eq.mp hc)), ite_eq_right (fun hc => ht4 (beq_iff_eq.mp hc))] at h2
            simp [SolanaM.fail] at h2
