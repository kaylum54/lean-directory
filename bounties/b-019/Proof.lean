import LeanBunker.Action

open LeanSVM in
private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s s' : SvmState} {b : β} (h : (m >>= f) s = .ok b s') :
    ∃ a s'', m s = .ok a s'' ∧ f a s'' = .ok b s' := by
  change (match m s with
    | .ok a s'' => f a s''
    | .err c s'' => SvmStep.err c s'') = .ok b s' at h
  cases hm : m s with
  | ok a s'' =>
      rw [hm] at h
      exact ⟨a, s'', rfl, h⟩
  | err c s'' =>
      rw [hm] at h
      cases h

open LeanSVM in
private theorem require_ok {cond : Bool} {code : UInt64} {s s' : SvmState} {a : Unit}
    (h : SolanaM.require cond code s = .ok a s') : cond = true ∧ s = s' := by
  unfold SolanaM.require at h
  by_cases hc : cond = true
  · rw [ite_eq_left hc] at h
    change SvmStep.ok () s = .ok a s' at h
    injection h with _ hs
    exact ⟨hc, hs⟩
  · rw [ite_eq_right hc] at h
    change SvmStep.err code s = .ok a s' at h
    cases h

open LeanSVM in
private theorem pure_ok {α : Type} {x a : α} {s s' : SvmState}
    (h : (Pure.pure x : SolanaM α) s = .ok a s') : a = x ∧ s = s' := by
  change SvmStep.ok x s = .ok a s' at h
  injection h with hx hs
  exact ⟨hx.symm, hs⟩

open LeanSVM in
private theorem loadU8_ok {p off : UInt64} {s s' : SvmState} {flag : UInt8}
    (h : loadU8 p off s = .ok flag s') : flag = s.readU8 (p + off) ∧ s = s' := by
  change SvmStep.ok (s.readU8 (p + off)) s = .ok flag s' at h
  injection h with hf hs
  exact ⟨hf.symm, hs⟩

open LeanSVM in
private theorem loadU64_ok {p off : UInt64} {s s' : SvmState} {v : UInt64}
    (h : loadU64 p off s = .ok v s') : s = s' := by
  change SvmStep.ok (s.readU64 (p + off)) s = .ok v s' at h
  simp only [SvmStep.ok.injEq] at h
  exact h.2

open LeanSVM in
private theorem if_bind_ok {α β : Type} {b : Bool} {m : SolanaM α} {f : α → SolanaM β}
    {x : α} {s s' : SvmState} {a : β}
    (h : (if b = true then (m >>= f) else ((Pure.pure x : SolanaM α) >>= f)) s = .ok a s') :
    ∃ v s'', f v s'' = .ok a s' := by
  by_cases hb : b = true
  · rw [ite_eq_left hb] at h
    obtain ⟨v, s'', -, hv⟩ := bind_ok h
    exact ⟨v, s'', hv⟩
  · rw [ite_eq_right hb] at h
    obtain ⟨v, s'', -, hv⟩ := bind_ok h
    exact ⟨v, s'', hv⟩

open LeanSVM in
private theorem takeOpt_spec {p len off size : UInt64} {s s' : SvmState}
    {present : Bool} {voff next : UInt64}
    (h : LeanBunker.Action.takeOpt p len off size s = .ok (present, voff, next) s') :
    s = s' ∧ s.readU8 (p + off) = (if present then 1 else 0) ∧
      next = off + 1 + (if present then size else 0) := by
  unfold LeanBunker.Action.takeOpt at h
  obtain ⟨⟨⟩, s1, hreq, h1⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := require_ok hreq
  obtain ⟨flag, s2, hflag, h2⟩ := bind_ok h1
  obtain ⟨rfl, rfl⟩ := loadU8_ok hflag
  try dsimp only at h2
  by_cases hf : s.readU8 (p + off) = 0
  · rw [ite_eq_left (by simp [hf])] at h2
    obtain ⟨hval, rfl⟩ := pure_ok h2
    cases hval
    exact ⟨rfl, by simp [hf], by simp⟩
  · rw [ite_eq_right (by simp [hf])] at h2
    obtain ⟨⟨⟩, s3, hreq2, h3⟩ := bind_ok h2
    obtain ⟨hcond, rfl⟩ := require_ok hreq2
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    try dsimp only at h3
    obtain ⟨hval, rfl⟩ := pure_ok h3
    cases hval
    exact ⟨rfl, by simp [hcond.1], by simp⟩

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
  obtain ⟨⟨⟩, s1, hreq, h1⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := require_ok hreq
  try dsimp only at h1
  obtain ⟨tag, s2, htag, h2⟩ := bind_ok h1
  obtain ⟨rfl, rfl⟩ := loadU8_ok htag
  by_cases h0 : s.readU8 (p + 0) = 0
  · rw [ite_eq_left (by rw [h0]; decide)] at h2
    obtain ⟨⟨⟩, s3, hreq2, h3⟩ := bind_ok h2
    obtain ⟨hlen, rfl⟩ := require_ok hreq2
    simp only [beq_iff_eq] at hlen
    try dsimp only at h3
    obtain ⟨lamports, s4, hlam, h4⟩ := bind_ok h3
    obtain rfl := loadU64_ok hlam
    try dsimp only at h4
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    exact Or.inl ⟨h0, hlen⟩
  · rw [ite_eq_right (by simp only [beq_iff_eq]; exact h0)] at h2
    by_cases h1' : s.readU8 (p + 0) = 1
    · rw [ite_eq_left (by rw [h1']; decide)] at h2
      obtain ⟨⟨⟩, s3, hreq2, h3⟩ := bind_ok h2
      obtain ⟨hlen, rfl⟩ := require_ok hreq2
      simp only [beq_iff_eq] at hlen
      try dsimp only at h3
      obtain ⟨rfl, rfl⟩ := pure_ok h3
      exact Or.inr (Or.inl ⟨h1', hlen⟩)
    · rw [ite_eq_right (by simp only [beq_iff_eq]; exact h1')] at h2
      by_cases h2' : s.readU8 (p + 0) = 2
      · rw [ite_eq_left (by rw [h2']; decide)] at h2
        obtain ⟨⟨hasUnixTs, tsOff, o1⟩, s3, htake1, h3⟩ := bind_ok h2
        obtain ⟨rfl, hflag1, ho1⟩ := takeOpt_spec htake1
        try dsimp only at h3
        obtain ⟨⟨hasEpoch, epOff, o2⟩, s4, htake2, h4⟩ := bind_ok h3
        obtain ⟨rfl, hflag2, ho2⟩ := takeOpt_spec htake2
        try dsimp only at h4
        obtain ⟨⟨hasCustodian, cuOff, o3⟩, s5, htake3, h5⟩ := bind_ok h4
        obtain ⟨rfl, hflag3, ho3⟩ := takeOpt_spec htake3
        try dsimp only at h5
        obtain ⟨⟨⟩, s6, hreq2, h6⟩ := bind_ok h5
        obtain ⟨hlen, rfl⟩ := require_ok hreq2
        simp only [beq_iff_eq] at hlen
        try dsimp only at h6
        obtain ⟨unixTs, s7, h7⟩ := if_bind_ok h6
        try dsimp only at h7
        obtain ⟨epoch, s8, h8⟩ := if_bind_ok h7
        try dsimp only at h8
        obtain ⟨rfl, rfl⟩ := pure_ok h8
        refine Or.inr (Or.inr (Or.inl ⟨h2', hflag1, ?_, ?_, ?_⟩))
        · have haddr : p + o1 = p + 34 + (if hasUnixTs then 8 else 0) := by
            rw [ho1]; cases hasUnixTs <;> simp <;> ac_rfl
          rw [← haddr]
          exact hflag2
        · have haddr : p + o2 = p + 35 + (if hasUnixTs then 8 else 0) +
              (if hasEpoch then 8 else 0) := by
            rw [ho2, ho1]; cases hasUnixTs <;> cases hasEpoch <;> simp <;> ac_rfl
          rw [← haddr]
          exact hflag3
        · rw [← hlen, ho3, ho2, ho1]; cases hasUnixTs <;> cases hasEpoch <;> cases hasCustodian <;> simp
      · rw [ite_eq_right (by simp only [beq_iff_eq]; exact h2')] at h2
        by_cases h3' : s.readU8 (p + 0) = 3
        · rw [ite_eq_left (by rw [h3']; decide)] at h2
          obtain ⟨⟨⟩, s3, hreq2, h3⟩ := bind_ok h2
          obtain ⟨hlen, rfl⟩ := require_ok hreq2
          simp only [beq_iff_eq] at hlen
          try dsimp only at h3
          obtain ⟨index, s4, hindex, h4⟩ := bind_ok h3
          obtain ⟨-, rfl⟩ := loadU8_ok hindex
          try dsimp only at h4
          obtain ⟨rfl, rfl⟩ := pure_ok h4
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3', by rw [hlen]; rfl⟩)))
        · rw [ite_eq_right (by simp only [beq_iff_eq]; exact h3')] at h2
          by_cases h4' : s.readU8 (p + 0) = 4
          · rw [ite_eq_left (by rw [h4']; decide)] at h2
            obtain ⟨⟨⟩, s3, hreq2, h3⟩ := bind_ok h2
            obtain ⟨hlen, rfl⟩ := require_ok hreq2
            simp only [beq_iff_eq] at hlen
            try dsimp only at h3
            obtain ⟨threshold, s4, hthr, h4⟩ := bind_ok h3
            obtain ⟨-, rfl⟩ := loadU8_ok hthr
            try dsimp only at h4
            obtain ⟨rfl, rfl⟩ := pure_ok h4
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h4', hlen⟩)))
          · rw [ite_eq_right (by simp only [beq_iff_eq]; exact h4')] at h2
            change SvmStep.err LeanSVM.Err.invalidInstructionData s = .ok a s' at h2
            cases h2
