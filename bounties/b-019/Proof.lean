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
  -- Generic inversion helpers for the SolanaM monad.
  have bind_ok : ∀ {α β : Type} (m : SolanaM α) {f : α → SolanaM β} {b : β}
      {t t' : SvmState}, (m >>= f) t = .ok b t' →
      ∃ x t₁, m t = .ok x t₁ ∧ f x t₁ = .ok b t' := by
    intro α β m f b t t' hb
    have hb' : SolanaM.bind m f t = .ok b t' := hb
    unfold SolanaM.bind at hb'
    cases hm : m t with
    | ok x t₁ => simp only [hm] at hb'; exact ⟨x, t₁, rfl, hb'⟩
    | err c t₁ => simp only [hm] at hb'; cases hb'
  have require_ok : ∀ {c : Bool} {code : UInt64} {t t' : SvmState},
      SolanaM.require c code t = .ok () t' → c = true ∧ t' = t := by
    intro c code t t' hr
    unfold SolanaM.require SolanaM.pure SolanaM.fail at hr
    by_cases hc : c = true
    · rw [ite_eq_left hc] at hr; cases hr; exact ⟨hc, rfl⟩
    · rw [ite_eq_right hc] at hr; cases hr
  have loadU8_ok : ∀ {q off : UInt64} {v : UInt8} {t t' : SvmState},
      loadU8 q off t = .ok v t' → v = t.readU8 (q + off) ∧ t' = t := by
    intro q off v t t' hl
    unfold loadU8 rawLoadU8 at hl
    cases hl; exact ⟨rfl, rfl⟩
  have loadU64_ok : ∀ {q off : UInt64} {v : UInt64} {t t' : SvmState},
      loadU64 q off t = .ok v t' → v = t.readU64 (q + off) ∧ t' = t := by
    intro q off v t t' hl
    unfold loadU64 rawLoadU64 at hl
    cases hl; exact ⟨rfl, rfl⟩
  have pure_ok : ∀ {α : Type} {x y : α} {t t' : SvmState},
      (Pure.pure x : SolanaM α) t = .ok y t' → y = x ∧ t' = t := by
    intro α x y t t' hp
    have hp' : SolanaM.pure x t = .ok y t' := hp
    unfold SolanaM.pure at hp'
    cases hp'; exact ⟨rfl, rfl⟩
  -- takeOpt: success pins the flag byte and the next offset.
  have takeOpt_ok : ∀ {q n off size : UInt64} {present : Bool} {voff next : UInt64}
      {t t' : SvmState},
      LeanBunker.Action.takeOpt q n off size t = .ok (present, voff, next) t' →
      t' = t ∧ t.readU8 (q + off) = (if present then 1 else 0) ∧
        next = off + 1 + (if present then size else 0) := by
    intro q n off size present voff next t t' ht
    unfold LeanBunker.Action.takeOpt at ht
    obtain ⟨u, t₁, h1, htk1⟩ := bind_ok (SolanaM.require (decide (off < n)) Err.invalidInstructionData) ht
    have htk := htk1
    try dsimp only at htk
    obtain ⟨-, rfl⟩ := require_ok h1
    obtain ⟨flag, t₂, h2, htk2⟩ := bind_ok (loadU8 q off) htk
    clear htk
    have htk := htk2
    try dsimp only at htk
    obtain ⟨rfl, rfl⟩ := loadU8_ok h2
    by_cases hflag : t₂.readU8 (q + off) = 0
    · have hb : (t₂.readU8 (q + off) == 0) = true := by simp [hflag]
      rw [ite_eq_left hb] at htk
      obtain ⟨hres, rfl⟩ := pure_ok htk
      cases hres
      exact ⟨rfl, by simp [hflag], by simp⟩
    · have hb : (t₂.readU8 (q + off) == 0) = false := by
        rw [beq_eq_false_iff_ne]; exact hflag
      rw [ite_eq_right (by simp [hb])] at htk
      obtain ⟨u, t₃, h3, htk3⟩ := bind_ok (SolanaM.require (t₂.readU8 (q + off) == 1 && decide (off + 1 + size ≤ n)) Err.invalidInstructionData) htk
      clear htk
      have htk := htk3
      try dsimp only at htk
      obtain ⟨hcond, rfl⟩ := require_ok h3
      obtain ⟨hres, rfl⟩ := pure_ok htk
      cases hres
      have hone : t'.readU8 (q + off) = 1 := by
        have h1' : (t'.readU8 (q + off) == 1) = true := by
          simpa using (Bool.and_eq_true_iff.mp hcond).1
        simpa using h1'
      exact ⟨rfl, by simp [hone], by simp⟩
  -- Walk decode.
  unfold LeanBunker.Action.decode at h
  obtain ⟨u, t₁, h1, hk0⟩ := bind_ok (SolanaM.require (decide (len ≥ 1)) Err.invalidInstructionData) h
  have hk := hk0
  try dsimp only at hk
  obtain ⟨-, rfl⟩ := require_ok h1
  obtain ⟨tag, t₂, h2, hk1⟩ := bind_ok (loadU8 p) hk
  clear hk
  have hk := hk1
  try dsimp only at hk
  obtain ⟨-, rfl⟩ := loadU8_ok h2
  by_cases htag : tag = 0
  · have hb : (tag == LeanBunker.Action.TAG_WITHDRAW) = true := by simp [htag]
    rw [ite_eq_left hb] at hk
    obtain ⟨u, t₃, h3, hk2⟩ := bind_ok (SolanaM.require (len == LeanBunker.Action.WITHDRAW_LEN) Err.invalidInstructionData) hk
    clear hk
    have hk := hk2
    try dsimp only at hk
    obtain ⟨hlen, rfl⟩ := require_ok h3
    have hlen' : len = 73 := by simpa using hlen
    obtain ⟨lamports, t₄, h4, hk3⟩ := bind_ok (loadU64 p 65) hk
    clear hk
    have hk := hk3
    try dsimp only at hk
    obtain ⟨-, rfl⟩ := loadU64_ok h4
    obtain ⟨rfl, rfl⟩ := pure_ok hk
    exact Or.inl ⟨by simp [htag], hlen'⟩
  · have hb : (tag == LeanBunker.Action.TAG_WITHDRAW) = false := by
      rw [beq_eq_false_iff_ne]; exact htag
    rw [ite_eq_right (by simp [hb])] at hk
    by_cases htag1 : tag = 1
    · have hb1 : (tag == LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER) = true := by
        simp [htag1]
      rw [ite_eq_left hb1] at hk
      obtain ⟨u, t₃, h3, hk4⟩ := bind_ok (SolanaM.require (len == LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN) Err.invalidInstructionData) hk
      clear hk
      have hk := hk4
      try dsimp only at hk
      obtain ⟨hlen, rfl⟩ := require_ok h3
      have hlen' : len = 65 := by simpa using hlen
      obtain ⟨rfl, rfl⟩ := pure_ok hk
      exact Or.inr (Or.inl ⟨by simp [htag1], hlen'⟩)
    · have hb1 : (tag == LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER) = false := by
        rw [beq_eq_false_iff_ne]; exact htag1
      rw [ite_eq_right (by simp [hb1])] at hk
      by_cases htag2 : tag = 2
      · have hb2 : (tag == LeanBunker.Action.TAG_SET_LOCKUP) = true := by simp [htag2]
        rw [ite_eq_left hb2] at hk
        obtain ⟨⟨hasUnixTs, tsOff, o1⟩, t₃, h3, hk11⟩ := bind_ok (LeanBunker.Action.takeOpt p len 33 8) hk
        clear hk
        have hk := hk11
        try dsimp only at hk
        obtain ⟨rfl, hflag1, ho1⟩ := takeOpt_ok h3
        obtain ⟨⟨hasEpoch, epOff, o2⟩, t₄, h4, hk12⟩ := bind_ok (LeanBunker.Action.takeOpt p len o1 8) hk
        clear hk
        have hk := hk12
        try dsimp only at hk
        obtain ⟨rfl, hflag2, ho2⟩ := takeOpt_ok h4
        obtain ⟨⟨hasCustodian, cuOff, o3⟩, t₅, h5, hk13⟩ := bind_ok (LeanBunker.Action.takeOpt p len o2 32) hk
        clear hk
        have hk := hk13
        try dsimp only at hk
        obtain ⟨rfl, hflag3, ho3⟩ := takeOpt_ok h5
        obtain ⟨u, t₆, h6, hk5⟩ := bind_ok (SolanaM.require (o3 == len) Err.invalidInstructionData) hk
        clear hk
        have hk := hk5
        try dsimp only at hk
        obtain ⟨hlen, rfl⟩ := require_ok h6
        have hlen' : o3 = len := by simpa using hlen
        -- Remaining binds only load values / pick pointers; walk to the return.
        cases hasUnixTs <;> cases hasEpoch <;> cases hasCustodian <;>
          try dsimp only at hk <;>
          try dsimp only at hk
        all_goals
          first
            | obtain ⟨unixTs, t₇, h7, hk6⟩ := bind_ok (loadU64 p tsOff) hk <;> clear hk <;> have hk := hk6
            | obtain ⟨unixTs, t₇, h7, hk7⟩ := bind_ok (Pure.pure (0 : UInt64) : SolanaM UInt64) hk <;> clear hk <;> have hk := hk7
        all_goals
          try dsimp only at hk
        all_goals try dsimp only at hk
        all_goals
          first
            | obtain ⟨epoch, t₈, h8, hk8⟩ := bind_ok (loadU64 p epOff) hk <;> clear hk <;> have hk := hk8
            | obtain ⟨epoch, t₈, h8, hk9⟩ := bind_ok (Pure.pure (0 : UInt64) : SolanaM UInt64) hk <;> clear hk <;> have hk := hk9
        all_goals try dsimp only at hk
        all_goals obtain ⟨rfl, rfl⟩ := pure_ok hk
        all_goals refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩))
        all_goals try case refine_1 => exact htag2
        all_goals try case refine_2 => exact hflag1
        all_goals try case refine_3 =>
          rw [ho1] at hflag2
          refine Eq.trans ?_ hflag2
          congr 1
          dsimp only
          try simp only [reduceCtorEq, ↓reduceIte, UInt64.add_assoc]
          try congr 1
          all_goals decide
        all_goals try case refine_4 =>
          rw [ho2, ho1] at hflag3
          refine Eq.trans ?_ hflag3
          congr 1
          dsimp only
          try simp only [reduceCtorEq, ↓reduceIte, UInt64.add_assoc]
          try congr 1
          all_goals decide
        all_goals try case refine_5 =>
          rw [← hlen', ho3, ho2, ho1]
          try dsimp only
          all_goals rfl
      · have hb2 : (tag == LeanBunker.Action.TAG_SET_LOCKUP) = false := by
          rw [beq_eq_false_iff_ne]; exact htag2
        rw [ite_eq_right (by simp [hb2])] at hk
        by_cases htag3 : tag = 3
        · have hb3 : (tag == LeanBunker.Action.TAG_REPLACE_KEY) = true := by simp [htag3]
          rw [ite_eq_left hb3] at hk
          obtain ⟨u, t₃, h3, hk10⟩ := bind_ok (SolanaM.require (len == LeanBunker.Action.REPLACE_KEY_LEN) Err.invalidInstructionData) hk
          clear hk
          have hk := hk10
          try dsimp only at hk
          obtain ⟨hlen, rfl⟩ := require_ok h3
          have hlen' : len = 899 := by
            have : len = LeanBunker.Action.REPLACE_KEY_LEN := by simpa using hlen
            rw [this]; rfl
          obtain ⟨index, t₄, h4, hk11⟩ := bind_ok (loadU8 p 1) hk
          clear hk
          have hk := hk11
          try dsimp only at hk
          obtain ⟨-, rfl⟩ := loadU8_ok h4
          obtain ⟨rfl, rfl⟩ := pure_ok hk
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [htag3], hlen'⟩)))
        · have hb3 : (tag == LeanBunker.Action.TAG_REPLACE_KEY) = false := by
            rw [beq_eq_false_iff_ne]; exact htag3
          rw [ite_eq_right (by simp [hb3])] at hk
          by_cases htag4 : tag = 4
          · have hb4 : (tag == LeanBunker.Action.TAG_SET_THRESHOLD) = true := by
              simp [htag4]
            rw [ite_eq_left hb4] at hk
            obtain ⟨u, t₃, h3, hk12⟩ := bind_ok (SolanaM.require (len == LeanBunker.Action.SET_THRESHOLD_LEN) Err.invalidInstructionData) hk
            clear hk
            have hk := hk12
            try dsimp only at hk
            obtain ⟨hlen, rfl⟩ := require_ok h3
            have hlen' : len = 2 := by simpa using hlen
            obtain ⟨threshold, t₄, h4, hk13⟩ := bind_ok (loadU8 p 1) hk
            clear hk
            have hk := hk13
            try dsimp only at hk
            obtain ⟨-, rfl⟩ := loadU8_ok h4
            obtain ⟨rfl, rfl⟩ := pure_ok hk
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [htag4], hlen'⟩)))
          · have hb4 : (tag == LeanBunker.Action.TAG_SET_THRESHOLD) = false := by
              rw [beq_eq_false_iff_ne]; exact htag4
            rw [ite_eq_right (by simp [hb4])] at hk
            unfold SolanaM.fail at hk
            cases hk
