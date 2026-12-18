import LeanBunker.Action

open LeanSVM in
private theorem bind_ok {α β : Type} {m : SolanaM α} {k : α → SolanaM β} {s s' : SvmState} {b : β}
    (h : (m >>= k) s = .ok b s') : ∃ a s1, m s = .ok a s1 ∧ k a s1 = .ok b s' := by
  change (match m s with | .ok a s1 => k a s1 | .err c s1 => .err c s1) = .ok b s' at h
  cases hm : m s with
  | err c s1 => rw [hm] at h; cases h
  | ok a s1 => rw [hm] at h; exact ⟨a, s1, rfl, h⟩

open LeanSVM in
private theorem require_ok {cond : Bool} {err : UInt64} {s s' : SvmState} {u : Unit}
    (h : SolanaM.require cond err s = .ok u s') : cond = true ∧ s' = s := by
  unfold SolanaM.require SolanaM.pure SolanaM.fail at h
  cases cond
  · simp at h
  · simp at h; exact ⟨rfl, h.symm⟩

open LeanSVM in
private theorem loadU8_ok {p off : UInt64} {s s' : SvmState} {v : UInt8}
    (h : loadU8 p off s = .ok v s') : v = s.readU8 (p + off) ∧ s' = s := by
  unfold loadU8 rawLoadU8 at h
  cases h
  exact ⟨rfl, rfl⟩

open LeanSVM in
private theorem loadU64_ok {p off : UInt64} {s s' : SvmState} {v : UInt64}
    (h : loadU64 p off s = .ok v s') : v = s.readU64 (p + off) ∧ s' = s := by
  unfold loadU64 rawLoadU64 at h
  cases h
  exact ⟨rfl, rfl⟩

open LeanSVM in
private theorem pure_ok {α : Type} {x y : α} {s s' : SvmState}
    (h : (pure x : SolanaM α) s = .ok y s') : y = x ∧ s' = s := by
  cases h
  exact ⟨rfl, rfl⟩

open LeanSVM in
private theorem takeOpt_ok {p len off size : UInt64} {s s' : SvmState}
    {has : Bool} {valOff nextOff : UInt64}
    (h : LeanBunker.Action.takeOpt p len off size s = .ok (has, valOff, nextOff) s') :
    s' = s ∧
    s.readU8 (p + off) = (if has then 1 else 0) ∧
    nextOff = off + 1 + (if has then size else 0) := by
  unfold LeanBunker.Action.takeOpt at h
  rcases bind_ok h with ⟨_, s1, h1, ha⟩
  rcases require_ok h1 with ⟨_, rfl⟩
  rcases bind_ok ha with ⟨flag, s2, h2, hb⟩
  rcases loadU8_ok h2 with ⟨rfl, rfl⟩
  split at hb
  · rename_i hflag
    simp only [beq_iff_eq] at hflag
    rcases pure_ok hb with ⟨hpair, rfl⟩
    cases hpair
    simp [hflag]
  · rcases bind_ok hb with ⟨_, s3, h3, hc⟩
    rcases require_ok h3 with ⟨hreq, rfl⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hreq
    rcases pure_ok hc with ⟨hpair, rfl⟩
    cases hpair
    simp [hreq.1]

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
  rcases bind_ok h with ⟨_, s1, h1, ha⟩
  rcases require_ok h1 with ⟨_, rfl⟩
  rcases bind_ok ha with ⟨tag, s2, h2, hb⟩
  rcases loadU8_ok h2 with ⟨rfl, rfl⟩
  split at hb
  · -- tag == 0
    rename_i htag
    simp only [beq_iff_eq] at htag
    rcases bind_ok hb with ⟨_, s3, h3, hc⟩
    rcases require_ok h3 with ⟨hlen, rfl⟩
    simp only [beq_iff_eq] at hlen
    rcases bind_ok hc with ⟨_, s4, h4, hd⟩
    rcases loadU64_ok h4 with ⟨_, rfl⟩
    rcases pure_ok hd with ⟨rfl, _⟩
    exact Or.inl ⟨htag, hlen⟩
  · split at hb
    · -- tag == 1
      rename_i _ htag
      simp only [beq_iff_eq] at htag
      rcases bind_ok hb with ⟨_, s3, h3, hc⟩
      rcases require_ok h3 with ⟨hlen, rfl⟩
      simp only [beq_iff_eq] at hlen
      rcases pure_ok hc with ⟨rfl, _⟩
      exact Or.inr (Or.inl ⟨htag, hlen⟩)
    · split at hb
      · -- tag == 2
        rename_i _ _ htag
        simp only [beq_iff_eq] at htag
        rcases bind_ok hb with ⟨⟨hasUnixTs, tsOff, o1⟩, s3, h3, hc⟩
        rcases takeOpt_ok h3 with ⟨rfl, hr1, ho1⟩
        rcases bind_ok hc with ⟨⟨hasEpoch, epOff, o2⟩, s4, h4, hd⟩
        rcases takeOpt_ok h4 with ⟨rfl, hr2, ho2⟩
        rcases bind_ok hd with ⟨⟨hasCustodian, cuOff, o3⟩, s5, h5, he⟩
        rcases takeOpt_ok h5 with ⟨rfl, hr3, ho3⟩
        rcases bind_ok he with ⟨_, s6, h6, hf⟩
        rcases require_ok h6 with ⟨hlen, rfl⟩
        simp only [beq_iff_eq] at hlen
        have ha_fields : a.tag = 2 ∧ a.hasUnixTs = hasUnixTs ∧ a.hasEpoch = hasEpoch ∧ a.hasCustodian = hasCustodian := by
          cases hasUnixTs <;> simp only [Bool.false_eq_true, ↓reduceIte] at hf
          · rcases bind_ok hf with ⟨_, _, _, hg⟩
            cases hasEpoch <;> simp only [Bool.false_eq_true, ↓reduceIte] at hg
            · rcases bind_ok hg with ⟨_, _, _, hh⟩
              rcases pure_ok hh with ⟨rfl, _⟩
              exact ⟨htag, rfl, rfl, rfl⟩
            · rcases bind_ok hg with ⟨_, _, _, hh⟩
              rcases pure_ok hh with ⟨rfl, _⟩
              exact ⟨htag, rfl, rfl, rfl⟩
          · rcases bind_ok hf with ⟨_, _, _, hg⟩
            cases hasEpoch <;> simp only [Bool.false_eq_true, ↓reduceIte] at hg
            · rcases bind_ok hg with ⟨_, _, _, hh⟩
              rcases pure_ok hh with ⟨rfl, _⟩
              exact ⟨htag, rfl, rfl, rfl⟩
            · rcases bind_ok hg with ⟨_, _, _, hh⟩
              rcases pure_ok hh with ⟨rfl, _⟩
              exact ⟨htag, rfl, rfl, rfl⟩
        rcases ha_fields with ⟨hatag, ha1, ha2, ha3⟩
        rw [ha1, ha2, ha3]
        right; right; left
        refine ⟨hatag, hr1, ?_, ?_, ?_⟩
        · cases hasUnixTs <;> rw [ho1] at hr2 <;> simpa [UInt64.add_assoc] using hr2
        · cases hasUnixTs <;> cases hasEpoch <;> rw [ho2, ho1] at hr3 <;> simpa [UInt64.add_assoc] using hr3
        · cases hasUnixTs <;> cases hasEpoch <;> cases hasCustodian <;>
            rw [← hlen, ho3, ho2, ho1] <;> decide
      · split at hb
        · -- tag == 3
          rename_i _ _ _ htag
          simp only [beq_iff_eq] at htag
          rcases bind_ok hb with ⟨_, s3, h3, hc⟩
          rcases require_ok h3 with ⟨hlen, rfl⟩
          simp only [beq_iff_eq] at hlen
          rcases bind_ok hc with ⟨_, s4, h4, hd⟩
          rcases loadU8_ok h4 with ⟨_, rfl⟩
          rcases pure_ok hd with ⟨rfl, _⟩
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨htag, hlen⟩)))
        · split at hb
          · -- tag == 4
            rename_i _ _ _ _ htag
            simp only [beq_iff_eq] at htag
            rcases bind_ok hb with ⟨_, s3, h3, hc⟩
            rcases require_ok h3 with ⟨hlen, rfl⟩
            simp only [beq_iff_eq] at hlen
            rcases bind_ok hc with ⟨_, s4, h4, hd⟩
            rcases loadU8_ok h4 with ⟨_, rfl⟩
            rcases pure_ok hd with ⟨rfl, _⟩
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨htag, hlen⟩)))
          · unfold SolanaM.fail at hb; cases hb
