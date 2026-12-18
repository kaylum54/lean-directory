import LeanBunker.Action

open LeanSVM

private theorem bind_ok {α β : Type} (m : SolanaM α) (f : α → SolanaM β)
    {s s' : SvmState} {b : β} (h : (m >>= f) s = .ok b s') :
    ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' := by
  simp only [Bind.bind, SolanaM.bind] at h
  match hm : m s with
  | .ok a s1 =>
    rw [hm] at h
    exact ⟨a, s1, rfl, h⟩
  | .err c s1 =>
    rw [hm] at h
    cases h

private theorem require_ok {c : Bool} {code : UInt64} {s s' : SvmState}
    (h : SolanaM.require c code s = .ok () s') : c = true ∧ s' = s := by
  unfold SolanaM.require SolanaM.pure SolanaM.fail at h
  cases c with
  | true =>
    cases h
    exact ⟨rfl, rfl⟩
  | false => cases h

private theorem pure_ok {α : Type} {a b : α} {s s' : SvmState}
    (h : SolanaM.pure a s = .ok b s') : a = b ∧ s' = s := by
  simp only [SolanaM.pure] at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem loadU8_ok {p off : UInt64} {v : UInt8} {s s' : SvmState}
    (h : loadU8 p off s = .ok v s') : v = s.readU8 (p + off) ∧ s' = s := by
  simp only [loadU8, rawLoadU8] at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem loadU64_ok {p off : UInt64} {v : UInt64} {s s' : SvmState}
    (h : loadU64 p off s = .ok v s') : v = s.readU64 (p + off) ∧ s' = s := by
  simp only [loadU64, rawLoadU64] at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem takeOpt_ok {p len off size : UInt64} {b : Bool} {voff next : UInt64}
    {s s' : SvmState}
    (h : LeanBunker.Action.takeOpt p len off size s = .ok (b, voff, next) s') :
    (b = false ∧ s.readU8 (p + off) = 0 ∧ next = off + 1 ∧ s' = s) ∨
    (b = true ∧ s.readU8 (p + off) = 1 ∧ voff = off + 1 ∧ next = off + 1 + size ∧ s' = s) := by
  unfold LeanBunker.Action.takeOpt at h
  cases bind_ok _ _ h with
  | intro u hu =>
    cases hu with
    | intro s1 hu =>
      have hreq := require_ok hu.1
      have hsx := hreq.2; subst hsx
      cases bind_ok _ _ hu.2 with
      | intro flag hflag =>
        cases hflag with
        | intro s2 hflag =>
          have hload := loadU8_ok hflag.1
          have hsx := hload.2; subst hsx
          by_cases hf : flag = 0
          · simp [hf] at hflag
            have hp := hflag.2
            exact Or.inl ⟨hp.1.1, by rw [← hload.1, hf], hp.1.2.2, hp.2⟩
          · simp [hf] at hflag
            cases bind_ok _ _ hflag.2 with
            | intro u2 hu2 =>
              cases hu2 with
              | intro s3 hu2 =>
                have hreq2 := require_ok hu2.1
                have hsx := hreq2.2; subst hsx
                have hp := pure_ok hu2.2
                cases hp.1
                have hflag1 : flag = 1 := by
                  have := hreq2.1
                  simp at this
                  exact this.1
                exact Or.inr ⟨rfl, by rw [← hload.1, hflag1], rfl, rfl, hp.2⟩

set_option maxHeartbeats 1600000 in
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
  have hsplit := bind_ok (SolanaM.require (decide (len ≥ 1)) Err.invalidInstructionData) (fun _ => loadU8 p >>= fun tag => _) h
  have ⟨u, s1, h1, hc1⟩ := hsplit
  dsimp only at hc1
  have hr := require_ok h1
  have hsx := hr.2; subst hsx
  have hsplit := bind_ok (loadU8 p) (fun tag => _) hc1
  have ⟨tag, s1, h1, hc2⟩ := hsplit
  have hl := loadU8_ok h1
  have hsx := hl.2; subst hsx
  by_cases htag : tag = 0
  · simp [htag] at hc2
    have hsplit := bind_ok (SolanaM.require _ _) (fun _ => _) hc2
    have ⟨u, s1, h1, hc3⟩ := hsplit
    have hr := require_ok h1
    have hsx := hr.2; subst hsx
    have hlen : len = 73 := by
      have := hr.1
      simp at this
      exact this
    have hsplit := bind_ok (loadU64 p 65) (fun _ => _) hc3
    have ⟨lam, s1, h1, hc4⟩ := hsplit
    dsimp only at hc4
    have hl2 := loadU64_ok h1
    have hsx := hl2.2; subst hsx
    have hp := pure_ok hc4
    have ha := hp.1; subst ha
    exact Or.inl ⟨rfl, hlen⟩
  by_cases htag1 : tag = 1
  · simp [htag, htag1] at hc2
    have hsplit := bind_ok (SolanaM.require _ _) (fun _ => _) hc2
    have ⟨u, s1, h1, hc5⟩ := hsplit
    dsimp only at hc5
    have hr := require_ok h1
    have hsx := hr.2; subst hsx
    have hlen : len = 65 := by
      have := hr.1
      simp at this
      exact this
    have hp := pure_ok hc5
    have ha := hp.1; subst ha
    exact Or.inr (Or.inl ⟨rfl, hlen⟩)
  by_cases htag2 : tag = 2
  · simp [htag, htag1, htag2] at hc2
    have hsplit := bind_ok (LeanBunker.Action.takeOpt p len 33 8) (fun _ => _) hc2
    have ⟨x1, s1, h1, hc6⟩ := hsplit
    cases x1 with
    | mk b1 r1 =>
      cases r1 with
      | mk v1 n1 =>
        have ht1 := takeOpt_ok h1
        have hsx := by cases ht1 with | inl x => exact x.2.2.2 | inr x => exact x.2.2.2.2
        subst hsx
        have hsplit := bind_ok (LeanBunker.Action.takeOpt p len n1 8) (fun _ => _) hc6
        have ⟨x2, s1, h1, hc7⟩ := hsplit
        dsimp only at hc7
        cases x2 with
        | mk b2 r2 =>
          cases r2 with
          | mk v2 n2 =>
            have ht2 := takeOpt_ok h1
            have hsx := by cases ht2 with | inl x => exact x.2.2.2 | inr x => exact x.2.2.2.2
            subst hsx
            have hsplit := bind_ok (LeanBunker.Action.takeOpt p len n2 32) (fun _ => _) hc7
            have ⟨x3, s1, h1, hc8⟩ := hsplit
            dsimp only at hc8
            cases x3 with
            | mk b3 r3 =>
              cases r3 with
              | mk v3 n3 =>
                have ht3 := takeOpt_ok h1
                have hsx := by cases ht3 with | inl x => exact x.2.2.2 | inr x => exact x.2.2.2.2
                subst hsx
                have hsplit := bind_ok (SolanaM.require _ _) (fun _ => _) hc8
                have ⟨u, s1, h1, hc9⟩ := hsplit
                dsimp only at hc9
                have hr := require_ok h1
                have hsx := hr.2; subst hsx
                have hlen : n3 = len := by
                  have := hr.1
                  simp at this
                  exact this
                cases b1 <;> cases b2 <;> cases b3 <;> simp at hc9
                all_goals
                  first
                    | (have hsplit := bind_ok (loadU64 p _) (fun _ => _) hc9
                       have ⟨ts, s1, h1, hc10⟩ := hsplit
                       have hl2 := loadU64_ok h1
                       have hsx := hl2.2; subst hsx
                       have hsplit := bind_ok (loadU64 p _) (fun _ => _) hc10
                       have ⟨ep, s1, h1, hc11⟩ := hsplit
                       have hl3 := loadU64_ok h1
                       have hsx := hl3.2; subst hsx
                       have hp := pure_ok hc11
                       have ha := hp.1; subst ha)
                    | (have hsplit := bind_ok (loadU64 p _) (fun _ => _) hc9
                       have ⟨ts, s1, h1, hc12⟩ := hsplit
                       have hl2 := loadU64_ok h1
                       have hsx := hl2.2; subst hsx
                       have hp := pure_ok hc12
                       have ha := hp.1; subst ha)
                    | (have hsplit := bind_ok (loadU64 p _) (fun _ => _) hc9
                       have ⟨ep, s1, h1, hc13⟩ := hsplit
                       have hl3 := loadU64_ok h1
                       have hsx := hl3.2; subst hsx
                       have hp := pure_ok hc13
                       have ha := hp.1; subst ha)
                    | (have ha := hc9.1; subst ha)
                all_goals
                  cases ht1 with
                  | inl x1 => cases ht2 with
                    | inl x2 => cases ht3 with
                      | inl x3 =>
                        have ⟨hb1,hf1,hn1, _⟩ := x1
                        have ⟨hb2,hf2,hn2, _⟩ := x2
                        have ⟨hb3,hf3,hn3, _⟩ := x3
                        dsimp only
                        simp only [eq_self_iff_true, ite_true, Bool.false_eq_true, ite_false]
                        refine Or.inr (Or.inr (Or.inl ⟨trivial, ?_, ?_, ?_, ?_⟩)) <;>
                          first
                            | exact hf1
                            | (rw [← hlen, hn3, hn2, hn1]; decide; done)
                            | (rw [← hf2]; apply congrArg; (repeat rw [UInt64.add_assoc]); rw [hn1]; apply congrArg (HAdd.hAdd p); decide; done)
                            | (rw [← hf3]; apply congrArg; (repeat rw [UInt64.add_assoc]); rw [hn2, hn1]; apply congrArg (HAdd.hAdd p); decide; done)
                            | (cases hb1; done)
                            | (cases hb2; done)
                            | (cases hb3; done)
                      | inr x3 =>
                        have ⟨hb1,hf1,hn1, _⟩ := x1
                        have ⟨hb2,hf2,hn2, _⟩ := x2
                        have ⟨hb3,hf3, _,hn3, _⟩ := x3
                        dsimp only
                        simp only [eq_self_iff_true, ite_true, Bool.false_eq_true, ite_false]
                        refine Or.inr (Or.inr (Or.inl ⟨trivial, ?_, ?_, ?_, ?_⟩)) <;>
                          first
                            | exact hf1
                            | (rw [← hlen, hn3, hn2, hn1]; decide; done)
                            | (rw [← hf2]; apply congrArg; (repeat rw [UInt64.add_assoc]); rw [hn1]; apply congrArg (HAdd.hAdd p); decide; done)
                            | (rw [← hf3]; apply congrArg; (repeat rw [UInt64.add_assoc]); rw [hn2, hn1]; apply congrArg (HAdd.hAdd p); decide; done)
                            | (cases hb1; done)
                            | (cases hb2; done)
                            | (cases hb3; done)
                    | inr x2 => cases ht3 with
                      | inl x3 =>
                        have ⟨hb1,hf1,hn1, _⟩ := x1
                        have ⟨hb2,hf2, _,hn2, _⟩ := x2
                        have ⟨hb3,hf3,hn3, _⟩ := x3
                        dsimp only
                        simp only [eq_self_iff_true, ite_true, Bool.false_eq_true, ite_false]
                        refine Or.inr (Or.inr (Or.inl ⟨trivial, ?_, ?_, ?_, ?_⟩)) <;>
                          first
                            | exact hf1
                            | (rw [← hlen, hn3, hn2, hn1]; decide; done)
                            | (rw [← hf2]; apply congrArg; (repeat rw [UInt64.add_assoc]); rw [hn1]; apply congrArg (HAdd.hAdd p); decide; done)
                            | (rw [← hf3]; apply congrArg; (repeat rw [UInt64.add_assoc]); rw [hn2, hn1]; apply congrArg (HAdd.hAdd p); decide; done)
                            | (cases hb1; done)
                            | (cases hb2; done)
                            | (cases hb3; done)
                      | inr x3 =>
                        have ⟨hb1,hf1,hn1, _⟩ := x1
                        have ⟨hb2,hf2, _,hn2, _⟩ := x2
                        have ⟨hb3,hf3, _,hn3, _⟩ := x3
                        dsimp only
                        simp only [eq_self_iff_true, ite_true, Bool.false_eq_true, ite_false]
                        refine Or.inr (Or.inr (Or.inl ⟨trivial, ?_, ?_, ?_, ?_⟩)) <;>
                          first
                            | exact hf1
                            | (rw [← hlen, hn3, hn2, hn1]; decide; done)
                            | (rw [← hf2]; apply congrArg; (repeat rw [UInt64.add_assoc]); rw [hn1]; apply congrArg (HAdd.hAdd p); decide; done)
                            | (rw [← hf3]; apply congrArg; (repeat rw [UInt64.add_assoc]); rw [hn2, hn1]; apply congrArg (HAdd.hAdd p); decide; done)
                            | (cases hb1; done)
                            | (cases hb2; done)
                            | (cases hb3; done)
                  | inr x1 => cases ht2 with
                    | inl x2 => cases ht3 with
                      | inl x3 =>
                        have ⟨hb1,hf1, _,hn1, _⟩ := x1
                        have ⟨hb2,hf2,hn2, _⟩ := x2
                        have ⟨hb3,hf3,hn3, _⟩ := x3
                        dsimp only
                        simp only [eq_self_iff_true, ite_true, Bool.false_eq_true, ite_false]
                        refine Or.inr (Or.inr (Or.inl ⟨trivial, ?_, ?_, ?_, ?_⟩)) <;>
                          first
                            | exact hf1
                            | (rw [← hlen, hn3, hn2, hn1]; decide; done)
                            | (rw [← hf2]; apply congrArg; (repeat rw [UInt64.add_assoc]); rw [hn1]; apply congrArg (HAdd.hAdd p); decide; done)
                            | (rw [← hf3]; apply congrArg; (repeat rw [UInt64.add_assoc]); rw [hn2, hn1]; apply congrArg (HAdd.hAdd p); decide; done)
                            | (cases hb1; done)
                            | (cases hb2; done)
                            | (cases hb3; done)
                      | inr x3 =>
                        have ⟨hb1,hf1, _,hn1, _⟩ := x1
                        have ⟨hb2,hf2,hn2, _⟩ := x2
                        have ⟨hb3,hf3, _,hn3, _⟩ := x3
                        dsimp only
                        simp only [eq_self_iff_true, ite_true, Bool.false_eq_true, ite_false]
                        refine Or.inr (Or.inr (Or.inl ⟨trivial, ?_, ?_, ?_, ?_⟩)) <;>
                          first
                            | exact hf1
                            | (rw [← hlen, hn3, hn2, hn1]; decide; done)
                            | (rw [← hf2]; apply congrArg; (repeat rw [UInt64.add_assoc]); rw [hn1]; apply congrArg (HAdd.hAdd p); decide; done)
                            | (rw [← hf3]; apply congrArg; (repeat rw [UInt64.add_assoc]); rw [hn2, hn1]; apply congrArg (HAdd.hAdd p); decide; done)
                            | (cases hb1; done)
                            | (cases hb2; done)
                            | (cases hb3; done)
                    | inr x2 => cases ht3 with
                      | inl x3 =>
                        have ⟨hb1,hf1, _,hn1, _⟩ := x1
                        have ⟨hb2,hf2, _,hn2, _⟩ := x2
                        have ⟨hb3,hf3,hn3, _⟩ := x3
                        dsimp only
                        simp only [eq_self_iff_true, ite_true, Bool.false_eq_true, ite_false]
                        refine Or.inr (Or.inr (Or.inl ⟨trivial, ?_, ?_, ?_, ?_⟩)) <;>
                          first
                            | exact hf1
                            | (rw [← hlen, hn3, hn2, hn1]; decide; done)
                            | (rw [← hf2]; apply congrArg; (repeat rw [UInt64.add_assoc]); rw [hn1]; apply congrArg (HAdd.hAdd p); decide; done)
                            | (rw [← hf3]; apply congrArg; (repeat rw [UInt64.add_assoc]); rw [hn2, hn1]; apply congrArg (HAdd.hAdd p); decide; done)
                            | (cases hb1; done)
                            | (cases hb2; done)
                            | (cases hb3; done)
                      | inr x3 =>
                        have ⟨hb1,hf1, _,hn1, _⟩ := x1
                        have ⟨hb2,hf2, _,hn2, _⟩ := x2
                        have ⟨hb3,hf3, _,hn3, _⟩ := x3
                        dsimp only
                        simp only [eq_self_iff_true, ite_true, Bool.false_eq_true, ite_false]
                        refine Or.inr (Or.inr (Or.inl ⟨trivial, ?_, ?_, ?_, ?_⟩)) <;>
                          first
                            | exact hf1
                            | (rw [← hlen, hn3, hn2, hn1]; decide; done)
                            | (rw [← hf2]; apply congrArg; (repeat rw [UInt64.add_assoc]); rw [hn1]; apply congrArg (HAdd.hAdd p); decide; done)
                            | (rw [← hf3]; apply congrArg; (repeat rw [UInt64.add_assoc]); rw [hn2, hn1]; apply congrArg (HAdd.hAdd p); decide; done)
                            | (cases hb1; done)
                            | (cases hb2; done)
                            | (cases hb3; done)
  by_cases htag3 : tag = 3
  · simp [htag, htag1, htag2, htag3] at hc2
    have hsplit := bind_ok (SolanaM.require _ _) (fun _ => _) hc2
    have ⟨u, s1, h1, hc14⟩ := hsplit
    have hr := require_ok h1
    have hsx := hr.2; subst hsx
    have hlen : len = 899 := by
      have := hr.1
      simp [LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.RAW_PUBKEY_LEN] at this
      exact this
    have hsplit := bind_ok (loadU8 p 1) (fun _ => _) hc14
    have ⟨idx, s1, h1, hc15⟩ := hsplit
    dsimp only at hc15
    have hl2 := loadU8_ok h1
    have hsx := hl2.2; subst hsx
    have hp := pure_ok hc15
    have ha := hp.1; subst ha
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hlen⟩)))
  by_cases htag4 : tag = 4
  · simp [htag, htag1, htag2, htag3, htag4] at hc2
    have hsplit := bind_ok (SolanaM.require _ _) (fun _ => _) hc2
    have ⟨u, s1, h1, hc16⟩ := hsplit
    have hr := require_ok h1
    have hsx := hr.2; subst hsx
    have hlen : len = 2 := by
      have := hr.1
      simp at this
      exact this
    have hsplit := bind_ok (loadU8 p 1) (fun _ => _) hc16
    have ⟨thr, s1, h1, hc17⟩ := hsplit
    dsimp only at hc17
    have hl2 := loadU8_ok h1
    have hsx := hl2.2; subst hsx
    have hp := pure_ok hc17
    have ha := hp.1; subst ha
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hlen⟩)))
  simp [htag, htag1, htag2, htag3, htag4, SolanaM.fail] at hc2
