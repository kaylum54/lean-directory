import Geppetto

open LeanSVM
open LeanSVM.Verify

private theorem b022_target_le (target : UInt64)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00) :
    target.toNat ≤ 2 ^ 64 - 256 := by
  have h' := UInt64.le_iff_toNat_le.mp htgt
  have hmax : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
  omega

private theorem b022_target_add_toNat (target : UInt64)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00) (c : UInt64) (hc : c ≤ 96) :
    (target + c).toNat = target.toNat + c.toNat := by
  apply LeanSVM.Verify.u64_add_toNat_noWrap
  have ht := b022_target_le target htgt
  have hcle : c.toNat ≤ 96 := by simpa using UInt64.le_iff_toNat_le.mp hc
  have hclt := c.toNat_lt
  omega

private theorem b022_readU64_writePubkey_disjoint (s : SvmState) (a b : UInt64) (k : Pubkey)
    (ha : a.toNat + 32 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64)
    (hd : LeanSVM.Verify.spansDisjoint a 32 b 8) :
    (LeanSVM.Verify.writePubkey s a k).readU64 b = s.readU64 b :=
  LeanSVM.Verify.readU64_eq_of_memEqRange hb
    (LeanSVM.Verify.memEqRange_of_memEqOutside_span
      (fun x hx => LeanSVM.Verify.mem_writePubkey_outside_span s a x k ha hx) hd)

private theorem b022_mem_writePubkey_zero (s : SvmState) (a : UInt64)
    (ha : a.toNat + 32 < 2 ^ 64) :
    ∀ k : UInt64, k < 32 → (LeanSVM.Verify.writePubkey s a Pubkey.zero).mem (a + k) = 0 := by
  intro k hk
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hk32 : k.toNat < 32 := by simpa [h32] using UInt64.lt_iff_toNat_lt.mp hk
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have hx : (a + k).toNat = a.toNat + k.toNat :=
    LeanSVM.Verify.u64_add_toNat_noWrap (by omega)
  have ha8 : (a + 8).toNat = a.toNat + 8 := by
    rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), h8]
  have ha16 : (a + 16).toNat = a.toNat + 16 := by
    rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), h16]
  have ha24 : (a + 24).toNat = a.toNat + 24 := by
    rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), h24]
  unfold LeanSVM.Verify.writePubkey Pubkey.zero
  dsimp only
  by_cases hc0 : k.toNat < 8
  · -- word 0
    have hnot8 : ¬ LeanSVM.Verify.inSpan (a + 8) 8 (a + k) := by
      intro hspan; unfold LeanSVM.Verify.inSpan at hspan; rw [ha8, h8] at hspan; omega
    have hnot16 : ¬ LeanSVM.Verify.inSpan (a + 16) 8 (a + k) := by
      intro hspan; unfold LeanSVM.Verify.inSpan at hspan; rw [ha16, h8] at hspan; omega
    have hnot24 : ¬ LeanSVM.Verify.inSpan (a + 24) 8 (a + k) := by
      intro hspan; unfold LeanSVM.Verify.inSpan at hspan; rw [ha24, h8] at hspan; omega
    rw [LeanSVM.Verify.mem_writeU64_outside_span _ (a + 24) (a + k) 0 (by omega) hnot24,
        LeanSVM.Verify.mem_writeU64_outside_span _ (a + 16) (a + k) 0 (by omega) hnot16,
        LeanSVM.Verify.mem_writeU64_outside_span _ (a + 8) (a + k) 0 (by omega) hnot8]
    exact LeanSVM.CPI.mem_writeU64_zero_inside s a (a + k) (by omega) (by omega) (by omega)
  · by_cases hc1 : k.toNat < 16
    · -- word 1
      have hk8 : 8 ≤ k.toNat := by omega
      have hnot16 : ¬ LeanSVM.Verify.inSpan (a + 16) 8 (a + k) := by
        intro hspan; unfold LeanSVM.Verify.inSpan at hspan; rw [ha16, h8] at hspan; omega
      have hnot24 : ¬ LeanSVM.Verify.inSpan (a + 24) 8 (a + k) := by
        intro hspan; unfold LeanSVM.Verify.inSpan at hspan; rw [ha24, h8] at hspan; omega
      rw [LeanSVM.Verify.mem_writeU64_outside_span _ (a + 24) (a + k) 0 (by omega) hnot24,
          LeanSVM.Verify.mem_writeU64_outside_span _ (a + 16) (a + k) 0 (by omega) hnot16]
      exact LeanSVM.CPI.mem_writeU64_zero_inside _ (a + 8) (a + k) (by omega) (by omega) (by omega)
    · by_cases hc2 : k.toNat < 24
      · -- word 2
        have hk16 : 16 ≤ k.toNat := by omega
        have hnot24 : ¬ LeanSVM.Verify.inSpan (a + 24) 8 (a + k) := by
          intro hspan; unfold LeanSVM.Verify.inSpan at hspan; rw [ha24, h8] at hspan; omega
        rw [LeanSVM.Verify.mem_writeU64_outside_span _ (a + 24) (a + k) 0 (by omega) hnot24]
        exact LeanSVM.CPI.mem_writeU64_zero_inside _ (a + 16) (a + k) (by omega) (by omega) (by omega)
      · -- word 3
        have hk24 : 24 ≤ k.toNat := by omega
        exact LeanSVM.CPI.mem_writeU64_zero_inside _ (a + 24) (a + k) (by rw [ha24]; omega) (by rw [ha24, hx]; exact Nat.add_le_add_left hk24 a.toNat) (by rw [ha24, hx]; omega)

private theorem b022_close_post (s s2 s4 s' : SvmState) (target recipient newRec : UInt64)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + 72 ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : (recipient + 72) + 8 ≤ target + 40 ∨ (target + 88) + 8 ≤ recipient + 72)
    (hnew : newRec = s.readU64 (recipient + 72) + s.readU64 (target + 72))
    (hs2 : s2 = (s.writeU64 (target + 72) 0).writeU64 (recipient + 72) newRec)
    (hs4 : s4 = s2.writeU64 (target + 80) 0 ∨
      s4 = (s2.writeU64 (target + 88) 0).writeU64 (target + 80) 0)
    (hs' : s' = LeanSVM.Verify.writePubkey s4 (target + 40) Pubkey.zero) :
    s'.readU64 (target + 72) = 0 ∧
    s'.readU64 (recipient + 72) =
      s.readU64 (recipient + 72) + s.readU64 (target + 72) ∧
    s'.readU64 (target + 80) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + 40 + k) = 0 := by
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h32n : (32 : UInt64).toNat = 32 := rfl
  have htle : target.toNat ≤ 2 ^ 64 - 256 := b022_target_le target htgt
  have h40 : (target + 40).toNat = target.toNat + 40 := by
    have h := b022_target_add_toNat target htgt 40 (by decide)
    have h40n : (40 : UInt64).toNat = 40 := rfl
    rw [h40n] at h
    exact h
  have h72 : (target + 72).toNat = target.toNat + 72 := by
    have h := b022_target_add_toNat target htgt 72 (by decide)
    have h72n : (72 : UInt64).toNat = 72 := rfl
    rw [h72n] at h
    exact h
  have h80 : (target + 80).toNat = target.toNat + 80 := by
    have h := b022_target_add_toNat target htgt 80 (by decide)
    have h80n : (80 : UInt64).toNat = 80 := rfl
    rw [h80n] at h
    exact h
  have h88 : (target + 88).toNat = target.toNat + 88 := by
    have h := b022_target_add_toNat target htgt 88 (by decide)
    have h88n : (88 : UInt64).toNat = 88 := rfl
    rw [h88n] at h
    exact h
  have h96 : (target + 96).toNat = target.toNat + 96 := by
    have h := b022_target_add_toNat target htgt 96 (by decide)
    have h96n : (96 : UInt64).toNat = 96 := rfl
    rw [h96n] at h
    exact h
  have haddr96 : (target + 88) + 8 = target + 96 := by
    rw [LeanSVM.Verify.u64_add_assoc]; rfl
  have hdisj' : (recipient + 72) + 8 ≤ target + 40 ∨ target + 96 ≤ recipient + 72 := by
    simpa [haddr96] using hdisj
  have hRle : (recipient + 72).toNat ≤ 2 ^ 64 - 9 := by
    have h := UInt64.le_iff_toNat_le.mp hrec
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    simpa [hmax] using h
  have hR8 : ((recipient + 72) + 8).toNat = (recipient + 72).toNat + 8 := by
    rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), h8n]
  have hRdisj : (recipient + 72).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + 72).toNat := by
    rcases hdisj' with h | h
    · left
      have hh := UInt64.le_iff_toNat_le.mp h
      rw [hR8, h40] at hh
      exact hh
    · right
      have hh := UInt64.le_iff_toNat_le.mp h
      rw [h96] at hh
      exact hh
  have hb72 : (target + 72).toNat + 8 ≤ 2 ^ 64 := by omega
  have hb80 : (target + 80).toNat + 8 ≤ 2 ^ 64 := by omega
  have hbR : (recipient + 72).toNat + 8 ≤ 2 ^ 64 := by omega
  have hbown : (target + 40).toNat + 32 ≤ 2 ^ 64 := by omega
  have hbown_strict : (target + 40).toNat + 32 < 2 ^ 64 := by omega
  -- owner-block disjointness facts
  have d_own_t72 : LeanSVM.Verify.spansDisjoint (target + 40) 32 (target + 72) 8 := by
    unfold LeanSVM.Verify.spansDisjoint; left; rw [h40, h72]; omega
  have d_own_t80 : LeanSVM.Verify.spansDisjoint (target + 40) 32 (target + 80) 8 := by
    unfold LeanSVM.Verify.spansDisjoint; left; rw [h40, h80]; omega
  have d_own_R : LeanSVM.Verify.spansDisjoint (target + 40) 32 (recipient + 72) 8 := by
    unfold LeanSVM.Verify.spansDisjoint
    rcases hRdisj with h | h
    · right; rw [h40]; omega
    · left; rw [h40]; omega
  have d_dl_t72 : LeanSVM.Verify.spansDisjoint (target + 80) 8 (target + 72) 8 := by
    unfold LeanSVM.Verify.spansDisjoint; right; rw [h80, h72]; omega
  have d_dl_R : LeanSVM.Verify.spansDisjoint (target + 80) 8 (recipient + 72) 8 := by
    unfold LeanSVM.Verify.spansDisjoint
    rcases hRdisj with h | h
    · right; rw [h80]; omega
    · left; rw [h80]; omega
  have d_data_t72 : LeanSVM.Verify.spansDisjoint (target + 88) 8 (target + 72) 8 := by
    unfold LeanSVM.Verify.spansDisjoint; right; rw [h88, h72]; omega
  have d_data_R : LeanSVM.Verify.spansDisjoint (target + 88) 8 (recipient + 72) 8 := by
    unfold LeanSVM.Verify.spansDisjoint
    rcases hRdisj with h | h
    · right; rw [h88]; omega
    · left; rw [h88]; omega
  have d_R_t72 : LeanSVM.Verify.spansDisjoint (recipient + 72) 8 (target + 72) 8 := by
    unfold LeanSVM.Verify.spansDisjoint
    rcases hRdisj with h | h
    · left; rw [h72]; omega
    · right; rw [h72]; omega
  -- peel the owner pubkey write
  have eo_t72 := b022_readU64_writePubkey_disjoint s4 (target + 40) (target + 72) Pubkey.zero
    hbown hb72 d_own_t72
  have eo_R := b022_readU64_writePubkey_disjoint s4 (target + 40) (recipient + 72) Pubkey.zero
    hbown hbR d_own_R
  have eo_t80 := b022_readU64_writePubkey_disjoint s4 (target + 40) (target + 80) Pubkey.zero
    hbown hb80 d_own_t80
  -- facts about s2
  have D_s2_t72 : s2.readU64 (target + 72) = 0 := by
    rw [hs2]
    rw [LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  have D_s2_R : s2.readU64 (recipient + 72) = newRec := by
    rw [hs2]
    exact SvmState.readU64_writeU64_same _ _ _
  -- facts about s4
  have D_t72 : s4.readU64 (target + 72) = 0 := by
    rcases hs4 with h | h
    · rw [h]
      rw [LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
        (by unfold LeanSVM.Verify.spansDisjoint; exact d_dl_t72)]
      exact D_s2_t72
    · rw [h]
      rw [LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
        (by unfold LeanSVM.Verify.spansDisjoint; exact d_dl_t72)]
      rw [LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
        (by unfold LeanSVM.Verify.spansDisjoint; exact d_data_t72)]
      exact D_s2_t72
  have D_t80 : s4.readU64 (target + 80) = 0 := by
    rcases hs4 with h | h
    · rw [h]; exact SvmState.readU64_writeU64_same _ _ _
    · rw [h]; exact SvmState.readU64_writeU64_same _ _ _
  have D_R : s4.readU64 (recipient + 72) = newRec := by
    rcases hs4 with h | h
    · rw [h]
      rw [LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
        (by unfold LeanSVM.Verify.spansDisjoint; exact d_dl_R)]
      exact D_s2_R
    · rw [h]
      rw [LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
        (by unfold LeanSVM.Verify.spansDisjoint; exact d_dl_R)]
      rw [LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
        (by unfold LeanSVM.Verify.spansDisjoint; exact d_data_R)]
      exact D_s2_R
  rw [hs']
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eo_t72, D_t72]
  · rw [eo_R, D_R]; exact hnew
  · rw [eo_t80, D_t80]
  · exact b022_mem_writePubkey_zero s4 (target + 40) hbown_strict

open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    rcases (Geppetto.Verify.requireWritable_ok_iff target _ s sw1).mp hw1 with ⟨hsw1, hWt⟩
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      rcases (Geppetto.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2 with ⟨hsw2, hWr⟩
      rw [hsw2] at h
      cases hpe : pubkeyEq (LeanSVM.AccountView.keyPtr target) (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hpe] at h; cases h
      | ok isSame ss =>
        rw [hpe] at h; dsimp only at h
        have hsp := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hpe
        rw [hsp.2] at h
        cases isSame
        · unfold SolanaM.require at h; simp [SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            have hspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
            rw [hadd] at h; dsimp only at h
            rw [hspec.2.2.2] at h
            rw [hspec.2.1] at h
            unfold LeanSVM.AccountView.setLamports at h
            dsimp only [LeanSVM.rawStoreU64] at h
            unfold LeanSVM.AccountView.dataLen LeanSVM.rawLoadU64 at h
            dsimp only at h
            let sum : UInt64 := s.readU64 (recipient + ABI.accLamportsOffset) +
              s.readU64 (target + ABI.accLamportsOffset)
            let s2 : SvmState := (s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
              (recipient + ABI.accLamportsOffset) sum
            by_cases hge : 8 ≤ ((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64 (recipient + ABI.accLamportsOffset) (s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset))).readU64 (target + ABI.accDataLenOffset)
            · rw [if_pos hge] at h
              simp only [SolanaM.bind, LeanSVM.rawStoreU64] at h
              dsimp only [LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr] at h
              let s4 : SvmState := (s2.writeU64 (target + ABI.accDataOffset) 0).writeU64
                (target + ABI.accDataLenOffset) 0
              have hs' : s' = LeanSVM.Verify.writePubkey s4 (target + ABI.accOwnerOffset) Pubkey.zero := by
                injection h with _ hst
                exact hst.symm
              refine b022_close_post s s2 s4 s' target recipient sum htgt ?_ ?_ rfl rfl (Or.inr rfl) hs'
              · exact hrec
              · exact hdisj
            · rw [if_neg hge] at h
              simp only [SolanaM.bind, LeanSVM.rawStoreU64] at h
              dsimp only [LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr] at h
              let s4 : SvmState := s2.writeU64 (target + ABI.accDataLenOffset) 0
              have hs' : s' = LeanSVM.Verify.writePubkey s4 (target + ABI.accOwnerOffset) Pubkey.zero := by
                injection h with _ hst
                exact hst.symm
              refine b022_close_post s s2 s4 s' target recipient sum htgt ?_ ?_ rfl rfl (Or.inl rfl) hs'
              · exact hrec
              · exact hdisj
        · unfold SolanaM.require at h; simp [SolanaM.fail] at h
