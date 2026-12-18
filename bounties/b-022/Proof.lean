import Geppetto

open LeanSVM

/-- Read over a disjoint `writeU64`, in `Nat` form. -/
private theorem rd_disjoint (st : SvmState) (a b v : UInt64)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64)
    (hd : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    (st.writeU64 a v).readU64 b = st.readU64 b := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  exact LeanSVM.Verify.readU64_writeU64_disjoint_span st a b v ha hb
    (by unfold LeanSVM.Verify.spansDisjoint; omega)

/-- Byte read over a `writeU64` outside the byte, in `Nat` form. -/
private theorem mem_outside (st : SvmState) (a x v : UInt64)
    (ha : a.toNat + 8 ≤ 2 ^ 64)
    (hx : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) :
    (st.writeU64 a v).mem x = st.mem x := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  exact LeanSVM.Verify.mem_writeU64_outside_span st a x v ha
    (by intro hIn; unfold LeanSVM.Verify.inSpan at hIn; omega)

/-- The tail of `close`: `data_len := 0`, then the four owner words `:= 0`,
    preserving the already-established lamport words. -/
private theorem close_tail (target recipient : AccountView) (s st : SvmState)
    (htNat : target.toNat ≤ 2 ^ 64 - 256)
    (hRNat : (recipient + 72).toNat ≤ 2 ^ 64 - 9)
    (hdNat : (recipient + 72).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + 72).toNat)
    (hT : st.readU64 (target + 72) = 0)
    (hR : st.readU64 (recipient + 72) =
      s.readU64 (recipient + 72) + s.readU64 (target + 72)) :
    (((((st.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64
        (target + 40 + 8) 0).writeU64 (target + 40 + 16) 0).writeU64
        (target + 40 + 24) 0).readU64 (target + 72) = 0 ∧
    (((((st.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64
        (target + 40 + 8) 0).writeU64 (target + 40 + 16) 0).writeU64
        (target + 40 + 24) 0).readU64 (recipient + 72) =
      s.readU64 (recipient + 72) + s.readU64 (target + 72) ∧
    (((((st.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64
        (target + 40 + 8) 0).writeU64 (target + 40 + 16) 0).writeU64
        (target + 40 + 24) 0).readU64 (target + 80) = 0 ∧
    ∀ k : UInt64, k < 32 →
      (((((st.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64
          (target + 40 + 8) 0).writeU64 (target + 40 + 16) 0).writeU64
          (target + 40 + 24) 0).mem (target + 40 + k) = 0 := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have h80 : (80 : UInt64).toNat = 80 := rfl
  have e40 : (target + 40).toNat = target.toNat + 40 := by
    rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), h40]
  have e48 : (target + 40 + 8).toNat = target.toNat + 48 := by
    rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), e40, h8]
  have e56 : (target + 40 + 16).toNat = target.toNat + 56 := by
    rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), e40, h16]
  have e64 : (target + 40 + 24).toNat = target.toNat + 64 := by
    rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), e40, h24]
  have e72 : (target + 72).toNat = target.toNat + 72 := by
    rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), h72]
  have e80 : (target + 80).toNat = target.toNat + 80 := by
    rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), h80]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rd_disjoint _ _ _ _ (by omega) (by omega) (by omega),
      rd_disjoint _ _ _ _ (by omega) (by omega) (by omega),
      rd_disjoint _ _ _ _ (by omega) (by omega) (by omega),
      rd_disjoint _ _ _ _ (by omega) (by omega) (by omega),
      rd_disjoint _ _ _ _ (by omega) (by omega) (by omega)]
    exact hT
  · rw [rd_disjoint _ _ _ _ (by omega) (by omega) (by omega),
      rd_disjoint _ _ _ _ (by omega) (by omega) (by omega),
      rd_disjoint _ _ _ _ (by omega) (by omega) (by omega),
      rd_disjoint _ _ _ _ (by omega) (by omega) (by omega),
      rd_disjoint _ _ _ _ (by omega) (by omega) (by omega)]
    exact hR
  · rw [rd_disjoint _ _ _ _ (by omega) (by omega) (by omega),
      rd_disjoint _ _ _ _ (by omega) (by omega) (by omega),
      rd_disjoint _ _ _ _ (by omega) (by omega) (by omega),
      rd_disjoint _ _ _ _ (by omega) (by omega) (by omega)]
    exact SvmState.readU64_writeU64_same st (target + 80) 0
  · intro k hk
    have hkNat : k.toNat < 32 := by
      have hlt := UInt64.lt_iff_toNat_lt.mp hk
      have h32 : (32 : UInt64).toNat = 32 := rfl
      omega
    have ex : (target + 40 + k).toNat = target.toNat + 40 + k.toNat := by
      rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), e40]
    by_cases hk8 : k.toNat < 8
    · rw [mem_outside _ _ _ _ (by omega) (by omega),
        mem_outside _ _ _ _ (by omega) (by omega),
        mem_outside _ _ _ _ (by omega) (by omega)]
      exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)
    by_cases hk16 : k.toNat < 16
    · rw [mem_outside _ _ _ _ (by omega) (by omega),
        mem_outside _ _ _ _ (by omega) (by omega)]
      exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)
    by_cases hk24 : k.toNat < 24
    · rw [mem_outside _ _ _ _ (by omega) (by omega)]
      exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)
    · exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)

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
  have htNat : target.toNat ≤ 2 ^ 64 - 256 := by
    have hle := UInt64.le_iff_toNat_le.mp htgt
    have hmax : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
    omega
  have hrec' : recipient + 72 ≤ 0xFFFFFFFFFFFFFFF7 := hrec
  have hRNat : (recipient + 72).toNat ≤ 2 ^ 64 - 9 := by
    have hle := UInt64.le_iff_toNat_le.mp hrec'
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have e40 : (target + 40).toNat = target.toNat + 40 := by
    rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), h40]
  have e72 : (target + 72).toNat = target.toNat + 72 := by
    rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), h72]
  have e88 : (target + 88).toNat = target.toNat + 88 := by
    rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), h88]
  have e96 : (target + 88 + 8).toNat = target.toNat + 96 := by
    rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), e88, h8]
  have eR8 : (recipient + 72 + 8).toNat = (recipient + 72).toNat + 8 := by
    rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), h8]
  have hdNat : (recipient + 72).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + 72).toNat := by
    rcases hdisj with hd | hd
    · left
      have hd' : recipient + 72 + 8 ≤ target + 40 := hd
      have hle := UInt64.le_iff_toNat_le.mp hd'
      rw [eR8, e40] at hle; exact hle
    · right
      have hd' : target + 88 + 8 ≤ recipient + 72 := hd
      have hle := UInt64.le_iff_toNat_le.mp hd'
      rw [e96] at hle; exact hle
  -- Peel the guards and the checked addition off `close`.
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target
      Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; try dsimp only at h
    have hsw1 : sw1 = s :=
      (Geppetto.Verify.requireWritable_ok_iff target _ s sw1).mp hw1 |>.1
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient
        Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; try dsimp only at h
      have hsw2 : sw2 = s :=
        (Geppetto.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2 |>.1
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target)
          (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; try dsimp only at h
        have hss : ss = s :=
          (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame |>.2
        rw [hss] at h
        cases isSame
        · unfold SolanaM.require at h; simp [SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + 72))
              (s.readU64 (target + 72)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            rw [hadd] at h; try dsimp only at h
            have hspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
            have hsadd : sadd = s := hspec.2.2.2
            have hnew : newRec = s.readU64 (recipient + 72) + s.readU64 (target + 72) :=
              hspec.2.1
            rw [hsadd] at h
            -- Step through the eight stores one bind at a time.
            have hm1 : LeanSVM.AccountView.setLamports target 0 s =
                .ok () (s.writeU64 (target + 72) 0) := rfl
            rw [hm1] at h; try dsimp only at h
            have hm2 : LeanSVM.AccountView.setLamports recipient newRec
                (s.writeU64 (target + 72) 0) =
                .ok () ((s.writeU64 (target + 72) 0).writeU64 (recipient + 72) newRec) := rfl
            rw [hm2] at h; try dsimp only at h
            have hm3 : LeanSVM.AccountView.dataLen target
                ((s.writeU64 (target + 72) 0).writeU64 (recipient + 72) newRec) =
                .ok (((s.writeU64 (target + 72) 0).writeU64
                  (recipient + 72) newRec).readU64 (target + 80))
                  ((s.writeU64 (target + 72) 0).writeU64 (recipient + 72) newRec) := rfl
            rw [hm3] at h; try dsimp only at h
            by_cases hdlen : (((s.writeU64 (target + 72) 0).writeU64
                (recipient + 72) newRec).readU64 (target + 80)) ≥ 8
            · simp only [hdlen, ↓reduceIte] at h
              have hm4 : rawStoreU64 (LeanSVM.AccountView.dataPtr target) 0
                  ((s.writeU64 (target + 72) 0).writeU64 (recipient + 72) newRec) =
                  .ok () (((s.writeU64 (target + 72) 0).writeU64
                    (recipient + 72) newRec).writeU64 (target + 88) 0) := rfl
              have h := Geppetto.Verify.bind_eq_ok hm4 h; try dsimp only at h
              -- Remaining stores: data_len, then the four owner words.
              have hm5 : rawStoreU64 (target + ABI.accDataLenOffset) 0
                  (((s.writeU64 (target + 72) 0).writeU64
                    (recipient + 72) newRec).writeU64 (target + 88) 0) =
                  .ok () ((((s.writeU64 (target + 72) 0).writeU64
                    (recipient + 72) newRec).writeU64 (target + 88) 0).writeU64
                    (target + 80) 0) := rfl
              have h := Geppetto.Verify.bind_eq_ok hm5 h; try dsimp only at h
              have hm6 : rawStoreU64 (LeanSVM.AccountView.ownerPtr target) 0
                  ((((s.writeU64 (target + 72) 0).writeU64
                    (recipient + 72) newRec).writeU64 (target + 88) 0).writeU64
                    (target + 80) 0) =
                  .ok () (((((s.writeU64 (target + 72) 0).writeU64
                    (recipient + 72) newRec).writeU64 (target + 88) 0).writeU64
                    (target + 80) 0).writeU64 (target + 40) 0) := rfl
              have h := Geppetto.Verify.bind_eq_ok hm6 h; try dsimp only at h
              have hm7 : rawStoreU64 (LeanSVM.AccountView.ownerPtr target + 8) 0
                  (((((s.writeU64 (target + 72) 0).writeU64
                    (recipient + 72) newRec).writeU64 (target + 88) 0).writeU64
                    (target + 80) 0).writeU64 (target + 40) 0) =
                  .ok () ((((((s.writeU64 (target + 72) 0).writeU64
                    (recipient + 72) newRec).writeU64 (target + 88) 0).writeU64
                    (target + 80) 0).writeU64 (target + 40) 0).writeU64
                    (target + 40 + 8) 0) := rfl
              have h := Geppetto.Verify.bind_eq_ok hm7 h; try dsimp only at h
              have hm8 : rawStoreU64 (LeanSVM.AccountView.ownerPtr target + 16) 0
                  ((((((s.writeU64 (target + 72) 0).writeU64
                    (recipient + 72) newRec).writeU64 (target + 88) 0).writeU64
                    (target + 80) 0).writeU64 (target + 40) 0).writeU64
                    (target + 40 + 8) 0) =
                  .ok () (((((((s.writeU64 (target + 72) 0).writeU64
                    (recipient + 72) newRec).writeU64 (target + 88) 0).writeU64
                    (target + 80) 0).writeU64 (target + 40) 0).writeU64
                    (target + 40 + 8) 0).writeU64 (target + 40 + 16) 0) := rfl
              have h := Geppetto.Verify.bind_eq_ok hm8 h; try dsimp only at h
              rw [show rawStoreU64 (LeanSVM.AccountView.ownerPtr target + 24) 0
                  (((((((s.writeU64 (target + 72) 0).writeU64
                    (recipient + 72) newRec).writeU64 (target + 88) 0).writeU64
                    (target + 80) 0).writeU64 (target + 40) 0).writeU64
                    (target + 40 + 8) 0).writeU64 (target + 40 + 16) 0) =
                  .ok () ((((((((s.writeU64 (target + 72) 0).writeU64
                    (recipient + 72) newRec).writeU64 (target + 88) 0).writeU64
                    (target + 80) 0).writeU64 (target + 40) 0).writeU64
                    (target + 40 + 8) 0).writeU64 (target + 40 + 16) 0).writeU64
                    (target + 40 + 24) 0) from rfl] at h
              cases h
              apply close_tail target recipient s _ htNat hRNat hdNat
              · rw [rd_disjoint _ _ _ _ (by omega) (by omega) (by omega),
                  rd_disjoint _ _ _ _ (by omega) (by omega) (by omega)]
                exact SvmState.readU64_writeU64_same s (target + 72) 0
              · rw [rd_disjoint _ _ _ _ (by omega) (by omega) (by omega),
                  SvmState.readU64_writeU64_same, hnew]
            · simp only [hdlen, ↓reduceIte] at h
              have hm4 : (pure () : SolanaM Unit)
                  ((s.writeU64 (target + 72) 0).writeU64 (recipient + 72) newRec) =
                  .ok () ((s.writeU64 (target + 72) 0).writeU64
                    (recipient + 72) newRec) := rfl
              have hm5 : rawStoreU64 (target + ABI.accDataLenOffset) 0
                  ((s.writeU64 (target + 72) 0).writeU64 (recipient + 72) newRec) =
                  .ok () (((s.writeU64 (target + 72) 0).writeU64
                    (recipient + 72) newRec).writeU64 (target + 80) 0) := rfl
              have h := Geppetto.Verify.bind_eq_ok hm5 h; try dsimp only at h
              have hm6 : rawStoreU64 (LeanSVM.AccountView.ownerPtr target) 0
                  (((s.writeU64 (target + 72) 0).writeU64
                    (recipient + 72) newRec).writeU64 (target + 80) 0) =
                  .ok () ((((s.writeU64 (target + 72) 0).writeU64
                    (recipient + 72) newRec).writeU64 (target + 80) 0).writeU64
                    (target + 40) 0) := rfl
              have h := Geppetto.Verify.bind_eq_ok hm6 h; try dsimp only at h
              have hm7 : rawStoreU64 (LeanSVM.AccountView.ownerPtr target + 8) 0
                  ((((s.writeU64 (target + 72) 0).writeU64
                    (recipient + 72) newRec).writeU64 (target + 80) 0).writeU64
                    (target + 40) 0) =
                  .ok () (((((s.writeU64 (target + 72) 0).writeU64
                    (recipient + 72) newRec).writeU64 (target + 80) 0).writeU64
                    (target + 40) 0).writeU64 (target + 40 + 8) 0) := rfl
              have h := Geppetto.Verify.bind_eq_ok hm7 h; try dsimp only at h
              have hm8 : rawStoreU64 (LeanSVM.AccountView.ownerPtr target + 16) 0
                  (((((s.writeU64 (target + 72) 0).writeU64
                    (recipient + 72) newRec).writeU64 (target + 80) 0).writeU64
                    (target + 40) 0).writeU64 (target + 40 + 8) 0) =
                  .ok () ((((((s.writeU64 (target + 72) 0).writeU64
                    (recipient + 72) newRec).writeU64 (target + 80) 0).writeU64
                    (target + 40) 0).writeU64 (target + 40 + 8) 0).writeU64
                    (target + 40 + 16) 0) := rfl
              have h := Geppetto.Verify.bind_eq_ok hm8 h; try dsimp only at h
              rw [show rawStoreU64 (LeanSVM.AccountView.ownerPtr target + 24) 0
                  ((((((s.writeU64 (target + 72) 0).writeU64
                    (recipient + 72) newRec).writeU64 (target + 80) 0).writeU64
                    (target + 40) 0).writeU64 (target + 40 + 8) 0).writeU64
                    (target + 40 + 16) 0) =
                  .ok () (((((((s.writeU64 (target + 72) 0).writeU64
                    (recipient + 72) newRec).writeU64 (target + 80) 0).writeU64
                    (target + 40) 0).writeU64 (target + 40 + 8) 0).writeU64
                    (target + 40 + 16) 0).writeU64 (target + 40 + 24) 0) from rfl] at h
              cases h
              apply close_tail target recipient s _ htNat hRNat hdNat
              · rw [rd_disjoint _ _ _ _ (by omega) (by omega) (by omega)]
                exact SvmState.readU64_writeU64_same s (target + 72) 0
              · rw [SvmState.readU64_writeU64_same, hnew]
        · unfold SolanaM.require at h; simp [SolanaM.fail] at h
