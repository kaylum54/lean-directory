import Geppetto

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
  -- Arithmetic setup: all target addresses are target + (40..88), no wraparound.
  have toNat_add : ∀ (a b : UInt64), a.toNat + b.toNat < 2 ^ 64 →
      (a + b).toNat = a.toNat + b.toNat := by
    intro a b hab
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hab]
  have htNat : target.toNat ≤ 2 ^ 64 - 256 := by
    have h1 := UInt64.le_iff_toNat_le.mp htgt
    have h2 : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
    omega
  have hrecNat : (recipient + ABI.accLamportsOffset).toNat ≤ 2 ^ 64 - 9 := by
    have h1 := UInt64.le_iff_toNat_le.mp hrec
    have h2 : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have eO : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 := by
    have h40 : (ABI.accOwnerOffset).toNat = 40 := rfl
    have := toNat_add target ABI.accOwnerOffset (by omega)
    omega
  have eO8 : (target + ABI.accOwnerOffset + 8).toNat = target.toNat + 48 := by
    have := toNat_add (target + ABI.accOwnerOffset) 8 (by omega)
    omega
  have eO16 : (target + ABI.accOwnerOffset + 16).toNat = target.toNat + 56 := by
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have := toNat_add (target + ABI.accOwnerOffset) 16 (by omega)
    omega
  have eO24 : (target + ABI.accOwnerOffset + 24).toNat = target.toNat + 64 := by
    have h24 : (24 : UInt64).toNat = 24 := rfl
    have := toNat_add (target + ABI.accOwnerOffset) 24 (by omega)
    omega
  have eL : (target + ABI.accLamportsOffset).toNat = target.toNat + 72 := by
    have h72 : (ABI.accLamportsOffset).toNat = 72 := rfl
    have := toNat_add target ABI.accLamportsOffset (by omega)
    omega
  have eD : (target + ABI.accDataLenOffset).toNat = target.toNat + 80 := by
    have h80 : (ABI.accDataLenOffset).toNat = 80 := rfl
    have := toNat_add target ABI.accDataLenOffset (by omega)
    omega
  have eP : (target + ABI.accDataOffset).toNat = target.toNat + 88 := by
    have h88 : (ABI.accDataOffset).toNat = 88 := rfl
    have := toNat_add target ABI.accDataOffset (by omega)
    omega
  have hdisjNat : (recipient + ABI.accLamportsOffset).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + ABI.accLamportsOffset).toNat := by
    rcases hdisj with hd | hd
    · left
      have h1 := UInt64.le_iff_toNat_le.mp hd
      have h2 := toNat_add (recipient + ABI.accLamportsOffset) 8 (by omega)
      omega
    · right
      have h1 := UInt64.le_iff_toNat_le.mp hd
      have h2 := toNat_add (target + ABI.accDataOffset) 8 (by omega)
      omega
  -- Read-over-write for disjoint words, in Nat form.
  have read_disj : ∀ (st : SvmState) (a b v : UInt64),
      a.toNat + 8 < 2 ^ 64 → b.toNat + 8 < 2 ^ 64 →
      (a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) →
      (st.writeU64 a v).readU64 b = st.readU64 b := by
    intro st a b v ha hb hd
    apply SvmState.readU64_writeU64_disjoint
    · rcases hd with hle | hle
      · left
        apply UInt64.le_iff_toNat_le.mpr
        rw [toNat_add a 8 (by omega)]
        omega
      · right
        apply UInt64.le_iff_toNat_le.mpr
        rw [toNat_add b 8 (by omega)]
        omega
    · apply UInt64.le_iff_toNat_le.mpr
      have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
      omega
    · apply UInt64.le_iff_toNat_le.mpr
      have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
      omega
  -- Peel the guards, following close_requires_writable_and_no_overflow.
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    rcases (Geppetto.Verify.requireWritable_ok_iff target _ s sw1).mp hw1 with ⟨hsw1, -⟩
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      rcases (Geppetto.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2 with ⟨hsw2, -⟩
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target) (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hsp := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame
        rw [hsp.2] at h
        cases isSame
        · unfold SolanaM.require at h; simp [SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            rw [hadd] at h; dsimp only at h
            have hspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
            have hnew : newRec =
                s.readU64 (recipient + ABI.accLamportsOffset) +
                  s.readU64 (target + ABI.accLamportsOffset) := hspec.2.1
            rw [hspec.2.2.2] at h
            -- The two lamport stores.
            cases hst1 : LeanSVM.AccountView.setLamports target 0 s with
            | err _ _ => rw [hst1] at h; cases h
            | ok _ s1 =>
              rw [hst1] at h; dsimp only at h
              have hs1 : s1 = s.writeU64 (target + ABI.accLamportsOffset) 0 := by
                unfold LeanSVM.AccountView.setLamports LeanSVM.rawStoreU64 at hst1
                cases hst1; rfl
              cases hst2 : LeanSVM.AccountView.setLamports recipient newRec s1 with
              | err _ _ => rw [hst2] at h; cases h
              | ok _ s2 =>
                rw [hst2] at h; dsimp only at h
                have hs2 : s2 = s1.writeU64 (recipient + ABI.accLamportsOffset) newRec := by
                  unfold LeanSVM.AccountView.setLamports LeanSVM.rawStoreU64 at hst2
                  cases hst2; rfl
                have hs2L : s2.readU64 (target + ABI.accLamportsOffset) = 0 := by
                  rw [hs2, read_disj _ (recipient + ABI.accLamportsOffset)
                    (target + ABI.accLamportsOffset) _ (by omega) (by omega) (by omega), hs1]
                  exact SvmState.readU64_writeU64_same _ _ _
                have hs2A : s2.readU64 (recipient + ABI.accLamportsOffset) = newRec := by
                  rw [hs2]
                  exact SvmState.readU64_writeU64_same _ _ _
                -- Read data_len (state unchanged).
                cases hdlen : LeanSVM.AccountView.dataLen target s2 with
                | err _ _ => rw [hdlen] at h; cases h
                | ok dlen s2' =>
                  rw [hdlen] at h; dsimp only at h
                  have hs2' : s2' = s2 := by
                    unfold LeanSVM.AccountView.dataLen LeanSVM.rawLoadU64 at hdlen
                    cases hdlen; rfl
                  rw [hs2'] at h
                  -- Remaining stores, factored over the post-discriminator state s3.
                  have finish : ∀ s3 : SvmState,
                      s3.readU64 (target + ABI.accLamportsOffset) = 0 →
                      s3.readU64 (recipient + ABI.accLamportsOffset) = newRec →
                      (SolanaM.bind (LeanSVM.rawStoreU64 (target + ABI.accDataLenOffset) 0) (fun _ =>
                        SolanaM.bind (LeanSVM.rawStoreU64 (LeanSVM.AccountView.ownerPtr target) 0) (fun _ =>
                        SolanaM.bind (LeanSVM.rawStoreU64 (LeanSVM.AccountView.ownerPtr target + 8) 0) (fun _ =>
                        SolanaM.bind (LeanSVM.rawStoreU64 (LeanSVM.AccountView.ownerPtr target + 16) 0) (fun _ =>
                          LeanSVM.rawStoreU64 (LeanSVM.AccountView.ownerPtr target + 24) 0))))) s3 =
                        .ok () s' →
                      s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
                      s'.readU64 (recipient + ABI.accLamportsOffset) =
                        s.readU64 (recipient + ABI.accLamportsOffset) +
                          s.readU64 (target + ABI.accLamportsOffset) ∧
                      s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
                      ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
                    intro s3 hs3L hs3A h
                    dsimp only [SolanaM.bind] at h
                    -- data_len store, then the four owner stores.
                    cases hst4 : LeanSVM.rawStoreU64 (target + ABI.accDataLenOffset) 0 s3 with
                    | err _ _ => rw [hst4] at h; cases h
                    | ok _ s4 =>
                      rw [hst4] at h; dsimp only at h
                      have hs4 : s4 = s3.writeU64 (target + ABI.accDataLenOffset) 0 := by
                        unfold LeanSVM.rawStoreU64 at hst4
                        cases hst4; rfl
                      cases hst5 : LeanSVM.rawStoreU64 (LeanSVM.AccountView.ownerPtr target) 0 s4 with
                      | err _ _ => rw [hst5] at h; cases h
                      | ok _ s5 =>
                        rw [hst5] at h; dsimp only at h
                        have hs5 : s5 = s4.writeU64 (target + ABI.accOwnerOffset) 0 := by
                          unfold LeanSVM.AccountView.ownerPtr LeanSVM.rawStoreU64 at hst5
                          cases hst5; rfl
                        cases hst6 : LeanSVM.rawStoreU64 (LeanSVM.AccountView.ownerPtr target + 8) 0 s5 with
                        | err _ _ => rw [hst6] at h; cases h
                        | ok _ s6 =>
                          rw [hst6] at h; dsimp only at h
                          have hs6 : s6 = s5.writeU64 (target + ABI.accOwnerOffset + 8) 0 := by
                            unfold LeanSVM.AccountView.ownerPtr LeanSVM.rawStoreU64 at hst6
                            cases hst6; rfl
                          cases hst7 : LeanSVM.rawStoreU64 (LeanSVM.AccountView.ownerPtr target + 16) 0 s6 with
                          | err _ _ => rw [hst7] at h; cases h
                          | ok _ s7 =>
                            rw [hst7] at h; dsimp only at h
                            have hs7 : s7 = s6.writeU64 (target + ABI.accOwnerOffset + 16) 0 := by
                              unfold LeanSVM.AccountView.ownerPtr LeanSVM.rawStoreU64 at hst7
                              cases hst7; rfl
                            cases hst8 : LeanSVM.rawStoreU64 (LeanSVM.AccountView.ownerPtr target + 24) 0 s7 with
                            | err _ _ => rw [hst8] at h; cases h
                            | ok _ s8 =>
                              rw [hst8] at h; try dsimp only at h
                              have hs8 : s8 = s7.writeU64 (target + ABI.accOwnerOffset + 24) 0 := by
                                unfold LeanSVM.AccountView.ownerPtr LeanSVM.rawStoreU64 at hst8
                                cases hst8; rfl
                              have hs' : s' = s8 := by cases h; rfl
                              rw [hs', hs8, hs7, hs6, hs5, hs4]
                              refine ⟨?_, ?_, ?_, ?_⟩
                              · -- target lamports: peel owner + data_len writes.
                                rw [read_disj _ (target + ABI.accOwnerOffset + 24)
                                    (target + ABI.accLamportsOffset) _ (by omega) (by omega) (by omega),
                                  read_disj _ (target + ABI.accOwnerOffset + 16)
                                    (target + ABI.accLamportsOffset) _ (by omega) (by omega) (by omega),
                                  read_disj _ (target + ABI.accOwnerOffset + 8)
                                    (target + ABI.accLamportsOffset) _ (by omega) (by omega) (by omega),
                                  read_disj _ (target + ABI.accOwnerOffset)
                                    (target + ABI.accLamportsOffset) _ (by omega) (by omega) (by omega),
                                  read_disj _ (target + ABI.accDataLenOffset)
                                    (target + ABI.accLamportsOffset) _ (by omega) (by omega) (by omega)]
                                exact hs3L
                              · -- recipient lamports: peel target-region writes.
                                rw [read_disj _ (target + ABI.accOwnerOffset + 24)
                                    (recipient + ABI.accLamportsOffset) _ (by omega) (by omega) (by omega),
                                  read_disj _ (target + ABI.accOwnerOffset + 16)
                                    (recipient + ABI.accLamportsOffset) _ (by omega) (by omega) (by omega),
                                  read_disj _ (target + ABI.accOwnerOffset + 8)
                                    (recipient + ABI.accLamportsOffset) _ (by omega) (by omega) (by omega),
                                  read_disj _ (target + ABI.accOwnerOffset)
                                    (recipient + ABI.accLamportsOffset) _ (by omega) (by omega) (by omega),
                                  read_disj _ (target + ABI.accDataLenOffset)
                                    (recipient + ABI.accLamportsOffset) _ (by omega) (by omega) (by omega)]
                                rw [hs3A, hnew]
                              · -- data_len: peel owner writes, then same-address.
                                rw [read_disj _ (target + ABI.accOwnerOffset + 24)
                                    (target + ABI.accDataLenOffset) _ (by omega) (by omega) (by omega),
                                  read_disj _ (target + ABI.accOwnerOffset + 16)
                                    (target + ABI.accDataLenOffset) _ (by omega) (by omega) (by omega),
                                  read_disj _ (target + ABI.accOwnerOffset + 8)
                                    (target + ABI.accDataLenOffset) _ (by omega) (by omega) (by omega),
                                  read_disj _ (target + ABI.accOwnerOffset)
                                    (target + ABI.accDataLenOffset) _ (by omega) (by omega) (by omega)]
                                exact SvmState.readU64_writeU64_same _ _ _
                              · -- owner bytes.
                                intro k hk
                                have hkNat : k.toNat < 32 := by
                                  have h1 := UInt64.lt_iff_toNat_lt.mp hk
                                  have h32 : (32 : UInt64).toNat = 32 := rfl
                                  omega
                                have ex : (target + ABI.accOwnerOffset + k).toNat =
                                    target.toNat + 40 + k.toNat := by
                                  have := toNat_add (target + ABI.accOwnerOffset) k (by omega)
                                  omega
                                by_cases hk24 : 24 ≤ k.toNat
                                · exact LeanSVM.CPI.mem_writeU64_zero_inside _
                                    (target + ABI.accOwnerOffset + 24)
                                    (target + ABI.accOwnerOffset + k)
                                    (by omega) (by omega) (by omega)
                                · by_cases hk16 : 16 ≤ k.toNat
                                  · rw [LeanSVM.CPI.mem_writeU64_outside_nat _
                                      (target + ABI.accOwnerOffset + 24)
                                      (target + ABI.accOwnerOffset + k) _
                                      (by omega) (by omega)]
                                    exact LeanSVM.CPI.mem_writeU64_zero_inside _
                                      (target + ABI.accOwnerOffset + 16)
                                      (target + ABI.accOwnerOffset + k)
                                      (by omega) (by omega) (by omega)
                                  · by_cases hk8 : 8 ≤ k.toNat
                                    · rw [LeanSVM.CPI.mem_writeU64_outside_nat _
                                        (target + ABI.accOwnerOffset + 24)
                                        (target + ABI.accOwnerOffset + k) _
                                        (by omega) (by omega),
                                        LeanSVM.CPI.mem_writeU64_outside_nat _
                                        (target + ABI.accOwnerOffset + 16)
                                        (target + ABI.accOwnerOffset + k) _
                                        (by omega) (by omega)]
                                      exact LeanSVM.CPI.mem_writeU64_zero_inside _
                                        (target + ABI.accOwnerOffset + 8)
                                        (target + ABI.accOwnerOffset + k)
                                        (by omega) (by omega) (by omega)
                                    · rw [LeanSVM.CPI.mem_writeU64_outside_nat _
                                        (target + ABI.accOwnerOffset + 24)
                                        (target + ABI.accOwnerOffset + k) _
                                        (by omega) (by omega),
                                        LeanSVM.CPI.mem_writeU64_outside_nat _
                                        (target + ABI.accOwnerOffset + 16)
                                        (target + ABI.accOwnerOffset + k) _
                                        (by omega) (by omega),
                                        LeanSVM.CPI.mem_writeU64_outside_nat _
                                        (target + ABI.accOwnerOffset + 8)
                                        (target + ABI.accOwnerOffset + k) _
                                        (by omega) (by omega)]
                                      exact LeanSVM.CPI.mem_writeU64_zero_inside _
                                        (target + ABI.accOwnerOffset)
                                        (target + ABI.accOwnerOffset + k)
                                        (by omega) (by omega) (by omega)
                  by_cases hc : dlen ≥ 8
                  · simp only [hc, ↓reduceIte] at h
                    dsimp only [SolanaM.bind] at h
                    cases hdisc : LeanSVM.rawStoreU64 (LeanSVM.AccountView.dataPtr target) 0 s2 with
                    | err _ _ => rw [hdisc] at h; cases h
                    | ok _ s3 =>
                      rw [hdisc] at h; dsimp only at h
                      have hs3 : s3 = s2.writeU64 (target + ABI.accDataOffset) 0 := by
                        unfold LeanSVM.AccountView.dataPtr LeanSVM.rawStoreU64 at hdisc
                        cases hdisc; rfl
                      apply finish s3 _ _ h
                      · rw [hs3, read_disj _ (target + ABI.accDataOffset)
                          (target + ABI.accLamportsOffset) _ (by omega) (by omega) (by omega)]
                        exact hs2L
                      · rw [hs3, read_disj _ (target + ABI.accDataOffset)
                          (recipient + ABI.accLamportsOffset) _ (by omega) (by omega) (by omega)]
                        exact hs2A
                  · simp only [hc, ↓reduceIte] at h
                    exact finish s2 hs2L hs2A h
        · unfold SolanaM.require at h; simp [SolanaM.fail] at h
