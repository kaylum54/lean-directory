import Geppetto

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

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
  dsimp only [bind, SolanaM.bind, SolanaM.pure] at h
  cases hw1 : Geppetto.AccountView.requireWritable target Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h
    dsimp only [bind, SolanaM.bind, SolanaM.pure] at h
    rcases (Geppetto.Verify.requireWritable_ok_iff target _ s sw1).mp hw1 with ⟨hsw1, -⟩
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h
      dsimp only [bind, SolanaM.bind, SolanaM.pure] at h
      rcases (Geppetto.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2 with ⟨hsw2, -⟩
      rw [hsw2] at h
      cases hsame : LeanSVM.pubkeyEq (LeanSVM.AccountView.keyPtr target) (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h
        dsimp only [bind, SolanaM.bind, SolanaM.pure] at h
        have hsp := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame
        rw [hsp.2] at h
        cases isSame
        · unfold SolanaM.require at h
          simp [SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only [bind, SolanaM.bind, SolanaM.pure] at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            rw [hadd] at h
            have hspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
            have hEq : newRec = s.readU64 (recipient + ABI.accLamportsOffset) +
                s.readU64 (target + ABI.accLamportsOffset) := hspec.2.1
            rw [hspec.2.2.2] at h
            dsimp only [bind, SolanaM.bind, SolanaM.pure] at h
            unfold LeanSVM.AccountView.setLamports LeanSVM.rawStoreU64 at h
            dsimp only [bind, SolanaM.bind, SolanaM.pure] at h
            unfold LeanSVM.AccountView.dataLen LeanSVM.rawLoadU64 at h
            dsimp only [bind, SolanaM.bind, SolanaM.pure] at h
            split at h
            · dsimp only [bind, SolanaM.bind, SolanaM.pure] at h
              cases h
              dsimp only [LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr,
                ABI.accOwnerOffset, ABI.accLamportsOffset, ABI.accDataLenOffset,
                ABI.accDataOffset] at *
              have htgtN : target.toNat + 256 ≤ 2 ^ 64 := by
                have h1 := UInt64.le_iff_toNat_le.mp htgt
                have h2 : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
                omega
              have hrecN : (recipient + 72).toNat + 9 ≤ 2 ^ 64 := by
                have h1 := UInt64.le_iff_toNat_le.mp hrec
                have h2 : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
                omega
              have n8 : (8 : UInt64).toNat = 8 := rfl
              have t40 : (target + 40).toNat = target.toNat + 40 := by
                rw [LeanSVM.Verify.u64_add_toNat_noWrap (a := target) (b := 40) (by show target.toNat + 40 < 2 ^ 64; omega),
                  show (40 : UInt64).toNat = 40 from rfl]
              have t8 : ((target + 40) + 8).toNat = target.toNat + 48 := by
                rw [LeanSVM.Verify.u64_add_toNat_noWrap (a := target + 40) (b := 8) (by show (target + 40).toNat + 8 < 2 ^ 64; omega),
                  t40, show (8 : UInt64).toNat = 8 from rfl]
              have t16 : ((target + 40) + 16).toNat = target.toNat + 56 := by
                rw [LeanSVM.Verify.u64_add_toNat_noWrap (a := target + 40) (b := 16) (by show (target + 40).toNat + 16 < 2 ^ 64; omega),
                  t40, show (16 : UInt64).toNat = 16 from rfl]
              have t24 : ((target + 40) + 24).toNat = target.toNat + 64 := by
                rw [LeanSVM.Verify.u64_add_toNat_noWrap (a := target + 40) (b := 24) (by show (target + 40).toNat + 24 < 2 ^ 64; omega),
                  t40, show (24 : UInt64).toNat = 24 from rfl]
              have t72 : (target + 72).toNat = target.toNat + 72 := by
                rw [LeanSVM.Verify.u64_add_toNat_noWrap (a := target) (b := 72) (by show target.toNat + 72 < 2 ^ 64; omega),
                  show (72 : UInt64).toNat = 72 from rfl]
              have t80 : (target + 80).toNat = target.toNat + 80 := by
                rw [LeanSVM.Verify.u64_add_toNat_noWrap (a := target) (b := 80) (by show target.toNat + 80 < 2 ^ 64; omega),
                  show (80 : UInt64).toNat = 80 from rfl]
              have t88 : (target + 88).toNat = target.toNat + 88 := by
                rw [LeanSVM.Verify.u64_add_toNat_noWrap (a := target) (b := 88) (by show target.toNat + 88 < 2 ^ 64; omega),
                  show (88 : UInt64).toNat = 88 from rfl]
              have hdjN : (recipient + 72).toNat + 8 ≤ target.toNat + 40 ∨
                  target.toNat + 96 ≤ (recipient + 72).toNat := by
                rcases hdisj with h' | h'
                · left
                  have h1 := UInt64.le_iff_toNat_le.mp h'
                  rw [LeanSVM.Verify.u64_add_toNat_noWrap (a := recipient + 72) (b := 8)
                      (by show (recipient + 72).toNat + 8 < 2 ^ 64; omega),
                    show (8 : UInt64).toNat = 8 from rfl] at h1
                  rw [LeanSVM.Verify.u64_add_toNat_noWrap (a := target) (b := 40)
                      (by show target.toNat + 40 < 2 ^ 64; omega),
                    show (40 : UInt64).toNat = 40 from rfl] at h1
                  exact h1
                · right
                  have h1 := UInt64.le_iff_toNat_le.mp h'
                  rw [LeanSVM.Verify.u64_add_toNat_noWrap (a := target + 88) (b := 8)
                      (by show (target + 88).toNat + 8 < 2 ^ 64; omega),
                    show (8 : UInt64).toNat = 8 from rfl] at h1
                  rw [t88] at h1
                  omega
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.SvmState.readU64_writeU64_same]
              · rw [LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.SvmState.readU64_writeU64_same, hEq]
              · rw [LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.SvmState.readU64_writeU64_same]
              · intro k hk
                have hk32 : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
                have xk : ((target + 40) + k).toNat = target.toNat + 40 + k.toNat := by
                  rw [LeanSVM.Verify.u64_add_toNat_noWrap (a := target + 40) (b := k) (by omega), t40]
                by_cases h1 : k.toNat < 8
                · rw [LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by omega),
                    LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by omega),
                    LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by omega),
                    LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)]
                · by_cases h2 : k.toNat < 16
                  · rw [LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by omega),
                      LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by omega),
                      LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)]
                  · by_cases h3 : k.toNat < 24
                    · rw [LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by omega),
                        LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)]
                    · rw [LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)]
            · dsimp only [bind, SolanaM.bind, SolanaM.pure] at h
              cases h
              dsimp only [LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr,
                ABI.accOwnerOffset, ABI.accLamportsOffset, ABI.accDataLenOffset,
                ABI.accDataOffset] at *
              have htgtN : target.toNat + 256 ≤ 2 ^ 64 := by
                have h1 := UInt64.le_iff_toNat_le.mp htgt
                have h2 : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
                omega
              have hrecN : (recipient + 72).toNat + 9 ≤ 2 ^ 64 := by
                have h1 := UInt64.le_iff_toNat_le.mp hrec
                have h2 : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
                omega
              have n8 : (8 : UInt64).toNat = 8 := rfl
              have t40 : (target + 40).toNat = target.toNat + 40 := by
                rw [LeanSVM.Verify.u64_add_toNat_noWrap (a := target) (b := 40) (by show target.toNat + 40 < 2 ^ 64; omega),
                  show (40 : UInt64).toNat = 40 from rfl]
              have t8 : ((target + 40) + 8).toNat = target.toNat + 48 := by
                rw [LeanSVM.Verify.u64_add_toNat_noWrap (a := target + 40) (b := 8) (by show (target + 40).toNat + 8 < 2 ^ 64; omega),
                  t40, show (8 : UInt64).toNat = 8 from rfl]
              have t16 : ((target + 40) + 16).toNat = target.toNat + 56 := by
                rw [LeanSVM.Verify.u64_add_toNat_noWrap (a := target + 40) (b := 16) (by show (target + 40).toNat + 16 < 2 ^ 64; omega),
                  t40, show (16 : UInt64).toNat = 16 from rfl]
              have t24 : ((target + 40) + 24).toNat = target.toNat + 64 := by
                rw [LeanSVM.Verify.u64_add_toNat_noWrap (a := target + 40) (b := 24) (by show (target + 40).toNat + 24 < 2 ^ 64; omega),
                  t40, show (24 : UInt64).toNat = 24 from rfl]
              have t72 : (target + 72).toNat = target.toNat + 72 := by
                rw [LeanSVM.Verify.u64_add_toNat_noWrap (a := target) (b := 72) (by show target.toNat + 72 < 2 ^ 64; omega),
                  show (72 : UInt64).toNat = 72 from rfl]
              have t80 : (target + 80).toNat = target.toNat + 80 := by
                rw [LeanSVM.Verify.u64_add_toNat_noWrap (a := target) (b := 80) (by show target.toNat + 80 < 2 ^ 64; omega),
                  show (80 : UInt64).toNat = 80 from rfl]
              have t88 : (target + 88).toNat = target.toNat + 88 := by
                rw [LeanSVM.Verify.u64_add_toNat_noWrap (a := target) (b := 88) (by show target.toNat + 88 < 2 ^ 64; omega),
                  show (88 : UInt64).toNat = 88 from rfl]
              have hdjN : (recipient + 72).toNat + 8 ≤ target.toNat + 40 ∨
                  target.toNat + 96 ≤ (recipient + 72).toNat := by
                rcases hdisj with h' | h'
                · left
                  have h1 := UInt64.le_iff_toNat_le.mp h'
                  rw [LeanSVM.Verify.u64_add_toNat_noWrap (a := recipient + 72) (b := 8)
                      (by show (recipient + 72).toNat + 8 < 2 ^ 64; omega),
                    show (8 : UInt64).toNat = 8 from rfl] at h1
                  rw [LeanSVM.Verify.u64_add_toNat_noWrap (a := target) (b := 40)
                      (by show target.toNat + 40 < 2 ^ 64; omega),
                    show (40 : UInt64).toNat = 40 from rfl] at h1
                  exact h1
                · right
                  have h1 := UInt64.le_iff_toNat_le.mp h'
                  rw [LeanSVM.Verify.u64_add_toNat_noWrap (a := target + 88) (b := 8)
                      (by show (target + 88).toNat + 8 < 2 ^ 64; omega),
                    show (8 : UInt64).toNat = 8 from rfl] at h1
                  rw [t88] at h1
                  omega
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.SvmState.readU64_writeU64_same]
              · rw [LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.SvmState.readU64_writeU64_same, hEq]
              · rw [LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.Verify.readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold LeanSVM.Verify.spansDisjoint; omega),
                  LeanSVM.SvmState.readU64_writeU64_same]
              · intro k hk
                have hk32 : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
                have xk : ((target + 40) + k).toNat = target.toNat + 40 + k.toNat := by
                  rw [LeanSVM.Verify.u64_add_toNat_noWrap (a := target + 40) (b := k) (by omega), t40]
                by_cases h1 : k.toNat < 8
                · rw [LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by omega),
                    LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by omega),
                    LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by omega),
                    LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)]
                · by_cases h2 : k.toNat < 16
                  · rw [LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by omega),
                      LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by omega),
                      LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)]
                  · by_cases h3 : k.toNat < 24
                    · rw [LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by omega),
                        LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)]
                    · rw [LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)]
        · unfold SolanaM.require at h
          simp [SolanaM.fail] at h
