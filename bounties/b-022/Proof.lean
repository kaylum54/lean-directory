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
  -- Numeric facts about the addresses involved (offsets: owner 40, lamports 72,
  -- data_len 80, data 88).  Everything is converted to `Nat` once, here.
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have ht : target.toNat ≤ 2 ^ 64 - 256 := by
    have h1 := UInt64.le_iff_toNat_le.mp htgt
    have hmax : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
    omega
  have hR : (recipient + 72).toNat ≤ 2 ^ 64 - 9 := by
    have hrec72 : recipient + 72 ≤ 0xFFFFFFFFFFFFFFF7 := hrec
    have h1 := UInt64.le_iff_toNat_le.mp hrec72
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have hTnat : ∀ c : UInt64, c.toNat ≤ 200 →
      (target + c).toNat = target.toNat + c.toNat := by
    intro c hc
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have e40 : (target + 40).toNat = target.toNat + 40 := by
    rw [hTnat 40 (by decide)]; rfl
  have e48 : (target + 40 + 8).toNat = target.toNat + 48 := by
    have e : target + 40 + 8 = target + 48 := by
      have h40 : (40 : UInt64) + 8 = 48 := by decide
      rw [UInt64.add_assoc, h40]
    rw [e, hTnat 48 (by decide)]; rfl
  have e56 : (target + 40 + 16).toNat = target.toNat + 56 := by
    have e : target + 40 + 16 = target + 56 := by
      have h40 : (40 : UInt64) + 16 = 56 := by decide
      rw [UInt64.add_assoc, h40]
    rw [e, hTnat 56 (by decide)]; rfl
  have e64 : (target + 40 + 24).toNat = target.toNat + 64 := by
    have e : target + 40 + 24 = target + 64 := by
      have h40 : (40 : UInt64) + 24 = 64 := by decide
      rw [UInt64.add_assoc, h40]
    rw [e, hTnat 64 (by decide)]; rfl
  have e72 : (target + 72).toNat = target.toNat + 72 := by
    rw [hTnat 72 (by decide)]; rfl
  have e80 : (target + 80).toNat = target.toNat + 80 := by
    rw [hTnat 80 (by decide)]; rfl
  have e88 : (target + 88).toNat = target.toNat + 88 := by
    rw [hTnat 88 (by decide)]; rfl
  have eLam : (target + ABI.accLamportsOffset).toNat = target.toNat + 72 := e72
  have eData : (target + ABI.accDataOffset).toNat = target.toNat + 88 := e88
  have eRec : (recipient + ABI.accLamportsOffset).toNat = (recipient + 72).toNat := rfl
  have hdisjNat : (recipient + 72).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + 72).toNat := by
    have hdisj72 : recipient + 72 + 8 ≤ target + 40 ∨
        target + 88 + 8 ≤ recipient + 72 := hdisj
    rcases hdisj72 with hd | hd
    · left
      have h1 := UInt64.le_iff_toNat_le.mp hd
      have e1 : (recipient + 72 + 8).toNat = (recipient + 72).toNat + 8 := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), h8]
      omega
    · right
      have h1 := UInt64.le_iff_toNat_le.mp hd
      have e1 : (target + 88 + 8).toNat = target.toNat + 96 := by
        have e : target + 88 + 8 = target + 96 := by
          have h88 : (88 : UInt64) + 8 = 96 := by decide
          rw [UInt64.add_assoc, h88]
        rw [e, hTnat 96 (by decide)]; rfl
      omega
  -- Read-over-write helpers, stated with `Nat` side conditions so `omega`
  -- discharges them from the facts above.
  have hread : ∀ (t : SvmState) (a b v : UInt64),
      (a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) →
      a.toNat + 8 < 2 ^ 64 → b.toNat + 8 < 2 ^ 64 →
      (t.writeU64 a v).readU64 b = t.readU64 b := by
    intro t a b v hd ha hb
    clear htgt hrec hdisj h ht hR hTnat e40 e48 e56 e64 e72 e80 e88 eLam eData eRec hdisjNat
    apply SvmState.readU64_writeU64_disjoint
    · rcases hd with hd | hd
      · left
        apply UInt64.le_iff_toNat_le.mpr
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), h8]
        omega
      · right
        apply UInt64.le_iff_toNat_le.mpr
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), h8]
        omega
    · apply UInt64.le_iff_toNat_le.mpr
      have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
      omega
    · apply UInt64.le_iff_toNat_le.mpr
      have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
      omega
  have hmem_out : ∀ (t : SvmState) (a x v : UInt64),
      a.toNat + 8 < 2 ^ 64 → (x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) →
      (t.writeU64 a v).mem x = t.mem x := by
    intro t a x v ha hx
    clear htgt hrec hdisj h ht hR hTnat e40 e48 e56 e64 e72 e80 e88 eLam eData eRec hdisjNat hread
    apply SvmState.mem_writeU64_outside
    · apply UInt64.le_iff_toNat_le.mpr
      have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
      omega
    · rcases hx with hx | hx
      · exact Or.inl (UInt64.lt_iff_toNat_lt.mpr hx)
      · right
        apply UInt64.le_iff_toNat_le.mpr
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), h8]
        omega
  have hmem_zero : ∀ (t : SvmState) (a x : UInt64),
      a.toNat + 8 < 2 ^ 64 → a.toNat ≤ x.toNat → x.toNat < a.toNat + 8 →
      (t.writeU64 a 0).mem x = 0 :=
    fun t a x ha h1 h2 => LeanSVM.CPI.mem_writeU64_zero_inside t a x ha h1 h2
  -- The final five stores of `close` (data_len, then the four owner words),
  -- applied to an arbitrary intermediate state `t`.
  have hfinal72 : ∀ t : SvmState,
      (((((t.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64
        (target + 40 + 8) 0).writeU64 (target + 40 + 16) 0).writeU64
        (target + 40 + 24) 0).readU64 (target + 72) = t.readU64 (target + 72) := by
    intro t
    clear htgt hrec hdisj h h8 hTnat e88 eLam eData eRec hmem_out hmem_zero
    rw [hread _ _ _ _ (by omega) (by omega) (by omega),
      hread _ _ _ _ (by omega) (by omega) (by omega),
      hread _ _ _ _ (by omega) (by omega) (by omega),
      hread _ _ _ _ (by omega) (by omega) (by omega),
      hread _ _ _ _ (by omega) (by omega) (by omega)]
  have hfinalR : ∀ t : SvmState,
      (((((t.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64
        (target + 40 + 8) 0).writeU64 (target + 40 + 16) 0).writeU64
        (target + 40 + 24) 0).readU64 (recipient + 72) = t.readU64 (recipient + 72) := by
    intro t
    clear htgt hrec hdisj h h8 hTnat e88 eLam eData eRec hmem_out hmem_zero hfinal72
    rw [hread _ _ _ _ (by omega) (by omega) (by omega),
      hread _ _ _ _ (by omega) (by omega) (by omega),
      hread _ _ _ _ (by omega) (by omega) (by omega),
      hread _ _ _ _ (by omega) (by omega) (by omega),
      hread _ _ _ _ (by omega) (by omega) (by omega)]
  have hfinal80 : ∀ t : SvmState,
      (((((t.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64
        (target + 40 + 8) 0).writeU64 (target + 40 + 16) 0).writeU64
        (target + 40 + 24) 0).readU64 (target + 80) = 0 := by
    intro t
    clear htgt hrec hdisj h h8 hR hTnat e72 e88 eLam eData eRec hdisjNat hmem_out hmem_zero hfinal72 hfinalR
    rw [hread _ _ _ _ (by omega) (by omega) (by omega),
      hread _ _ _ _ (by omega) (by omega) (by omega),
      hread _ _ _ _ (by omega) (by omega) (by omega),
      hread _ _ _ _ (by omega) (by omega) (by omega),
      SvmState.readU64_writeU64_same]
  have hfinalOwner : ∀ (t : SvmState) (k : UInt64), k < 32 →
      (((((t.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64
        (target + 40 + 8) 0).writeU64 (target + 40 + 16) 0).writeU64
        (target + 40 + 24) 0).mem (target + 40 + k) = 0 := by
    intro t k hk
    clear htgt hrec hdisj h h8 hR e72 e80 e88 eLam eData eRec hdisjNat hread hfinal72 hfinalR hfinal80
    have hkNat : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
    have ex : (target + 40 + k).toNat = target.toNat + 40 + k.toNat := by
      have e : target + 40 + k = target + (40 + k) := by rw [UInt64.add_assoc]
      have h40k : (40 + k).toNat = 40 + k.toNat := by
        have h40 : (40 : UInt64).toNat = 40 := rfl
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), h40]
      rw [e, hTnat (40 + k) (by omega), h40k, Nat.add_assoc]
    clear hTnat
    by_cases h1 : k.toNat < 8
    · rw [hmem_out _ _ _ _ (by omega) (by omega),
        hmem_out _ _ _ _ (by omega) (by omega),
        hmem_out _ _ _ _ (by omega) (by omega),
        hmem_zero _ _ _ (by omega) (by omega) (by omega)]
    · by_cases h2 : k.toNat < 16
      · rw [hmem_out _ _ _ _ (by omega) (by omega),
          hmem_out _ _ _ _ (by omega) (by omega),
          hmem_zero _ _ _ (by omega) (by omega) (by omega)]
      · by_cases h3 : k.toNat < 24
        · rw [hmem_out _ _ _ _ (by omega) (by omega),
            hmem_zero _ _ _ (by omega) (by omega) (by omega)]
        · rw [hmem_zero _ _ _ (by omega) (by omega) (by omega)]
  -- Peel the checks of `close`, as in `close_requires_writable_and_no_overflow`.
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target
      Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    have hsw1 : sw1 = s :=
      ((Geppetto.Verify.requireWritable_ok_iff target _ s sw1).mp hw1).1
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient
        Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      have hsw2 : sw2 = s :=
        ((Geppetto.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2).1
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target)
          (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hss : ss = s :=
          (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame |>.2
        rw [hss] at h
        cases isSame
        · unfold SolanaM.require at h; simp [SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            have hspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
            rw [hadd, hspec.2.2.2] at h
            dsimp only at h
            unfold LeanSVM.AccountView.setLamports LeanSVM.AccountView.dataLen
              LeanSVM.AccountView.dataPtr LeanSVM.AccountView.ownerPtr at h
            unfold LeanSVM.rawStoreU64 LeanSVM.rawLoadU64 at h
            dsimp only [bind, SolanaM.bind] at h
            -- `h` is now the explicit chain of stores, with the optional
            -- discriminator store guarded by the data length.
            clear hw1 hw2 hsame hadd hsw1 hsw2 hss hmem_out hmem_zero hTnat htgt hrec hdisj h8
            split at h
            · cases h
              refine ⟨?_, ?_, hfinal80 _, fun k hk => hfinalOwner _ k hk⟩
              · rw [hfinal72, hread _ _ _ _ (by omega) (by omega) (by omega),
                  hread _ _ _ _ (by omega) (by omega) (by omega),
                  SvmState.readU64_writeU64_same]
              · rw [hfinalR, hread _ _ _ _ (by omega) (by omega) (by omega),
                  SvmState.readU64_writeU64_same, hspec.2.1]
            · cases h
              refine ⟨?_, ?_, hfinal80 _, fun k hk => hfinalOwner _ k hk⟩
              · rw [hfinal72, hread _ _ _ _ (by omega) (by omega) (by omega),
                  SvmState.readU64_writeU64_same]
              · rw [hfinalR, SvmState.readU64_writeU64_same, hspec.2.1]
        · unfold SolanaM.require at h; simp [SolanaM.fail] at h
