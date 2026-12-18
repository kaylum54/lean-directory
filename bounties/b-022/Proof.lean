import Geppetto

namespace LDB022

open LeanSVM
open LeanSVM.Verify
open LeanSVM.CPI

/-- The state `close` leaves on success, store by store. -/
def closeState (target recipient : LeanSVM.AccountView) (s : SvmState) : SvmState :=
  let lam := s.readU64 (target + ABI.accLamportsOffset)
  let recLam := s.readU64 (recipient + ABI.accLamportsOffset)
  let s2 := (s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
    (recipient + ABI.accLamportsOffset) (recLam + lam)
  let s3 := if s2.readU64 (target + ABI.accDataLenOffset) ≥ 8 then
      s2.writeU64 (LeanSVM.AccountView.dataPtr target) 0 else s2
  let s4 := s3.writeU64 (target + ABI.accDataLenOffset) 0
  let o := LeanSVM.AccountView.ownerPtr target
  (((s4.writeU64 o 0).writeU64 (o + 8) 0).writeU64 (o + 16) 0).writeU64 (o + 24) 0

theorem close_state (target recipient : LeanSVM.AccountView) (s s' : SvmState)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    (s.readU64 (recipient + ABI.accLamportsOffset)).toNat +
      (s.readU64 (target + ABI.accLamportsOffset)).toNat < UInt64.size ∧
    s' = closeState target recipient s := by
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
            have hspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
            refine ⟨hspec.1, ?_⟩
            rw [hadd] at h
            rcases hspec with ⟨-, rfl, -, rfl⟩
            simp only [LeanSVM.AccountView.setLamports, LeanSVM.AccountView.dataLen,
              LeanSVM.rawStoreU64, LeanSVM.rawLoadU64] at h
            unfold closeState
            dsimp only
            split at h
            · rename_i hge
              rw [if_pos hge]
              simp only [SolanaM.bind, LeanSVM.rawStoreU64] at h
              cases h; rfl
            · rename_i hge
              rw [if_neg hge]
              simp only [SolanaM.bind, LeanSVM.rawStoreU64] at h
              cases h; rfl
        · simp [SolanaM.require, SolanaM.fail] at h

theorem toNat_off (a k : UInt64) (h : a.toNat + k.toNat < 2 ^ 64) :
    (a + k).toNat = a.toNat + k.toNat :=
  u64_add_toNat_noWrap h

theorem strip (s : SvmState) (a b v : UInt64) (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64)
    (hd : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    (s.writeU64 a v).readU64 b = s.readU64 b :=
  readU64_writeU64_disjoint_span s a b v ha hb (by unfold spansDisjoint; simpa using hd)

/-- Every byte of four consecutive zero words reads back as 0. -/
theorem owner_bytes_zero (q : SvmState) (o x : UInt64) (ho : o.toNat + 32 < 2 ^ 64)
    (hx1 : o.toNat ≤ x.toNat) (hx2 : x.toNat < o.toNat + 32) :
    ((((q.writeU64 o 0).writeU64 (o + 8) 0).writeU64 (o + 16) 0).writeU64 (o + 24) 0).mem x = 0 := by
  have e8 : (o + 8).toNat = o.toNat + 8 := toNat_off _ 8 (by simp; omega)
  have e16 : (o + 16).toNat = o.toNat + 16 := toNat_off _ 16 (by simp; omega)
  have e24 : (o + 24).toNat = o.toNat + 24 := toNat_off _ 24 (by simp; omega)
  by_cases h3 : o.toNat + 24 ≤ x.toNat
  · exact mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)
  rw [mem_writeU64_outside_nat _ _ _ _ (by omega) (by omega)]
  by_cases h2 : o.toNat + 16 ≤ x.toNat
  · exact mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)
  rw [mem_writeU64_outside_nat _ _ _ _ (by omega) (by omega)]
  by_cases h1 : o.toNat + 8 ≤ x.toNat
  · exact mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)
  rw [mem_writeU64_outside_nat _ _ _ _ (by omega) (by omega)]
  exact mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)

end LDB022

set_option maxHeartbeats 1000000 in
open LeanSVM in
theorem LDB022.close_exact_aux (target recipient : AccountView) (s s' : SvmState)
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
  obtain ⟨-, rfl⟩ := LDB022.close_state target recipient s s' h
  have hT : target.toNat ≤ 2 ^ 64 - 256 := by
    have h0 : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
    have := UInt64.le_iff_toNat_le.mp htgt; omega
  have hR : (recipient + 72).toNat ≤ 2 ^ 64 - 9 := by
    have h0 : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    have := UInt64.le_iff_toNat_le.mp hrec; simp only [ABI.accLamportsOffset] at this; omega
  have t40 : (target + 40).toNat = target.toNat + 40 := LDB022.toNat_off _ 40 (by simp; omega)
  have t72 : (target + 72).toNat = target.toNat + 72 := LDB022.toNat_off _ 72 (by simp; omega)
  have t80 : (target + 80).toNat = target.toNat + 80 := LDB022.toNat_off _ 80 (by simp; omega)
  have t88 : (target + 88).toNat = target.toNat + 88 := LDB022.toNat_off _ 88 (by simp; omega)
  have t96 : (target + 88 + 8).toNat = target.toNat + 96 := by
    rw [LDB022.toNat_off _ 8 (by simp; omega), t88]; rfl
  have r80 : (recipient + 72 + 8).toNat = (recipient + 72).toNat + 8 :=
    LDB022.toNat_off _ 8 (by rw [show (8 : UInt64).toNat = 8 from rfl]; omega)
  have hd : (recipient + 72).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + 72).toNat := by
    simp only [ABI.accLamportsOffset, ABI.accOwnerOffset, ABI.accDataOffset] at hdisj
    rcases hdisj with h1 | h1
    · left; have := UInt64.le_iff_toNat_le.mp h1; rw [r80, t40] at this; exact this
    · right; have := UInt64.le_iff_toNat_le.mp h1; rw [t96] at this; exact this
  have o8 : (target + 40 + 8).toNat = target.toNat + 48 := by
    rw [LDB022.toNat_off _ 8 (by simp; omega), t40]; rfl
  have o16 : (target + 40 + 16).toNat = target.toNat + 56 := by
    rw [LDB022.toNat_off _ 16 (by simp; omega), t40]; rfl
  have o24 : (target + 40 + 24).toNat = target.toNat + 64 := by
    rw [LDB022.toNat_off _ 24 (by simp; omega), t40]; rfl
  simp only [LDB022.closeState, LeanSVM.AccountView.ownerPtr, LeanSVM.AccountView.dataPtr,
    ABI.accLamportsOffset, ABI.accOwnerOffset, ABI.accDataLenOffset, ABI.accDataOffset]
  refine ⟨?_, ?_, ?_, ?_⟩
  · split <;>
    · simp (disch := omega) only [LDB022.strip, LeanSVM.Verify.readU64_writeU64_same', t40, t72, t80, t88, o8, o16, o24]
  · split <;>
    · simp (disch := omega) only [LDB022.strip, LeanSVM.Verify.readU64_writeU64_same', t40, t72, t80, t88, o8, o16, o24]
  · split <;>
    · simp (disch := omega) only [LDB022.strip, LeanSVM.Verify.readU64_writeU64_same', t40, t72, t80, t88, o8, o16, o24]
  · intro k hk
    have hk' : k.toNat < 32 := by simpa using UInt64.lt_iff_toNat_lt.mp hk
    have hx : (target + 40 + k).toNat = target.toNat + 40 + k.toNat := by
      rw [LDB022.toNat_off _ k (by omega), t40]
    exact LDB022.owner_bytes_zero _ _ _ (by omega) (by omega) (by omega)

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
  exact LDB022.close_exact_aux target recipient s s' htgt hrec hdisj h
