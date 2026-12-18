import Geppetto

open LeanSVM LeanSVM.Verify

namespace CloseLayout

theorem clear (s : SvmState) (a k : UInt64) (ha : a ≤ 0xFFFFFFFFFFFFFFD0) (hk : k < 32) :
    ((((s.writeU64 a 0).writeU64 (a+8) 0).writeU64 (a+16) 0).writeU64 (a+24) 0).mem (a+k) = 0 := by
  simp only [UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt] at ha hk
  change a.toNat ≤ 18446744073709551568 at ha
  change k.toNat < 32 at hk
  have a8 : (a+8).toNat = a.toNat + 8 := u64_add_toNat_noWrap (by change a.toNat + 8 < 2^64; omega)
  have a16 : (a+16).toNat = a.toNat + 16 := u64_add_toNat_noWrap (by change a.toNat + 16 < 2^64; omega)
  have a24 : (a+24).toNat = a.toNat + 24 := u64_add_toNat_noWrap (by change a.toNat + 24 < 2^64; omega)
  have ak := u64_add_toNat_noWrap (a:=a) (b:=k) (by omega)
  by_cases hi : 24 ≤ k.toNat
  · apply CPI.mem_writeU64_zero_inside <;> omega
  rw [CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by omega)]
  by_cases mid : 16 ≤ k.toNat
  · apply CPI.mem_writeU64_zero_inside <;> omega
  rw [CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by omega)]
  by_cases lo : 8 ≤ k.toNat
  · apply CPI.mem_writeU64_zero_inside <;> omega
  rw [CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by omega)]
  apply CPI.mem_writeU64_zero_inside <;> omega

end CloseLayout

set_option maxHeartbeats 2500000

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
  obtain ⟨⟨⟩,s1,w1,h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨stateEq,_⟩ := (Geppetto.Verify.requireWritable_ok_iff ..).mp w1
  subst s1
  obtain ⟨⟨⟩,s2,w2,h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨stateEq,_⟩ := (Geppetto.Verify.requireWritable_ok_iff ..).mp w2
  subst s2
  obtain ⟨same,ss,eq,h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_,stateEq⟩ := (pubkeyEq_ok_iff ..).mp eq
  subst ss
  obtain ⟨_,sr,req,h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_,stateEq⟩ := (require_ok_iff ..).mp req
  subst sr
  dsimp only [AccountView.lamports,rawLoadU64,Bind.bind,SolanaM.bind] at h
  cases hc : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
      (s.readU64 (target + ABI.accLamportsOffset)) s with
  | err _ _ => rw [hc] at h; cases h
  | ok total post =>
    rw [hc] at h
    obtain ⟨_,sum,_,hs⟩ := (checkedAdd64_ok_iff ..).mp hc
    subst post
    dsimp only [AccountView.setLamports,AccountView.dataLen,AccountView.dataPtr,
      AccountView.ownerPtr,rawStoreU64,rawLoadU64] at h
    split at h <;> cases h
    all_goals
      rw [← sum]
      simp only [ABI.accOwnerOffset,ABI.accDataLenOffset,ABI.accDataOffset,ABI.accLamportsOffset] at hdisj hrec ⊢
      generalize recipient + 72 = r at hrec hdisj ⊢
      simp only [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_ofNat] at hrec htgt hdisj
      refine ⟨?_,?_,?_,fun k hk => CloseLayout.clear _ _ k ?_ hk⟩
      all_goals
        first
        | simp (disch := (simp only [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_ofNat]; omega))
            only [SvmState.readU64_writeU64_same, SvmState.readU64_writeU64_disjoint]
        | simp only [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_ofNat]; omega
