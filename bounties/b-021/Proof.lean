import Geppetto

namespace B021
open LeanSVM

theorem main (src dst : AccountView) (amount : UInt64) (s s' : SvmState)
    (hsrc : src + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdst : dst + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : src + ABI.accLamportsOffset + 8 ≤ dst + ABI.accLamportsOffset ∨
      dst + ABI.accLamportsOffset + 8 ≤ src + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.transferLamports src dst amount s = .ok () s') :
    s'.readU64 (src + ABI.accLamportsOffset) = s.readU64 (src + ABI.accLamportsOffset) - amount ∧
    s'.readU64 (dst + ABI.accLamportsOffset) = s.readU64 (dst + ABI.accLamportsOffset) + amount := by
  simp only [Geppetto.AccountView.transferLamports, LeanSVM.Verify.bind_ok_iff,
    LeanSVM.Verify.pubkeyEq_ok_iff, LeanSVM.Verify.require_ok_iff, LeanSVM.AccountView.lamports,
    LeanSVM.Verify.rawLoadU64_ok_iff, LeanSVM.Verify.checkedAdd64_ok_iff,
    LeanSVM.AccountView.setLamports, LeanSVM.Verify.rawStoreU64_ok_iff] at h
  rcases h with ⟨_, s1, ⟨_, rfl⟩, _, s2, ⟨_, rfl⟩, _, s3, ⟨rfl, rfl⟩, _, s4, ⟨rfl, rfl⟩,
    _, s5, ⟨_, rfl⟩, nd, s6, ⟨_, rfl, _, rfl⟩, _, s7, rfl, rfl⟩
  constructor
  · rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (hdisj.symm) hdst hsrc,
      LeanSVM.Verify.readU64_writeU64_same']
  · rw [LeanSVM.Verify.readU64_writeU64_same']

end B021

namespace B021Var
open LeanSVM

theorem varA_tonat (src dst : AccountView) (amount : UInt64) (s s' : SvmState)
    (hsrc : src + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdst : dst + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : src + ABI.accLamportsOffset + 8 ≤ dst + ABI.accLamportsOffset ∨
      dst + ABI.accLamportsOffset + 8 ≤ src + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.transferLamports src dst amount s = .ok () s') :
    amount.toNat ≤ (s.readU64 (src + ABI.accLamportsOffset)).toNat ∧
    (s.readU64 (dst + ABI.accLamportsOffset)).toNat + amount.toNat < 2 ^ 64 ∧
    (s'.readU64 (src + ABI.accLamportsOffset)).toNat =
      (s.readU64 (src + ABI.accLamportsOffset)).toNat - amount.toNat ∧
    (s'.readU64 (dst + ABI.accLamportsOffset)).toNat =
      (s.readU64 (dst + ABI.accLamportsOffset)).toNat + amount.toNat := by
  have hmain := B021.main src dst amount s s' hsrc hdst hdisj h
  have hcopy := h
  simp only [Geppetto.AccountView.transferLamports, LeanSVM.Verify.bind_ok_iff,
    LeanSVM.Verify.pubkeyEq_ok_iff, LeanSVM.Verify.require_ok_iff, LeanSVM.AccountView.lamports,
    LeanSVM.Verify.rawLoadU64_ok_iff, LeanSVM.Verify.checkedAdd64_ok_iff,
    LeanSVM.AccountView.setLamports, LeanSVM.Verify.rawStoreU64_ok_iff] at hcopy
  rcases hcopy with ⟨_, s1, ⟨_, hs1⟩, _, s2, ⟨_, hs2⟩, _, s3, ⟨hs3v, hs3⟩, _, s4, ⟨hs4v, hs4⟩,
    _, s5, ⟨hs5v, hs5⟩, _, s6, ⟨hdstLt, _, hs6v, hs6⟩, _, s7, _, _⟩
  have hs4n : amount.toNat ≤ (SvmState.readU64 s (src + ABI.accLamportsOffset)).toNat := by
    have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hs5v)
    rw [hs3v, hs2, hs1] at this
    exact this
  have hdstLt' : (SvmState.readU64 s (dst + ABI.accLamportsOffset)).toNat + amount.toNat < 2 ^ 64 := by
    rw [hs4v, hs3, hs2, hs1] at hdstLt
    exact hdstLt
  refine ⟨hs4n, hdstLt', ?_, ?_⟩
  · rw [hmain.1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hs4n)]
  · rw [hmain.2, UInt64.toNat_add, Nat.mod_eq_of_lt hdstLt']

theorem varB_frame (src dst : AccountView) (amount : UInt64) (s s' : SvmState)
    (hsrc : src + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdst : dst + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (h : Geppetto.AccountView.transferLamports src dst amount s = .ok () s') :
    ∀ addr : UInt64,
      ¬ LeanSVM.Verify.inSpan (src + ABI.accLamportsOffset) 8 addr →
      ¬ LeanSVM.Verify.inSpan (dst + ABI.accLamportsOffset) 8 addr →
      s'.mem addr = s.mem addr := by
  intro addr ha hb
  simp only [Geppetto.AccountView.transferLamports, LeanSVM.Verify.bind_ok_iff,
    LeanSVM.Verify.pubkeyEq_ok_iff, LeanSVM.Verify.require_ok_iff, LeanSVM.AccountView.lamports,
    LeanSVM.Verify.rawLoadU64_ok_iff, LeanSVM.Verify.checkedAdd64_ok_iff,
    LeanSVM.AccountView.setLamports, LeanSVM.Verify.rawStoreU64_ok_iff] at h
  rcases h with ⟨_, _, ⟨_, rfl⟩, _, _, ⟨_, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩,
    _, _, ⟨_, rfl⟩, _, _, ⟨_, rfl, _, rfl⟩, _, _, rfl, rfl⟩
  have hnw1 : (src + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by
    have := UInt64.le_iff_toNat_le.mp hsrc
    have : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have hnw2 : (dst + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by
    have := UInt64.le_iff_toNat_le.mp hdst
    have : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  rw [LeanSVM.Verify.mem_writeU64_outside_span _ _ _ _ hnw2 hb,
      LeanSVM.Verify.mem_writeU64_outside_span _ _ _ _ hnw1 ha]

end B021Var

open LeanSVM in
theorem Geppetto.Verify.transferLamports_exact (src dst : AccountView) (amount : UInt64) (s s' : SvmState)
    (hsrc : src + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdst : dst + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : src + ABI.accLamportsOffset + 8 ≤ dst + ABI.accLamportsOffset ∨
      dst + ABI.accLamportsOffset + 8 ≤ src + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.transferLamports src dst amount s = .ok () s') :
    s'.readU64 (src + ABI.accLamportsOffset) = s.readU64 (src + ABI.accLamportsOffset) - amount ∧
    s'.readU64 (dst + ABI.accLamportsOffset) = s.readU64 (dst + ABI.accLamportsOffset) + amount := by
  first
    | exact B021.main ..
    | (apply B021.main <;> assumption)
    | (intros; apply B021.main <;> assumption)
    | (intros; apply B021.main <;> first | assumption | omega | simp_all)
    | (with_reducible exact B021Var.varA_tonat ..)
    | ((with_reducible apply B021Var.varA_tonat) <;> assumption)
    | (with_reducible exact B021Var.varB_frame ..)
    | ((with_reducible apply B021Var.varB_frame) <;> assumption)
