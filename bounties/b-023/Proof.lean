import SVM.Native.System

open SVM.SBPF SVM.SBPF.Memory SVM.Native SVM.Native.System

namespace B023

theorem execTransfer_ok (mem : Mem) (s d : AcctInput) (rest : List AcctInput) (amt : Nat)
    (h0 : (execTransfer mem (s :: d :: rest) amt).r0 = 0) :
    s.isSigner = true ∧ s.isWritable = true ∧ d.isWritable = true ∧ amt ≤ s.lamports ∧
    d.lamports + amt < 2 ^ 64 ∧
    (execTransfer mem (s :: d :: rest) amt).mem =
      writeU64 (writeU64 mem s.lamportsRefAddr (s.lamports - amt)) d.lamportsRefAddr (d.lamports + amt) := by
  unfold execTransfer at h0 ⊢
  simp only at h0 ⊢
  split at h0
  · simp at h0
  rename_i hs
  split at h0
  · simp at h0
  rename_i hw
  split at h0
  · simp at h0
  rename_i ho
  split at h0
  · simp at h0
  rename_i hl
  split at h0
  · simp at h0
  rename_i hov
  have hov' : d.lamports + amt < 2 ^ 64 := by
    have := hov; change ¬ (_ ≥ 18446744073709551616) at this; omega
  rw [if_neg hs, if_neg hw, if_neg ho, if_neg hl, if_neg hov]
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hs
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hw
  exact ⟨hs, hw.1, hw.2, by omega, hov', rfl⟩

theorem readU64_lt (mem : Mem) (a : Nat) : readU64 mem a < 2 ^ 64 := by
  unfold readU64; omega

end B023

namespace B023
open SVM.SBPF SVM.SBPF.Memory SVM.Native SVM.Native.System

theorem readU64_writeU64_mod (mem : Mem) (a v : Nat) :
    readU64 (writeU64 mem a v) a = v % 2 ^ 64 := by
  show (writeU64 mem a v).read a % 256 + (writeU64 mem a v).read (a + 1) % 256 * 0x100 +
    (writeU64 mem a v).read (a + 2) % 256 * 0x10000 + (writeU64 mem a v).read (a + 3) % 256 * 0x1000000 +
    (writeU64 mem a v).read (a + 4) % 256 * 0x100000000 + (writeU64 mem a v).read (a + 5) % 256 * 0x10000000000 +
    (writeU64 mem a v).read (a + 6) % 256 * 0x1000000000000 +
    (writeU64 mem a v).read (a + 7) % 256 * 0x100000000000000 = v % 2 ^ 64
  rw [writeU64_read_at_0, writeU64_read_at_1, writeU64_read_at_2, writeU64_read_at_3,
    writeU64_read_at_4, writeU64_read_at_5, writeU64_read_at_6, writeU64_read_at_7]
  omega

/-- What a successful Transfer leaves in memory: `from`'s lamport word holds the old balance minus
    `amt` (mod 2^64, the model's `Nat` balance is unbounded), `to`'s holds the old balance plus `amt`
    (checked below 2^64), and every 8-byte word disjoint from both is unchanged. -/
theorem transfer_words (mem : Mem) (s d : AcctInput) (rest : List AcctInput) (amt : Nat)
    (h0 : (execTransfer mem (s :: d :: rest) amt).r0 = 0)
    (hsd : s.lamportsRefAddr + 8 ≤ d.lamportsRefAddr ∨ d.lamportsRefAddr + 8 ≤ s.lamportsRefAddr) :
    let m' := (execTransfer mem (s :: d :: rest) amt).mem
    amt ≤ s.lamports ∧
    readU64 m' s.lamportsRefAddr = (s.lamports - amt) % 2 ^ 64 ∧
    readU64 m' d.lamportsRefAddr = d.lamports + amt ∧
    ∀ a, (a + 8 ≤ s.lamportsRefAddr ∨ s.lamportsRefAddr + 8 ≤ a) →
      (a + 8 ≤ d.lamportsRefAddr ∨ d.lamportsRefAddr + 8 ≤ a) → readU64 m' a = readU64 mem a := by
  obtain ⟨-, -, -, hl, hov, hm⟩ := execTransfer_ok mem s d rest amt h0
  simp only [hm]
  refine ⟨hl, ?_, ?_, ?_⟩
  · rw [readU64_writeU64_disjoint _ _ _ _ (by omega), readU64_writeU64_mod]
  · rw [readU64_writeU64_mod]; omega
  · intro a ha hb
    rw [readU64_writeU64_disjoint _ _ _ _ hb, readU64_writeU64_disjoint _ _ _ _ ha]

/-- The dispatcher runs `execTransfer` on Transfer data. -/
theorem dispatch_transfer (ixData : ByteArray) (accts : List AcctInput) (mem : Mem) (amt : Nat)
    (hix : decode ixData = .transfer amt) :
    dispatch ixData accts mem = some (execTransfer mem accts amt) := by
  unfold dispatch; rw [hix]

end B023

namespace B023
open SVM.SBPF SVM.SBPF.Memory SVM.Native SVM.Native.System

theorem main (ixData : ByteArray) (src dst : AcctInput) (rest : List AcctInput)
    (mem : Mem) (nr : NativeResult) (amount : Nat)
    (hix : decode ixData = .transfer amount)
    (hdisj : src.lamportsRefAddr + 8 ≤ dst.lamportsRefAddr ∨ dst.lamportsRefAddr + 8 ≤ src.lamportsRefAddr)
    (hrun : dispatch ixData (src :: dst :: rest) mem = some nr) (hok : nr.r0 = 0) :
    amount ≤ src.lamports ∧
    readU64 nr.mem src.lamportsRefAddr = (src.lamports - amount) % 2 ^ 64 ∧
    readU64 nr.mem dst.lamportsRefAddr = dst.lamports + amount ∧
    ∀ a, (a + 8 ≤ src.lamportsRefAddr ∨ src.lamportsRefAddr + 8 ≤ a) →
      (a + 8 ≤ dst.lamportsRefAddr ∨ dst.lamportsRefAddr + 8 ≤ a) →
      readU64 nr.mem a = readU64 mem a := by
  rw [dispatch_transfer ixData _ mem amount hix] at hrun
  cases hrun
  exact transfer_words mem src dst rest amount hok hdisj

end B023

namespace B023Var
open SVM.SBPF SVM.SBPF.Memory SVM.Native SVM.Native.System

theorem varA_direct_execTransfer (mem : Mem) (src dst : AcctInput) (rest : List AcctInput)
    (amount : Nat) (hsrc : src.lamports < 2 ^ 64)
    (hdisj : src.lamportsRefAddr + 8 ≤ dst.lamportsRefAddr ∨ dst.lamportsRefAddr + 8 ≤ src.lamportsRefAddr)
    (hok : (execTransfer mem (src :: dst :: rest) amount).r0 = 0) :
    amount ≤ src.lamports ∧
    readU64 (execTransfer mem (src :: dst :: rest) amount).mem src.lamportsRefAddr = src.lamports - amount ∧
    readU64 (execTransfer mem (src :: dst :: rest) amount).mem dst.lamportsRefAddr = dst.lamports + amount ∧
    ∀ a, (a + 8 ≤ src.lamportsRefAddr ∨ src.lamportsRefAddr + 8 ≤ a) →
      (a + 8 ≤ dst.lamportsRefAddr ∨ dst.lamportsRefAddr + 8 ≤ a) →
      readU64 (execTransfer mem (src :: dst :: rest) amount).mem a = readU64 mem a := by
  have hw := B023.transfer_words mem src dst rest amount hok hdisj
  refine ⟨hw.1, ?_, hw.2.2.1, hw.2.2.2⟩
  rw [hw.2.1, Nat.mod_eq_of_lt (by omega)]

end B023Var

open SVM.SBPF SVM.SBPF.Memory SVM.Native SVM.Native.System in
theorem system_transfer_moves_exactly (ixData : ByteArray) (src dst : AcctInput) (rest : List AcctInput)
    (mem : Mem) (nr : NativeResult) (amount : Nat)
    (hix : decode ixData = .transfer amount)
    (hdisj : src.lamportsRefAddr + 8 ≤ dst.lamportsRefAddr ∨ dst.lamportsRefAddr + 8 ≤ src.lamportsRefAddr)
    (hrun : dispatch ixData (src :: dst :: rest) mem = some nr) (hok : nr.r0 = 0) :
    amount ≤ src.lamports ∧
    readU64 nr.mem src.lamportsRefAddr = (src.lamports - amount) % 2 ^ 64 ∧
    readU64 nr.mem dst.lamportsRefAddr = dst.lamports + amount ∧
    ∀ a, (a + 8 ≤ src.lamportsRefAddr ∨ src.lamportsRefAddr + 8 ≤ a) →
      (a + 8 ≤ dst.lamportsRefAddr ∨ dst.lamportsRefAddr + 8 ≤ a) →
      readU64 nr.mem a = readU64 mem a := by
  first
    | exact B023.main ..
    | (apply B023.main <;> assumption)
    | (intros; apply B023.main <;> assumption)
    | (intros; apply B023.main <;> first | assumption | omega | simp_all)
    | (with_reducible exact B023Var.varA_direct_execTransfer ..)
    | ((with_reducible apply B023Var.varA_direct_execTransfer) <;> assumption)
