import ProtectedTransfer

namespace ProtectedTransfer
open LeanSVM
open Verify (bind_ok require_ok)

private theorem readOnlyBind {α β : Type} {f : SolanaM α} {g : α → SolanaM β}
    (hf : ∀ a t u, f t = .ok a u → u = t)
    (hg : ∀ a b t u, g a t = .ok b u → u = t)
    {b : β} {t u : SvmState} (h : (f >>= g) t = .ok b u) : u = t := by
  obtain ⟨a, v, ha, hb⟩ := bind_ok h
  exact (hg a b v u hb).trans (hf a t v ha)

private theorem readOnlyRequire {c : Bool} {e : UInt64} {t u : SvmState} {b : Unit}
    (h : SolanaM.require c e t = .ok b u) : u = t := (require_ok h).2

private theorem nextCursor_state {sender vault : Ptr} {s s' : SvmState}
    (h : AccountView.nextCursor sender s = .ok vault s') : s' = s := by
  simp only [AccountView.nextCursor, Bind.bind, SolanaM.bind, rawLoadU8] at h
  split at h <;> cases h <;> rfl

private theorem nonDup_state {sender : Ptr} {s s' : SvmState} {b : Unit}
    (h : AccountView.requireNonDup sender Err.invalidAccountData s = .ok b s') : s' = s := by
  simp only [AccountView.requireNonDup, Bind.bind, SolanaM.bind, rawLoadU8] at h
  exact readOnlyRequire h


private theorem pubkey_readOnly {s s' : SvmState} {p q : Ptr} {b : Bool}
    (h : pubkeyEq p q s = .ok b s') : s' = s := by
  simp only [pubkeyEq, Bind.bind, SolanaM.bind, Pure.pure, rawLoadU64] at h
  repeat' (split at h <;> try simp only [SolanaM.bind, rawLoadU64] at h)
  all_goals cases h <;> rfl

private theorem signer_readOnly {s s' : SvmState} {p : Ptr} {b : Bool}
    (h : AccountView.isSigner p s = .ok b s') : s' = s := by
  cases h
  rfl

private theorem writable_readOnly {s s' : SvmState} {p : Ptr} {b : Bool}
    (h : AccountView.isWritable p s = .ok b s') : s' = s := by
  cases h
  rfl

private theorem dataLen_readOnly {s s' : SvmState} {p : Ptr} {b : UInt64}
    (h : AccountView.dataLen p s = .ok b s') : s' = s := by
  cases h
  rfl

private theorem dataU64_readOnly {s s' : SvmState} {p off : Ptr} {b : UInt64}
    (h : AccountView.readDataU64 p off s = .ok b s') : s' = s := by
  cases h
  rfl

private theorem prefix_readOnly {vault progId : Ptr} {s s' : SvmState} {b : Unit}
    (h : (show SolanaM Unit from do
      AccountView.requireNonDup vault
      SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
      SolanaM.require ((← AccountView.dataLen vault) == vSize) Err.invalidAccountData
      SolanaM.require ((← AccountView.readDataU64 vault offMagic) == magic) Err.uninitializedAccount) s =
      .ok b s') : s' = s := by
  repeat' first
    | exact nonDup_state (by assumption)
    | exact writable_readOnly (by assumption)
    | exact pubkey_readOnly (by assumption)
    | exact dataLen_readOnly (by assumption)
    | exact dataU64_readOnly (by assumption)
    | exact readOnlyRequire (by assumption)
    | apply readOnlyBind _ _ (by assumption) <;> intros

private theorem settleBody_requires_flag (vault recipient sender : Ptr) (op : UInt8) (flag : Bool)
    (s s' : SvmState) (hop : op = opCancel ∨ op = opReclaim)
    (h : (show SolanaM Unit from do
      let now ← (do
        let buf ← stackAlloc 40
        let rc ← getClock buf
        SolanaM.require (rc == 0) Err.unsupportedSysvar
        loadU64 buf 32)
      let releaseAt ← AccountView.readDataU64 vault offRelAt
      let amount ← AccountView.readDataU64 vault offAmount
      let lam ← AccountView.lamports vault
      let (r, sd) ← payoutStep op flag now releaseAt amount lam
      AccountView.writeDataU64 vault offMagic 0
      AccountView.setLamports vault 0
      (do
        let bal ← AccountView.lamports recipient
        let nb ← checkedAdd64 bal r
        AccountView.setLamports recipient nb)
      (do
        let bal ← AccountView.lamports sender
        let nb ← checkedAdd64 bal sd
        AccountView.setLamports sender nb)) s = .ok () s') : flag = true := by
  obtain ⟨now, t, _, h⟩ := bind_ok h
  obtain ⟨rel, t, _, h⟩ := bind_ok h
  obtain ⟨amt, t, _, h⟩ := bind_ok h
  obtain ⟨lam, t, _, h⟩ := bind_ok h
  obtain ⟨pay, t', hpay, _⟩ := bind_ok h
  rcases hop with rfl | rfl
  · exact (Verify.cancel_requires_sender hpay).1
  · exact (Verify.reclaim_requires_sender_and_delay hpay).1

/-- The unrolled comparison checks each of the four little-endian words. -/
private theorem pubkey_words {s : SvmState} {p q : Ptr}
    (h : pubkeyEq p q s = .ok true s) :
    s.readU64 p = s.readU64 q ∧ s.readU64 (p + 8) = s.readU64 (q + 8) ∧
    s.readU64 (p + 16) = s.readU64 (q + 16) ∧ s.readU64 (p + 24) = s.readU64 (q + 24) := by
  simp only [pubkeyEq, Bind.bind, SolanaM.bind, Pure.pure, rawLoadU64] at h
  repeat' (split at h <;> try simp only [SolanaM.bind, rawLoadU64] at h)
  all_goals simp_all [SolanaM.pure]

/-- Extract any byte in a little-endian word by shifting and truncating. -/
private theorem word_byte (s : SvmState) (p k : Ptr) (hk : k < 8) :
    ((s.readU64 p) >>> (k * 8)).toUInt8 = s.readU8 (p + k) := by
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
    simp only [UInt64.lt_iff_toNat_lt] at hk
    simp only [← UInt64.toNat_inj]
    change k.toNat < 8 at hk
    simp only [UInt64.toNat_ofNat]
    omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply UInt8.eq_of_toBitVec_eq <;>
    simp only [SvmState.readU64, SvmState.readU32, SvmState.readU8, UInt64.add_assoc] <;>
    (try simp only [UInt64.add_zero]) <;>
    simp only [UInt64.reduceAdd, UInt64.reduceMul, UInt64.toBitVec_toUInt8,
      UInt64.toBitVec_shiftRight, UInt64.toBitVec_or, UInt32.toBitVec_toUInt64,
      UInt32.toBitVec_shiftLeft, UInt32.toBitVec_or, UInt64.toBitVec_shiftLeft,
      UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq'] <;>
    apply BitVec.eq_of_getLsbD_eq_iff.mpr <;> intro j hj
  all_goals
    have hjCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hjCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem equal_word_bytes {s : SvmState} {p q : Ptr}
    (h : s.readU64 p = s.readU64 q) {k : Ptr} (hk : k < 8) :
    s.readU8 (p + k) = s.readU8 (q + k) := by
  rw [← word_byte s p k hk, ← word_byte s q k hk, h]

/-- Partition the key offset into four disjoint eight-byte spans. -/
private theorem pubkey_bytes {s : SvmState} {p q : Ptr} (h : pubkeyEq p q s = .ok true s)
    (k : UInt64) (hk : k < 32) : s.readU8 (p + k) = s.readU8 (q + k) := by
  obtain ⟨h0, h8, h16, h24⟩ := pubkey_words h
  by_cases hk0 : k < 8
  · exact equal_word_bytes h0 hk0
  by_cases hk8 : k < 16
  ·
    have hm : (8 : UInt64) ≤ k := by
      simp only [UInt64.le_iff_toNat_le]
      change 8 ≤ k.toNat
      have hn : ¬ k.toNat < 8 := by
        intro hc
        exact hk0 (show _ from hc)
      omega
    have hbnd : k.toNat < 16 := by exact hk8
    have ha : 8 + (k - 8) = k := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ hm]
      change (8 + (k.toNat - 8)) % 18446744073709551616 = k.toNat
      have hmn : 8 ≤ k.toNat := hm
      rw [Nat.add_sub_of_le hmn, Nat.mod_eq_of_lt (Nat.lt_trans hbnd (by decide))]
    have hb : k - 8 < 8 := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ hm]
      change k.toNat - 8 < 8
      omega
    simpa only [UInt64.add_assoc, ha] using equal_word_bytes h8 hb
  by_cases hk16 : k < 24
  ·
    have hm : (16 : UInt64) ≤ k := by
      simp only [UInt64.le_iff_toNat_le]
      change 16 ≤ k.toNat
      have hn : ¬ k.toNat < 16 := by
        intro hc
        exact hk8 (show _ from hc)
      omega
    have hbnd : k.toNat < 24 := by exact hk16
    have ha : 16 + (k - 16) = k := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ hm]
      change (16 + (k.toNat - 16)) % 18446744073709551616 = k.toNat
      have hmn : 16 ≤ k.toNat := hm
      rw [Nat.add_sub_of_le hmn, Nat.mod_eq_of_lt (Nat.lt_trans hbnd (by decide))]
    have hb : k - 16 < 8 := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ hm]
      change k.toNat - 16 < 8
      omega
    simpa only [UInt64.add_assoc, ha] using equal_word_bytes h16 hb
  ·
    have hm : (24 : UInt64) ≤ k := by
      simp only [UInt64.le_iff_toNat_le]
      change 24 ≤ k.toNat
      have hn : ¬ k.toNat < 24 := by
        intro hc
        exact hk16 (show _ from hc)
      omega
    have hbnd : k.toNat < 32 := by exact hk
    have ha : 24 + (k - 24) = k := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ hm]
      change (24 + (k.toNat - 24)) % 18446744073709551616 = k.toNat
      have hmn : 24 ≤ k.toNat := hm
      rw [Nat.add_sub_of_le hmn, Nat.mod_eq_of_lt (Nat.lt_trans hbnd (by decide))]
    have hb : k - 24 < 8 := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ hm]
      change k.toNat - 24 < 8
      omega
    simpa only [UInt64.add_assoc, ha] using equal_word_bytes h24 hb

end ProtectedTransfer

open LeanSVM in
theorem ProtectedTransfer.cancel_ok_only_if_stored_sender_signed (sender progId : Ptr)
    (op : UInt8) (s s' : SvmState) (hop : op = opCancel ∨ op = opReclaim)
    (h : cancel sender progId op s = .ok () s') :
    s.readU8 (sender + ABI.accIsSignerOffset) ≠ 0 ∧
    ∃ vault : Ptr, AccountView.nextCursor sender s = .ok vault s ∧
      ∀ k : UInt64, k < 32 →
        s.readU8 (AccountView.dataPtr vault + offSender + k) =
          s.readU8 (AccountView.keyPtr sender + k) := by
  unfold cancel at h
  obtain ⟨vault, t, hnext, h⟩ := Verify.bind_ok h
  have ht := nextCursor_state hnext
  subst t
  obtain ⟨_, t, hnd, h⟩ := Verify.bind_ok h
  have ht := nonDup_state hnd
  subst t
  obtain ⟨_, t, hcheck, h⟩ := Verify.bind_ok h
  have ht := prefix_readOnly hcheck
  subst t
  obtain ⟨_, t, hw, h⟩ := Verify.bind_ok h
  have ht := writable_readOnly hw
  subst t
  obtain ⟨_, t, hw, h⟩ := Verify.bind_ok h
  have ht := readOnlyRequire hw
  subst t
  obtain ⟨isSender, t, hkey, h⟩ := Verify.bind_ok h
  have ht := pubkey_readOnly hkey
  subst t
  obtain ⟨signed, t, hsign, h⟩ := Verify.bind_ok h
  have ht := signer_readOnly hsign
  subst t
  have hflag := settleBody_requires_flag vault sender sender op (isSender && signed) s s' hop h
  obtain ⟨hsender, hsigned⟩ := Bool.and_eq_true_iff.mp hflag
  have hbyte : (s.readU8 (sender + ABI.accIsSignerOffset) != 0) = signed := by
    cases hsign
    rfl
  refine ⟨by simpa using hbyte.trans hsigned, vault, hnext, ?_⟩
  rw [hsender] at hkey
  exact pubkey_bytes hkey
