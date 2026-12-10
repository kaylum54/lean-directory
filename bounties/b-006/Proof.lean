import ProtectedTransfer

open LeanSVM

namespace CancelProof

open ProtectedTransfer ProtectedTransfer.Verify

/-- Replica of the handler's private clock helper (same body), so the private
    helpers below can be unfolded in this file. -/
private def readUnixTime' : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← getClock buf
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  loadU64 buf 32

/-- Replica of the handler's private credit helper (same body). -/
private def credit' (acc : AccountView) (amt : UInt64) : SolanaM Unit := do
  let bal ← AccountView.lamports acc
  let nb ← checkedAdd64 bal amt
  AccountView.setLamports acc nb

/-- Replica of the handler's private vault check (same body): reads only. -/
private def checkVault' (vault : AccountView) (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup vault
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) == vSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 vault offMagic) == magic) Err.uninitializedAccount

/-- Replica of the handler's private settle step (same body). -/
private def settle' (vault toRecip toSender : AccountView) (op : UInt8) (senderOk : Bool) :
    SolanaM Unit := do
  let now ← readUnixTime'
  let releaseAt ← AccountView.readDataU64 vault offRelAt
  let amount ← AccountView.readDataU64 vault offAmount
  let lam ← AccountView.lamports vault
  let (r, s) ← payoutStep op senderOk now releaseAt amount lam
  AccountView.writeDataU64 vault offMagic 0
  AccountView.setLamports vault 0
  credit' toRecip r
  credit' toSender s

/-- Replica of `cancel` built from the replicas above. -/
private def cancel' (sender : AccountView) (progId : Ptr) (op : UInt8) : SolanaM Unit := do
  let vault ← AccountView.nextCursor sender
  AccountView.requireNonDup sender
  checkVault' vault progId
  SolanaM.require (← AccountView.isWritable sender) Err.invalidAccountData
  let isSender ← pubkeyEq (AccountView.dataPtr vault + offSender) (AccountView.keyPtr sender)
  let signed ← AccountView.isSigner sender
  settle' vault sender sender op (isSender && signed)

/-- The replica is definitionally the handler itself. -/
private theorem cancel_eq_cancel' : ProtectedTransfer.cancel = cancel' := rfl

private theorem nextCursor_state {acc : AccountView} {s s' : SvmState} {v : Ptr}
    (h : AccountView.nextCursor acc s = .ok v s') : s' = s := by
  unfold AccountView.nextCursor at h
  obtain ⟨dup, s1, h1, h2⟩ := bind_ok h
  simp only [rawLoadU8, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  by_cases hd : (s.readU8 acc == ABI.nonDupMarker) = true
  · simp only [hd, ite_true] at h2
    obtain ⟨dlen, s2, h3, h4⟩ := bind_ok h2
    simp only [rawLoadU64, SvmStep.ok.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨_, rfl⟩ := pure_ok h4
    rfl
  · simp only [hd] at h2
    obtain ⟨_, rfl⟩ := pure_ok h2
    rfl

private theorem requireNonDup_state {acc : AccountView} {s s' : SvmState} {u : Unit}
    (h : AccountView.requireNonDup acc Err.invalidAccountData s = .ok u s') : s' = s := by
  unfold AccountView.requireNonDup at h
  obtain ⟨b, s1, h1, h2⟩ := bind_ok h
  simp only [rawLoadU8, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨_, rfl⟩ := require_ok h2
  rfl

private theorem pubkeyEq_eq (p1 p2 : Ptr) (s : SvmState) :
    pubkeyEq p1 p2 s = .ok ((s.readU64 p1 == s.readU64 p2) &&
      (s.readU64 (p1 + 8) == s.readU64 (p2 + 8)) &&
      (s.readU64 (p1 + 16) == s.readU64 (p2 + 16)) &&
      (s.readU64 (p1 + 24) == s.readU64 (p2 + 24))) s := by
  by_cases h0 : s.readU64 p1 = s.readU64 p2 <;>
  by_cases h1 : s.readU64 (p1 + 8) = s.readU64 (p2 + 8) <;>
  by_cases h2 : s.readU64 (p1 + 16) = s.readU64 (p2 + 16) <;>
  by_cases h3 : s.readU64 (p1 + 24) = s.readU64 (p2 + 24) <;>
  simp [pubkeyEq, rawLoadU64, SolanaM.bind, Bind.bind, Pure.pure, SolanaM.pure, h0, h1, h2, h3]

private theorem pubkeyEq_state {p1 p2 : Ptr} {s s' : SvmState} {b : Bool}
    (h : pubkeyEq p1 p2 s = .ok b s') : s' = s := by
  rw [pubkeyEq_eq] at h
  simp only [SvmStep.ok.injEq] at h
  exact h.2.symm

private theorem pubkeyEq_ok_true {p1 p2 : Ptr} {s s' : SvmState}
    (h : pubkeyEq p1 p2 s = .ok true s') :
    s' = s ∧ s.readU64 p1 = s.readU64 p2 ∧
      s.readU64 (p1 + 8) = s.readU64 (p2 + 8) ∧
      s.readU64 (p1 + 16) = s.readU64 (p2 + 16) ∧
      s.readU64 (p1 + 24) = s.readU64 (p2 + 24) := by
  rw [pubkeyEq_eq] at h
  simp only [SvmStep.ok.injEq] at h
  obtain ⟨hb, rfl⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  exact ⟨rfl, hb.1.1.1, hb.1.1.2, hb.1.2, hb.2⟩

private theorem checkVault'_state {vault : AccountView} {progId : Ptr}
    {s s' : SvmState} {u : Unit}
    (h : checkVault' vault progId s = .ok u s') : s' = s := by
  unfold checkVault' at h
  obtain ⟨_, s1, h1, hr1⟩ := bind_ok h
  have hs1 : s1 = s := requireNonDup_state h1
  obtain ⟨w, s2, h2, hr2⟩ := bind_ok hr1
  have hw : AccountView.isWritable vault s1 =
      .ok (s1.readU8 (vault + ABI.accIsWritableOffset) != 0) s1 := rfl
  rw [hw] at h2
  simp only [SvmStep.ok.injEq] at h2
  obtain ⟨rfl, hs2'⟩ := h2
  have hs2 : s2 = s := hs2'.symm.trans hs1
  obtain ⟨_, s3, h3, hr3⟩ := bind_ok hr2
  obtain ⟨_, hs3'⟩ := require_ok h3
  have hs3 : s3 = s := hs3'.trans hs2
  obtain ⟨eq, s4, h4, hr4⟩ := bind_ok hr3
  have hs4 : s4 = s := (pubkeyEq_state h4).trans hs3
  obtain ⟨_, s5, h5, hr5⟩ := bind_ok hr4
  obtain ⟨_, hs5'⟩ := require_ok h5
  have hs5 : s5 = s := hs5'.trans hs4
  obtain ⟨dl, s6, h6, hr6⟩ := bind_ok hr5
  have hdl : AccountView.dataLen vault s5 =
      .ok (s5.readU64 (vault + ABI.accDataLenOffset)) s5 := rfl
  rw [hdl] at h6
  simp only [SvmStep.ok.injEq] at h6
  obtain ⟨rfl, hs6'⟩ := h6
  have hs6 : s6 = s := hs6'.symm.trans hs5
  obtain ⟨_, s7, h7, hr7⟩ := bind_ok hr6
  obtain ⟨_, hs7'⟩ := require_ok h7
  have hs7 : s7 = s := hs7'.trans hs6
  obtain ⟨mg, s8, h8, hr8⟩ := bind_ok hr7
  have hmg : AccountView.readDataU64 vault offMagic s7 =
      .ok (s7.readU64 (vault + (ABI.accDataOffset + offMagic))) s7 := rfl
  rw [hmg] at h8
  simp only [SvmStep.ok.injEq] at h8
  obtain ⟨rfl, hs8'⟩ := h8
  have hs8 : s8 = s := hs8'.symm.trans hs7
  obtain ⟨_, hfin⟩ := require_ok hr8
  exact hfin.trans hs8

/-- A successful settle for cancel/reclaim means `senderOk` was true, because
    both of those `payoutStep` branches require it. -/
private theorem settle'_senderOk {vault a b : AccountView} {op : UInt8} {ok : Bool}
    {s s' : SvmState} (hop : op = opCancel ∨ op = opReclaim)
    (h : settle' vault a b op ok s = .ok () s') : ok = true := by
  unfold settle' at h
  obtain ⟨now, s1, _, h⟩ := bind_ok h
  obtain ⟨rel, s2, _, h⟩ := bind_ok h
  obtain ⟨amt, s3, _, h⟩ := bind_ok h
  obtain ⟨lam, s4, _, h⟩ := bind_ok h
  obtain ⟨⟨r, sd⟩, s5, hpayout, _⟩ := bind_ok h
  obtain ⟨_, _, hc | hc | hc⟩ := payoutStep_ok hpayout
  · exact hc.2.1
  · rcases hop with rfl | rfl
    · exact absurd rfl hc.1
    · exact absurd hc.2.1 (by decide)
  · exact hc.2.2.2.1

private theorem or_shift_eq_add {b a i : Nat} (hb : b < 2 ^ i) :
    b ||| a <<< i = b + a * 2 ^ i := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hb a, Nat.shiftLeft_eq, Nat.add_comm]

private theorem word_formula (x0 x1 x2 x3 x4 x5 x6 x7 : Nat)
    (h0 : x0 < 256) (h1 : x1 < 256) (h2 : x2 < 256) (h3 : x3 < 256)
    (h4 : x4 < 256) (h5 : x5 < 256) (h6 : x6 < 256) (_h7 : x7 < 256) :
    ((x0 ||| x1 <<< 8) ||| x2 <<< 16) ||| x3 <<< 24 |||
      (((x4 ||| x5 <<< 8) ||| x6 <<< 16) ||| x7 <<< 24) <<< 32 =
    x0 + x1 * 256 + x2 * 65536 + x3 * 16777216 + x4 * 4294967296 +
      x5 * 1099511627776 + x6 * 281474976710656 + x7 * 72057594037927936 := by
  rw [or_shift_eq_add (b := x0) (a := x1) (i := 8) (by omega),
      or_shift_eq_add (b := x4) (a := x5) (i := 8) (by omega)]
  rw [or_shift_eq_add (b := x0 + x1 * 2 ^ 8) (a := x2) (i := 16) (by omega),
      or_shift_eq_add (b := x4 + x5 * 2 ^ 8) (a := x6) (i := 16) (by omega)]
  rw [or_shift_eq_add (b := x0 + x1 * 2 ^ 8 + x2 * 2 ^ 16) (a := x3) (i := 24) (by omega),
      or_shift_eq_add (b := x4 + x5 * 2 ^ 8 + x6 * 2 ^ 16) (a := x7) (i := 24) (by omega)]
  rw [or_shift_eq_add (b := x0 + x1 * 2 ^ 8 + x2 * 2 ^ 16 + x3 * 2 ^ 24)
        (a := x4 + x5 * 2 ^ 8 + x6 * 2 ^ 16 + x7 * 2 ^ 24) (i := 32) (by omega)]
  omega

/-- A little-endian word's value is the sum of its bytes at powers of 256. -/
private theorem readU64_toNat (s : SvmState) (a : Ptr) : (s.readU64 a).toNat =
    (s.mem a).toNat + (s.mem (a + 1)).toNat * 256 + (s.mem (a + 2)).toNat * 65536 +
    (s.mem (a + 3)).toNat * 16777216 + (s.mem (a + 4)).toNat * 4294967296 +
    (s.mem (a + 5)).toNat * 1099511627776 + (s.mem (a + 6)).toNat * 281474976710656 +
    (s.mem (a + 7)).toNat * 72057594037927936 := by
  unfold SvmState.readU64 SvmState.readU32
  rw [show a + 4 + 1 = a + 5 by simp [UInt64.add_assoc],
      show a + 4 + 2 = a + 6 by simp [UInt64.add_assoc],
      show a + 4 + 3 = a + 7 by simp [UInt64.add_assoc]]
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64,
    UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32]
  have h0 := (s.mem a).toNat_lt
  have h1 := (s.mem (a + 1)).toNat_lt
  have h2 := (s.mem (a + 2)).toNat_lt
  have h3 := (s.mem (a + 3)).toNat_lt
  have h4 := (s.mem (a + 4)).toNat_lt
  have h5 := (s.mem (a + 5)).toNat_lt
  have h6 := (s.mem (a + 6)).toNat_lt
  have h7 := (s.mem (a + 7)).toNat_lt
  simp only [show UInt32.toNat 8 % 32 = 8 from rfl,
    show UInt32.toNat 16 % 32 = 16 from rfl,
    show UInt32.toNat 24 % 32 = 24 from rfl,
    show UInt64.toNat 32 % 64 = 32 from rfl, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : (s.mem (a + 1)).toNat * 2 ^ 8 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (s.mem (a + 2)).toNat * 2 ^ 16 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (s.mem (a + 3)).toNat * 2 ^ 24 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (s.mem (a + 5)).toNat * 2 ^ 8 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (s.mem (a + 6)).toNat * 2 ^ 16 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (s.mem (a + 7)).toNat * 2 ^ 24 < 2 ^ 32)]
  have hhi : ((s.mem (a + 4)).toNat ||| (s.mem (a + 5)).toNat * 2 ^ 8 |||
      (s.mem (a + 6)).toNat * 2 ^ 16 ||| (s.mem (a + 7)).toNat * 2 ^ 24) < 2 ^ 32 := by
    apply Nat.or_lt_two_pow _ (by omega)
    apply Nat.or_lt_two_pow _ (by omega)
    apply Nat.or_lt_two_pow <;> omega
  rw [Nat.mod_eq_of_lt (by omega :
    ((s.mem (a + 4)).toNat ||| (s.mem (a + 5)).toNat * 2 ^ 8 |||
      (s.mem (a + 6)).toNat * 2 ^ 16 ||| (s.mem (a + 7)).toNat * 2 ^ 24) * 2 ^ 32 < 2 ^ 64)]
  simp only [← Nat.shiftLeft_eq]
  exact word_formula _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7

/-- Equal little-endian words have equal bytes: each byte is a base-256 digit
    of the word's value, recovered by `omega` from the digit-sum formula. -/
private theorem byte_eq_of_readU64_eq {s : SvmState} {a b : Ptr}
    (h : s.readU64 a = s.readU64 b) (r : UInt64) (hr : r < 8) :
    s.readU8 (a + r) = s.readU8 (b + r) := by
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by
    grind
  have hnat : (s.readU64 a).toNat = (s.readU64 b).toNat := by rw [h]
  rw [readU64_toNat, readU64_toNat] at hnat
  have := (s.mem a).toNat_lt
  have := (s.mem (a + 1)).toNat_lt
  have := (s.mem (a + 2)).toNat_lt
  have := (s.mem (a + 3)).toNat_lt
  have := (s.mem (a + 4)).toNat_lt
  have := (s.mem (a + 5)).toNat_lt
  have := (s.mem (a + 6)).toNat_lt
  have := (s.mem (a + 7)).toNat_lt
  have := (s.mem b).toNat_lt
  have := (s.mem (b + 1)).toNat_lt
  have := (s.mem (b + 2)).toNat_lt
  have := (s.mem (b + 3)).toNat_lt
  have := (s.mem (b + 4)).toNat_lt
  have := (s.mem (b + 5)).toNat_lt
  have := (s.mem (b + 6)).toNat_lt
  have := (s.mem (b + 7)).toNat_lt
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · unfold SvmState.readU8
      try rw [show a + 0 = a by simp, show b + 0 = b by simp]
      apply UInt8.toNat_inj.mp
      omega

private theorem uint64_cases_lt_32 (k : UInt64) (hk : k < 32) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by
  have hkn : k.toNat < 32 := by
    have h2 := UInt64.lt_iff_toNat_lt.mp hk
    simpa using h2
  have hnat : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 ∨ k.toNat = 8 ∨ k.toNat = 9 ∨ k.toNat = 10 ∨ k.toNat = 11 ∨ k.toNat = 12 ∨ k.toNat = 13 ∨ k.toNat = 14 ∨ k.toNat = 15 ∨ k.toNat = 16 ∨ k.toNat = 17 ∨ k.toNat = 18 ∨ k.toNat = 19 ∨ k.toNat = 20 ∨ k.toNat = 21 ∨ k.toNat = 22 ∨ k.toNat = 23 ∨ k.toNat = 24 ∨ k.toNat = 25 ∨ k.toNat = 26 ∨ k.toNat = 27 ∨ k.toNat = 28 ∨ k.toNat = 29 ∨ k.toNat = 30 ∨ k.toNat = 31 := by omega
  rcases hnat with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact Or.inl (UInt64.toNat_inj.mp (by simp [h]))
  · exact Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h])))
  · exact Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h]))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h])))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h]))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h])))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h]))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h])))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h]))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h])))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h]))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h])))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h]))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h])))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h]))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h])))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h]))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h])))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h]))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h])))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h]))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h])))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h]))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h])))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h]))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h])))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h]))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h])))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h]))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h])))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by simp [h]))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt64.toNat_inj.mp (by simp [h]))))))))))))))))))))))))))))))))

/-- Four equal words give all 32 pubkey bytes equal. -/
private theorem bytes32_eq_of_words {s : SvmState} {a b : Ptr}
    (h0 : s.readU64 a = s.readU64 b)
    (h1 : s.readU64 (a + 8) = s.readU64 (b + 8))
    (h2 : s.readU64 (a + 16) = s.readU64 (b + 16))
    (h3 : s.readU64 (a + 24) = s.readU64 (b + 24))
    (k : UInt64) (hk : k < 32) :
    s.readU8 (a + k) = s.readU8 (b + k) := by
  have hcases := uint64_cases_lt_32 k hk
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first
        | exact byte_eq_of_readU64_eq h0 0 (by decide)
        | exact byte_eq_of_readU64_eq h0 1 (by decide)
        | exact byte_eq_of_readU64_eq h0 2 (by decide)
        | exact byte_eq_of_readU64_eq h0 3 (by decide)
        | exact byte_eq_of_readU64_eq h0 4 (by decide)
        | exact byte_eq_of_readU64_eq h0 5 (by decide)
        | exact byte_eq_of_readU64_eq h0 6 (by decide)
        | exact byte_eq_of_readU64_eq h0 7 (by decide)
        | (have hb := byte_eq_of_readU64_eq h1 0 (by decide)
           rwa [show a + 8 + 0 = a + 8 by simp,
                show b + 8 + 0 = b + 8 by simp] at hb)
        | (have hb := byte_eq_of_readU64_eq h1 1 (by decide)
           rwa [show a + 8 + 1 = a + 9 by simp [UInt64.add_assoc],
                show b + 8 + 1 = b + 9 by simp [UInt64.add_assoc]] at hb)
        | (have hb := byte_eq_of_readU64_eq h1 2 (by decide)
           rwa [show a + 8 + 2 = a + 10 by simp [UInt64.add_assoc],
                show b + 8 + 2 = b + 10 by simp [UInt64.add_assoc]] at hb)
        | (have hb := byte_eq_of_readU64_eq h1 3 (by decide)
           rwa [show a + 8 + 3 = a + 11 by simp [UInt64.add_assoc],
                show b + 8 + 3 = b + 11 by simp [UInt64.add_assoc]] at hb)
        | (have hb := byte_eq_of_readU64_eq h1 4 (by decide)
           rwa [show a + 8 + 4 = a + 12 by simp [UInt64.add_assoc],
                show b + 8 + 4 = b + 12 by simp [UInt64.add_assoc]] at hb)
        | (have hb := byte_eq_of_readU64_eq h1 5 (by decide)
           rwa [show a + 8 + 5 = a + 13 by simp [UInt64.add_assoc],
                show b + 8 + 5 = b + 13 by simp [UInt64.add_assoc]] at hb)
        | (have hb := byte_eq_of_readU64_eq h1 6 (by decide)
           rwa [show a + 8 + 6 = a + 14 by simp [UInt64.add_assoc],
                show b + 8 + 6 = b + 14 by simp [UInt64.add_assoc]] at hb)
        | (have hb := byte_eq_of_readU64_eq h1 7 (by decide)
           rwa [show a + 8 + 7 = a + 15 by simp [UInt64.add_assoc],
                show b + 8 + 7 = b + 15 by simp [UInt64.add_assoc]] at hb)
        | (have hb := byte_eq_of_readU64_eq h2 0 (by decide)
           rwa [show a + 16 + 0 = a + 16 by simp,
                show b + 16 + 0 = b + 16 by simp] at hb)
        | (have hb := byte_eq_of_readU64_eq h2 1 (by decide)
           rwa [show a + 16 + 1 = a + 17 by simp [UInt64.add_assoc],
                show b + 16 + 1 = b + 17 by simp [UInt64.add_assoc]] at hb)
        | (have hb := byte_eq_of_readU64_eq h2 2 (by decide)
           rwa [show a + 16 + 2 = a + 18 by simp [UInt64.add_assoc],
                show b + 16 + 2 = b + 18 by simp [UInt64.add_assoc]] at hb)
        | (have hb := byte_eq_of_readU64_eq h2 3 (by decide)
           rwa [show a + 16 + 3 = a + 19 by simp [UInt64.add_assoc],
                show b + 16 + 3 = b + 19 by simp [UInt64.add_assoc]] at hb)
        | (have hb := byte_eq_of_readU64_eq h2 4 (by decide)
           rwa [show a + 16 + 4 = a + 20 by simp [UInt64.add_assoc],
                show b + 16 + 4 = b + 20 by simp [UInt64.add_assoc]] at hb)
        | (have hb := byte_eq_of_readU64_eq h2 5 (by decide)
           rwa [show a + 16 + 5 = a + 21 by simp [UInt64.add_assoc],
                show b + 16 + 5 = b + 21 by simp [UInt64.add_assoc]] at hb)
        | (have hb := byte_eq_of_readU64_eq h2 6 (by decide)
           rwa [show a + 16 + 6 = a + 22 by simp [UInt64.add_assoc],
                show b + 16 + 6 = b + 22 by simp [UInt64.add_assoc]] at hb)
        | (have hb := byte_eq_of_readU64_eq h2 7 (by decide)
           rwa [show a + 16 + 7 = a + 23 by simp [UInt64.add_assoc],
                show b + 16 + 7 = b + 23 by simp [UInt64.add_assoc]] at hb)
        | (have hb := byte_eq_of_readU64_eq h3 0 (by decide)
           rwa [show a + 24 + 0 = a + 24 by simp,
                show b + 24 + 0 = b + 24 by simp] at hb)
        | (have hb := byte_eq_of_readU64_eq h3 1 (by decide)
           rwa [show a + 24 + 1 = a + 25 by simp [UInt64.add_assoc],
                show b + 24 + 1 = b + 25 by simp [UInt64.add_assoc]] at hb)
        | (have hb := byte_eq_of_readU64_eq h3 2 (by decide)
           rwa [show a + 24 + 2 = a + 26 by simp [UInt64.add_assoc],
                show b + 24 + 2 = b + 26 by simp [UInt64.add_assoc]] at hb)
        | (have hb := byte_eq_of_readU64_eq h3 3 (by decide)
           rwa [show a + 24 + 3 = a + 27 by simp [UInt64.add_assoc],
                show b + 24 + 3 = b + 27 by simp [UInt64.add_assoc]] at hb)
        | (have hb := byte_eq_of_readU64_eq h3 4 (by decide)
           rwa [show a + 24 + 4 = a + 28 by simp [UInt64.add_assoc],
                show b + 24 + 4 = b + 28 by simp [UInt64.add_assoc]] at hb)
        | (have hb := byte_eq_of_readU64_eq h3 5 (by decide)
           rwa [show a + 24 + 5 = a + 29 by simp [UInt64.add_assoc],
                show b + 24 + 5 = b + 29 by simp [UInt64.add_assoc]] at hb)
        | (have hb := byte_eq_of_readU64_eq h3 6 (by decide)
           rwa [show a + 24 + 6 = a + 30 by simp [UInt64.add_assoc],
                show b + 24 + 6 = b + 30 by simp [UInt64.add_assoc]] at hb)
        | (have hb := byte_eq_of_readU64_eq h3 7 (by decide)
           rwa [show a + 24 + 7 = a + 31 by simp [UInt64.add_assoc],
                show b + 24 + 7 = b + 31 by simp [UInt64.add_assoc]] at hb)

end CancelProof

open LeanSVM in
theorem ProtectedTransfer.cancel_ok_only_if_stored_sender_signed (sender progId : Ptr)
    (op : UInt8) (s s' : SvmState) (hop : op = opCancel ∨ op = opReclaim)
    (h : cancel sender progId op s = .ok () s') :
    s.readU8 (sender + ABI.accIsSignerOffset) ≠ 0 ∧
    ∃ vault : Ptr, AccountView.nextCursor sender s = .ok vault s ∧
      ∀ k : UInt64, k < 32 →
        s.readU8 (AccountView.dataPtr vault + offSender + k) =
          s.readU8 (AccountView.keyPtr sender + k) := by
  rw [CancelProof.cancel_eq_cancel'] at h
  unfold CancelProof.cancel' at h
  obtain ⟨vault, s1, hv, hr1⟩ := ProtectedTransfer.Verify.bind_ok h
  have hs1 : s1 = s := CancelProof.nextCursor_state hv
  obtain ⟨_, s2, hnd, hr2⟩ := ProtectedTransfer.Verify.bind_ok hr1
  have hs2 : s2 = s := (CancelProof.requireNonDup_state hnd).trans hs1
  obtain ⟨_, s3, hcv, hr3⟩ := ProtectedTransfer.Verify.bind_ok hr2
  have hs3 : s3 = s := (CancelProof.checkVault'_state hcv).trans hs2
  obtain ⟨w, s4, hw, hr4⟩ := ProtectedTransfer.Verify.bind_ok hr3
  have hweq : AccountView.isWritable sender s3 =
      .ok (s3.readU8 (sender + ABI.accIsWritableOffset) != 0) s3 := rfl
  rw [hweq] at hw
  simp only [SvmStep.ok.injEq] at hw
  obtain ⟨rfl, hs4'⟩ := hw
  have hs4 : s4 = s := hs4'.symm.trans hs3
  obtain ⟨_, s5, hreq, hr5⟩ := ProtectedTransfer.Verify.bind_ok hr4
  obtain ⟨_, hs5'⟩ := ProtectedTransfer.Verify.require_ok hreq
  have hs5 : s5 = s := hs5'.trans hs4
  obtain ⟨isSender, s6, his, hr6⟩ := ProtectedTransfer.Verify.bind_ok hr5
  have hs6 : s6 = s := (CancelProof.pubkeyEq_state his).trans hs5
  obtain ⟨signed, s7, hsg, hsettle⟩ := ProtectedTransfer.Verify.bind_ok hr6
  have hsgeq : AccountView.isSigner sender s6 =
      .ok (s6.readU8 (sender + ABI.accIsSignerOffset) != 0) s6 := rfl
  rw [hsgeq] at hsg
  simp only [SvmStep.ok.injEq] at hsg
  obtain ⟨hsgb, -⟩ := hsg
  have hok : (isSender && signed) = true :=
    CancelProof.settle'_senderOk hop hsettle
  simp only [Bool.and_eq_true] at hok
  obtain ⟨rfl, rfl⟩ := hok
  rw [hs5, hs6] at his
  obtain ⟨_, h0, h1, h2, h3⟩ := CancelProof.pubkeyEq_ok_true his
  rw [hs1] at hv
  rw [hs6] at hsgb
  refine ⟨by simpa using hsgb.symm, vault, hv, fun k hk => ?_⟩
  exact CancelProof.bytes32_eq_of_words h0 h1 h2 h3 k hk
