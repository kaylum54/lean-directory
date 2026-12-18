import FoundraSpendQuota

open LeanSVM LeanSVM.Verify Foundra.SpendQuota

namespace QuotaPath

theorem key (p q : Ptr) (s : SvmState) :
    pubkeyEq p q s = .ok (decide (readPubkey s p = readPubkey s q)) s :=
  (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl,rfl⟩

theorem cursor (a : AccountView) (s : SvmState) :
    ∃ p, AccountView.nextCursor a s = .ok p s :=
  ⟨_, AccountView.nextCursor_exact a s⟩

theorem parsed (input auth : Ptr) (s : SvmState) (n : s.readU64 input = 2)
    (ha : AccountView.nextCursor (Input.firstAccount input) s = .ok auth s) :
    ∃ ix pid, Input.parse2 input s = .ok (Input.firstAccount input, auth, ix, pid) s := by
  obtain ⟨p,hp⟩ := cursor auth s
  simp [Input.parse2, Input.numAccounts, rawLoadU64, Bind.bind, SolanaM.bind,
    SolanaM.require, Pure.pure, SolanaM.pure, n, ha, hp, Input.skipAccounts]

set_option maxHeartbeats 1000000 in
theorem path (input auth : Ptr) (s r : SvmState)
    (ha : AccountView.nextCursor (Input.firstAccount input) s = .ok auth s)
    (ok : SolanaM.runEntry (entrypoint input) s = (0, r)) :
    s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
    ∃ x y, SolanaM.runEntry (initializeQuota (Input.firstAccount input) auth x y) s = (0,r) ∨
           SolanaM.runEntry (reserveQuota (Input.firstAccount input) auth x y) s = (0,r) := by
  by_cases n : s.readU64 input = 2
  case neg =>
    simp [SolanaM.runEntry, entrypoint, Input.numAccounts, rawLoadU64, n, Bind.bind,
      SolanaM.bind, SolanaM.require, SolanaM.fail, Err.invalidArgument] at ok
  obtain ⟨ix,pid,hp⟩ := parsed input auth s n ha
  simp only [SolanaM.runEntry, entrypoint, Input.numAccounts, rawLoadU64, n, Bind.bind,
    SolanaM.bind, SolanaM.require, SolanaM.pure, Pure.pure, hp,
    AccountView.requireNonDup, rawLoadU8, AccountView.requireWritable, AccountView.isWritable,
    AccountView.requireSigner, AccountView.isSigner, requireKeyEq, key, AccountView.dataLen,
    loadU64, beq_self_eq_true, ite_true] at ok
  by_cases h0 : (ix.len == 24) = true
  case neg =>
    rw [ite_eq_right h0] at ok
    simp [SolanaM.fail, Err.invalidInstructionData] at ok
  rw [ite_eq_left h0] at ok
  dsimp only [SolanaM.pure] at ok
  by_cases h1 : (s.readU8 (Input.firstAccount input) == ABI.nonDupMarker) = true
  case neg =>
    rw [ite_eq_right h1] at ok
    simp [SolanaM.fail, Err.invalidAccountData] at ok
  rw [ite_eq_left h1] at ok
  dsimp only [SolanaM.pure] at ok
  by_cases h2 : (s.readU8 auth == ABI.nonDupMarker) = true
  case neg =>
    rw [ite_eq_right h2] at ok
    simp [SolanaM.fail, Err.invalidAccountData] at ok
  rw [ite_eq_left h2] at ok
  dsimp only [SolanaM.pure] at ok
  by_cases h3 : (s.readU8 (Input.firstAccount input + ABI.accIsWritableOffset) != 0) = true
  case neg =>
    rw [ite_eq_right h3] at ok
    simp [SolanaM.fail, Err.invalidAccountData] at ok
  rw [ite_eq_left h3] at ok
  dsimp only [SolanaM.pure] at ok
  by_cases h4 : (s.readU8 (auth + ABI.accIsSignerOffset) != 0) = true
  case neg =>
    rw [ite_eq_right h4] at ok
    simp [SolanaM.fail, Err.missingRequiredSignature] at ok
  rw [ite_eq_left h4] at ok
  dsimp only [SolanaM.pure] at ok
  by_cases h5 : (decide (readPubkey s (Input.firstAccount input).ownerPtr = readPubkey s pid)) = true
  case neg =>
    rw [ite_eq_right h5] at ok
    simp [SolanaM.fail, Err.illegalOwner] at ok
  rw [ite_eq_left h5] at ok
  dsimp only [SolanaM.pure] at ok
  by_cases h6 : (s.readU64 (Input.firstAccount input + ABI.accDataLenOffset) == quotaSize) = true
  case neg =>
    rw [ite_eq_right h6] at ok
    simp [SolanaM.fail, Err.invalidAccountData] at ok
  rw [ite_eq_left h6] at ok
  dsimp only [SolanaM.pure] at ok
  refine ⟨bne_iff_ne.mp h4, s.readU64 (ix.ptr + 8), s.readU64 (ix.ptr + 16), ?_⟩
  by_cases one : (s.readU64 (ix.ptr + 0) == 1) = true
  · rw [ite_eq_left one] at ok
    exact Or.inl ok
  rw [ite_eq_right one] at ok
  by_cases two : (s.readU64 (ix.ptr + 0) == 2) = true
  · rw [ite_eq_left two] at ok
    exact Or.inr ok
  rw [ite_eq_right two] at ok
  simp [SolanaM.fail, Err.invalidInstructionData] at ok
end QuotaPath

namespace QuotaFrame

theorem away (base a off : UInt64) (fits : base.toNat + 72 ≤ 2^64)
    (outside : a.toNat < base.toNat ∨ base.toNat + 72 ≤ a.toNat)
    (within : off.toNat ≤ 64) (s : SvmState) (v : UInt64) :
    (s.writeU64 (base + off) v).mem a = s.mem a := by
  have eight : (8 : UInt64).toNat = 8 := rfl
  have e := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
  exact mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; omega)

theorem pureReserve (b c d e x y : UInt64) (s : SvmState) :
    (∃ z, reserve b c d e x y s = .ok z s) ∨ (∃ err, reserve b c d e x y s = .err err s) := by
  unfold reserve
  repeat' first | (left; exact ⟨_,rfl⟩) | (right; exact ⟨_,rfl⟩) | split

set_option maxHeartbeats 1400000 in
theorem keep (q auth : AccountView) (x y : UInt64) (s r : SvmState) (a : UInt64)
    (fits : q.dataPtr.toNat + 72 ≤ 2^64)
    (outside : a.toNat < q.dataPtr.toNat ∨ q.dataPtr.toNat + 72 ≤ a.toNat)
    (op : SolanaM.runEntry (initializeQuota q auth x y) s = (0,r) ∨
          SolanaM.runEntry (reserveQuota q auth x y) s = (0,r)) :
    r.readU8 a = s.readU8 a := by
  have loc (off : UInt64) := away q.dataPtr a off fits outside
  unfold AccountView.dataPtr at loc fits outside
  rcases op with init|res
  · simp only [SolanaM.runEntry, initializeQuota, AccountView.requireSigner, AccountView.isSigner,
      AccountView.readDataU64, AccountView.writeDataU64, rawLoadU8, rawLoadU64, rawStoreU64,
      Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require, pubkeyCopy,
      AccountView.dataPtr, ← UInt64.add_assoc, UInt64.add_zero] at init
    by_cases h : (s.readU8 (q + ABI.accIsSignerOffset) != 0) = true
    case neg => rw [ite_eq_right h] at init; exact congrArg (fun w => w.2.readU8 a) init.symm
    rw [ite_eq_left h] at init
    dsimp only [SolanaM.pure] at init
    by_cases z : (s.readU64 (q + ABI.accDataOffset) == 0) = true
    case neg => rw [ite_eq_right z] at init; exact congrArg (fun w => w.2.readU8 a) init.symm
    rw [ite_eq_left z] at init
    dsimp only [SolanaM.pure] at init
    by_cases b : (y != 0 && decide (y ≤ x)) = true
    case neg => rw [ite_eq_right b] at init; exact congrArg (fun w => w.2.readU8 a) init.symm
    rw [ite_eq_left b] at init
    dsimp only [SolanaM.pure] at init
    have e := congrArg Prod.snd init
    dsimp only at e
    rw [← e]
    unfold SvmState.readU8
    have baseWrite (t : SvmState) (v : UInt64) :
        (t.writeU64 (q + ABI.accDataOffset) v).mem a = t.mem a := by
      simpa using loc 0 (by decide) t v
    rw [baseWrite, loc sequenceOffset (by decide), loc reservedOffset (by decide),
      loc perRequestOffset (by decide), loc budgetOffset (by decide)]
    rw [UInt64.add_assoc (q + ABI.accDataOffset) authorityOffset 24,
      loc (authorityOffset + 24) (by decide),
      UInt64.add_assoc (q + ABI.accDataOffset) authorityOffset 16,
      loc (authorityOffset + 16) (by decide),
      UInt64.add_assoc (q + ABI.accDataOffset) authorityOffset 8,
      loc (authorityOffset + 8) (by decide), loc authorityOffset (by decide)]
  · simp only [SolanaM.runEntry, reserveQuota, AccountView.readDataU64, AccountView.writeDataU64,
      rawLoadU64, rawStoreU64, Bind.bind, SolanaM.bind, SolanaM.require, requireKeyEq,
      QuotaPath.key, AccountView.dataPtr, ← UInt64.add_assoc, UInt64.add_zero] at res
    by_cases z : (s.readU64 (q + ABI.accDataOffset) == 1) = true
    case neg => rw [ite_eq_right z] at res; exact congrArg (fun w => w.2.readU8 a) res.symm
    rw [ite_eq_left z] at res
    dsimp only [SolanaM.pure] at res
    by_cases k : decide (readPubkey s (q + ABI.accDataOffset + authorityOffset) =
        readPubkey s auth.keyPtr) = true
    case neg => rw [ite_eq_right k] at res; exact congrArg (fun w => w.2.readU8 a) res.symm
    rw [ite_eq_left k] at res
    dsimp only [SolanaM.pure] at res
    let base := q + ABI.accDataOffset
    rcases pureReserve (s.readU64 (base + budgetOffset)) (s.readU64 (base + perRequestOffset))
        (s.readU64 (base + reservedOffset)) (s.readU64 (base + sequenceOffset)) x y s with
        ⟨v,hv⟩|⟨err,he⟩
    · rw [hv] at res
      cases res
      unfold SvmState.readU8
      rw [loc sequenceOffset (by decide), loc reservedOffset (by decide)]
    · rw [he] at res
      cases res
      rfl
end QuotaFrame

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  obtain ⟨auth,ha⟩ := QuotaPath.cursor (Input.firstAccount input) state
  obtain ⟨_,x,y,op⟩ := QuotaPath.path input auth state result ha accepted
  exact QuotaFrame.keep _ _ x y _ _ addr fits outside op
