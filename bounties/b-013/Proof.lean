import FoundraSpendQuota

open LeanSVM LeanSVM.Verify Foundra.SpendQuota

private theorem keyEval (p q : Ptr) (code : UInt64) (s : SvmState) :
    requireKeyEq p q code s =
      if readPubkey s p = readPubkey s q then .ok () s else .err code s := by
  have eqCheck := (pubkeyEq_ok_iff p q
    (decide (readPubkey s p = readPubkey s q)) s s).mpr ⟨rfl, rfl⟩
  by_cases eq : readPubkey s p = readPubkey s q <;>
    simp [requireKeyEq, Bind.bind, SolanaM.bind, eqCheck, eq,
      SolanaM.require, SolanaM.pure, SolanaM.fail]

private theorem fieldFrame (s : SvmState) (base off v addr : UInt64)
    (fits : base.toNat + 72 ≤ 2 ^ 64) (offsetFits : off.toNat + 8 ≤ 72)
    (outside : addr.toNat < base.toNat ∨ base.toNat + 72 ≤ addr.toNat) :
    (s.writeU64 (base + off) v).readU8 addr = s.readU8 addr := by
  have atOffset : (base + off).toNat = base.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  change (s.writeU64 (base + off) v).mem addr = s.mem addr
  refine mem_writeU64_outside_span _ _ _ _ (by rw [atOffset]; omega) ?_
  unfold inSpan
  rw [atOffset]
  change ¬ (base.toNat + off.toNat ≤ addr.toNat ∧ addr.toNat < base.toNat + off.toNat + 8)
  omega

set_option maxHeartbeats 400000 in
private theorem initFrame (quota authority : AccountView) (budget cap : UInt64)
    (s result : SvmState) (addr : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (outside : addr.toNat < (AccountView.dataPtr quota).toNat ∨
      (AccountView.dataPtr quota).toNat + 72 ≤ addr.toNat)
    (accepted : SolanaM.runEntry (initializeQuota quota authority budget cap) s = (0, result)) :
    result.readU8 addr = s.readU8 addr := by
  have field (t : SvmState) (off v : UInt64) (ho : off.toNat + 8 ≤ 72) :=
    fieldFrame t (AccountView.dataPtr quota) off v addr fits ho outside
  have signed : s.readU8 (quota + ABI.accIsSignerOffset) ≠ 0 := by
    intro h
    simp [SolanaM.runEntry, initializeQuota, AccountView.requireSigner, AccountView.isSigner,
      rawLoadU8, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail,
      h, Err.missingRequiredSignature] at accepted
  by_cases fresh : s.readU64 (quota + ABI.accDataOffset) = 0
  · by_cases valid : (cap != 0 && cap <= budget) = true
    · let dst := AccountView.dataPtr quota + authorityOffset
      have dstNat : dst.toNat = (AccountView.dataPtr quota).toNat + 8 := by
        change (AccountView.dataPtr quota + authorityOffset).toNat = _
        rw [u64_add_toNat_noWrap (by change (AccountView.dataPtr quota).toNat + 8 < 2 ^ 64; omega)]
        rfl
      let src := AccountView.keyPtr authority
      let t0 := s.writeU64 dst (s.readU64 src)
      let t1 := t0.writeU64 (dst + 8) (t0.readU64 (src + 8))
      let t2 := t1.writeU64 (dst + 16) (t1.readU64 (src + 16))
      let copied := t2.writeU64 (dst + 24) (t2.readU64 (src + 24))
      have hc : pubkeyCopy (quota + ABI.accDataOffset + authorityOffset) authority.keyPtr s =
          .ok () copied := rfl
      have out := (LeanSVM.CPI.pubkeyCopy_preserves_outside dst src s copied
        (by rw [dstNat]; omega) hc).2 addr (by rw [dstNat]; omega)
      simp [SolanaM.runEntry, initializeQuota, AccountView.requireSigner,
        AccountView.isSigner, AccountView.readDataU64, AccountView.writeDataU64,
        AccountView.dataPtr, rawLoadU8, rawLoadU64, rawStoreU64, Bind.bind, Pure.pure,
        SolanaM.bind, SolanaM.require, SolanaM.pure, ← UInt64.add_assoc,
        signed, fresh, valid, hc] at accepted
      subst result
      change (((((copied.writeU64 (quota.dataPtr + budgetOffset) budget).writeU64
        (quota.dataPtr + perRequestOffset) cap).writeU64
        (quota.dataPtr + reservedOffset) 0).writeU64
        (quota.dataPtr + sequenceOffset) 1).writeU64
        quota.dataPtr 1).readU8 addr = s.readU8 addr
      have field0 (t : SvmState) : (t.writeU64 quota.dataPtr 1).readU8 addr = t.readU8 addr := by
        simpa only [UInt64.add_zero] using field t 0 1 (by decide)
      rw [field0, field _ sequenceOffset _ (by decide),
        field _ reservedOffset _ (by decide), field _ perRequestOffset _ (by decide),
        field _ budgetOffset _ (by decide)]
      exact out
    · simp [SolanaM.runEntry, initializeQuota, AccountView.requireSigner,
        AccountView.isSigner, AccountView.readDataU64, rawLoadU8, rawLoadU64,
        Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail,
        signed, fresh, valid, Err.invalidArgument] at accepted
  · simp [SolanaM.runEntry, initializeQuota, AccountView.requireSigner,
      AccountView.isSigner, AccountView.readDataU64, rawLoadU8, rawLoadU64,
      Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail,
      signed, fresh, Err.accountAlreadyInitialized] at accepted

private theorem reserveFrame (quota authority : AccountView) (seq amount : UInt64)
    (s result : SvmState) (addr : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (outside : addr.toNat < (AccountView.dataPtr quota).toNat ∨
      (AccountView.dataPtr quota).toNat + 72 ≤ addr.toNat)
    (accepted : SolanaM.runEntry (reserveQuota quota authority seq amount) s = (0, result)) :
    result.readU8 addr = s.readU8 addr := by
  let base := AccountView.dataPtr quota
  have ver : s.readU64 base = 1 := by
    by_cases h : s.readU64 (quota + ABI.accDataOffset) = 1
    · exact h
    · simp [SolanaM.runEntry, reserveQuota, AccountView.readDataU64, rawLoadU64,
        Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail, h,
        Err.uninitializedAccount] at accepted
  have key : readPubkey s (base + authorityOffset) = readPubkey s (AccountView.keyPtr authority) := by
    by_cases h : readPubkey s (base + authorityOffset) = readPubkey s (AccountView.keyPtr authority)
    · exact h
    · have hv : s.readU64 (quota + ABI.accDataOffset) = 1 := ver
      simp [SolanaM.runEntry, reserveQuota, AccountView.readDataU64, rawLoadU64,
        Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, keyEval, hv,
        show readPubkey s (quota + ABI.accDataOffset + authorityOffset) ≠
          readPubkey s (AccountView.keyPtr authority) from h, AccountView.dataPtr,
        Err.incorrectProgramId] at accepted
  have hv : s.readU64 (quota + ABI.accDataOffset) = 1 := ver
  have hk : readPubkey s (quota + ABI.accDataOffset + authorityOffset) =
      readPubkey s (AccountView.keyPtr authority) := key
  simp [SolanaM.runEntry, reserveQuota, AccountView.readDataU64, AccountView.writeDataU64,
    rawLoadU64, rawStoreU64, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure,
    keyEval, hv, hk, AccountView.dataPtr, ← UInt64.add_assoc] at accepted
  cases h : reserve (s.readU64 (base + budgetOffset)) (s.readU64 (base + perRequestOffset))
      (s.readU64 (base + reservedOffset)) (s.readU64 (base + sequenceOffset)) seq amount s with
  | ok values next =>
    obtain ⟨total, following⟩ := values
    have nextEq := (successfulReservation _ _ _ _ _ _ _ _ _ _ h).2.2.2.2.2.2.2
    subst next
    dsimp only [base, AccountView.dataPtr] at h
    rw [h] at accepted
    have eq : (s.writeU64 (quota.dataPtr + reservedOffset) total).writeU64
        (quota.dataPtr + sequenceOffset) following = result := congrArg Prod.snd accepted
    rw [← eq]
    rw [fieldFrame _ _ _ _ _ fits (by decide : sequenceOffset.toNat + 8 ≤ 72) outside,
        fieldFrame _ _ _ _ _ fits (by decide : reservedOffset.toNat + 8 ≤ 72) outside]
  | err code next =>
    have ne : code ≠ 0 := by
      unfold reserve at h
      split at h
      · cases h; decide
      · split at h
        · cases h; decide
        · split at h
          · cases h; decide
          · split at h
            · cases h; decide
            · cases h
    dsimp only [base, AccountView.dataPtr] at h
    rw [h] at accepted
    exact (ne (congrArg Prod.fst accepted)).elim

private def advance (quota : AccountView) (s : SvmState) : Ptr :=
  if s.readU8 quota == ABI.nonDupMarker then
    quota + ((s.readU64 (quota + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
  else quota + 8

private theorem cursorStep (quota : AccountView) (s : SvmState) :
    AccountView.nextCursor quota s = .ok (advance quota s) s := by
  simp [advance, AccountView.nextCursor, rawLoadU8, Bind.bind, SolanaM.bind, Pure.pure] <;>
    split <;> rfl

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  have hcount : state.readU64 input = 2 := by
    by_cases h : state.readU64 input = 2
    · exact h
    · simp [SolanaM.runEntry, entrypoint, Input.numAccounts, rawLoadU64, Bind.bind,
        SolanaM.bind, SolanaM.require, SolanaM.fail, h, Err.invalidArgument] at accepted
  let quota := Input.firstAccount input
  let authority := advance quota state
  let after := advance authority state
  let ix : ByteSlice := ⟨after + 8, state.readU64 after⟩
  have parsed : Input.parse2 input state =
      .ok (Input.firstAccount input, authority, ix, ix.ptr + ix.len) state := by
    simp [Input.parse2, Input.numAccounts, rawLoadU64, hcount, Bind.bind, SolanaM.bind,
      SolanaM.require, Pure.pure, SolanaM.pure, cursorStep, Input.skipAccounts, ix,
      after, authority, quota]
  simp only [SolanaM.runEntry, entrypoint, Input.numAccounts, keyEval,
    Bind.bind, SolanaM.bind, rawLoadU64, hcount, beq_self_eq_true, ↓reduceIte, parsed,
    AccountView.requireNonDup, AccountView.requireSigner, AccountView.requireWritable,
    AccountView.isSigner, AccountView.isWritable, Pure.pure, rawLoadU8, AccountView.dataLen,
    SolanaM.pure, SolanaM.require, loadU64, UInt64.add_zero] at accepted
  by_cases len : ix.len = 24 <;>
    simp [len, SolanaM.pure, SolanaM.fail, Err.invalidInstructionData] at accepted
  by_cases nondup0 : state.readU8 (Input.firstAccount input) = ABI.nonDupMarker <;>
    simp [nondup0, SolanaM.pure, SolanaM.fail, Err.invalidAccountData] at accepted
  by_cases nondup1 : state.readU8 authority = ABI.nonDupMarker <;>
    simp [nondup1, SolanaM.pure, SolanaM.fail] at accepted
  by_cases writable : state.readU8 (Input.firstAccount input + ABI.accIsWritableOffset) = 0 <;>
    simp [writable, SolanaM.pure, SolanaM.fail] at accepted
  by_cases signed : state.readU8 (authority + ABI.accIsSignerOffset) = 0 <;>
    simp [signed, SolanaM.pure, SolanaM.fail, Err.missingRequiredSignature] at accepted
  by_cases owner : readPubkey state (Input.firstAccount input).ownerPtr =
      readPubkey state (ix.ptr + 24) <;>
    simp [owner, Err.illegalOwner] at accepted
  by_cases size : state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) = quotaSize <;>
    simp [size, SolanaM.pure, SolanaM.fail] at accepted
  by_cases init : state.readU64 ix.ptr = 1 <;> simp [init] at accepted
  · exact initFrame quota authority _ _ state result addr fits outside accepted
  by_cases reserving : state.readU64 ix.ptr = 2 <;>
    simp [reserving, SolanaM.fail] at accepted
  exact reserveFrame quota authority _ _ state result addr fits outside accepted
