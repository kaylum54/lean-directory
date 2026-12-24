import FoundraSpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  have hcount : state.readU64 input = 2 := by
    by_cases h : state.readU64 input = 2
    · exact h
    · simp [entrypoint, Input.numAccounts, rawLoadU64, Bind.bind, SolanaM.bind, SolanaM.require,
        SolanaM.fail, SolanaM.runEntry, Err.invalidArgument, h] at accepted
  let quota := Input.firstAccount input
  let after1 :=
    if state.mem authority = ABI.nonDupMarker then
      authority + ((state.readU64 (authority + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
    else authority + 8
  let ix : ByteSlice := { ptr := after1 + 8, len := state.readU64 after1 }
  let programId : Ptr := after1 + 8 + state.readU64 after1
  have hskip0 : ∀ p, Input.skipAccounts p 0 state = .ok p state := by
    intro p
    unfold Input.skipAccounts
    simp [Pure.pure, SolanaM.pure]
  have hparse : Input.parse2 input state = .ok (quota, authority, ix, programId) state := by
    unfold Input.parse2 Input.numAccounts rawLoadU64 SolanaM.require
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, hcount]
    rw [show (decide ((2 : UInt64) ≥ 2)) = true by decide]
    simp only [↓reduceIte, SolanaM.pure]
    rw [second]
    dsimp only
    rw [AccountView.nextCursor_exact]
    dsimp only
    rw [show (2 : UInt64) - 2 = 0 by decide, hskip0]
  have hentry :
      SolanaM.runEntry (do
        SolanaM.require (ix.len == 24) Err.invalidInstructionData
        AccountView.requireNonDup quota
        AccountView.requireNonDup authority
        AccountView.requireWritable quota
        AccountView.requireSigner authority
        requireKeyEq (AccountView.ownerPtr quota) programId Err.illegalOwner
        let size ← AccountView.dataLen quota
        SolanaM.require (size == quotaSize) Err.invalidAccountData
        let operation ← loadU64 ix.ptr 0
        let first ← loadU64 ix.ptr 8
        let secondArg ← loadU64 ix.ptr 16
        if operation == 1 then initializeQuota quota authority first secondArg
        else if operation == 2 then reserveQuota quota authority first secondArg
        else SolanaM.fail Err.invalidInstructionData) state = (0, result) := by
    unfold SolanaM.runEntry at accepted ⊢
    have hstep : entrypoint input state =
        (do
          SolanaM.require (ix.len == 24) Err.invalidInstructionData
          AccountView.requireNonDup quota
          AccountView.requireNonDup authority
          AccountView.requireWritable quota
          AccountView.requireSigner authority
          requireKeyEq (AccountView.ownerPtr quota) programId Err.illegalOwner
          let size ← AccountView.dataLen quota
          SolanaM.require (size == quotaSize) Err.invalidAccountData
          let operation ← loadU64 ix.ptr 0
          let first ← loadU64 ix.ptr 8
          let secondArg ← loadU64 ix.ptr 16
          if operation == 1 then initializeQuota quota authority first secondArg
          else if operation == 2 then reserveQuota quota authority first secondArg
          else SolanaM.fail Err.invalidInstructionData) state := by
      unfold entrypoint Input.numAccounts
      simp only [Bind.bind, SolanaM.bind, rawLoadU64, hcount, SolanaM.require, beq_self_eq_true,
        ↓reduceIte, SolanaM.pure, hparse]
    rw [hstep] at accepted
    exact accepted
  have hlen : ix.len = 24 := by
    by_cases h : ix.len = 24
    · exact h
    · simp [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail, SolanaM.runEntry,
        Err.invalidInstructionData, h] at hentry
  have hnd0 : state.readU8 quota = ABI.nonDupMarker := by
    by_cases h : state.readU8 quota = ABI.nonDupMarker
    · exact h
    · simp [AccountView.requireNonDup, rawLoadU8, Bind.bind, SolanaM.bind, SolanaM.require,
        SolanaM.pure, SolanaM.fail, SolanaM.runEntry, Err.invalidAccountData, hlen, h] at hentry
  have hnd1 : state.readU8 authority = ABI.nonDupMarker := by
    by_cases h : state.readU8 authority = ABI.nonDupMarker
    · exact h
    · simp [AccountView.requireNonDup, rawLoadU8, Bind.bind, SolanaM.bind, SolanaM.require,
        SolanaM.pure, SolanaM.fail, SolanaM.runEntry, Err.invalidAccountData, hlen, hnd0, h] at hentry
  have hw : state.readU8 (quota + ABI.accIsWritableOffset) ≠ 0 := by
    intro h
    simp [AccountView.requireNonDup, AccountView.requireWritable, AccountView.isWritable,
      rawLoadU8, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail,
      SolanaM.runEntry, Err.invalidAccountData, hlen, hnd0, hnd1, h] at hentry
  have hsigner : state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 := by
    intro h
    simp [AccountView.requireNonDup, AccountView.requireWritable, AccountView.isWritable,
      AccountView.requireSigner, AccountView.isSigner, rawLoadU8, Bind.bind, Pure.pure,
      SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, SolanaM.runEntry,
      Err.missingRequiredSignature, hlen, hnd0, hnd1, hw, h] at hentry
  have hownCheck := (pubkeyEq_ok_iff (AccountView.ownerPtr quota) programId
    (decide (readPubkey state (AccountView.ownerPtr quota) = readPubkey state programId))
    state state).mpr ⟨rfl, rfl⟩
  have hown : readPubkey state (AccountView.ownerPtr quota) = readPubkey state programId := by
    by_cases h : readPubkey state (AccountView.ownerPtr quota) = readPubkey state programId
    · exact h
    · simp [AccountView.requireNonDup, AccountView.requireWritable, AccountView.isWritable,
        AccountView.requireSigner, AccountView.isSigner, requireKeyEq, rawLoadU8, Bind.bind,
        Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, SolanaM.runEntry,
        Err.illegalOwner, hlen, hnd0, hnd1, hw, hsigner, hownCheck, h] at hentry
  have hsize : state.readU64 (quota + ABI.accDataLenOffset) = quotaSize := by
    by_cases h : state.readU64 (quota + ABI.accDataLenOffset) = quotaSize
    · exact h
    · simp [AccountView.requireNonDup, AccountView.requireWritable, AccountView.isWritable,
        AccountView.requireSigner, AccountView.isSigner, requireKeyEq, AccountView.dataLen,
        rawLoadU8, rawLoadU64, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure,
        SolanaM.fail, SolanaM.runEntry, Err.invalidAccountData, hlen, hnd0, hnd1, hw, hsigner,
        hownCheck, hown, h] at hentry
  have hdispatch :
      SolanaM.runEntry
        (if state.readU64 (ix.ptr + 0) == 1 then
          initializeQuota quota authority (state.readU64 (ix.ptr + 8)) (state.readU64 (ix.ptr + 16))
        else if state.readU64 (ix.ptr + 0) == 2 then
          reserveQuota quota authority (state.readU64 (ix.ptr + 8)) (state.readU64 (ix.ptr + 16))
        else SolanaM.fail Err.invalidInstructionData) state = (0, result) := by
    unfold SolanaM.runEntry at hentry ⊢
    simpa [AccountView.requireNonDup, AccountView.requireWritable, AccountView.isWritable,
      AccountView.requireSigner, AccountView.isSigner, requireKeyEq, AccountView.dataLen,
      loadU64, rawLoadU8, rawLoadU64, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require,
      SolanaM.pure, hlen, hnd0, hnd1, hw, hsigner, hownCheck, hown, hsize] using hentry
  have hne1 : state.readU64 (ix.ptr + 0) ≠ 1 := by
    intro hop1
    simp only [hop1, beq_self_eq_true, ↓reduceIte] at hdispatch
    have hinitNe0 : state.readU64 (AccountView.dataPtr quota) ≠ 0 := by
      rw [initialized]; decide
    have hrej := initializeQuotaRejectsInitialized quota authority
      (state.readU64 (ix.ptr + 8)) (state.readU64 (ix.ptr + 16)) state hinitNe0
    rw [hdispatch] at hrej
    exact hrej.1 rfl
  have heq2 : state.readU64 (ix.ptr + 0) = 2 := by
    by_cases h : state.readU64 (ix.ptr + 0) = 2
    · exact h
    · simp only [beq_iff_eq, hne1, h, ↓reduceIte, SolanaM.fail, SolanaM.runEntry,
        Err.invalidInstructionData] at hdispatch
      cases hdispatch
  rw [heq2] at hdispatch
  simp only [show ((2 : UInt64) == 1) = false by decide,
    show ((2 : UInt64) == 2) = true by decide, Bool.false_eq_true, ↓reduceIte] at hdispatch
  have hkeyCheck := (pubkeyEq_ok_iff (AccountView.dataPtr quota + authorityOffset)
    (AccountView.keyPtr authority)
    (decide (readPubkey state (AccountView.dataPtr quota + authorityOffset) =
      readPubkey state (AccountView.keyPtr authority)))
    state state).mpr ⟨rfl, rfl⟩
  have hkey : readPubkey state (AccountView.dataPtr quota + authorityOffset) =
      readPubkey state (AccountView.keyPtr authority) := by
    by_cases h : readPubkey state (AccountView.dataPtr quota + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority)
    · exact h
    · unfold reserveQuota requireKeyEq AccountView.readDataU64 rawLoadU64 at hdispatch
      simp only [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.runEntry] at hdispatch
      have hv : state.readU64 (quota + (ABI.accDataOffset + 0)) = 1 := by
        simpa [AccountView.dataPtr] using initialized
      rw [hv] at hdispatch
      simp only [beq_self_eq_true, ↓reduceIte, SolanaM.pure] at hdispatch
      rw [hkeyCheck] at hdispatch
      simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail,
        Err.incorrectProgramId] at hdispatch
      cases hdispatch
  exact ⟨hsigner, hkey⟩
