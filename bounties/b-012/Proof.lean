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
  have hc : state.readU64 input = 2 := by
    by_cases hn : state.readU64 input = 2
    · exact hn
    · simp [entrypoint, Input.numAccounts, rawLoadU64, Bind.bind, SolanaM.bind,
        SolanaM.require, SolanaM.fail, SolanaM.runEntry, hn] at accepted
      exact ((by decide : Err.invalidArgument ≠ 0) accepted.1).elim
  let after := if state.mem authority = ABI.nonDupMarker then
      authority + ((state.readU64 (authority + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
    else authority + 8
  have ha : AccountView.nextCursor authority state = .ok after state :=
    AccountView.nextCursor_exact _ _
  have hp : Input.parse2 input state = .ok (Input.firstAccount input, authority,
      {ptr := after + 8, len := state.readU64 after}, after + 8 + state.readU64 after) state := by
    simp [Input.parse2, Input.numAccounts, rawLoadU64, Bind.bind, Pure.pure,
      SolanaM.bind, SolanaM.pure, SolanaM.require, hc, second, ha, Input.skipAccounts]
  let quota := Input.firstAccount input
  let programId := after + 8 + state.readU64 after
  have ownerCheck := (pubkeyEq_ok_iff (AccountView.ownerPtr quota) programId
    (decide (readPubkey state (AccountView.ownerPtr quota) = readPubkey state programId))
    state state).mpr ⟨rfl, rfl⟩
  have keyCheck := (pubkeyEq_ok_iff (AccountView.dataPtr quota + authorityOffset) (AccountView.keyPtr authority)
    (decide (readPubkey state (AccountView.dataPtr quota + authorityOffset) = readPubkey state (AccountView.keyPtr authority)))
    state state).mpr ⟨rfl, rfl⟩
  change state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
    readPubkey state (AccountView.dataPtr quota + authorityOffset) = readPubkey state (AccountView.keyPtr authority)
  simp only [entrypoint, Input.numAccounts, Bind.bind, SolanaM.require] at accepted
  simp only [AccountView.requireNonDup, AccountView.requireWritable, AccountView.isWritable,
    AccountView.requireSigner, AccountView.isSigner, AccountView.dataLen, requireKeyEq,
    rawLoadU8, rawLoadU64, loadU64, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
    SolanaM.require, SolanaM.runEntry] at accepted
  simp [hc, hp, SolanaM.pure] at accepted
  have hlen : state.readU64 after = 24 := by
    by_cases hh : state.readU64 after = 24
    · exact hh
    · simp [hh, SolanaM.fail] at accepted
      exact ((by decide : Err.invalidInstructionData ≠ 0) accepted.1).elim
  simp [hlen, SolanaM.pure] at accepted
  have hnd0 : state.readU8 (Input.firstAccount input) = ABI.nonDupMarker := by
    by_cases hh : state.readU8 (Input.firstAccount input) = ABI.nonDupMarker
    · exact hh
    · simp [hh, SolanaM.fail] at accepted
      exact ((by decide : Err.invalidAccountData ≠ 0) accepted.1).elim
  simp [hnd0, SolanaM.pure] at accepted
  have hnd1 : state.readU8 authority = ABI.nonDupMarker := by
    by_cases hh : state.readU8 authority = ABI.nonDupMarker
    · exact hh
    · simp [hh, SolanaM.fail] at accepted
      exact ((by decide : Err.invalidAccountData ≠ 0) accepted.1).elim
  simp [hnd1, SolanaM.pure] at accepted
  have hwr : state.readU8 (Input.firstAccount input + ABI.accIsWritableOffset) ≠ 0 := by
    intro hh
    simp [hh, SolanaM.fail] at accepted
    exact (by decide : Err.invalidAccountData ≠ 0) accepted.1
  simp [hwr, SolanaM.pure] at accepted
  have hsig : state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 := by
    intro hh
    simp [hh, SolanaM.fail] at accepted
    exact (by decide : Err.missingRequiredSignature ≠ 0) accepted.1
  simp [hsig, SolanaM.pure] at accepted
  refine ⟨hsig, ?_⟩
  have ownerCheck' : pubkeyEq (Input.firstAccount input).ownerPtr (after + 8 + 24) state =
      .ok (decide (readPubkey state (Input.firstAccount input).ownerPtr = readPubkey state (after + 8 + 24))) state := by
    simpa [quota, programId, hlen] using ownerCheck
  rw [ownerCheck'] at accepted
  have ho : readPubkey state (Input.firstAccount input).ownerPtr = readPubkey state (after + 8 + 24) := by
    by_cases hh : readPubkey state (Input.firstAccount input).ownerPtr = readPubkey state (after + 8 + 24)
    · exact hh
    · simp [hh, SolanaM.fail] at accepted
      exact ((by decide : Err.illegalOwner ≠ 0) accepted.1).elim
  simp [ho, SolanaM.pure] at accepted
  have hsize : state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) = quotaSize := by
    by_cases hh : state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) = quotaSize
    · exact hh
    · simp [hh, SolanaM.fail] at accepted
      exact ((by decide : Err.invalidAccountData ≠ 0) accepted.1).elim
  simp [hsize, SolanaM.pure] at accepted
  have hinit : state.readU64 (Input.firstAccount input + ABI.accDataOffset) = 1 := initialized
  by_cases hop1 : state.readU64 (after + 8) = 1
  · simp [hop1] at accepted
    by_cases qs : state.readU8 (Input.firstAccount input + ABI.accIsSignerOffset) = 0
    · simp [initializeQuota, AccountView.requireSigner, AccountView.isSigner,
        rawLoadU8, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure,
        SolanaM.fail, qs] at accepted
      exact ((by decide : Err.missingRequiredSignature ≠ 0) accepted.1).elim
    · simp [initializeQuota, AccountView.requireSigner, AccountView.isSigner, AccountView.readDataU64,
        rawLoadU8, rawLoadU64, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure,
        SolanaM.fail, qs, hinit] at accepted
      exact ((by decide : Err.accountAlreadyInitialized ≠ 0) accepted.1).elim
  · simp [hop1] at accepted
    by_cases hop2 : state.readU64 (after + 8) = 2
    · simp [hop2] at accepted
      by_cases hk : readPubkey state (quota.dataPtr + authorityOffset) = readPubkey state (AccountView.keyPtr authority)
      · exact hk
      · have hk' : readPubkey state ((Input.firstAccount input).dataPtr + authorityOffset) ≠
            readPubkey state (AccountView.keyPtr authority) := hk
        have keyCheck' : pubkeyEq ((Input.firstAccount input).dataPtr + authorityOffset) (AccountView.keyPtr authority) state =
            .ok (decide (readPubkey state ((Input.firstAccount input).dataPtr + authorityOffset) =
              readPubkey state (AccountView.keyPtr authority))) state := keyCheck
        simp [reserveQuota, requireKeyEq, AccountView.readDataU64, rawLoadU64, Bind.bind,
          SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, hinit, keyCheck', hk'] at accepted
        exact ((by decide : Err.incorrectProgramId ≠ 0) accepted.1).elim
    · simp [hop2, SolanaM.fail] at accepted
      exact ((by decide : Err.invalidInstructionData ≠ 0) accepted.1).elim
