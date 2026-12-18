import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

private theorem keyEval (p q : Ptr) (code : UInt64) (s : SvmState) :
    requireKeyEq p q code s =
      if readPubkey s p = readPubkey s q then .ok () s else .err code s := by
  have eqCheck := (pubkeyEq_ok_iff p q
    (decide (readPubkey s p = readPubkey s q)) s s).mpr ⟨rfl, rfl⟩
  by_cases eq : readPubkey s p = readPubkey s q <;>
    simp [requireKeyEq, Bind.bind, SolanaM.bind, eqCheck, eq,
      SolanaM.require, SolanaM.pure, SolanaM.fail]

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  have code := congrArg Prod.fst accepted
  have hcount : state.readU64 input = 2 := by
    by_cases h : state.readU64 input = 2
    · exact h
    · exfalso
      simp [SolanaM.runEntry, entrypoint, Input.numAccounts, rawLoadU64, Bind.bind,
        SolanaM.bind, SolanaM.require, SolanaM.fail, h, Err.invalidArgument] at code
  let after := if state.readU8 authority == ABI.nonDupMarker then
    authority + ((state.readU64 (authority + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&&
      ABI.align8Mask) else authority + 8
  let ix : ByteSlice := ⟨after + 8, state.readU64 after⟩
  have next : AccountView.nextCursor authority state = .ok after state := by
    simp [after, AccountView.nextCursor, rawLoadU8, Bind.bind, SolanaM.bind,
      Pure.pure] <;>
      split <;> rfl
  have parsed : Input.parse2 input state =
      .ok (Input.firstAccount input, authority, ix, ix.ptr + ix.len) state := by
    simp [Input.parse2, Input.numAccounts, rawLoadU64, hcount, Bind.bind, SolanaM.bind,
      SolanaM.require, Pure.pure, SolanaM.pure, second, next, Input.skipAccounts, ix]
  simp only [SolanaM.runEntry, entrypoint, Input.numAccounts, keyEval,
    Bind.bind, SolanaM.bind, rawLoadU64, hcount, beq_self_eq_true, ↓reduceIte, parsed,
    AccountView.requireNonDup, AccountView.requireSigner, AccountView.requireWritable,
    AccountView.isSigner, AccountView.isWritable, Pure.pure, rawLoadU8, AccountView.dataLen,
    SolanaM.pure, SolanaM.require, loadU64, UInt64.add_zero] at code
  by_cases len : ix.len = 24 <;>
    simp [len, SolanaM.pure, SolanaM.fail, Err.invalidInstructionData] at code
  by_cases nondup0 : state.readU8 (Input.firstAccount input) = ABI.nonDupMarker <;>
    simp [nondup0, SolanaM.pure, SolanaM.fail, Err.invalidAccountData] at code
  by_cases nondup1 : state.readU8 authority = ABI.nonDupMarker <;>
    simp [nondup1, SolanaM.pure, SolanaM.fail] at code
  by_cases writable : state.readU8 (Input.firstAccount input + ABI.accIsWritableOffset) = 0 <;>
    simp [writable, SolanaM.pure, SolanaM.fail] at code
  by_cases signed : state.readU8 (authority + ABI.accIsSignerOffset) = 0 <;>
    simp [signed, SolanaM.pure, SolanaM.fail, Err.missingRequiredSignature] at code
  by_cases owner : readPubkey state (Input.firstAccount input).ownerPtr =
      readPubkey state (ix.ptr + 24) <;>
    simp [owner, Err.illegalOwner] at code
  by_cases size : state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) = quotaSize <;>
    simp [size, SolanaM.pure, SolanaM.fail] at code
  by_cases init : state.readU64 ix.ptr = 1 <;> simp [init] at code
  · have nonfresh : state.readU64 (Input.firstAccount input + ABI.accDataOffset) ≠ 0 := by
      change state.readU64 (AccountView.dataPtr (Input.firstAccount input)) ≠ 0
      rw [initialized]
      decide
    by_cases signedQuota : state.readU8 (Input.firstAccount input + ABI.accIsSignerOffset) = 0 <;>
      simp [initializeQuota, AccountView.requireSigner, AccountView.isSigner, rawLoadU8,
        AccountView.readDataU64, rawLoadU64, Bind.bind, SolanaM.bind, Pure.pure,
        SolanaM.pure, SolanaM.fail, SolanaM.require, signedQuota, nonfresh,
        Err.missingRequiredSignature, Err.accountAlreadyInitialized] at code
  by_cases reserving : state.readU64 ix.ptr = 2 <;>
    simp [reserving, SolanaM.fail] at code
  refine ⟨signed, ?_⟩
  by_cases key : readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
      readPubkey state (AccountView.keyPtr authority)
  · exact key
  · exfalso
    have version : state.readU64 (Input.firstAccount input + ABI.accDataOffset) = 1 := initialized
    have badKey : readPubkey state (Input.firstAccount input + ABI.accDataOffset + authorityOffset) ≠
        readPubkey state (AccountView.keyPtr authority) := key
    simp [reserveQuota, AccountView.readDataU64, rawLoadU64, Bind.bind, SolanaM.bind,
      SolanaM.pure, SolanaM.require, keyEval, AccountView.dataPtr,
      version, badKey, Err.incorrectProgramId] at code
