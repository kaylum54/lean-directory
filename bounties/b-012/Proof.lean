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

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  obtain ⟨sigok,x,y,op⟩ := QuotaPath.path input authority state result second accepted
  refine ⟨sigok, ?_⟩
  rcases op with init|res
  · have h := initializeQuotaRejectsInitialized (Input.firstAccount input) authority x y state
      (by rw [initialized]; decide)
    rw [init] at h
    exact False.elim (h.1 rfl)
  · apply Classical.byContradiction
    intro wrong
    have auth := QuotaPath.key (AccountView.dataPtr (Input.firstAccount input) + authorityOffset)
      (AccountView.keyPtr authority) state
    rw [decide_eq_false wrong] at auth
    simp [SolanaM.runEntry, reserveQuota, requireKeyEq, AccountView.readDataU64, rawLoadU64,
      Bind.bind, SolanaM.bind, SolanaM.require,
      AccountView.dataPtr] at res initialized auth
    simp [initialized, auth, SolanaM.pure, SolanaM.fail, Err.incorrectProgramId] at res
