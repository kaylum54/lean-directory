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
  have hOk : entrypoint input state = .ok () result := by
    cases h : entrypoint input state with
    | ok u s' =>
      cases u
      unfold SolanaM.runEntry at accepted
      rw [h] at accepted
      cases accepted
      rfl
    | err code s' =>
      unfold SolanaM.runEntry at accepted
      rw [h] at accepted
      have code0 : code = 0 := congrArg Prod.fst accepted
      subst code
      exfalso
      unfold entrypoint at h
      simp only [Input.numAccounts, Input.parse2, AccountView.requireNonDup,
        AccountView.requireWritable, AccountView.requireSigner, AccountView.isSigner,
        AccountView.isWritable, AccountView.dataLen, loadU64, rawLoadU8, rawLoadU64,
        Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure] at h
      unfold SolanaM.fail at h
      by_cases hcount : (state.readU64 input == 2) = true
      · simp only [hcount, ↓reduceIte] at h
        dsimp only [SolanaM.pure] at h
        have hcount2 : state.readU64 input = 2 := beq_iff_eq.mp hcount
        simp only [hcount2] at h
        unfold SolanaM.pure at h
        simp only [decide_eq_true_eq, show ((2 : UInt64) ≥ 2) by decide, ↓reduceIte, second] at h
        obtain ⟨after, hAfter⟩ : ∃ after,
            AccountView.nextCursor authority state = .ok after state :=
          ⟨_, (nextCursor_ok_iff authority _ state state).mpr ⟨rfl, rfl⟩⟩
        have hSkip : Input.skipAccounts after 0 state = .ok after state := by unfold Input.skipAccounts; rfl
        simp only [hAfter, show (2 : UInt64) - 2 = 0 by decide, hSkip] at h
        by_cases hix : (state.readU64 after == 24) = true
        · simp only [hix, ↓reduceIte] at h
          by_cases hnd1 : (state.readU8 (Input.firstAccount input) == ABI.nonDupMarker) = true
          · simp only [hnd1, ↓reduceIte] at h
            by_cases hnd2 : (state.readU8 authority == ABI.nonDupMarker) = true
            · simp only [hnd2, ↓reduceIte] at h
              by_cases hwr : (state.readU8 (Input.firstAccount input + ABI.accIsWritableOffset) != 0) = true
              · simp only [hwr, ↓reduceIte] at h
                by_cases hsign : (state.readU8 (authority + ABI.accIsSignerOffset) != 0) = true
                · simp only [hsign, ↓reduceIte] at h
                  by_cases howner : readPubkey state (Input.firstAccount input).ownerPtr =
                      readPubkey state (after + 8 + state.readU64 after)
                  · have hOwnerOk : requireKeyEq (Input.firstAccount input).ownerPtr
                        (after + 8 + state.readU64 after) Err.illegalOwner state = .ok () state :=
                      (requireKeyEq_ok_iff _ _ _ _ _).mpr ⟨howner, rfl⟩
                    simp only [hOwnerOk] at h
                    by_cases hsize : (state.readU64
                        (Input.firstAccount input + ABI.accDataLenOffset) == quotaSize) = true
                    · simp only [hsize, ↓reduceIte] at h
                      by_cases hop1 : (state.readU64 (after + 8 + 0) == 1) = true
                      · simp only [hop1, ↓reduceIte] at h
                        have hInit := initializeQuotaRejectsInitialized
                          (Input.firstAccount input) authority
                          (state.readU64 (after + 8 + 8)) (state.readU64 (after + 8 + 16))
                          state (by rw [initialized]; decide)
                        simp only [SolanaM.runEntry, h] at hInit
                        exact hInit.1 rfl
                      · by_cases hop2 : (state.readU64 (after + 8 + 0) == 2) = true
                        · simp only [hop1, hop2, Bool.false_eq_true, ↓reduceIte] at h
                          unfold reserveQuota at h
                          simp only [AccountView.readDataU64, AccountView.writeDataU64,
                            rawLoadU64, rawStoreU64, Bind.bind, SolanaM.bind,
                            SolanaM.require, AccountView.dataPtr] at h
                          have hVersion : state.readU64
                              (Input.firstAccount input + (ABI.accDataOffset + 0)) = 1 := by
                            simpa [AccountView.dataPtr] using initialized
                          simp only [hVersion, beq_self_eq_true, ↓reduceIte] at h
                          unfold SolanaM.pure at h
                          dsimp only at h
                          by_cases hkey : readPubkey state
                              (Input.firstAccount input + ABI.accDataOffset + authorityOffset) =
                              readPubkey state (AccountView.keyPtr authority)
                          · have hKeyOk : requireKeyEq
                                (Input.firstAccount input + ABI.accDataOffset + authorityOffset)
                                (AccountView.keyPtr authority) Err.incorrectProgramId state =
                                .ok () state :=
                              (requireKeyEq_ok_iff _ _ _ _ _).mpr ⟨hkey, rfl⟩
                            simp only [hKeyOk] at h
                            cases hReserve : reserve
                                (state.readU64 (Input.firstAccount input + (ABI.accDataOffset + budgetOffset)))
                                (state.readU64 (Input.firstAccount input + (ABI.accDataOffset + perRequestOffset)))
                                (state.readU64 (Input.firstAccount input + (ABI.accDataOffset + reservedOffset)))
                                (state.readU64 (Input.firstAccount input + (ABI.accDataOffset + sequenceOffset)))
                                (state.readU64 (after + 8 + 8)) (state.readU64 (after + 8 + 16)) state with
                            | ok values next => simp [hReserve] at h
                            | err code next =>
                              simp only [hReserve] at h
                              cases h
                              unfold reserve at hReserve
                              repeat' split at hReserve <;> simp_all [unexpectedSequence, invalidAmount,
                                budgetExceeded, Err.arithmeticOverflow, SolanaM.fail, SolanaM.pure]
                          · have hKeyErr : requireKeyEq
                                (Input.firstAccount input + ABI.accDataOffset + authorityOffset)
                                (AccountView.keyPtr authority) Err.incorrectProgramId state =
                                .err Err.incorrectProgramId state := by
                              unfold requireKeyEq
                              have hpe := (pubkeyEq_ok_iff
                                (Input.firstAccount input + ABI.accDataOffset + authorityOffset)
                                (AccountView.keyPtr authority)
                                (decide (readPubkey state
                                  (Input.firstAccount input + ABI.accDataOffset + authorityOffset) =
                                  readPubkey state (AccountView.keyPtr authority))) state state).mpr ⟨rfl, rfl⟩
                              simp [Bind.bind, SolanaM.bind, hpe, hkey, SolanaM.require, SolanaM.fail]
                            simp [hKeyErr, Err.incorrectProgramId] at h
                        · have hop1' : state.readU64 (after + 8) ≠ 1 := by simpa using hop1
                          have hop2' : state.readU64 (after + 8) ≠ 2 := by simpa using hop2
                          simp [hop1', hop2', Err.invalidInstructionData] at h
                    · simp [hsize, Err.invalidAccountData] at h
                  · have hOwnerErr : requireKeyEq (Input.firstAccount input).ownerPtr
                        (after + 8 + state.readU64 after) Err.illegalOwner state =
                        .err Err.illegalOwner state := by
                      unfold requireKeyEq
                      have hpe := (pubkeyEq_ok_iff (Input.firstAccount input).ownerPtr
                        (after + 8 + state.readU64 after)
                        (decide (readPubkey state (Input.firstAccount input).ownerPtr =
                          readPubkey state (after + 8 + state.readU64 after))) state state).mpr ⟨rfl, rfl⟩
                      simp [Bind.bind, SolanaM.bind, hpe, howner, SolanaM.require, SolanaM.fail]
                    simp [hOwnerErr, Err.illegalOwner] at h
                · simp [hsign, Err.missingRequiredSignature] at h
              · simp [hwr, Err.invalidAccountData] at h
            · simp [hnd2, Err.invalidAccountData] at h
          · simp [hnd1, Err.invalidAccountData] at h
        · simp [hix, Err.invalidInstructionData] at h
      · simp [hcount, Err.invalidArgument] at h
  unfold entrypoint at hOk
  simp only [bind_ok_iff] at hOk
  rcases hOk with ⟨count, s1, hCountStep, hOk⟩
  rcases hOk with ⟨_, s2, hCountReq, hOk⟩
  rcases hOk with ⟨⟨quota, auth, ix, prog⟩, s3, hParse, hOk⟩
  rcases hOk with ⟨_, s4, hIxReq, hOk⟩
  rcases hOk with ⟨_, s5, hNd1, hOk⟩
  rcases hOk with ⟨_, s6, hNd2, hOk⟩
  rcases hOk with ⟨_, s7, hWritable, hOk⟩
  rcases hOk with ⟨_, s8, hSigner, hOk⟩
  rcases hOk with ⟨_, s9, hOwner, hOk⟩
  rcases hOk with ⟨size, s10, hSizeStep, hOk⟩
  rcases hOk with ⟨_, s11, hSizeReq, hOk⟩
  rcases hOk with ⟨operation, s12, hOpStep, hOk⟩
  rcases hOk with ⟨first, s13, hFirstStep, hOk⟩
  rcases hOk with ⟨secondArg, s14, hSecondStep, hDispatch⟩
  dsimp only at hSigner hDispatch hParse hNd1 hNd2 hWritable hOwner hSizeStep hOpStep hFirstStep hSecondStep
  simp only [Input.numAccounts, rawLoadU64, SvmStep.ok.injEq] at hCountStep
  obtain ⟨rfl, rfl⟩ := hCountStep
  have ⟨hcount, hs2⟩ := (require_ok_iff _ _ _ _ _).mp hCountReq
  subst hs2
  have hs3 : s3 = s2 := PureM.eq_state (PureM.parse2 input) hParse
  subst hs3
  have ⟨_, hs4⟩ := (require_ok_iff _ _ _ _ _).mp hIxReq
  subst hs4
  have ⟨_, hs5⟩ := (AccountView.requireNonDup_ok_iff _ _ _ _).mp hNd1
  subst hs5
  have ⟨_, hs6⟩ := (AccountView.requireNonDup_ok_iff _ _ _ _).mp hNd2
  subst hs6
  have ⟨_, hs7⟩ := (requireWritable_ok_iff _ _ _ _).mp hWritable
  subst hs7
  have ⟨hsignerFact, hs8⟩ := (requireSigner_ok_iff _ _ _ _).mp hSigner
  subst hs8
  have ⟨_, hs9⟩ := (requireKeyEq_ok_iff _ _ _ _ _).mp hOwner
  subst hs9
  simp only [AccountView.dataLen, rawLoadU64, SvmStep.ok.injEq] at hSizeStep
  obtain ⟨rfl, hs10⟩ := hSizeStep
  subst hs10
  have ⟨_, hs11⟩ := (require_ok_iff _ _ _ _ _).mp hSizeReq
  subst hs11
  simp only [loadU64, rawLoadU64, SvmStep.ok.injEq] at hOpStep hFirstStep hSecondStep
  obtain ⟨rfl, hs12⟩ := hOpStep
  subst hs12
  obtain ⟨rfl, hs13⟩ := hFirstStep
  subst hs13
  obtain ⟨rfl, hs14⟩ := hSecondStep
  subst hs14
  unfold Input.parse2 at hParse
  simp only [bind_ok_iff] at hParse
  rcases hParse with ⟨n, t1, hnStep, hParse⟩
  rcases hParse with ⟨_, t2, hnReq, hParse⟩
  rcases hParse with ⟨acc1, t3, hAcc1, hParse⟩
  rcases hParse with ⟨after, t4, hAfter, hParse⟩
  rcases hParse with ⟨after2, t5, hSkip, hParse⟩
  rcases hParse with ⟨ixLen, t6, hIxLen, hParse⟩
  simp only [Input.numAccounts, rawLoadU64, SvmStep.ok.injEq] at hnStep
  obtain ⟨rfl, rfl⟩ := hnStep
  have ⟨_, ht2⟩ := (require_ok_iff _ _ _ _ _).mp hnReq
  subst ht2
  rw [second] at hAcc1
  cases hAcc1
  simp only [Pure.pure, SolanaM.pure, SvmStep.ok.injEq, Prod.mk.injEq] at hParse
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, ht6⟩ := hParse
  dsimp only at hDispatch
  by_cases hop1 : (t2.readU64 (after2 + 8 + 0) == 1) = true
  · simp only [hop1, ↓reduceIte] at hDispatch
    exfalso
    have hInit := initializeQuotaRejectsInitialized (Input.firstAccount input) authority
      (t2.readU64 (after2 + 8 + 8)) (t2.readU64 (after2 + 8 + 16)) t2
      (by rw [initialized]; decide)
    simp only [SolanaM.runEntry, hDispatch] at hInit
    exact hInit.1 rfl
  · by_cases hop2 : (t2.readU64 (after2 + 8 + 0) == 2) = true
    · simp only [hop1, hop2, Bool.false_eq_true, ↓reduceIte] at hDispatch
      unfold reserveQuota at hDispatch
      simp only [bind_ok_iff] at hDispatch
      rcases hDispatch with ⟨version, u1, hVersionStep, hDispatch⟩
      rcases hDispatch with ⟨_, u2, hVersionReq, hDispatch⟩
      rcases hDispatch with ⟨_, u3, hKeyStep, hDispatch⟩
      simp only [AccountView.readDataU64, rawLoadU64, SvmStep.ok.injEq] at hVersionStep
      obtain ⟨rfl, rfl⟩ := hVersionStep
      have ⟨_, hu2⟩ := (require_ok_iff _ _ _ _ _).mp hVersionReq
      subst hu2
      have ⟨hkeyFact, _⟩ := (requireKeyEq_ok_iff _ _ _ _ _).mp hKeyStep
      exact ⟨hsignerFact, hkeyFact⟩
    · have hop1' : t2.readU64 (after2 + 8) ≠ 1 := by simpa using hop1
      have hop2' : t2.readU64 (after2 + 8) ≠ 2 := by simpa using hop2
      simp [hop1', hop2', SolanaM.fail, Err.invalidInstructionData] at hDispatch
