import FoundraSpendQuota

open LeanSVM LeanSVM.Verify
open Foundra.SpendQuota

/-- A computation that either succeeds without changing state, or fails
    with a nonzero error code without changing state. In particular it
    can never produce the `err 0` outcome that `runEntry` maps to `0`. -/
private def Good {α : Type} (m : SolanaM α) : Prop :=
  ∀ s : SvmState, (∃ a, m s = .ok a s) ∨ (∃ c, c ≠ 0 ∧ m s = .err c s)

private theorem Good.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : Good m) (hf : ∀ a, Good (f a)) : Good (m >>= f) := by
  intro s
  rcases hm s with ⟨a, ha⟩ | ⟨c, hc, ha⟩
  · rcases hf a s with ⟨b, hb⟩ | ⟨c, hc, hb⟩
    · exact Or.inl ⟨b, by
        change SolanaM.bind m f s = .ok b s
        unfold SolanaM.bind
        rw [ha]
        exact hb⟩
    · exact Or.inr ⟨c, hc, by
        change SolanaM.bind m f s = .err c s
        unfold SolanaM.bind
        rw [ha]
        exact hb⟩
  · exact Or.inr ⟨c, hc, by
      change SolanaM.bind m f s = .err c s
      unfold SolanaM.bind
      rw [ha]⟩

private theorem Good.pure {α : Type} (a : α) : Good (Pure.pure a : SolanaM α) :=
  fun _s => Or.inl ⟨a, rfl⟩

private theorem Good.require (cond : Bool) (code : UInt64) (hcode : code ≠ 0) :
    Good (SolanaM.require cond code) := by
  intro s
  unfold SolanaM.require
  cases cond with
  | true => exact Or.inl ⟨(), rfl⟩
  | false => exact Or.inr ⟨code, hcode, rfl⟩

private theorem Good.fail (code : UInt64) (hcode : code ≠ 0) :
    Good (SolanaM.fail code : SolanaM Unit) :=
  fun _s => Or.inr ⟨code, hcode, rfl⟩

private theorem Good.rawLoadU8 (ptr : Ptr) : Good (LeanSVM.rawLoadU8 ptr) :=
  fun s => Or.inl ⟨s.readU8 ptr, rfl⟩

private theorem Good.rawLoadU64 (ptr : Ptr) : Good (LeanSVM.rawLoadU64 ptr) :=
  fun s => Or.inl ⟨s.readU64 ptr, rfl⟩

private theorem Good.cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : b = true → Good t) (he : b = false → Good e) :
    Good (if b then t else e) := by
  cases b with
  | true => exact ht rfl
  | false => exact he rfl

private theorem Good.isSigner (acc : AccountView) : Good (AccountView.isSigner acc) :=
  Good.bind (Good.rawLoadU8 _) (fun _ => Good.pure _)

private theorem Good.isWritable (acc : AccountView) : Good (AccountView.isWritable acc) :=
  Good.bind (Good.rawLoadU8 _) (fun _ => Good.pure _)

private theorem Good.requireSigner (acc : AccountView) :
    Good (AccountView.requireSigner acc) :=
  Good.bind (Good.isSigner acc) (fun _ => Good.require _ _ (by decide))

private theorem Good.requireWritable (acc : AccountView) :
    Good (AccountView.requireWritable acc) :=
  Good.bind (Good.isWritable acc) (fun _ => Good.require _ _ (by decide))

private theorem Good.requireNonDup (acc : AccountView) :
    Good (AccountView.requireNonDup acc) :=
  Good.bind (Good.rawLoadU8 _) (fun _ => Good.require _ _ (by decide))

private theorem Good.pubkeyEq (p1 p2 : Ptr) : Good (LeanSVM.pubkeyEq p1 p2) := by
  unfold LeanSVM.pubkeyEq
  refine Good.bind (Good.rawLoadU64 _) fun _ => Good.bind (Good.rawLoadU64 _) fun _ =>
    Good.cond _ (fun _ => Good.pure _) fun _ =>
    Good.bind (Good.rawLoadU64 _) fun _ => Good.bind (Good.rawLoadU64 _) fun _ =>
    Good.cond _ (fun _ => Good.pure _) fun _ =>
    Good.bind (Good.rawLoadU64 _) fun _ => Good.bind (Good.rawLoadU64 _) fun _ =>
    Good.cond _ (fun _ => Good.pure _) fun _ =>
    Good.bind (Good.rawLoadU64 _) fun _ => Good.bind (Good.rawLoadU64 _) fun _ =>
    Good.pure _

private theorem Good.requireKeyEq (p1 p2 : Ptr) (err : UInt64) (herr : err ≠ 0) :
    Good (LeanSVM.requireKeyEq p1 p2 err) :=
  Good.bind (Good.pubkeyEq p1 p2) (fun _ => Good.require _ _ herr)

private theorem Good.dataLen (acc : AccountView) : Good (AccountView.dataLen acc) :=
  Good.rawLoadU64 _

private theorem Good.loadU64 (ptr : Ptr) (off : UInt64 := 0) :
    Good (LeanSVM.loadU64 ptr off) :=
  Good.rawLoadU64 _

private theorem Good.numAccounts (input : Ptr) : Good (Input.numAccounts input) :=
  Good.rawLoadU64 _

private theorem Good.nextCursor (acc : AccountView) :
    Good (AccountView.nextCursor acc) :=
  Good.bind (Good.rawLoadU8 _) fun _ =>
    Good.cond _ (fun _ => Good.bind (Good.rawLoadU64 _) (fun _ => Good.pure _))
      (fun _ => Good.pure _)

private theorem Good.skipAccounts (cursor : Ptr) (rem : UInt64) :
    Good (Input.skipAccounts cursor rem) := by
  suffices ∀ (n : Nat) (r : UInt64) (c : Ptr), r.toNat = n →
      Good (Input.skipAccounts c r) from this rem.toNat rem cursor rfl
  intro n
  induction n with
  | zero =>
    intro r c hr
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    rw [hr0]
    unfold Input.skipAccounts
    simp only [↓reduceDIte]
    exact Good.pure _
  | succ k ih =>
    intro r c hr
    have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hrsub : (r - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega
    unfold Input.skipAccounts
    simp only [hne, ↓reduceDIte]
    exact Good.bind (Good.nextCursor c) (fun nxt => ih (r - 1) nxt hrsub)

private theorem Good.parse2 (input : Ptr) : Good (Input.parse2 input) :=
  Good.bind (Good.numAccounts input) fun _ =>
  Good.bind (Good.require _ _ (by decide)) fun _ =>
  Good.bind (Good.nextCursor _) fun _ => Good.bind (Good.nextCursor _) fun _ =>
  Good.bind (Good.skipAccounts _ _) fun _ => Good.bind (Good.rawLoadU64 _) fun _ =>
  Good.pure _

/-- If a `Good` computation is the first step of a run whose overall
    outcome maps to exit code `0`, that step must have succeeded, with
    the state unchanged, and the rest of the run still maps to `0`. -/
private theorem Good.peel {α : Type} {m : SolanaM α} {f : α → SolanaM Unit}
    (hm : Good m) {s r : SvmState}
    (h : (m >>= f) s = .ok () r ∨ (m >>= f) s = .err 0 r) :
    ∃ a, m s = .ok a s ∧ (f a s = .ok () r ∨ f a s = .err 0 r) := by
  rcases hm s with ⟨a, ha⟩ | ⟨c, hc, ha⟩
  · refine ⟨a, ha, ?_⟩
    have hbind : (m >>= f) s = f a s := by
      change SolanaM.bind m f s = f a s
      unfold SolanaM.bind
      rw [ha]
    rw [hbind] at h
    exact h
  · exfalso
    have hbind : (m >>= f) s = .err c s := by
      change SolanaM.bind m f s = .err c s
      unfold SolanaM.bind
      rw [ha]
    rw [hbind] at h
    cases h with
    | inl h => cases h
    | inr h =>
      cases h
      exact hc rfl

private theorem Good.state_of_ok {α : Type} {m : SolanaM α} (hm : Good m)
    {s s' : SvmState} {a : α} (h : m s = .ok a s') : s' = s := by
  rcases hm s with ⟨b, hb⟩ | ⟨c, -, hb⟩
  · have heq := hb.symm.trans h
    cases heq
    rfl
  · have heq := hb.symm.trans h
    cases heq

/-- `parse2` returns the first account and the account after it. -/
private theorem parse2_accounts (input authority : Ptr) (s : SvmState)
    (a : AccountView × AccountView × ByteSlice × Ptr)
    (h : Input.parse2 input s = .ok a s)
    (second : AccountView.nextCursor (Input.firstAccount input) s = .ok authority s) :
    a.1 = Input.firstAccount input ∧ a.2.1 = authority := by
  unfold Input.parse2 at h
  simp only [bind_ok_iff] at h
  rcases h with ⟨n, s1, hn, ⟨u, s2, hu, ⟨acc1, s3, hacc1, ⟨after1, s4, -,
    ⟨after, s5, -, ⟨ixLen, s6, -, hfin⟩⟩⟩⟩⟩⟩
  have hs1 : s1 = s := Good.state_of_ok (Good.numAccounts input) hn
  have hs2 : s2 = s := by
    have hstate := Good.state_of_ok (Good.require _ _ (by decide)) hu
    rw [hs1] at hstate
    exact hstate
  rw [hs2] at hacc1
  have hacc : acc1 = authority := by
    have heq := hacc1.symm.trans second
    cases heq
    rfl
  cases hfin
  exact ⟨rfl, hacc⟩

/-- A successful `reserveQuota` run checked the stored authority key. -/
private theorem reserveQuota_authority_key (quota authority : AccountView)
    (sequence amount : UInt64) (state result : SvmState)
    (accepted : SolanaM.runEntry (reserveQuota quota authority sequence amount) state =
      (0, result)) :
    readPubkey state (AccountView.dataPtr quota + authorityOffset) =
      readPubkey state (AccountView.keyPtr authority) := by
  by_cases key : readPubkey state (AccountView.dataPtr quota + authorityOffset) =
      readPubkey state (AccountView.keyPtr authority)
  · exact key
  · exfalso
    have keyCheck := (pubkeyEq_ok_iff (quota + ABI.accDataOffset + authorityOffset)
      (AccountView.keyPtr authority)
      (decide (readPubkey state (quota + ABI.accDataOffset + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority)))
      state state).mpr ⟨rfl, rfl⟩
    by_cases initialized : state.readU64 (quota + ABI.accDataOffset) = 1
    · simp [reserveQuota, requireKeyEq, AccountView.readDataU64, rawLoadU64, Bind.bind,
        SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, SolanaM.runEntry,
        AccountView.dataPtr, initialized,
        show pubkeyEq (quota + ABI.accDataOffset + authorityOffset) authority.keyPtr state = _
          from keyCheck,
        show readPubkey state (quota + ABI.accDataOffset + authorityOffset) ≠
          readPubkey state (AccountView.keyPtr authority) from key,
        Err.incorrectProgramId] at accepted
    · simp [reserveQuota, AccountView.readDataU64, rawLoadU64, Bind.bind, SolanaM.bind,
        SolanaM.require, SolanaM.fail, SolanaM.runEntry, initialized,
        Err.uninitializedAccount] at accepted

/-- Step form of `initializeQuota`: on a version-1 quota it always fails
    with a nonzero code (signer check first, then the version check). -/
private theorem initializeQuota_step (quota authority : AccountView)
    (budget perRequest : UInt64) (state : SvmState) :
    let base := AccountView.dataPtr quota
    initializeQuota quota authority budget perRequest state =
      if state.readU8 (quota + ABI.accIsSignerOffset) = 0 then
        .err Err.missingRequiredSignature state
      else if state.readU64 base ≠ 0 then .err Err.accountAlreadyInitialized state
      else if perRequest != 0 && perRequest <= budget then
        match pubkeyCopy (base + authorityOffset) (AccountView.keyPtr authority) state with
        | .ok _ copied =>
          let limits := (copied.writeU64 (base + budgetOffset) budget).writeU64
            (base + perRequestOffset) perRequest
          let counters := (limits.writeU64 (base + reservedOffset) 0).writeU64
            (base + sequenceOffset) 1
          .ok () (counters.writeU64 (base + 0) 1)
        | .err code next => .err code next
      else .err Err.invalidArgument state := by
  simp only [initializeQuota, AccountView.requireSigner, AccountView.isSigner,
    AccountView.readDataU64, AccountView.writeDataU64, AccountView.dataPtr, rawLoadU8,
    rawLoadU64, rawStoreU64, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require,
    SolanaM.pure, UInt64.add_assoc, UInt64.add_zero]
  by_cases unsigned : state.readU8 (quota + ABI.accIsSignerOffset) = 0
  · simp [unsigned, SolanaM.fail]
  by_cases fresh : state.readU64 (quota + ABI.accDataOffset) = 0
  · by_cases valid : (perRequest != 0 && perRequest <= budget) = true
    · simp [unsigned, fresh, valid, SolanaM.pure]
      cases pubkeyCopy (quota + (ABI.accDataOffset + authorityOffset))
        (AccountView.keyPtr authority) state <;> rfl
    · simp [unsigned, fresh, valid, SolanaM.pure, SolanaM.fail]
  · simp [unsigned, fresh, SolanaM.pure, SolanaM.fail]

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  -- `runEntry` returning `0` means the run was `ok`, or `err 0`.
  have h : entrypoint input state = .ok () result ∨
      entrypoint input state = .err 0 result := by
    unfold SolanaM.runEntry at accepted
    cases hstep : entrypoint input state with
    | ok u s' =>
      cases u
      rw [hstep] at accepted
      cases accepted
      exact Or.inl rfl
    | err c s' =>
      rw [hstep] at accepted
      cases accepted
      exact Or.inr rfl
  -- Peel the entrypoint prefix: every step is `Good`, so each succeeded
  -- with the state unchanged.
  unfold entrypoint at h
  obtain ⟨count, -, h⟩ := Good.peel (Good.numAccounts input) h
  obtain ⟨-, -, h⟩ := Good.peel (Good.require _ _ (by decide)) h
  obtain ⟨⟨quota, auth2, ix, programId⟩, hparse, h⟩ := Good.peel (Good.parse2 input) h
  dsimp only at h
  obtain ⟨hquota, hauth⟩ := parse2_accounts input authority state _ hparse second
  dsimp only at hquota hauth
  rw [hquota, hauth] at h
  obtain ⟨-, -, h⟩ := Good.peel (Good.require _ _ (by decide)) h
  obtain ⟨-, -, h⟩ := Good.peel (Good.requireNonDup _) h
  obtain ⟨-, -, h⟩ := Good.peel (Good.requireNonDup _) h
  obtain ⟨-, -, h⟩ := Good.peel (Good.requireWritable _) h
  obtain ⟨u, hsign, h⟩ := Good.peel (Good.requireSigner authority) h
  cases u
  have signer : state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 :=
    ((requireSigner_ok_iff authority Err.missingRequiredSignature state state).mp hsign).1
  obtain ⟨-, -, h⟩ := Good.peel (Good.requireKeyEq _ _ _ (by decide)) h
  obtain ⟨size, -, h⟩ := Good.peel (Good.dataLen _) h
  obtain ⟨-, -, h⟩ := Good.peel (Good.require _ _ (by decide)) h
  obtain ⟨operation, -, h⟩ := Good.peel (Good.loadU64 _ _) h
  obtain ⟨first, -, h⟩ := Good.peel (Good.loadU64 _ _) h
  obtain ⟨secondArg, -, h⟩ := Good.peel (Good.loadU64 _ _) h
  refine ⟨signer, ?_⟩
  -- Dispatch: initialize cannot succeed on a version-1 quota, and any
  -- other operation fails; so this was a successful reserve.
  by_cases hop1 : (operation == 1) = true
  · exfalso
    rw [hop1] at h
    simp only [↓reduceIte] at h
    have step := initializeQuota_step (Input.firstAccount input) authority first secondArg state
    dsimp only at step
    rw [step] at h
    by_cases unsigned : state.readU8 (Input.firstAccount input + ABI.accIsSignerOffset) = 0
    · rw [ite_eq_left unsigned] at h
      cases h with
      | inl h => cases h
      | inr h =>
        cases h
    · rw [ite_eq_right unsigned, ite_eq_left (by rw [initialized]; decide)] at h
      cases h with
      | inl h => cases h
      | inr h =>
        cases h
  · rw [show (operation == 1) = false from Bool.eq_false_iff.mpr hop1] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hop2 : (operation == 2) = true
    · rw [hop2] at h
      simp only [↓reduceIte] at h
      apply reserveQuota_authority_key _ _ _ _ state result
      unfold SolanaM.runEntry
      cases h with
      | inl h => rw [h]
      | inr h => rw [h]
    · exfalso
      rw [show (operation == 2) = false from Bool.eq_false_iff.mpr hop2] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases h with
      | inl h => cases h
      | inr h =>
        cases h
