import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

namespace Foundra.SpendQuota

/-- A computation that never changes state on success, and never changes
    state on an error with code `0` either. -/
private def Pure0 {α : Type} (m : SolanaM α) : Prop :=
  (∀ (s : SvmState) (a : α) (s' : SvmState), m s = .ok a s' → s' = s) ∧
  (∀ (s s' : SvmState), m s = .err 0 s' → s' = s)

private theorem Pure0.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : Pure0 m) (hf : ∀ a, Pure0 (f a)) : Pure0 (m >>= f) := by
  constructor
  · intro s b s' h
    change SolanaM.bind m f s = .ok b s' at h
    unfold SolanaM.bind at h
    cases hms : m s with
    | err c st => rw [hms] at h; cases h
    | ok a s1 =>
      rw [hms] at h
      have hs1 : s1 = s := hm.1 s a s1 hms
      rw [hs1] at h
      exact (hf a).1 s b s' h
  · intro s s' h
    change SolanaM.bind m f s = .err 0 s' at h
    unfold SolanaM.bind at h
    cases hms : m s with
    | err c st =>
      rw [hms] at h
      cases h
      exact hm.2 s s' hms
    | ok a s1 =>
      rw [hms] at h
      have hs1 : s1 = s := hm.1 s a s1 hms
      rw [hs1] at h
      exact (hf a).2 s s' h

private theorem Pure0.pure {α : Type} (a : α) : Pure0 (Pure.pure a : SolanaM α) := by
  constructor
  · intro s b s' h; cases h; rfl
  · intro s s' h; cases h

private theorem Pure0.require (cond : Bool) (code : UInt64) :
    Pure0 (SolanaM.require cond code) := by
  constructor
  · intro s a s' h
    unfold SolanaM.require at h
    cases cond <;> cases h <;> rfl
  · intro s s' h
    unfold SolanaM.require at h
    cases cond <;> cases h <;> rfl

private theorem Pure0.fail (code : UInt64) : Pure0 (SolanaM.fail code : SolanaM Unit) := by
  constructor
  · intro s a s' h; cases h
  · intro s s' h; cases h; rfl

private theorem Pure0.rawLoadU8 (ptr : Ptr) : Pure0 (LeanSVM.rawLoadU8 ptr) := by
  constructor
  · intro s a s' h; cases h; rfl
  · intro s s' h; cases h

private theorem Pure0.rawLoadU64 (ptr : Ptr) : Pure0 (LeanSVM.rawLoadU64 ptr) := by
  constructor
  · intro s a s' h; cases h; rfl
  · intro s s' h; cases h

private theorem Pure0.cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : b = true → Pure0 t) (he : b = false → Pure0 e) :
    Pure0 (if b then t else e) := by
  cases b with
  | true => exact ht rfl
  | false => exact he rfl

private theorem Pure0.isSigner (acc : AccountView) : Pure0 (AccountView.isSigner acc) :=
  Pure0.bind (Pure0.rawLoadU8 _) (fun _ => Pure0.pure _)

private theorem Pure0.isWritable (acc : AccountView) : Pure0 (AccountView.isWritable acc) :=
  Pure0.bind (Pure0.rawLoadU8 _) (fun _ => Pure0.pure _)

private theorem Pure0.requireSigner (acc : AccountView)
    (err : UInt64 := Err.missingRequiredSignature) :
    Pure0 (AccountView.requireSigner acc err) :=
  Pure0.bind (Pure0.isSigner acc) (fun _ => Pure0.require _ _)

private theorem Pure0.requireWritable (acc : AccountView)
    (err : UInt64 := Err.invalidAccountData) :
    Pure0 (AccountView.requireWritable acc err) :=
  Pure0.bind (Pure0.isWritable acc) (fun _ => Pure0.require _ _)

private theorem Pure0.requireNonDup (acc : AccountView)
    (err : UInt64 := Err.invalidAccountData) :
    Pure0 (AccountView.requireNonDup acc err) :=
  Pure0.bind (Pure0.rawLoadU8 _) (fun _ => Pure0.require _ _)

private theorem Pure0.pubkeyEq (p1 p2 : Ptr) : Pure0 (LeanSVM.pubkeyEq p1 p2) := by
  unfold LeanSVM.pubkeyEq
  refine Pure0.bind (Pure0.rawLoadU64 _) fun _ => Pure0.bind (Pure0.rawLoadU64 _) fun _ =>
    Pure0.cond _ (fun _ => Pure0.pure _) fun _ =>
    Pure0.bind (Pure0.rawLoadU64 _) fun _ => Pure0.bind (Pure0.rawLoadU64 _) fun _ =>
    Pure0.cond _ (fun _ => Pure0.pure _) fun _ =>
    Pure0.bind (Pure0.rawLoadU64 _) fun _ => Pure0.bind (Pure0.rawLoadU64 _) fun _ =>
    Pure0.cond _ (fun _ => Pure0.pure _) fun _ =>
    Pure0.bind (Pure0.rawLoadU64 _) fun _ => Pure0.bind (Pure0.rawLoadU64 _) fun _ =>
    Pure0.pure _

private theorem Pure0.requireKeyEq (p1 p2 : Ptr)
    (err : UInt64 := Err.invalidAccountData) :
    Pure0 (LeanSVM.requireKeyEq p1 p2 err) :=
  Pure0.bind (Pure0.pubkeyEq p1 p2) (fun _ => Pure0.require _ _)

private theorem Pure0.dataLen (acc : AccountView) : Pure0 (AccountView.dataLen acc) :=
  Pure0.rawLoadU64 _

private theorem Pure0.loadU64 (ptr : Ptr) (off : UInt64 := 0) :
    Pure0 (LeanSVM.loadU64 ptr off) :=
  Pure0.rawLoadU64 _

private theorem Pure0.numAccounts (input : Ptr) : Pure0 (Input.numAccounts input) :=
  Pure0.rawLoadU64 _

private theorem Pure0.nextCursor (acc : AccountView) :
    Pure0 (AccountView.nextCursor acc) :=
  Pure0.bind (Pure0.rawLoadU8 _) fun _ =>
    Pure0.cond _ (fun _ => Pure0.bind (Pure0.rawLoadU64 _) (fun _ => Pure0.pure _))
      (fun _ => Pure0.pure _)

private theorem Pure0.skipAccounts (cursor : Ptr) (rem : UInt64) :
    Pure0 (Input.skipAccounts cursor rem) := by
  suffices ∀ (n : Nat) (r : UInt64) (c : Ptr), r.toNat = n →
      Pure0 (Input.skipAccounts c r) from this rem.toNat rem cursor rfl
  intro n
  induction n with
  | zero =>
    intro r c hr
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    rw [hr0]
    unfold Input.skipAccounts
    simp only [↓reduceDIte]
    exact Pure0.pure _
  | succ k ih =>
    intro r c hr
    have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hrsub : (r - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega
    unfold Input.skipAccounts
    simp only [hne, ↓reduceDIte]
    exact Pure0.bind (Pure0.nextCursor c) (fun nxt => ih (r - 1) nxt hrsub)

private theorem Pure0.parse2 (input : Ptr) : Pure0 (Input.parse2 input) :=
  Pure0.bind (Pure0.numAccounts input) fun _ => Pure0.bind (Pure0.require _ _) fun _ =>
  Pure0.bind (Pure0.nextCursor _) fun _ => Pure0.bind (Pure0.nextCursor _) fun _ =>
  Pure0.bind (Pure0.skipAccounts _ _) fun _ => Pure0.bind (Pure0.rawLoadU64 _) fun _ =>
  Pure0.pure _


/-- Frame property for a `Unit` computation, covering both success and a
    (hypothetical) error with code `0`, since `runEntry` maps both to `0`. -/
private def Frame (R : UInt64 → Prop) (m : SolanaM Unit) : Prop :=
  ∀ (s s' : SvmState), m s = .ok () s' ∨ m s = .err 0 s' →
    memEqOutside s'.mem s.mem R

private theorem Frame.bind_pure0 {α : Type} {R : UInt64 → Prop}
    {m : SolanaM α} {f : α → SolanaM Unit}
    (hm : Pure0 m) (hf : ∀ a, Frame R (f a)) : Frame R (m >>= f) := by
  intro s s' h
  change SolanaM.bind m f s = .ok () s' ∨ SolanaM.bind m f s = .err 0 s' at h
  unfold SolanaM.bind at h
  cases hms : m s with
  | err c st =>
    rw [hms] at h
    cases h with
    | inl h => cases h
    | inr h =>
      cases h
      have hst : s' = s := hm.2 s s' hms
      rw [hst]
      intro x _
      rfl
  | ok a s1 =>
    rw [hms] at h
    have hs1 : s1 = s := hm.1 s a s1 hms
    rw [hs1] at h
    exact hf a s s' h

private theorem Frame.cond {R : UInt64 → Prop} (b : Bool) {t e : SolanaM Unit}
    (ht : Frame R t) (he : Frame R e) : Frame R (if b then t else e) := by
  cases b with
  | true => exact ht
  | false => exact he

private theorem Frame.fail {R : UInt64 → Prop} (code : UInt64) :
    Frame R (SolanaM.fail code) := by
  intro s s' h
  cases h with
  | inl h => cases h
  | inr h => cases h; intro x _; rfl

private theorem parse2_fst (input : Ptr) (s s' : SvmState)
    (a : AccountView × AccountView × ByteSlice × Ptr)
    (h : Input.parse2 input s = .ok a s') :
    a.1 = Input.firstAccount input ∧ s' = s := by
  have hs' : s' = s := (Pure0.parse2 input).1 s a s' h
  refine ⟨?_, hs'⟩
  unfold Input.parse2 at h
  simp only [bind_ok_iff] at h
  rcases h with ⟨n, s1, -, ⟨u, s2, -, ⟨acc1, s3, -, ⟨after1, s4, -, ⟨after, s5, -,
    ⟨ixLen, s6, -, hfin⟩⟩⟩⟩⟩⟩
  cases hfin
  rfl

private theorem reserveQuotaStepAux (quota authority : AccountView) (sequence amount : UInt64)
    (state : SvmState) :
    let base := AccountView.dataPtr quota
    reserveQuota quota authority sequence amount state =
      if state.readU64 base ≠ 1 then .err Err.uninitializedAccount state
      else if readPubkey state (base + authorityOffset) ≠ readPubkey state (AccountView.keyPtr authority)
        then .err Err.incorrectProgramId state
      else match reserve (state.readU64 (base + budgetOffset))
          (state.readU64 (base + perRequestOffset)) (state.readU64 (base + reservedOffset))
          (state.readU64 (base + sequenceOffset)) sequence amount state with
        | .ok values next =>
          .ok () ((next.writeU64 (base + reservedOffset) values.1).writeU64 (base + sequenceOffset) values.2)
        | .err code next => .err code next := by
  let keyPtr := quota + ABI.accDataOffset + authorityOffset
  have keyCheck := (pubkeyEq_ok_iff keyPtr (AccountView.keyPtr authority)
    (decide (readPubkey state keyPtr = readPubkey state (AccountView.keyPtr authority)))
    state state).mpr ⟨rfl, rfl⟩
  by_cases initialized : state.readU64 (quota + ABI.accDataOffset) = 1
  · by_cases key : readPubkey state keyPtr = readPubkey state (AccountView.keyPtr authority)
    · simp [reserveQuota, requireKeyEq, AccountView.readDataU64, AccountView.writeDataU64, rawLoadU64,
        rawStoreU64, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, ← UInt64.add_assoc,
        AccountView.dataPtr, initialized,
        show pubkeyEq (quota + ABI.accDataOffset + authorityOffset) authority.keyPtr state = _ from keyCheck,
        key, show readPubkey state (quota + ABI.accDataOffset + authorityOffset) = _ from key]
      let base := quota + ABI.accDataOffset
      generalize reserve (state.readU64 (base + budgetOffset)) (state.readU64 (base + perRequestOffset))
        (state.readU64 (base + reservedOffset)) (state.readU64 (base + sequenceOffset)) sequence amount state = outcome
      cases outcome <;> rfl
    · simp [reserveQuota, requireKeyEq, AccountView.readDataU64, rawLoadU64, Bind.bind,
        SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, AccountView.dataPtr, initialized,
        show pubkeyEq (quota + ABI.accDataOffset + authorityOffset) authority.keyPtr state = _ from keyCheck,
        key, show readPubkey state (quota + ABI.accDataOffset + authorityOffset) ≠ _ from key]
  · simp [reserveQuota, AccountView.readDataU64, rawLoadU64, Bind.bind, SolanaM.bind,
      SolanaM.require, SolanaM.fail, AccountView.dataPtr, initialized]

private theorem reserveErrorAux (budget cap reserved expected sequence amount code : UInt64)
    (state next : SvmState) (failed : reserve budget cap reserved expected sequence amount state = .err code next) :
    code ≠ 0 ∧ next = state := by
  unfold reserve at failed
  split at failed
  · cases failed; exact ⟨by decide, rfl⟩
  · split at failed
    · cases failed; exact ⟨by decide, rfl⟩
    · split at failed
      · cases failed; exact ⟨by decide, rfl⟩
      · split at failed
        · cases failed; exact ⟨by decide, rfl⟩
        · cases failed

private theorem reserveQuota_writes_within (quota authority : AccountView) (sequence amount : UInt64)
    (state result : SvmState) (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (reserveQuota quota authority sequence amount) state = (0, result))
    (x : UInt64) (hx : ¬ inSpan (AccountView.dataPtr quota) 72 x) :
    result.mem x = state.mem x := by
  have step := reserveQuotaStepAux quota authority sequence amount state
  unfold SolanaM.runEntry at accepted
  by_cases initialized : state.readU64 (AccountView.dataPtr quota) = 1
  · by_cases key : readPubkey state (AccountView.dataPtr quota + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority)
    · simp only [initialized, key, ne_self_iff_false, ↓reduceIte] at step
      cases outcome : reserve (state.readU64 (AccountView.dataPtr quota + budgetOffset))
          (state.readU64 (AccountView.dataPtr quota + perRequestOffset))
          (state.readU64 (AccountView.dataPtr quota + reservedOffset))
          (state.readU64 (AccountView.dataPtr quota + sequenceOffset)) sequence amount state with
      | err code next =>
        have rejected := reserveErrorAux _ _ _ _ _ _ _ _ _ outcome
        rw [step, outcome] at accepted
        exact (rejected.1 (congrArg Prod.fst accepted)).elim
      | ok values next =>
        obtain ⟨total, following⟩ := values
        obtain ⟨_, _, _, _, _, _, _, sameState⟩ :=
          successfulReservation _ _ _ _ _ _ _ _ _ _ outcome
        rw [step, outcome, sameState] at accepted
        have resultEq : result =
            (state.writeU64 (AccountView.dataPtr quota + reservedOffset) total).writeU64
              (AccountView.dataPtr quota + sequenceOffset) following :=
          (congrArg Prod.snd accepted).symm
        rw [resultEq]
        have hr : (reservedOffset : UInt64).toNat = 56 := rfl
        have hs : (sequenceOffset : UInt64).toNat = 64 := rfl
        have h72 : (72 : UInt64).toNat = 72 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hbase : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64 := fits
        have off1 : (AccountView.dataPtr quota + reservedOffset).toNat =
            (AccountView.dataPtr quota).toNat + 56 := by
          rw [u64_add_toNat_noWrap (by omega)]; rfl
        have off2 : (AccountView.dataPtr quota + sequenceOffset).toNat =
            (AccountView.dataPtr quota).toNat + 64 := by
          rw [u64_add_toNat_noWrap (by omega)]; rfl
        rw [mem_writeU64_outside_span _ _ x _ (by omega)
          (fun hin => hx (by unfold inSpan at hin ⊢; omega)),
          mem_writeU64_outside_span _ _ x _ (by omega)
          (fun hin => hx (by unfold inSpan at hin ⊢; omega))]
    · rw [show reserveQuota quota authority sequence amount state = .err Err.incorrectProgramId state by
        simpa [initialized, key] using step] at accepted
      simp [Err.incorrectProgramId] at accepted
  · rw [show reserveQuota quota authority sequence amount state = .err Err.uninitializedAccount state by
      simpa [initialized] using step] at accepted
    simp [Err.uninitializedAccount] at accepted

private theorem initializeQuotaStepAux (quota authority : AccountView) (budget perRequest : UInt64)
    (state : SvmState) :
    let base := AccountView.dataPtr quota
    initializeQuota quota authority budget perRequest state =
      if state.readU8 (quota + ABI.accIsSignerOffset) = 0 then .err Err.missingRequiredSignature state
      else if state.readU64 base ≠ 0 then .err Err.accountAlreadyInitialized state
      else if perRequest != 0 && perRequest <= budget then
        match pubkeyCopy (base + authorityOffset) (AccountView.keyPtr authority) state with
        | .ok _ copied =>
          let limits := (copied.writeU64 (base + budgetOffset) budget).writeU64 (base + perRequestOffset) perRequest
          let counters := (limits.writeU64 (base + reservedOffset) 0).writeU64 (base + sequenceOffset) 1
          .ok () (counters.writeU64 (base + 0) 1)
        | .err code next => .err code next
      else .err Err.invalidArgument state := by
  simp only [initializeQuota, AccountView.requireSigner, AccountView.isSigner, AccountView.readDataU64,
    AccountView.writeDataU64, AccountView.dataPtr, rawLoadU8, rawLoadU64, rawStoreU64, Bind.bind, Pure.pure,
    SolanaM.bind, SolanaM.require, SolanaM.pure, UInt64.add_assoc, UInt64.add_zero]
  by_cases unsigned : state.readU8 (quota + ABI.accIsSignerOffset) = 0
  · simp [unsigned, SolanaM.fail]
  by_cases fresh : state.readU64 (quota + ABI.accDataOffset) = 0
  · by_cases valid : (perRequest != 0 && perRequest <= budget) = true
    · simp [unsigned, fresh, valid, SolanaM.pure]
      cases pubkeyCopy (quota + (ABI.accDataOffset + authorityOffset)) (AccountView.keyPtr authority) state <;> rfl
    · simp [unsigned, fresh, valid, SolanaM.pure, SolanaM.fail]
  · simp [unsigned, fresh, SolanaM.pure, SolanaM.fail]


private theorem pubkeyCopy_never_err (dst src : Ptr) (s s' : SvmState) (code : UInt64) :
    pubkeyCopy dst src s ≠ .err code s' := by
  intro h
  unfold pubkeyCopy at h
  simp [Bind.bind, SolanaM.bind, rawLoadU64, rawStoreU64] at h

private theorem reserveQuota_frame (quota authority : AccountView) (sequence amount : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    Frame (inSpan (AccountView.dataPtr quota) 72)
      (reserveQuota quota authority sequence amount) := by
  intro state result h
  cases h with
  | inl hok =>
    intro x hx
    apply reserveQuota_writes_within quota authority sequence amount state result fits _ x hx
    unfold SolanaM.runEntry
    rw [hok]
  | inr herr =>
    exfalso
    have step := reserveQuotaStepAux quota authority sequence amount state
    by_cases initialized : state.readU64 (AccountView.dataPtr quota) = 1
    · by_cases key : readPubkey state (AccountView.dataPtr quota + authorityOffset) =
          readPubkey state (AccountView.keyPtr authority)
      · simp only [initialized, key, ne_self_iff_false, ↓reduceIte] at step
        rw [step] at herr
        cases outcome : reserve (state.readU64 (AccountView.dataPtr quota + budgetOffset))
            (state.readU64 (AccountView.dataPtr quota + perRequestOffset))
            (state.readU64 (AccountView.dataPtr quota + reservedOffset))
            (state.readU64 (AccountView.dataPtr quota + sequenceOffset)) sequence amount state with
        | err code next =>
          rw [outcome] at herr
          simp only [SvmStep.err.injEq] at herr
          exact (reserveErrorAux _ _ _ _ _ _ _ _ _ outcome).1 herr.1
        | ok values next =>
          rw [outcome] at herr
          cases herr
      · rw [show reserveQuota quota authority sequence amount state =
            .err Err.incorrectProgramId state by simpa [initialized, key] using step] at herr
        simp only [SvmStep.err.injEq] at herr
        exact absurd herr.1 (by decide)
    · rw [show reserveQuota quota authority sequence amount state =
          .err Err.uninitializedAccount state by simpa [initialized] using step] at herr
      simp only [SvmStep.err.injEq] at herr
      exact absurd herr.1 (by decide)

private theorem initializeQuota_frame (quota authority : AccountView) (budget perRequest : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    Frame (inSpan (AccountView.dataPtr quota) 72)
      (initializeQuota quota authority budget perRequest) := by
  intro state result h
  have step := initializeQuotaStepAux quota authority budget perRequest state
  cases h with
  | inl accepted =>
    intro x hx
    rw [step] at accepted
    dsimp only at accepted
    split at accepted
    · contradiction
    split at accepted
    · contradiction
    split at accepted
    · rename_i valid
      cases hcopy : pubkeyCopy (AccountView.dataPtr quota + authorityOffset)
          (AccountView.keyPtr authority) state with
      | err code next => rw [hcopy] at accepted; contradiction
      | ok u copied =>
        rw [hcopy] at accepted
        cases accepted
        have hbase : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64 := fits
        have hr : (reservedOffset : UInt64).toNat = 56 := rfl
        have hs : (sequenceOffset : UInt64).toNat = 64 := rfl
        have hb : (budgetOffset : UInt64).toNat = 40 := rfl
        have hp : (perRequestOffset : UInt64).toNat = 48 := rfl
        have ha : (authorityOffset : UInt64).toNat = 8 := rfl
        have h72 : (72 : UInt64).toNat = 72 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have h32 : (32 : UInt64).toNat = 32 := rfl
        have off : ∀ o : UInt64, o.toNat ≤ 64 →
            (AccountView.dataPtr quota + o).toNat = (AccountView.dataPtr quota).toNat + o.toNat :=
          fun o ho => u64_add_toNat_noWrap (by omega)
        simp only [UInt64.add_zero]
        rw [mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => hx (by unfold inSpan at hin ⊢; omega)),
          mem_writeU64_outside_span _ _ x _ (by rw [off _ (by omega)]; omega)
            (fun hin => hx (by unfold inSpan at hin ⊢; rw [off _ (by omega)] at hin; omega)),
          mem_writeU64_outside_span _ _ x _ (by rw [off _ (by omega)]; omega)
            (fun hin => hx (by unfold inSpan at hin ⊢; rw [off _ (by omega)] at hin; omega)),
          mem_writeU64_outside_span _ _ x _ (by rw [off _ (by omega)]; omega)
            (fun hin => hx (by unfold inSpan at hin ⊢; rw [off _ (by omega)] at hin; omega)),
          mem_writeU64_outside_span _ _ x _ (by rw [off _ (by omega)]; omega)
            (fun hin => hx (by unfold inSpan at hin ⊢; rw [off _ (by omega)] at hin; omega))]
        have hd : (AccountView.dataPtr quota + authorityOffset).toNat + 32 ≤ 2 ^ 64 := by
          rw [off _ (by omega)]; omega
        have hxcopy : ¬ inSpan (AccountView.dataPtr quota + authorityOffset) 32 x := by
          intro hin
          apply hx
          unfold inSpan at hin ⊢
          rw [off _ (by omega)] at hin
          omega
        exact WritesWithin.pubkeyCopy _ _ hd state () copied hcopy x hxcopy
    · contradiction
  | inr herr =>
    exfalso
    rw [step] at herr
    dsimp only at herr
    split at herr
    · simp only [SvmStep.err.injEq] at herr
      exact absurd herr.1 (by decide)
    split at herr
    · simp only [SvmStep.err.injEq] at herr
      exact absurd herr.1 (by decide)
    split at herr
    · cases hcopy : pubkeyCopy (AccountView.dataPtr quota + authorityOffset)
          (AccountView.keyPtr authority) state with
      | err code next =>
        rw [hcopy] at herr
        exact pubkeyCopy_never_err _ _ _ _ _ hcopy
      | ok u copied =>
        rw [hcopy] at herr
        cases herr
    · simp only [SvmStep.err.injEq] at herr
      exact absurd herr.1 (by decide)

private theorem Frame.bind_parse2 {R : UInt64 → Prop} {input : Ptr}
    {cont : AccountView × AccountView × ByteSlice × Ptr → SolanaM Unit}
    (hf : ∀ (authority : AccountView) (ix : ByteSlice) (programId : Ptr),
      Frame R (cont (Input.firstAccount input, authority, ix, programId))) :
    Frame R (Input.parse2 input >>= cont) := by
  intro s s' h
  change SolanaM.bind (Input.parse2 input) cont s = .ok () s' ∨
    SolanaM.bind (Input.parse2 input) cont s = .err 0 s' at h
  unfold SolanaM.bind at h
  cases hms : Input.parse2 input s with
  | err c st =>
    rw [hms] at h
    cases h with
    | inl h => cases h
    | inr h =>
      cases h
      have hst : s' = s := (Pure0.parse2 input).2 s s' hms
      rw [hst]
      intro x _
      rfl
  | ok a s1 =>
    rw [hms] at h
    obtain ⟨hfst, hs1⟩ := parse2_fst input s s1 a hms
    obtain ⟨quota, authority, ix, programId⟩ := a
    simp only [] at hfst
    subst hfst
    rw [hs1] at h
    exact hf authority ix programId s s' h

private theorem entrypoint_frame (input : Ptr)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64) :
    Frame (inSpan (AccountView.dataPtr (Input.firstAccount input)) 72)
      (entrypoint input) := by
  unfold entrypoint
  refine Frame.bind_pure0 (Pure0.numAccounts input) fun count => ?_
  refine Frame.bind_pure0 (Pure0.require _ _) fun _ => ?_
  refine Frame.bind_parse2 fun authority ix programId => ?_
  dsimp only
  refine Frame.bind_pure0 (Pure0.require _ _) fun _ => ?_
  refine Frame.bind_pure0 (Pure0.requireNonDup _) fun _ => ?_
  refine Frame.bind_pure0 (Pure0.requireNonDup _) fun _ => ?_
  refine Frame.bind_pure0 (Pure0.requireWritable _) fun _ => ?_
  refine Frame.bind_pure0 (Pure0.requireSigner _) fun _ => ?_
  refine Frame.bind_pure0 (Pure0.requireKeyEq _ _ _) fun _ => ?_
  refine Frame.bind_pure0 (Pure0.dataLen _) fun size => ?_
  refine Frame.bind_pure0 (Pure0.require _ _) fun _ => ?_
  refine Frame.bind_pure0 (Pure0.loadU64 _ _) fun operation => ?_
  refine Frame.bind_pure0 (Pure0.loadU64 _ _) fun a => ?_
  refine Frame.bind_pure0 (Pure0.loadU64 _ _) fun b => ?_
  exact Frame.cond _ (initializeQuota_frame _ _ _ _ fits)
    (Frame.cond _ (reserveQuota_frame _ _ _ _ fits) (Frame.fail _))

end Foundra.SpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  have hframe := Foundra.SpendQuota.entrypoint_frame input fits state result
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
  have hmem := hframe h addr (by
    intro hin
    unfold inSpan at hin
    have h72 : (72 : UInt64).toNat = 72 := rfl
    omega)
  exact hmem
