import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

/-- A computation whose errors all carry a nonzero code, so a `runEntry`
    result of `0` can only come from success. -/
private def ErrNonzero {α : Type} (m : SolanaM α) : Prop :=
  ∀ s c s', m s = .err c s' → c ≠ 0

namespace ErrNonzero

theorem bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : ErrNonzero m) (hf : ∀ a, ErrNonzero (f a)) : ErrNonzero (m >>= f) := by
  intro s c s' h
  cases hm_eq : m s with
  | err c1 s1 =>
    simp only [Bind.bind, SolanaM.bind, hm_eq] at h
    cases h
    exact hm s c s' hm_eq
  | ok a s1 =>
    simp only [Bind.bind, SolanaM.bind, hm_eq] at h
    exact hf a s1 c s' h

theorem pure {α : Type} (a : α) : ErrNonzero (Pure.pure a : SolanaM α) := by
  intro s c s' h
  cases h

theorem solanaPure {α : Type} (a : α) : ErrNonzero (SolanaM.pure a) := by
  intro s c s' h
  cases h

theorem fail {α : Type} {code : UInt64} (hc : code ≠ 0) :
    ErrNonzero (SolanaM.fail code : SolanaM α) := by
  intro s c s' h
  simp only [SolanaM.fail] at h
  cases h
  exact hc

theorem require (cond : Bool) {code : UInt64} (hc : code ≠ 0) :
    ErrNonzero (SolanaM.require cond code) := by
  unfold SolanaM.require
  cases cond
  · exact fail hc
  · exact solanaPure ()

theorem ite {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α}
    (ht : c → ErrNonzero t) (he : ¬ c → ErrNonzero e) :
    ErrNonzero (if c then t else e) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ht hc
  · simp only [hc, ↓reduceIte]; exact he hc

theorem cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : b = true → ErrNonzero t) (he : b = false → ErrNonzero e) :
    ErrNonzero (if b then t else e) := by
  cases b with
  | true => exact ht rfl
  | false => exact he rfl

theorem rawLoadU8 (ptr : Ptr) : ErrNonzero (rawLoadU8 ptr) := by
  intro s c s' h
  unfold LeanSVM.rawLoadU8 at h
  cases h

theorem rawLoadU64 (ptr : Ptr) : ErrNonzero (rawLoadU64 ptr) := by
  intro s c s' h
  unfold LeanSVM.rawLoadU64 at h
  cases h

theorem rawStoreU64 (ptr v : UInt64) : ErrNonzero (rawStoreU64 ptr v) := by
  intro s c s' h
  unfold LeanSVM.rawStoreU64 at h
  cases h

theorem loadU64 (ptr off : UInt64) : ErrNonzero (loadU64 ptr off) :=
  rawLoadU64 (ptr + off)

theorem numAccounts (input : Ptr) : ErrNonzero (Input.numAccounts input) :=
  rawLoadU64 input

theorem dataLen (acc : AccountView) : ErrNonzero (AccountView.dataLen acc) :=
  rawLoadU64 _

theorem readDataU64 (acc : AccountView) (off : UInt64) :
    ErrNonzero (AccountView.readDataU64 acc off) :=
  rawLoadU64 _

theorem writeDataU64 (acc : AccountView) (off v : UInt64) :
    ErrNonzero (AccountView.writeDataU64 acc off v) :=
  rawStoreU64 _ _

theorem isSigner (acc : AccountView) : ErrNonzero (AccountView.isSigner acc) :=
  bind (rawLoadU8 _) fun _ => pure _

theorem isWritable (acc : AccountView) : ErrNonzero (AccountView.isWritable acc) :=
  bind (rawLoadU8 _) fun _ => pure _

theorem requireSigner (acc : AccountView) :
    ErrNonzero (AccountView.requireSigner acc) :=
  bind (isSigner acc) fun _ => require _ (by decide)

theorem requireWritable (acc : AccountView) :
    ErrNonzero (AccountView.requireWritable acc) :=
  bind (isWritable acc) fun _ => require _ (by decide)

theorem requireNonDup (acc : AccountView) :
    ErrNonzero (AccountView.requireNonDup acc) :=
  bind (rawLoadU8 _) fun _ => require _ (by decide)

theorem pubkeyEq (p1 p2 : Ptr) : ErrNonzero (LeanSVM.pubkeyEq p1 p2) := by
  unfold LeanSVM.pubkeyEq
  refine bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ => pure _

theorem requireKeyEq (p1 p2 : Ptr) (err : UInt64) (herr : err ≠ 0) :
    ErrNonzero (LeanSVM.requireKeyEq p1 p2 err) :=
  bind (pubkeyEq p1 p2) fun _ => require _ herr

theorem pubkeyCopy (dst src : Ptr) : ErrNonzero (LeanSVM.pubkeyCopy dst src) := by
  unfold LeanSVM.pubkeyCopy
  refine bind (rawLoadU64 _) fun _ => bind (rawStoreU64 _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawStoreU64 _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawStoreU64 _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => rawStoreU64 _ _

theorem nextCursor (acc : AccountView) : ErrNonzero (AccountView.nextCursor acc) :=
  bind (rawLoadU8 _) fun _ =>
    cond _ (fun _ => bind (rawLoadU64 _) fun _ => pure _) (fun _ => pure _)

theorem skipAccounts (cursor : Ptr) (rem : UInt64) :
    ErrNonzero (Input.skipAccounts cursor rem) := by
  intro s c s' h
  suffices ∀ n : Nat, ∀ (r : UInt64) (cur : Ptr), r.toNat = n →
      Input.skipAccounts cur r s = .err c s' → c ≠ 0 from
    this rem.toNat rem cursor rfl h
  intro n
  induction n with
  | zero =>
    intro r cur hr hok
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    rw [hr0] at hok
    unfold Input.skipAccounts at hok
    simp only [↓reduceDIte, Pure.pure, SolanaM.pure] at hok
    cases hok
  | succ k ih =>
    intro r cur hr hok
    have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
    unfold Input.skipAccounts at hok
    simp only [hne, ↓reduceDIte, Bind.bind, SolanaM.bind] at hok
    cases hnc : AccountView.nextCursor cur s with
    | err e st =>
      rw [hnc] at hok
      cases hok
      exact nextCursor cur s c s' hnc
    | ok nxt s1 =>
      rw [hnc] at hok
      dsimp only at hok
      have hs1 : s1 = s := PureM.nextCursor cur s nxt s1 hnc
      rw [hs1] at hok
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hrsub : (r - 1).toNat = k := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega
      exact ih (r - 1) nxt hrsub hok

theorem parse2 (input : Ptr) : ErrNonzero (Input.parse2 input) :=
  bind (numAccounts input) fun _ => bind (require _ (by decide)) fun _ =>
  bind (nextCursor _) fun _ => bind (nextCursor _) fun _ =>
  bind (skipAccounts _ _) fun _ => bind (rawLoadU64 _) fun _ => pure _

theorem reserve (budget perRequest reserved expected sequence amount : UInt64) :
    ErrNonzero (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
  unfold Foundra.SpendQuota.reserve
  refine ite _ (fun _ => fail (by decide)) fun _ =>
    ite _ (fun _ => fail (by decide)) fun _ =>
    ite _ (fun _ => fail (by decide)) fun _ =>
    ite _ (fun _ => fail (by decide)) fun _ => solanaPure _

theorem initializeQuota (quota authority : AccountView) (budget perRequest : UInt64) :
    ErrNonzero (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota
  refine bind (requireSigner quota) fun _ =>
    bind (readDataU64 quota 0) fun _ =>
    bind (require _ (by decide)) fun _ =>
    bind (require _ (by decide)) fun _ =>
    bind (pubkeyCopy _ _) fun _ =>
    bind (writeDataU64 quota _ _) fun _ =>
    bind (writeDataU64 quota _ _) fun _ =>
    bind (writeDataU64 quota _ _) fun _ =>
    bind (writeDataU64 quota _ _) fun _ =>
    writeDataU64 quota _ _

theorem reserveQuota (quota authority : AccountView) (sequence amount : UInt64) :
    ErrNonzero (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  unfold Foundra.SpendQuota.reserveQuota
  refine bind (readDataU64 quota 0) fun _ =>
    bind (require _ (by decide)) fun _ =>
    bind (requireKeyEq _ _ _ (by decide)) fun _ =>
    bind (readDataU64 quota _) fun _ =>
    bind (readDataU64 quota _) fun _ =>
    bind (readDataU64 quota _) fun _ =>
    bind (readDataU64 quota _) fun _ =>
    bind (reserve _ _ _ _ sequence amount) fun values => ?_
  obtain ⟨total, following⟩ := values
  exact bind (writeDataU64 quota _ total) fun _ => writeDataU64 quota _ following

theorem entrypoint (input : Ptr) :
    ErrNonzero (Foundra.SpendQuota.entrypoint input) := by
  unfold Foundra.SpendQuota.entrypoint
  refine bind (numAccounts input) fun _ =>
    bind (require _ (by decide)) fun _ =>
    bind (parse2 input) fun parsed => ?_
  obtain ⟨quota, authority, ix, programId⟩ := parsed
  refine bind (require _ (by decide)) fun _ =>
    bind (requireNonDup quota) fun _ =>
    bind (requireNonDup authority) fun _ =>
    bind (requireWritable quota) fun _ =>
    bind (requireSigner authority) fun _ =>
    bind (requireKeyEq _ _ _ (by decide)) fun _ =>
    bind (dataLen quota) fun _ =>
    bind (require _ (by decide)) fun _ =>
    bind (loadU64 ix.ptr 0) fun operation =>
    bind (loadU64 ix.ptr 8) fun first =>
    bind (loadU64 ix.ptr 16) fun second =>
    cond _ (fun _ => initializeQuota quota authority first second) fun _ =>
    cond _ (fun _ => reserveQuota quota authority first second) fun _ =>
    fail (by decide)

end ErrNonzero

/-- Writing one `u64` field inside the 72-byte quota data stays in span. -/
private theorem writeDataU64_within (quota : AccountView) (off v : UInt64)
    (hoff : off.toNat + 8 ≤ 72)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (AccountView.writeDataU64 quota off v) := by
  have haddr : (quota + (ABI.accDataOffset + off)).toNat
      = (AccountView.dataPtr quota).toNat + off.toNat := by
    rw [← UInt64.add_assoc]
    have hdata : quota + ABI.accDataOffset = AccountView.dataPtr quota := rfl
    rw [hdata]
    exact u64_add_toNat_noWrap (by omega)
  refine WritesWithin.weaken (fun x hx => ?_)
    (WritesWithin.writeDataU64 quota off v (by rw [haddr]; omega))
  unfold inSpan at hx ⊢
  rw [haddr] at hx
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  omega

/-- Copying the authority key into bytes `[8, 40)` stays in span. -/
private theorem pubkeyCopy_within (quota authority : AccountView)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (pubkeyCopy (AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset)
        (AccountView.keyPtr authority)) := by
  have hoff8 : Foundra.SpendQuota.authorityOffset.toNat = 8 := rfl
  have haddr : (AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset).toNat
      = (AccountView.dataPtr quota).toNat + 8 :=
    u64_add_toNat_noWrap (by omega)
  refine WritesWithin.weaken (fun x hx => ?_)
    (WritesWithin.pubkeyCopy _ _ (by rw [haddr]; omega))
  unfold inSpan at hx ⊢
  rw [haddr] at hx
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  omega

private theorem initializeQuota_writes (quota authority : AccountView)
    (budget perRequest : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota
  refine WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.requireSigner quota)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota 0)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.require _ _)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.require _ _)) fun _ =>
    WritesWithin.bind (pubkeyCopy_within quota authority fits) fun _ =>
    WritesWithin.bind (writeDataU64_within quota _ _ (by decide) fits) fun _ =>
    WritesWithin.bind (writeDataU64_within quota _ _ (by decide) fits) fun _ =>
    WritesWithin.bind (writeDataU64_within quota _ _ (by decide) fits) fun _ =>
    WritesWithin.bind (writeDataU64_within quota _ _ (by decide) fits) fun _ =>
    writeDataU64_within quota _ _ (by decide) fits

private theorem reserve_pure (budget perRequest reserved expected sequence amount : UInt64) :
    PureM (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
  intro s a s' h
  unfold Foundra.SpendQuota.reserve at h
  split at h
  · simp [SolanaM.fail] at h
  split at h
  · simp [SolanaM.fail] at h
  split at h
  · simp [SolanaM.fail] at h
  split at h
  · simp [SolanaM.fail] at h
  simp [SolanaM.pure] at h
  exact h.2.symm

private theorem reserveQuota_writes (quota authority : AccountView)
    (sequence amount : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  unfold Foundra.SpendQuota.reserveQuota
  refine WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota 0)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.require _ _)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.requireKeyEq _ _ _)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota _)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota _)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota _)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota _)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (reserve_pure _ _ _ _ sequence amount))
      fun values => ?_
  obtain ⟨total, following⟩ := values
  exact WritesWithin.bind (writeDataU64_within quota _ total (by decide) fits) fun _ =>
    writeDataU64_within quota _ following (by decide) fits

/-- The first account returned by `parse2` is `firstAccount input`. -/
private theorem parse2_fst {input : Ptr} {s s' : SvmState}
    {quota authority : AccountView} {ix : ByteSlice} {programId : Ptr}
    (h : Input.parse2 input s = .ok (quota, authority, ix, programId) s') :
    quota = Input.firstAccount input := by
  unfold Input.parse2 at h
  simp only [bind_ok_iff] at h
  obtain ⟨n, s1, -, h⟩ := h
  obtain ⟨-, s2, -, h⟩ := h
  obtain ⟨acc1, s3, -, h⟩ := h
  obtain ⟨after1, s4, -, h⟩ := h
  obtain ⟨after, s5, -, h⟩ := h
  obtain ⟨ixLen, s6, -, h⟩ := h
  cases h
  rfl

/-- Peel a pure first step off a successful bind, keeping the same state. -/
private theorem bind_pure_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hp : PureM m) {s s' : SvmState} {b : β}
    (h : (m >>= f) s = .ok b s') : ∃ a, m s = .ok a s ∧ f a s = .ok b s' := by
  rcases (bind_ok_iff m f b s s').mp h with ⟨a, s1, h1, h2⟩
  have hs1 : s1 = s := hp s a s1 h1
  subst hs1
  exact ⟨a, h1, h2⟩

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  -- A zero exit code cannot come from an error: every error code is nonzero.
  have hok : Foundra.SpendQuota.entrypoint input state = .ok () result := by
    cases h : Foundra.SpendQuota.entrypoint input state with
    | ok u s' =>
      unfold SolanaM.runEntry at accepted
      rw [h] at accepted
      have hs' : s' = result := congrArg Prod.snd accepted
      subst hs'
      cases u
      rfl
    | err c s' =>
      have hc := ErrNonzero.entrypoint input state c s' h
      unfold SolanaM.runEntry at accepted
      rw [h] at accepted
      exact absurd (congrArg Prod.fst accepted) hc
  -- Peel the pure prefix of the entrypoint; the state never changes there.
  unfold Foundra.SpendQuota.entrypoint at hok
  obtain ⟨count, -, hok⟩ := bind_pure_ok (PureM.numAccounts input) hok
  obtain ⟨-, -, hok⟩ := bind_pure_ok (PureM.require _ _) hok
  obtain ⟨⟨quota, authority, ix, programId⟩, hparse, hok⟩ :=
    bind_pure_ok (PureM.parse2 input) hok
  have hquota : quota = Input.firstAccount input := parse2_fst hparse
  obtain ⟨-, -, hok⟩ := bind_pure_ok (PureM.require _ _) hok
  obtain ⟨-, -, hok⟩ := bind_pure_ok (PureM.requireNonDup quota) hok
  obtain ⟨-, -, hok⟩ := bind_pure_ok (PureM.requireNonDup authority) hok
  obtain ⟨-, -, hok⟩ := bind_pure_ok (PureM.requireWritable quota) hok
  obtain ⟨-, -, hok⟩ := bind_pure_ok (PureM.requireSigner authority) hok
  obtain ⟨-, -, hok⟩ := bind_pure_ok (PureM.requireKeyEq _ _ _) hok
  obtain ⟨size, -, hok⟩ := bind_pure_ok (PureM.dataLen quota) hok
  obtain ⟨-, -, hok⟩ := bind_pure_ok (PureM.require _ _) hok
  obtain ⟨operation, -, hok⟩ := bind_pure_ok (PureM.loadU64 ix.ptr 0) hok
  obtain ⟨first, -, hok⟩ := bind_pure_ok (PureM.loadU64 ix.ptr 8) hok
  obtain ⟨second, -, hok⟩ := bind_pure_ok (PureM.loadU64 ix.ptr 16) hok
  have hnot : ¬ inSpan (AccountView.dataPtr quota) 72 addr := by
    rw [hquota]
    unfold inSpan
    have h72 : (72 : UInt64).toNat = 72 := rfl
    rintro ⟨h1, h2⟩
    rcases outside with h | h <;> omega
  have hfits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64 := by
    rw [hquota]; exact fits
  cases hop1 : operation == 1 with
  | true =>
    simp only [hop1, ↓reduceIte] at hok
    exact WritesWithin.readU8_outside
      (initializeQuota_writes quota authority first second hfits) hok hnot
  | false =>
    cases hop2 : operation == 2 with
    | true =>
      simp only [hop1, hop2, ↓reduceIte] at hok
      exact WritesWithin.readU8_outside
        (reserveQuota_writes quota authority first second hfits) hok hnot
    | false =>
      simp [hop1, hop2, SolanaM.fail] at hok
