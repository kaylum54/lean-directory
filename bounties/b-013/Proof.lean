import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

/-- Every error code this computation can produce is nonzero. -/
private def ErrNe {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s : SvmState) (c : UInt64) (s' : SvmState), m s = .err c s' → c ≠ 0

private theorem ErrNe.pure {α : Type} (a : α) : ErrNe (Pure.pure a : SolanaM α) := by
  intro s c s' h
  cases h

private theorem ErrNe.solanaPure {α : Type} (a : α) : ErrNe (SolanaM.pure a) := by
  intro s c s' h
  cases h

private theorem ErrNe.fail {α : Type} {code : UInt64} (hc : code ≠ 0) :
    ErrNe (SolanaM.fail code : SolanaM α) := by
  intro s c s' h
  cases h
  exact hc

private theorem ErrNe.require {cond : Bool} {code : UInt64} (hc : code ≠ 0) :
    ErrNe (SolanaM.require cond code) := by
  intro s c s' h
  cases hcond : cond with
  | true => simp [SolanaM.require, hcond, SolanaM.pure] at h
  | false =>
    simp [SolanaM.require, hcond, SolanaM.fail] at h
    obtain ⟨rfl, -⟩ := h
    exact hc

private theorem ErrNe.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : ErrNe m) (hf : ∀ a, ErrNe (f a)) : ErrNe (m >>= f) := by
  intro s c s' h
  change SolanaM.bind m f s = .err c s' at h
  unfold SolanaM.bind at h
  cases hm_eq : m s with
  | err c1 s1 =>
    rw [hm_eq] at h
    cases h
    exact hm s _ _ hm_eq
  | ok a s1 =>
    rw [hm_eq] at h
    exact hf a s1 c s' h

private theorem ErrNe.ite {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α}
    (ht : c → ErrNe t) (he : ¬ c → ErrNe e) : ErrNe (if c then t else e) := by
  intro s code s' h
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    exact ht hc s code s' h
  · simp only [hc, ↓reduceIte] at h
    exact he hc s code s' h

private theorem ErrNe.cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : b = true → ErrNe t) (he : b = false → ErrNe e) :
    ErrNe (if b then t else e) :=
  ErrNe.ite (b = true) ht (fun h => he (Bool.eq_false_iff.mpr h))

private theorem ErrNe.rawLoadU8 (ptr : Ptr) : ErrNe (rawLoadU8 ptr) := by
  intro s c s' h
  cases h

private theorem ErrNe.rawLoadU64 (ptr : Ptr) : ErrNe (rawLoadU64 ptr) := by
  intro s c s' h
  cases h

private theorem ErrNe.rawStoreU64 (ptr v : UInt64) : ErrNe (rawStoreU64 ptr v) := by
  intro s c s' h
  cases h

private theorem ErrNe.pubkeyEq (p1 p2 : Ptr) : ErrNe (pubkeyEq p1 p2) := by
  unfold LeanSVM.pubkeyEq
  refine ErrNe.bind (ErrNe.rawLoadU64 _) fun _ => ErrNe.bind (ErrNe.rawLoadU64 _) fun _ =>
    ErrNe.cond _ (fun _ => ErrNe.pure _) fun _ =>
    ErrNe.bind (ErrNe.rawLoadU64 _) fun _ => ErrNe.bind (ErrNe.rawLoadU64 _) fun _ =>
    ErrNe.cond _ (fun _ => ErrNe.pure _) fun _ =>
    ErrNe.bind (ErrNe.rawLoadU64 _) fun _ => ErrNe.bind (ErrNe.rawLoadU64 _) fun _ =>
    ErrNe.cond _ (fun _ => ErrNe.pure _) fun _ =>
    ErrNe.bind (ErrNe.rawLoadU64 _) fun _ => ErrNe.bind (ErrNe.rawLoadU64 _) fun _ =>
    ErrNe.pure _

private theorem ErrNe.pubkeyCopy (dst src : Ptr) : ErrNe (pubkeyCopy dst src) := by
  unfold LeanSVM.pubkeyCopy
  refine ErrNe.bind (ErrNe.rawLoadU64 _) fun _ => ErrNe.bind (ErrNe.rawStoreU64 _ _) fun _ =>
    ErrNe.bind (ErrNe.rawLoadU64 _) fun _ => ErrNe.bind (ErrNe.rawStoreU64 _ _) fun _ =>
    ErrNe.bind (ErrNe.rawLoadU64 _) fun _ => ErrNe.bind (ErrNe.rawStoreU64 _ _) fun _ =>
    ErrNe.bind (ErrNe.rawLoadU64 _) fun _ => ErrNe.rawStoreU64 _ _

private theorem ErrNe.requireKeyEq (p1 p2 : Ptr) {err : UInt64} (herr : err ≠ 0) :
    ErrNe (requireKeyEq p1 p2 err) := by
  unfold LeanSVM.requireKeyEq
  exact ErrNe.bind (ErrNe.pubkeyEq p1 p2) fun _ => ErrNe.require herr

private theorem ErrNe.requireSigner (acc : AccountView) :
    ErrNe (AccountView.requireSigner acc) := by
  unfold AccountView.requireSigner AccountView.isSigner
  exact ErrNe.bind (ErrNe.bind (ErrNe.rawLoadU8 _) fun _ => ErrNe.pure _) fun _ =>
    ErrNe.require (by decide)

private theorem ErrNe.requireWritable (acc : AccountView) :
    ErrNe (AccountView.requireWritable acc) := by
  unfold AccountView.requireWritable AccountView.isWritable
  exact ErrNe.bind (ErrNe.bind (ErrNe.rawLoadU8 _) fun _ => ErrNe.pure _) fun _ =>
    ErrNe.require (by decide)

private theorem ErrNe.requireNonDup (acc : AccountView) :
    ErrNe (AccountView.requireNonDup acc) := by
  unfold AccountView.requireNonDup
  exact ErrNe.bind (ErrNe.rawLoadU8 _) fun _ => ErrNe.require (by decide)

private theorem ErrNe.nextCursor (acc : AccountView) :
    ErrNe (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  exact ErrNe.bind (ErrNe.rawLoadU8 _) fun _ =>
    ErrNe.cond _ (fun _ => ErrNe.bind (ErrNe.rawLoadU64 _) fun _ => ErrNe.pure _)
      (fun _ => ErrNe.pure _)

private theorem ErrNe.skipAccounts (cursor : Ptr) (rem : UInt64) :
    ErrNe (Input.skipAccounts cursor rem) := by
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
      dsimp only at hok
      cases hok
      exact ErrNe.nextCursor cur s _ _ hnc
    | ok nxt s1 =>
      rw [hnc] at hok
      dsimp only at hok
      have hs1 : s = s1 := (PureM.nextCursor cur s nxt s1 hnc).symm
      subst hs1
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hrsub : (r - 1).toNat = k := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega
      exact ih (r - 1) nxt hrsub hok

private theorem ErrNe.parse2 (input : Ptr) : ErrNe (Input.parse2 input) := by
  unfold Input.parse2 Input.numAccounts
  refine ErrNe.bind (ErrNe.rawLoadU64 _) fun _ =>
    ErrNe.bind (ErrNe.require (by decide)) fun _ =>
    ErrNe.bind (ErrNe.nextCursor _) fun _ =>
    ErrNe.bind (ErrNe.nextCursor _) fun _ =>
    ErrNe.bind (ErrNe.skipAccounts _ _) fun _ =>
    ErrNe.bind (ErrNe.rawLoadU64 _) fun _ => ErrNe.pure _

private theorem ErrNe.reserve (budget perRequest reserved expected sequence amount : UInt64) :
    ErrNe (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
  unfold Foundra.SpendQuota.reserve
  refine ErrNe.ite _ (fun _ => ErrNe.fail (by decide)) fun _ =>
    ErrNe.ite _ (fun _ => ErrNe.fail (by decide)) fun _ =>
    ErrNe.ite _ (fun _ => ErrNe.fail (by decide)) fun _ =>
    ErrNe.ite _ (fun _ => ErrNe.fail (by decide)) fun _ =>
    ErrNe.solanaPure _

private theorem ErrNe.initializeQuota (quota authority : AccountView)
    (budget perRequest : UInt64) :
    ErrNe (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota AccountView.readDataU64 AccountView.writeDataU64
  refine ErrNe.bind (ErrNe.requireSigner quota) fun _ =>
    ErrNe.bind (ErrNe.rawLoadU64 _) fun _ =>
    ErrNe.bind (ErrNe.require (by decide)) fun _ =>
    ErrNe.bind (ErrNe.require (by decide)) fun _ =>
    ErrNe.bind (ErrNe.pubkeyCopy _ _) fun _ =>
    ErrNe.bind (ErrNe.rawStoreU64 _ _) fun _ =>
    ErrNe.bind (ErrNe.rawStoreU64 _ _) fun _ =>
    ErrNe.bind (ErrNe.rawStoreU64 _ _) fun _ =>
    ErrNe.bind (ErrNe.rawStoreU64 _ _) fun _ =>
    ErrNe.rawStoreU64 _ _

private theorem ErrNe.reserveQuota (quota authority : AccountView)
    (sequence amount : UInt64) :
    ErrNe (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  unfold Foundra.SpendQuota.reserveQuota AccountView.readDataU64 AccountView.writeDataU64
  refine ErrNe.bind (ErrNe.rawLoadU64 _) fun _ =>
    ErrNe.bind (ErrNe.require (by decide)) fun _ =>
    ErrNe.bind (ErrNe.requireKeyEq _ _ (by decide)) fun _ =>
    ErrNe.bind (ErrNe.rawLoadU64 _) fun _ =>
    ErrNe.bind (ErrNe.rawLoadU64 _) fun _ =>
    ErrNe.bind (ErrNe.rawLoadU64 _) fun _ =>
    ErrNe.bind (ErrNe.rawLoadU64 _) fun _ =>
    ErrNe.bind (ErrNe.reserve _ _ _ _ _ _) fun values =>
    ?_
  obtain ⟨total, following⟩ := values
  exact ErrNe.bind (ErrNe.rawStoreU64 _ _) fun _ => ErrNe.rawStoreU64 _ _

private theorem ErrNe.entrypoint (input : Ptr) :
    ErrNe (Foundra.SpendQuota.entrypoint input) := by
  unfold Foundra.SpendQuota.entrypoint Input.numAccounts AccountView.dataLen loadU64
  refine ErrNe.bind (ErrNe.rawLoadU64 _) fun _ =>
    ErrNe.bind (ErrNe.require (by decide)) fun _ =>
    ErrNe.bind (ErrNe.parse2 input) fun parsed =>
    ?_
  obtain ⟨quota, authority, ix, programId⟩ := parsed
  refine ErrNe.bind (ErrNe.require (by decide)) fun _ =>
    ErrNe.bind (ErrNe.requireNonDup quota) fun _ =>
    ErrNe.bind (ErrNe.requireNonDup authority) fun _ =>
    ErrNe.bind (ErrNe.requireWritable quota) fun _ =>
    ErrNe.bind (ErrNe.requireSigner authority) fun _ =>
    ErrNe.bind (ErrNe.requireKeyEq _ _ (by decide)) fun _ =>
    ErrNe.bind (ErrNe.rawLoadU64 _) fun _ =>
    ErrNe.bind (ErrNe.require (by decide)) fun _ =>
    ErrNe.bind (ErrNe.rawLoadU64 _) fun _ =>
    ErrNe.bind (ErrNe.rawLoadU64 _) fun _ =>
    ErrNe.bind (ErrNe.rawLoadU64 _) fun _ =>
    ErrNe.ite _ (fun _ => ErrNe.initializeQuota quota authority _ _) fun _ =>
    ErrNe.ite _ (fun _ => ErrNe.reserveQuota quota authority _ _) fun _ =>
    ErrNe.fail (by decide)


/-- The first account returned by `parse2` is `Input.firstAccount input`, and parsing is pure. -/
private theorem parse2_fst {input : Ptr} {state : SvmState}
    {q a : AccountView} {ix : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : Input.parse2 input state = .ok (q, a, ix, pid) s') :
    q = Input.firstAccount input ∧ s' = state := by
  unfold Input.parse2 at h
  simp only [bind_ok_iff] at h
  obtain ⟨n, s1, hn, _, s2, hreq, a1, s3, ha1, after1, s4, hafter1,
    after, s5, hafter, ixLen, s6, hixLen, hpure⟩ := h
  have hs1 : state = s1 := (PureM.numAccounts input state n s1 hn).symm
  subst hs1
  have hs2 : state = s2 := (PureM.require _ _ state _ s2 hreq).symm
  subst hs2
  have hs3 : state = s3 := (PureM.nextCursor _ state a1 s3 ha1).symm
  subst hs3
  have hs4 : state = s4 := (PureM.nextCursor _ state after1 s4 hafter1).symm
  subst hs4
  have hs5 : state = s5 := (PureM.skipAccounts _ _ state after s5 hafter).symm
  subst hs5
  have hs6 : state = s6 := (PureM.rawLoadU64 _ state ixLen s6 hixLen).symm
  subst hs6
  simp only [pure_ok_iff, Prod.mk.injEq] at hpure
  obtain ⟨⟨hq, -, -, -⟩, hs'⟩ := hpure
  exact ⟨hq, hs'⟩

private theorem pureM_requireSigner (acc : AccountView) :
    PureM (AccountView.requireSigner acc) := by
  unfold AccountView.requireSigner
  exact PureM.bind (PureM.isSigner acc) fun _ => PureM.require _ _

private theorem pureM_requireWritable (acc : AccountView) :
    PureM (AccountView.requireWritable acc) := by
  unfold AccountView.requireWritable
  exact PureM.bind (PureM.isWritable acc) fun _ => PureM.require _ _

private theorem pureM_requireNonDup (acc : AccountView) :
    PureM (AccountView.requireNonDup acc) := by
  unfold AccountView.requireNonDup
  exact PureM.bind (PureM.rawLoadU8 acc) fun _ => PureM.require _ _

private theorem pureM_reserve (budget perRequest reserved expected sequence amount : UInt64) :
    PureM (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
  unfold Foundra.SpendQuota.reserve
  exact PureM.ite _ (fun _ => PureM.fail _) fun _ =>
    PureM.ite _ (fun _ => PureM.fail _) fun _ =>
    PureM.ite _ (fun _ => PureM.fail _) fun _ =>
    PureM.ite _ (fun _ => PureM.fail _) fun _ =>
    PureM.solanaPure _

/-- A `writeDataU64` at an offset inside the 72-byte quota data writes only within that span. -/
private theorem writesWithin_writeDataU64 {quota : AccountView} {off v : UInt64}
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (hoff : off.toNat + 8 ≤ 72) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (AccountView.writeDataU64 quota off v) := by
  have haddr : (quota + (ABI.accDataOffset + off)).toNat =
      (AccountView.dataPtr quota).toNat + off.toNat := by
    show (quota + (88 + off)).toNat = (quota + 88).toNat + off.toNat
    rw [← UInt64.add_assoc]
    apply u64_add_toNat_noWrap
    show (quota + 88).toNat + off.toNat < 2 ^ 64
    change (AccountView.dataPtr quota).toNat + off.toNat < 2 ^ 64
    omega
  refine WritesWithin.weaken ?_ (WritesWithin.writeDataU64 quota off v (by rw [haddr]; omega))
  intro x hx
  unfold inSpan at hx ⊢
  rw [haddr] at hx
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  rw [h8n] at hx
  rw [h72]
  omega

/-- Copying the authority pubkey into offset 8 writes only within the 72-byte quota data. -/
private theorem writesWithin_pubkeyCopy {quota authority : AccountView}
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (pubkeyCopy (AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset)
        (AccountView.keyPtr authority)) := by
  have h8 : (Foundra.SpendQuota.authorityOffset).toNat = 8 := rfl
  have hdst : (AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset).toNat =
      (AccountView.dataPtr quota).toNat + 8 := by
    rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]
  refine WritesWithin.weaken ?_ (WritesWithin.pubkeyCopy _ _ (by rw [hdst]; omega))
  intro x hx
  unfold inSpan at hx ⊢
  rw [hdst] at hx
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  rw [h32] at hx
  rw [h72]
  omega

private theorem writesWithin_initializeQuota (quota authority : AccountView)
    (budget perRequest : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota
  refine WritesWithin.bind (WritesWithin.of_pureM_any _ (pureM_requireSigner quota)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota 0)) fun _ =>
    WritesWithin.bind (WritesWithin.require _ _ _) fun _ =>
    WritesWithin.bind (WritesWithin.require _ _ _) fun _ =>
    WritesWithin.bind (writesWithin_pubkeyCopy fits) fun _ =>
    WritesWithin.bind (writesWithin_writeDataU64 fits (by decide)) fun _ =>
    WritesWithin.bind (writesWithin_writeDataU64 fits (by decide)) fun _ =>
    WritesWithin.bind (writesWithin_writeDataU64 fits (by decide)) fun _ =>
    WritesWithin.bind (writesWithin_writeDataU64 fits (by decide)) fun _ =>
    writesWithin_writeDataU64 fits (by decide)

private theorem writesWithin_reserveQuota (quota authority : AccountView)
    (sequence amount : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  unfold Foundra.SpendQuota.reserveQuota
  refine WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota 0)) fun _ =>
    WritesWithin.bind (WritesWithin.require _ _ _) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.requireKeyEq _ _ _)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _
      (PureM.readDataU64 quota Foundra.SpendQuota.budgetOffset)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _
      (PureM.readDataU64 quota Foundra.SpendQuota.perRequestOffset)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _
      (PureM.readDataU64 quota Foundra.SpendQuota.reservedOffset)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _
      (PureM.readDataU64 quota Foundra.SpendQuota.sequenceOffset)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (pureM_reserve _ _ _ _ _ _)) fun values => ?_
  obtain ⟨total, following⟩ := values
  exact WritesWithin.bind (writesWithin_writeDataU64 fits (by decide)) fun _ =>
    writesWithin_writeDataU64 fits (by decide)

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  have hok : Foundra.SpendQuota.entrypoint input state = .ok () result := by
    unfold SolanaM.runEntry at accepted
    cases h : Foundra.SpendQuota.entrypoint input state with
    | ok u s' =>
      rw [h] at accepted
      cases accepted
      obtain rfl : u = () := Subsingleton.elim u ()
      rfl
    | err c s' =>
      rw [h] at accepted
      cases accepted
      exact absurd rfl (ErrNe.entrypoint input state _ _ h)
  unfold Foundra.SpendQuota.entrypoint at hok
  simp only [bind_ok_iff] at hok
  obtain ⟨count, s1, hcount, _, s2, hreqCount, ⟨quota, authority, ix, programId⟩, s3, hparse,
    _, s4, hixLen, _, s5, hndQuota, _, s6, hndAuth, _, s7, hwritable, _, s8, hsigner,
    _, s9, howner, size, s10, hsizeRead, _, s11, hsizeReq, operation, s12, hoperation,
    first, s13, hfirst, second, s14, hsecond, hdispatch⟩ := hok
  dsimp only at hixLen hndQuota hndAuth hwritable hsigner howner hsizeRead hsizeReq hoperation hfirst hsecond hdispatch
  have hs1 : state = s1 := (PureM.numAccounts input state count s1 hcount).symm
  subst hs1
  have hs2 : state = s2 := (PureM.require _ _ state _ s2 hreqCount).symm
  subst hs2
  obtain ⟨hquota, hs3⟩ := parse2_fst hparse
  have hs3' : state = s3 := hs3.symm
  subst hs3'
  subst hquota
  have hs4 : state = s4 := (PureM.require _ _ state _ s4 hixLen).symm
  subst hs4
  have hs5 : state = s5 := (pureM_requireNonDup _ state _ s5 hndQuota).symm
  subst hs5
  have hs6 : state = s6 := (pureM_requireNonDup _ state _ s6 hndAuth).symm
  subst hs6
  have hs7 : state = s7 := (pureM_requireWritable _ state _ s7 hwritable).symm
  subst hs7
  have hs8 : state = s8 := (pureM_requireSigner _ state _ s8 hsigner).symm
  subst hs8
  have hs9 : state = s9 := (PureM.requireKeyEq _ _ _ state _ s9 howner).symm
  subst hs9
  have hs10 : state = s10 := (PureM.dataLen _ state size s10 hsizeRead).symm
  subst hs10
  have hs11 : state = s11 := (PureM.require _ _ state _ s11 hsizeReq).symm
  subst hs11
  have hs12 : state = s12 := (PureM.loadU64 _ _ state operation s12 hoperation).symm
  subst hs12
  have hs13 : state = s13 := (PureM.loadU64 _ _ state first s13 hfirst).symm
  subst hs13
  have hs14 : state = s14 := (PureM.loadU64 _ _ state second s14 hsecond).symm
  subst hs14
  have hframe : WritesWithin (inSpan (AccountView.dataPtr (Input.firstAccount input)) 72)
      (if operation == 1 then
        Foundra.SpendQuota.initializeQuota (Input.firstAccount input) authority first second
       else if operation == 2 then
        Foundra.SpendQuota.reserveQuota (Input.firstAccount input) authority first second
       else SolanaM.fail Err.invalidInstructionData) :=
    WritesWithin.ite _ (fun _ => writesWithin_initializeQuota _ _ _ _ fits) fun _ =>
      WritesWithin.ite _ (fun _ => writesWithin_reserveQuota _ _ _ _ fits) fun _ =>
        WritesWithin.fail _ _
  refine WritesWithin.readU8_outside hframe hdispatch ?_
  intro hin
  unfold inSpan at hin
  have h72 : (72 : UInt64).toNat = 72 := rfl
  rw [h72] at hin
  rcases outside with h | h <;> omega
