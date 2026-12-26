import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

/-- Every error code this computation can fail with is nonzero. -/
private def ErrNe {α : Type} (m : SolanaM α) : Prop :=
  ∀ (code : UInt64) (s s' : SvmState), m s = .err code s' → code ≠ 0

private theorem errNe_pure {α : Type} (a : α) : ErrNe (Pure.pure a : SolanaM α) := by
  intro code s s' h
  simp [Pure.pure, SolanaM.pure] at h

private theorem errNe_fail {α : Type} {c : UInt64} (hc : c ≠ 0) :
    ErrNe (SolanaM.fail c : SolanaM α) := by
  intro code s s' h
  unfold SolanaM.fail at h
  cases h
  exact hc

private theorem errNe_require {cond : Bool} {c : UInt64} (hc : c ≠ 0) :
    ErrNe (SolanaM.require cond c) := by
  intro code s s' h
  unfold SolanaM.require at h
  cases cond
  · simp [SolanaM.fail] at h
    rcases h with ⟨rfl, -⟩
    exact hc
  · simp [SolanaM.pure] at h

private theorem errNe_rawLoadU8 (ptr : Ptr) : ErrNe (rawLoadU8 ptr) := by
  intro code s s' h
  unfold rawLoadU8 at h
  cases h

private theorem errNe_rawLoadU64 (ptr : Ptr) : ErrNe (rawLoadU64 ptr) := by
  intro code s s' h
  unfold rawLoadU64 at h
  cases h

private theorem errNe_rawStoreU64 (ptr : Ptr) (v : UInt64) : ErrNe (rawStoreU64 ptr v) := by
  intro code s s' h
  unfold rawStoreU64 at h
  cases h

private theorem errNe_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : ErrNe m) (hf : ∀ a, ErrNe (f a)) : ErrNe (m >>= f) := by
  intro code s s' h
  change SolanaM.bind m f s = .err code s' at h
  unfold SolanaM.bind at h
  cases hm_eq : m s with
  | err c st =>
    rw [hm_eq] at h
    cases h
    exact hm code s s' hm_eq
  | ok a s1 =>
    rw [hm_eq] at h
    exact hf a code s1 s' h

private theorem errNe_ite {α : Type} {c : Prop} [Decidable c] {m n : SolanaM α}
    (hm : ErrNe m) (hn : ErrNe n) : ErrNe (if c then m else n) := by
  intro code s s' h
  by_cases hc : c <;> simp [hc] at h
  · exact hm code s s' h
  · exact hn code s s' h

private theorem errNe_nextCursor (acc : AccountView) :
    ErrNe (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  apply errNe_bind (errNe_rawLoadU8 _)
  intro dup
  apply errNe_ite
  · apply errNe_bind (errNe_rawLoadU64 _)
    intro dlen
    exact errNe_pure _
  · exact errNe_pure _

private theorem errNe_skipAccounts (cursor : Ptr) (rem : UInt64) :
    ErrNe (Input.skipAccounts cursor rem) := by
  suffices h : ∀ (n : Nat) (c : Ptr) (r : UInt64), r.toNat = n →
      ErrNe (Input.skipAccounts c r) from h rem.toNat cursor rem rfl
  intro n
  induction n with
  | zero =>
    intro c r hr
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    subst hr0
    unfold Input.skipAccounts
    simp only [↓reduceDIte]
    exact errNe_pure _
  | succ k ih =>
    intro c r hr
    have hne : r ≠ 0 := fun h0 => by subst h0; cases hr
    rw [Input.skipAccounts]
    simp only [hne, ↓reduceDIte]
    apply errNe_bind (errNe_nextCursor c)
    intro nxt
    apply ih
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
    omega

private theorem errNe_parse2 (input : Ptr) : ErrNe (Input.parse2 input) := by
  unfold Input.parse2
  apply errNe_bind (errNe_rawLoadU64 _)
  intro n
  apply errNe_bind (errNe_require (by decide))
  intro _
  dsimp only
  apply errNe_bind (errNe_nextCursor _)
  intro acc1
  apply errNe_bind (errNe_nextCursor _)
  intro after1
  apply errNe_bind (errNe_skipAccounts _ _)
  intro after
  apply errNe_bind (errNe_rawLoadU64 _)
  intro ixLen
  exact errNe_pure _

private theorem errNe_requireNonDup (acc : AccountView) (err : UInt64)
    (herr : err ≠ 0) : ErrNe (AccountView.requireNonDup acc err) := by
  unfold AccountView.requireNonDup
  apply errNe_bind (errNe_rawLoadU8 _)
  intro b
  exact errNe_require herr

private theorem errNe_requireSigner (acc : AccountView) (err : UInt64)
    (herr : err ≠ 0) : ErrNe (AccountView.requireSigner acc err) := by
  unfold AccountView.requireSigner AccountView.isSigner
  apply errNe_bind (errNe_bind (errNe_rawLoadU8 _) (fun _ => errNe_pure _))
  intro ok
  exact errNe_require herr

private theorem errNe_requireWritable (acc : AccountView) (err : UInt64)
    (herr : err ≠ 0) : ErrNe (AccountView.requireWritable acc err) := by
  unfold AccountView.requireWritable AccountView.isWritable
  apply errNe_bind (errNe_bind (errNe_rawLoadU8 _) (fun _ => errNe_pure _))
  intro ok
  exact errNe_require herr

private theorem errNe_pubkeyEq (p1 p2 : Ptr) : ErrNe (pubkeyEq p1 p2) := by
  unfold pubkeyEq
  apply errNe_bind (errNe_rawLoadU64 _); intro a0
  apply errNe_bind (errNe_rawLoadU64 _); intro b0
  apply errNe_ite
  · exact errNe_pure _
  · apply errNe_bind (errNe_rawLoadU64 _); intro a1
    apply errNe_bind (errNe_rawLoadU64 _); intro b1
    apply errNe_ite
    · exact errNe_pure _
    · apply errNe_bind (errNe_rawLoadU64 _); intro a2
      apply errNe_bind (errNe_rawLoadU64 _); intro b2
      apply errNe_ite
      · exact errNe_pure _
      · apply errNe_bind (errNe_rawLoadU64 _); intro a3
        apply errNe_bind (errNe_rawLoadU64 _); intro b3
        exact errNe_pure _

private theorem errNe_requireKeyEq (p1 p2 : Ptr) (err : UInt64)
    (herr : err ≠ 0) : ErrNe (requireKeyEq p1 p2 err) := by
  unfold requireKeyEq
  apply errNe_bind (errNe_pubkeyEq _ _)
  intro eq
  exact errNe_require herr

private theorem errNe_pubkeyCopy (dst src : Ptr) : ErrNe (pubkeyCopy dst src) := by
  unfold pubkeyCopy
  apply errNe_bind (errNe_rawLoadU64 _); intro w0
  apply errNe_bind (errNe_rawStoreU64 _ _); intro _
  apply errNe_bind (errNe_rawLoadU64 _); intro w1
  apply errNe_bind (errNe_rawStoreU64 _ _); intro _
  apply errNe_bind (errNe_rawLoadU64 _); intro w2
  apply errNe_bind (errNe_rawStoreU64 _ _); intro _
  apply errNe_bind (errNe_rawLoadU64 _); intro w3
  exact errNe_rawStoreU64 _ _

private theorem errNe_reserve (budget perRequest reserved expected sequence amount : UInt64) :
    ErrNe (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
  unfold Foundra.SpendQuota.reserve
  dsimp only
  apply errNe_ite
  · exact errNe_fail (by decide)
  · apply errNe_ite
    · exact errNe_fail (by decide)
    · apply errNe_ite
      · exact errNe_fail (by decide)
      · apply errNe_ite
        · exact errNe_fail (by decide)
        · exact errNe_pure _

private theorem errNe_initializeQuota (quota authority : AccountView)
    (budget perRequest : UInt64) :
    ErrNe (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota
  apply errNe_bind (errNe_requireSigner _ _ (by decide)); intro _
  apply errNe_bind (errNe_rawLoadU64 _); intro version
  apply errNe_bind (errNe_require (by decide)); intro _
  apply errNe_bind (errNe_require (by decide)); intro _
  apply errNe_bind (errNe_pubkeyCopy _ _); intro _
  apply errNe_bind (errNe_rawStoreU64 _ _); intro _
  apply errNe_bind (errNe_rawStoreU64 _ _); intro _
  apply errNe_bind (errNe_rawStoreU64 _ _); intro _
  apply errNe_bind (errNe_rawStoreU64 _ _); intro _
  exact errNe_rawStoreU64 _ _

private theorem errNe_reserveQuota (quota authority : AccountView)
    (sequence amount : UInt64) :
    ErrNe (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  unfold Foundra.SpendQuota.reserveQuota
  apply errNe_bind (errNe_rawLoadU64 _); intro version
  apply errNe_bind (errNe_require (by decide)); intro _
  apply errNe_bind (errNe_requireKeyEq _ _ _ (by decide)); intro _
  apply errNe_bind (errNe_rawLoadU64 _); intro budget
  apply errNe_bind (errNe_rawLoadU64 _); intro perRequest
  apply errNe_bind (errNe_rawLoadU64 _); intro reserved
  apply errNe_bind (errNe_rawLoadU64 _); intro expected
  apply errNe_bind (errNe_reserve _ _ _ _ _ _); intro values
  obtain ⟨total, following⟩ := values
  apply errNe_bind (errNe_rawStoreU64 _ _); intro _
  exact errNe_rawStoreU64 _ _

private theorem errNe_entrypoint (input : Ptr) :
    ErrNe (Foundra.SpendQuota.entrypoint input) := by
  unfold Foundra.SpendQuota.entrypoint
  apply errNe_bind (errNe_rawLoadU64 _); intro count
  apply errNe_bind (errNe_require (by decide)); intro _
  apply errNe_bind (errNe_parse2 _); rintro ⟨quota, authority, ix, programId⟩
  apply errNe_bind (errNe_require (by decide)); intro _
  apply errNe_bind (errNe_requireNonDup _ _ (by decide)); intro _
  apply errNe_bind (errNe_requireNonDup _ _ (by decide)); intro _
  apply errNe_bind (errNe_requireWritable _ _ (by decide)); intro _
  apply errNe_bind (errNe_requireSigner _ _ (by decide)); intro _
  apply errNe_bind (errNe_requireKeyEq _ _ _ (by decide)); intro _
  apply errNe_bind (errNe_rawLoadU64 _); intro size
  apply errNe_bind (errNe_require (by decide)); intro _
  apply errNe_bind (errNe_rawLoadU64 _); intro operation
  apply errNe_bind (errNe_rawLoadU64 _); intro first
  apply errNe_bind (errNe_rawLoadU64 _); intro second
  apply errNe_ite
  · exact errNe_initializeQuota _ _ _ _
  · apply errNe_ite
    · exact errNe_reserveQuota _ _ _ _
    · exact errNe_fail (by decide)

/-- A successful `parse2` returns the first account, the account reached by
    `nextCursor` from it, and leaves the state unchanged. -/
private theorem parse2_ok_elim {input : Ptr} {s s' : SvmState}
    {quota authority : AccountView} {ix : ByteSlice} {programId : Ptr}
    (h : Input.parse2 input s = .ok (quota, authority, ix, programId) s') :
    s' = s ∧ quota = Input.firstAccount input ∧
      AccountView.nextCursor quota s = .ok authority s := by
  unfold Input.parse2 at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨n, s1, hn, h⟩
  try dsimp only at h
  have hs1 : s = s1 := by
    have hn' : rawLoadU64 input s = .ok n s1 := hn
    exact ((rawLoadU64_ok_iff _ _ _ _).mp hn').2.symm
  subst hs1
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s2, hreq, h⟩
  have hs2 : s = s2 := ((require_ok_iff _ _ _ _ _).mp hreq |>.2).symm
  subst hs2
  try dsimp only at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨acc1, s3, hnext, h⟩
  try dsimp only at h
  have hs3 : s = s3 := ((nextCursor_ok_iff _ _ _ _).mp hnext |>.1).symm
  subst hs3
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨after1, s4, hnext1, h⟩
  try dsimp only at h
  have hs4 : s = s4 := ((nextCursor_ok_iff _ _ _ _).mp hnext1 |>.1).symm
  subst hs4
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨after, s5, hskip, h⟩
  try dsimp only at h
  have hs5 : s = s5 := (Input.skipAccounts_preserves_state _ _ _ _ _ hskip).symm
  subst hs5
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨ixLen, s6, hlen, h⟩
  try dsimp only at h
  have hs6 : s = s6 := ((rawLoadU64_ok_iff _ _ _ _).mp hlen |>.2).symm
  subst hs6
  have htuple : (quota, authority, ix, programId) =
      (Input.firstAccount input, acc1, { ptr := after + 8, len := ixLen }, after + 8 + ixLen) := by
    have hEq := (pure_ok_iff _ _ _ _).mp h
    exact hEq.1
  have hs' : s' = s := ((pure_ok_iff _ _ _ _).mp h).2
  injection htuple with hquota hrest
  injection hrest with hauthority _
  subst hquota
  subst hauthority
  exact ⟨hs', rfl, hnext⟩

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  -- `runEntry` returning 0 means success, since every failure code is nonzero.
  have hok : Foundra.SpendQuota.entrypoint input state = .ok () result := by
    cases h : Foundra.SpendQuota.entrypoint input state with
    | ok u s' =>
      cases u
      unfold SolanaM.runEntry at accepted
      rw [h] at accepted
      cases accepted
      rfl
    | err code s' =>
      unfold SolanaM.runEntry at accepted
      rw [h] at accepted
      exact absurd (congrArg Prod.fst accepted)
        (errNe_entrypoint input code state s' h)
  unfold Foundra.SpendQuota.entrypoint at hok
  -- Account count check: state unchanged.
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨count, s1, hcount, hok⟩
  try dsimp only at hok
  have hs1 : state = s1 := by
    have hcount' : rawLoadU64 input state = .ok count s1 := hcount
    exact ((rawLoadU64_ok_iff _ _ _ _).mp hcount').2.symm
  subst hs1
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, s2, hreq, hok⟩
  have hs2 : state = s2 := ((require_ok_iff _ _ _ _ _).mp hreq |>.2).symm
  subst hs2
  -- Parse the two accounts; identify them using `second`.
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨⟨quota, auth, ix, programId⟩, s3, hparse, hok⟩
  try dsimp only at hok
  obtain ⟨hs3, hquota, hnext⟩ := parse2_ok_elim hparse
  have hs3' : state = s3 := hs3.symm
  subst hs3'
  subst hquota
  rw [second] at hnext
  injection hnext with hauth _
  subst hauth
  -- Instruction length, duplicate, writable and signer checks: state unchanged,
  -- and the signer check gives the first conclusion.
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, s4, hreq, hok⟩
  try dsimp only at hok
  have hs4 : state = s4 := ((require_ok_iff _ _ _ _ _).mp hreq |>.2).symm
  subst hs4
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, s5, hnd, hok⟩
  try dsimp only at hok
  have hs5 : state = s5 := ((AccountView.requireNonDup_ok_iff _ _ _ _).mp hnd |>.2).symm
  subst hs5
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, s6, hnd, hok⟩
  try dsimp only at hok
  have hs6 : state = s6 := ((AccountView.requireNonDup_ok_iff _ _ _ _).mp hnd |>.2).symm
  subst hs6
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, s7, hw, hok⟩
  try dsimp only at hok
  have hs7 : state = s7 := ((requireWritable_ok_iff _ _ _ _).mp hw |>.2).symm
  subst hs7
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, s8, hsigner, hok⟩
  try dsimp only at hok
  obtain ⟨hsigned, hs8⟩ := (requireSigner_ok_iff _ _ _ _).mp hsigner
  have hs8' : state = s8 := hs8.symm
  subst hs8'
  -- Owner check and account size check: state unchanged.
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, s9, howner, hok⟩
  try dsimp only at hok
  have hs9 : state = s9 := ((requireKeyEq_ok_iff _ _ _ _ _).mp howner |>.2).symm
  subst hs9
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨size, s10, hsize, hok⟩
  try dsimp only at hok
  have hs10 : state = s10 := by
    have hsize' : rawLoadU64 _ state = .ok size s10 := hsize
    exact ((rawLoadU64_ok_iff _ _ _ _).mp hsize').2.symm
  subst hs10
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, s11, hreq, hok⟩
  try dsimp only at hok
  have hs11 : state = s11 := ((require_ok_iff _ _ _ _ _).mp hreq |>.2).symm
  subst hs11
  -- Load operation and arguments: state unchanged.
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨operation, s12, hop, hok⟩
  try dsimp only at hok
  have hs12 : state = s12 := ((loadU64_ok_iff _ _ _ _ _).mp hop |>.2).symm
  subst hs12
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨first, s13, hfirst, hok⟩
  try dsimp only at hok
  have hs13 : state = s13 := ((loadU64_ok_iff _ _ _ _ _).mp hfirst |>.2).symm
  subst hs13
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨secondArg, s14, hsecond, hok⟩
  try dsimp only at hok
  have hs14 : state = s14 := ((loadU64_ok_iff _ _ _ _ _).mp hsecond |>.2).symm
  subst hs14
  refine ⟨hsigned, ?_⟩
  -- Dispatch. Operation 1 cannot succeed on an initialized quota.
  by_cases hop1 : operation == 1
  · rw [ite_eq_left hop1] at hok
    have hinit := Foundra.SpendQuota.initializeQuotaRejectsInitialized
      (Input.firstAccount input) authority first secondArg state (by
        rw [initialized]
        decide)
    have hrun : SolanaM.runEntry
        (Foundra.SpendQuota.initializeQuota (Input.firstAccount input) authority
          first secondArg) state = (0, result) := by
      unfold SolanaM.runEntry
      rw [hok]
    rw [hrun] at hinit
    dsimp only at hinit
    exact absurd rfl hinit.1
  · by_cases hop2 : operation == 2
    · rw [ite_eq_right hop1, ite_eq_left hop2] at hok
      -- `reserveQuota` checks the stored authority key before anything writes.
      unfold Foundra.SpendQuota.reserveQuota at hok
      rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨version, t1, hversion, hok⟩
      try dsimp only at hok
      have ht1 : state = t1 := by
        have hversion' : rawLoadU64 _ state = .ok version t1 := hversion
        exact ((rawLoadU64_ok_iff _ _ _ _).mp hversion').2.symm
      subst ht1
      rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, t2, hreq, hok⟩
      try dsimp only at hok
      have ht2 : state = t2 := ((require_ok_iff _ _ _ _ _).mp hreq |>.2).symm
      subst ht2
      rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, t3, hkey, _⟩
      exact (requireKeyEq_ok_iff _ _ _ _ _).mp hkey |>.1
    · rw [ite_eq_right hop1, ite_eq_right hop2] at hok
      simp [SolanaM.fail] at hok
