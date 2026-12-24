import FoundraSpendQuota

open LeanSVM LeanSVM.Verify Foundra.SpendQuota

private theorem readU8_writeU64_outside_b013 {base addr : UInt64}
    (fits : base.toNat + 72 ≤ 2 ^ 64)
    (outside : addr.toNat < base.toNat ∨ base.toNat + 72 ≤ addr.toNat)
    (s : SvmState) {off v : UInt64} (hoff : off.toNat + 8 ≤ 72) :
    (s.writeU64 (base + off) v).readU8 addr = s.readU8 addr := by
  have hbaseoff : (base + off).toNat = base.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  unfold SvmState.readU8
  apply mem_writeU64_outside_span
  · rw [hbaseoff]; omega
  · intro hin
    unfold inSpan at hin
    rw [hbaseoff] at hin
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega

private theorem writeDataU64_eq_b013 {quota : AccountView} {off v : UInt64}
    {s t : SvmState}
    (h : AccountView.writeDataU64 quota off v s = .ok () t) :
    t = s.writeU64 (AccountView.dataPtr quota + off) v := by
  unfold AccountView.writeDataU64 rawStoreU64 at h
  cases h
  have haddr : quota + (ABI.accDataOffset + off) =
      AccountView.dataPtr quota + off := by
    unfold AccountView.dataPtr
    exact (UInt64.add_assoc quota ABI.accDataOffset off).symm
  rw [haddr]

private theorem pubkeyCopy_frame_b013 {base addr : UInt64}
    (fits : base.toNat + 72 ≤ 2 ^ 64)
    (outside : addr.toNat < base.toNat ∨ base.toNat + 72 ≤ addr.toNat)
    {src : Ptr} {s t : SvmState}
    (h : pubkeyCopy (base + 8) src s = .ok () t) :
    t.readU8 addr = s.readU8 addr := by
  unfold pubkeyCopy at h
  simp only [bind_ok_iff, rawLoadU64_ok_iff, rawStoreU64_ok_iff] at h
  obtain ⟨w0, s1, ⟨-, rfl⟩, h⟩ := h
  obtain ⟨u1, s2, hs2, h⟩ := h
  obtain ⟨w1, s3, ⟨-, rfl⟩, h⟩ := h
  obtain ⟨u2, s4, hs4, h⟩ := h
  obtain ⟨w2, s5, ⟨-, rfl⟩, h⟩ := h
  obtain ⟨u3, s6, hs6, h⟩ := h
  obtain ⟨w3, s7, ⟨-, rfl⟩, h⟩ := h
  have e16 : base + 8 + 8 = base + 16 := by
    rw [UInt64.add_assoc, show (8 : UInt64) + 8 = 16 from rfl]
  have e24 : base + 8 + 16 = base + 24 := by
    rw [UInt64.add_assoc, show (8 : UInt64) + 16 = 24 from rfl]
  have e32 : base + 8 + 24 = base + 32 := by
    rw [UInt64.add_assoc, show (8 : UInt64) + 24 = 32 from rfl]
  rw [h, e32, readU8_writeU64_outside_b013 fits outside _ (by decide),
    hs6, e24, readU8_writeU64_outside_b013 fits outside _ (by decide),
    hs4, e16, readU8_writeU64_outside_b013 fits outside _ (by decide),
    hs2, readU8_writeU64_outside_b013 fits outside _ (by decide)]

private theorem initialize_frame_b013 {quota authority : AccountView}
    {budget perRequest : UInt64} {s t : SvmState} {addr : UInt64}
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (outside : addr.toNat < (AccountView.dataPtr quota).toNat ∨
      (AccountView.dataPtr quota).toNat + 72 ≤ addr.toNat)
    (h : initializeQuota quota authority budget perRequest s = .ok () t) :
    t.readU8 addr = s.readU8 addr := by
  unfold initializeQuota at h
  simp only [bind_ok_iff] at h
  obtain ⟨u4, s1, h1, h⟩ := h
  obtain ⟨version, s2, h2, h⟩ := h
  obtain ⟨u5, s3, h3, h⟩ := h
  obtain ⟨u6, s4, h4, h⟩ := h
  obtain ⟨u7, s5, h5, h⟩ := h
  obtain ⟨u8, s6, h6, h⟩ := h
  obtain ⟨u9, s7, h7, h⟩ := h
  obtain ⟨u10, s8, h8, h⟩ := h
  obtain ⟨u11, s9, h9, h⟩ := h
  have e1 : s1 = s := PureM.requireSigner quota _ s () s1 h1
  have e2 : s2 = s1 := PureM.readDataU64 quota 0 s1 version s2 h2
  have e3 : s3 = s2 := PureM.require _ _ s2 () s3 h3
  have e4 : s4 = s3 := PureM.require _ _ s3 () s4 h4
  subst e1; subst e2; subst e3; subst e4
  rw [writeDataU64_eq_b013 h, readU8_writeU64_outside_b013 fits outside _ (by decide),
    writeDataU64_eq_b013 h9, readU8_writeU64_outside_b013 fits outside _ (by decide),
    writeDataU64_eq_b013 h8, readU8_writeU64_outside_b013 fits outside _ (by decide),
    writeDataU64_eq_b013 h7, readU8_writeU64_outside_b013 fits outside _ (by decide),
    writeDataU64_eq_b013 h6, readU8_writeU64_outside_b013 fits outside _ (by decide)]
  exact pubkeyCopy_frame_b013 fits outside h5

private theorem reserve_frame_b013 {quota authority : AccountView}
    {sequence amount : UInt64} {s t : SvmState} {addr : UInt64}
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (outside : addr.toNat < (AccountView.dataPtr quota).toNat ∨
      (AccountView.dataPtr quota).toNat + 72 ≤ addr.toNat)
    (h : reserveQuota quota authority sequence amount s = .ok () t) :
    t.readU8 addr = s.readU8 addr := by
  unfold reserveQuota at h
  simp only [bind_ok_iff] at h
  obtain ⟨version, s1, h1, h⟩ := h
  obtain ⟨u12, s2, h2, h⟩ := h
  obtain ⟨u13, s3, h3, h⟩ := h
  obtain ⟨budget, s4, h4, h⟩ := h
  obtain ⟨cap, s5, h5, h⟩ := h
  obtain ⟨reserved, s6, h6, h⟩ := h
  obtain ⟨expected, s7, h7, h⟩ := h
  obtain ⟨⟨total, following⟩, s8, h8, h⟩ := h
  obtain ⟨u14, s9, h9, h⟩ := h
  dsimp only at h h9
  have e1 : s1 = s := PureM.readDataU64 quota 0 s version s1 h1
  have e2 : s2 = s1 := PureM.require _ _ s1 () s2 h2
  have e3 : s3 = s2 := PureM.requireKeyEq _ _ _ s2 () s3 h3
  have e4 : s4 = s3 := PureM.readDataU64 quota budgetOffset s3 budget s4 h4
  have e5 : s5 = s4 := PureM.readDataU64 quota perRequestOffset s4 cap s5 h5
  have e6 : s6 = s5 := PureM.readDataU64 quota reservedOffset s5 reserved s6 h6
  have e7 : s7 = s6 := PureM.readDataU64 quota sequenceOffset s6 expected s7 h7
  have hs7 : s7 = s := by rw [e7, e6, e5, e4, e3, e2, e1]
  rw [hs7] at h8
  have e8 : s8 = s :=
    (successfulReservation budget cap reserved expected sequence amount total following
      s s8 h8).2.2.2.2.2.2.2
  subst e8
  rw [writeDataU64_eq_b013 h, readU8_writeU64_outside_b013 fits outside _ (by decide),
    writeDataU64_eq_b013 h9, readU8_writeU64_outside_b013 fits outside _ (by decide)]

private theorem parse2_fst_b013 {input : Ptr} {s t : SvmState}
    {r : AccountView × AccountView × ByteSlice × Ptr}
    (h : Input.parse2 input s = .ok r t) :
    r.1 = Input.firstAccount input ∧ t = s := by
  have ht : t = s := PureM.parse2 input s r t h
  unfold Input.parse2 at h
  simp only [bind_ok_iff] at h
  obtain ⟨n, s1, -, h⟩ := h
  obtain ⟨u15, s2, -, h⟩ := h
  obtain ⟨acc1, s3, -, h⟩ := h
  obtain ⟨after1, s4, -, h⟩ := h
  obtain ⟨after, s5, -, h⟩ := h
  obtain ⟨ixLen, s6, -, h⟩ := h
  simp only [pure_ok_iff] at h
  obtain ⟨hr, -⟩ := h
  subst hr
  exact ⟨rfl, ht⟩

private def ErrNe_b013 {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s : SvmState) (code : UInt64) (t : SvmState), m s = .err code t → code ≠ 0

private theorem errNe_bind_b013 {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : ErrNe_b013 m) (hf : ∀ a, ErrNe_b013 (f a)) : ErrNe_b013 (m >>= f) := by
  intro s code t h
  change SolanaM.bind m f s = .err code t at h
  unfold SolanaM.bind at h
  cases hm_eq : m s with
  | err c st =>
    rw [hm_eq] at h
    cases h
    exact hm s code t hm_eq
  | ok a s1 =>
    rw [hm_eq] at h
    exact hf a s1 code t h

private theorem errNe_pure_b013 {α : Type} (a : α) :
    ErrNe_b013 (Pure.pure a : SolanaM α) := by
  intro s code t h
  cases h

private theorem errNe_solanaPure_b013 {α : Type} (a : α) :
    ErrNe_b013 (SolanaM.pure a) := by
  intro s code t h
  cases h

private theorem errNe_fail_b013 {α : Type} {code : UInt64} (hcode : code ≠ 0) :
    ErrNe_b013 (SolanaM.fail code : SolanaM α) := by
  intro s c t h
  unfold SolanaM.fail at h
  cases h
  exact hcode

private theorem errNe_require_b013 {cond : Bool} {code : UInt64} (hcode : code ≠ 0) :
    ErrNe_b013 (SolanaM.require cond code) := by
  intro s c t h
  unfold SolanaM.require at h
  cases cond <;> simp only [Bool.false_eq_true, ↓reduceIte, SolanaM.pure,
    SolanaM.fail] at h
  · cases h
    exact hcode
  · cases h

private theorem errNe_ite_b013 {α : Type} {c : Prop} [Decidable c]
    {t e : SolanaM α} (ht : ErrNe_b013 t) (he : ErrNe_b013 e) :
    ErrNe_b013 (if c then t else e) := by
  intro s code st h
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    exact ht s code st h
  · simp only [hc, ↓reduceIte] at h
    exact he s code st h

private theorem errNe_rawLoadU8_b013 (ptr : Ptr) : ErrNe_b013 (rawLoadU8 ptr) := by
  intro s code t h
  cases h

private theorem errNe_rawLoadU64_b013 (ptr : Ptr) : ErrNe_b013 (rawLoadU64 ptr) := by
  intro s code t h
  cases h

private theorem errNe_rawStoreU64_b013 (ptr v : UInt64) :
    ErrNe_b013 (rawStoreU64 ptr v) := by
  intro s code t h
  cases h

private theorem errNe_loadU64_b013 (ptr off : UInt64) :
    ErrNe_b013 (loadU64 ptr off) :=
  errNe_rawLoadU64_b013 (ptr + off)

private theorem errNe_readDataU64_b013 (acc : AccountView) (off : UInt64) :
    ErrNe_b013 (AccountView.readDataU64 acc off) :=
  errNe_rawLoadU64_b013 _

private theorem errNe_writeDataU64_b013 (acc : AccountView) (off v : UInt64) :
    ErrNe_b013 (AccountView.writeDataU64 acc off v) :=
  errNe_rawStoreU64_b013 _ _

private theorem errNe_dataLen_b013 (acc : AccountView) :
    ErrNe_b013 (AccountView.dataLen acc) :=
  errNe_rawLoadU64_b013 _

private theorem errNe_requireSigner_b013 (acc : AccountView) :
    ErrNe_b013 (AccountView.requireSigner acc) := by
  unfold AccountView.requireSigner AccountView.isSigner
  refine errNe_bind_b013 (errNe_bind_b013 (errNe_rawLoadU8_b013 _) fun _ =>
    errNe_pure_b013 _) fun _ => errNe_require_b013 (by decide)

private theorem errNe_requireWritable_b013 (acc : AccountView) :
    ErrNe_b013 (AccountView.requireWritable acc) := by
  unfold AccountView.requireWritable AccountView.isWritable
  refine errNe_bind_b013 (errNe_bind_b013 (errNe_rawLoadU8_b013 _) fun _ =>
    errNe_pure_b013 _) fun _ => errNe_require_b013 (by decide)

private theorem errNe_requireNonDup_b013 (acc : AccountView) :
    ErrNe_b013 (AccountView.requireNonDup acc) := by
  unfold AccountView.requireNonDup
  refine errNe_bind_b013 (errNe_rawLoadU8_b013 _) fun _ =>
    errNe_require_b013 (by decide)

private theorem errNe_pubkeyEq_b013 (p1 p2 : Ptr) : ErrNe_b013 (pubkeyEq p1 p2) := by
  unfold pubkeyEq
  refine errNe_bind_b013 (errNe_rawLoadU64_b013 _) fun _ =>
    errNe_bind_b013 (errNe_rawLoadU64_b013 _) fun _ =>
    errNe_ite_b013 (errNe_pure_b013 _) ?_
  refine errNe_bind_b013 (errNe_rawLoadU64_b013 _) fun _ =>
    errNe_bind_b013 (errNe_rawLoadU64_b013 _) fun _ =>
    errNe_ite_b013 (errNe_pure_b013 _) ?_
  refine errNe_bind_b013 (errNe_rawLoadU64_b013 _) fun _ =>
    errNe_bind_b013 (errNe_rawLoadU64_b013 _) fun _ =>
    errNe_ite_b013 (errNe_pure_b013 _) ?_
  refine errNe_bind_b013 (errNe_rawLoadU64_b013 _) fun _ =>
    errNe_bind_b013 (errNe_rawLoadU64_b013 _) fun _ => errNe_pure_b013 _

private theorem errNe_requireKeyEq_b013 (p1 p2 : Ptr) (err : UInt64) (hcode : err ≠ 0) :
    ErrNe_b013 (requireKeyEq p1 p2 err) := by
  unfold requireKeyEq
  refine errNe_bind_b013 (errNe_pubkeyEq_b013 p1 p2) fun _ =>
    errNe_require_b013 hcode

private theorem errNe_pubkeyCopy_b013 (dst src : Ptr) :
    ErrNe_b013 (pubkeyCopy dst src) := by
  unfold pubkeyCopy
  refine errNe_bind_b013 (errNe_rawLoadU64_b013 _) fun _ =>
    errNe_bind_b013 (errNe_rawStoreU64_b013 _ _) fun _ =>
    errNe_bind_b013 (errNe_rawLoadU64_b013 _) fun _ =>
    errNe_bind_b013 (errNe_rawStoreU64_b013 _ _) fun _ =>
    errNe_bind_b013 (errNe_rawLoadU64_b013 _) fun _ =>
    errNe_bind_b013 (errNe_rawStoreU64_b013 _ _) fun _ =>
    errNe_bind_b013 (errNe_rawLoadU64_b013 _) fun _ =>
    errNe_rawStoreU64_b013 _ _

private theorem errNe_nextCursor_b013 (acc : AccountView) :
    ErrNe_b013 (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  refine errNe_bind_b013 (errNe_rawLoadU8_b013 _) fun _ =>
    errNe_ite_b013 ?_ (errNe_pure_b013 _)
  refine errNe_bind_b013 (errNe_rawLoadU64_b013 _) fun _ => errNe_pure_b013 _

private theorem errNe_skipAccounts_b013 (cursor : Ptr) (rem : UInt64) :
    ErrNe_b013 (Input.skipAccounts cursor rem) := by
  suffices hsuff : ∀ n : Nat, ∀ (r : UInt64) (c : Ptr), r.toNat = n →
      ErrNe_b013 (Input.skipAccounts c r) from hsuff rem.toNat rem cursor rfl
  intro n
  induction n with
  | zero =>
    intro r c hr s code t h
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    rw [hr0] at h
    unfold Input.skipAccounts at h
    simp only [↓reduceDIte, Pure.pure, SolanaM.pure] at h
    cases h
  | succ k ih =>
    intro r c hr s code t h
    have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
    unfold Input.skipAccounts at h
    simp only [hne, ↓reduceDIte] at h
    change SolanaM.bind (AccountView.nextCursor c)
      (fun next => Input.skipAccounts next (r - 1)) s = .err code t at h
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hrsub : (r - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
      omega
    exact errNe_bind_b013 (errNe_nextCursor_b013 c)
      (fun next => ih (r - 1) next hrsub) s code t h

private theorem errNe_parse2_b013 (input : Ptr) : ErrNe_b013 (Input.parse2 input) := by
  unfold Input.parse2 Input.numAccounts
  refine errNe_bind_b013 (errNe_rawLoadU64_b013 _) fun _ =>
    errNe_bind_b013 (errNe_require_b013 (by decide)) fun _ => ?_
  dsimp only
  refine errNe_bind_b013 (errNe_nextCursor_b013 _) fun _ =>
    errNe_bind_b013 (errNe_nextCursor_b013 _) fun _ =>
    errNe_bind_b013 (errNe_skipAccounts_b013 _ _) fun _ =>
    errNe_bind_b013 (errNe_rawLoadU64_b013 _) fun _ => errNe_pure_b013 _

private theorem errNe_reserve_b013 (budget perRequest reserved expected sequence
    amount : UInt64) :
    ErrNe_b013 (reserve budget perRequest reserved expected sequence amount) := by
  unfold reserve
  refine errNe_ite_b013 (errNe_fail_b013 (by decide)) ?_
  refine errNe_ite_b013 (errNe_fail_b013 (by decide)) ?_
  refine errNe_ite_b013 (errNe_fail_b013 (by decide)) ?_
  refine errNe_ite_b013 (errNe_fail_b013 (by decide)) (errNe_solanaPure_b013 _)

private theorem errNe_initialize_b013 (quota authority : AccountView)
    (budget perRequest : UInt64) :
    ErrNe_b013 (initializeQuota quota authority budget perRequest) := by
  unfold initializeQuota
  refine errNe_bind_b013 (errNe_requireSigner_b013 quota) fun _ =>
    errNe_bind_b013 (errNe_readDataU64_b013 quota 0) fun _ =>
    errNe_bind_b013 (errNe_require_b013 (by decide)) fun _ =>
    errNe_bind_b013 (errNe_require_b013 (by decide)) fun _ =>
    errNe_bind_b013 (errNe_pubkeyCopy_b013 _ _) fun _ =>
    errNe_bind_b013 (errNe_writeDataU64_b013 quota budgetOffset budget) fun _ =>
    errNe_bind_b013 (errNe_writeDataU64_b013 quota perRequestOffset perRequest) fun _ =>
    errNe_bind_b013 (errNe_writeDataU64_b013 quota reservedOffset 0) fun _ =>
    errNe_bind_b013 (errNe_writeDataU64_b013 quota sequenceOffset 1) fun _ =>
    errNe_writeDataU64_b013 quota 0 1

private theorem errNe_reserveQuota_b013 (quota authority : AccountView)
    (sequence amount : UInt64) :
    ErrNe_b013 (reserveQuota quota authority sequence amount) := by
  unfold reserveQuota
  refine errNe_bind_b013 (errNe_readDataU64_b013 quota 0) fun _ =>
    errNe_bind_b013 (errNe_require_b013 (by decide)) fun _ =>
    errNe_bind_b013 (errNe_requireKeyEq_b013 _ _ _ (by decide)) fun _ =>
    errNe_bind_b013 (errNe_readDataU64_b013 quota budgetOffset) fun budget =>
    errNe_bind_b013 (errNe_readDataU64_b013 quota perRequestOffset) fun cap =>
    errNe_bind_b013 (errNe_readDataU64_b013 quota reservedOffset) fun reserved =>
    errNe_bind_b013 (errNe_readDataU64_b013 quota sequenceOffset) fun expected =>
    errNe_bind_b013 (errNe_reserve_b013 budget cap reserved expected sequence amount)
      fun ⟨total, following⟩ => ?_
  dsimp only
  refine errNe_bind_b013 (errNe_writeDataU64_b013 quota reservedOffset total) fun _ =>
    errNe_writeDataU64_b013 quota sequenceOffset following

private theorem errNe_entrypoint_b013 (input : Ptr) :
    ErrNe_b013 (entrypoint input) := by
  unfold entrypoint Input.numAccounts
  refine errNe_bind_b013 (errNe_rawLoadU64_b013 _) fun _ =>
    errNe_bind_b013 (errNe_require_b013 (by decide)) fun _ =>
    errNe_bind_b013 (errNe_parse2_b013 input) fun ⟨quota, authority, ix, programId⟩ => ?_
  dsimp only
  refine errNe_bind_b013 (errNe_require_b013 (by decide)) fun _ =>
    errNe_bind_b013 (errNe_requireNonDup_b013 quota) fun _ =>
    errNe_bind_b013 (errNe_requireNonDup_b013 authority) fun _ =>
    errNe_bind_b013 (errNe_requireWritable_b013 quota) fun _ =>
    errNe_bind_b013 (errNe_requireSigner_b013 authority) fun _ =>
    errNe_bind_b013 (errNe_requireKeyEq_b013 _ _ _ (by decide)) fun _ =>
    errNe_bind_b013 (errNe_dataLen_b013 quota) fun _ =>
    errNe_bind_b013 (errNe_require_b013 (by decide)) fun _ =>
    errNe_bind_b013 (errNe_loadU64_b013 ix.ptr 0) fun operation =>
    errNe_bind_b013 (errNe_loadU64_b013 ix.ptr 8) fun first =>
    errNe_bind_b013 (errNe_loadU64_b013 ix.ptr 16) fun second =>
    errNe_ite_b013 (errNe_initialize_b013 quota authority first second)
      (errNe_ite_b013 (errNe_reserveQuota_b013 quota authority first second)
        (errNe_fail_b013 (by decide)))


open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  have hok : entrypoint input state = .ok () result := by
    unfold SolanaM.runEntry at accepted
    cases hentry : entrypoint input state with
    | ok u t =>
      cases u
      rw [hentry] at accepted
      cases accepted
      rfl
    | err code t =>
      exfalso
      have hne := errNe_entrypoint_b013 input state code t hentry
      rw [hentry] at accepted
      dsimp only at accepted
      exact hne (congrArg Prod.fst accepted)
  unfold entrypoint at hok
  simp only [bind_ok_iff] at hok
  obtain ⟨count, s1, h1, hok⟩ := hok
  obtain ⟨u16, s2, h2, hok⟩ := hok
  obtain ⟨⟨quota, authority, ix, programId⟩, s3, h3, hok⟩ := hok
  obtain ⟨u17, s4, h4, hok⟩ := hok
  obtain ⟨u18, s5, h5, hok⟩ := hok
  obtain ⟨u19, s6, h6, hok⟩ := hok
  obtain ⟨u20, s7, h7, hok⟩ := hok
  obtain ⟨u21, s8, h8, hok⟩ := hok
  obtain ⟨u22, s9, h9, hok⟩ := hok
  obtain ⟨size, s10, h10, hok⟩ := hok
  obtain ⟨u23, s11, h11, hok⟩ := hok
  obtain ⟨operation, s12, h12, hok⟩ := hok
  obtain ⟨first, s13, h13, hok⟩ := hok
  obtain ⟨second, s14, h14, hok⟩ := hok
  dsimp only at h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hok
  have e1 : s1 = state := PureM.numAccounts input state count s1 h1
  have e2 : s2 = s1 := PureM.require _ _ s1 () s2 h2
  have hquota : quota = Input.firstAccount input := (parse2_fst_b013 h3).1
  have e3 : s3 = s2 := (parse2_fst_b013 h3).2
  have e4 : s4 = s3 := PureM.require _ _ s3 () s4 h4
  have e5 : s5 = s4 := PureM.requireNonDup quota _ s4 () s5 h5
  have e6 : s6 = s5 := PureM.requireNonDup authority _ s5 () s6 h6
  have e7 : s7 = s6 := PureM.requireWritable quota _ s6 () s7 h7
  have e8 : s8 = s7 := PureM.requireSigner authority _ s7 () s8 h8
  have e9 : s9 = s8 := PureM.requireKeyEq _ _ _ s8 () s9 h9
  have e10 : s10 = s9 := PureM.dataLen quota s9 size s10 h10
  have e11 : s11 = s10 := PureM.require _ _ s10 () s11 h11
  have e12 : s12 = s11 := PureM.loadU64 ix.ptr 0 s11 operation s12 h12
  have e13 : s13 = s12 := PureM.loadU64 ix.ptr 8 s12 first s13 h13
  have e14 : s14 = s13 := PureM.loadU64 ix.ptr 16 s13 second s14 h14
  subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7
  subst e8; subst e9; subst e10; subst e11; subst e12; subst e13; subst e14
  subst hquota
  by_cases hop1 : operation = 1
  · simp only [hop1, beq_self_eq_true, ↓reduceIte] at hok
    exact initialize_frame_b013 fits outside hok
  by_cases hop2 : operation = 2
  · simp only [hop2, beq_self_eq_true, ↓reduceIte] at hok
    exact reserve_frame_b013 fits outside hok
  · have hne1 : (operation == 1) = false := beq_eq_false_iff_ne.mpr hop1
    have hne2 : (operation == 2) = false := beq_eq_false_iff_ne.mpr hop2
    simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hok
    cases hok
