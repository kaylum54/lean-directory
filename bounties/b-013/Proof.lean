import FoundraSpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  generalize hquota : Input.firstAccount input = quota
  generalize hbase : AccountView.dataPtr quota = base
  have hfits : base.toNat + 72 ≤ 2 ^ 64 := by rw [← hbase, ← hquota]; exact fits
  have houtside : addr.toNat < base.toNat ∨ base.toNat + 72 ≤ addr.toNat := by
    rw [← hbase, ← hquota]; exact outside
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  -- Frame at the fixed outside address `addr`, for both success and failure
  -- outcomes. Failure outcomes matter because `runEntry` reporting code 0
  -- does not by itself rule out an error outcome carrying code 0.
  let Frame : ∀ {α : Type}, SolanaM α → Prop := fun {α} m =>
    ∀ s t : SvmState, (∃ a, m s = .ok a t) ∨ (∃ c, m s = .err c t) → t.mem addr = s.mem addr
  have frameBind : ∀ {α β : Type} (m : SolanaM α) (f : α → SolanaM β),
      Frame m → (∀ a, Frame (f a)) → Frame (m >>= f) := by
    intro α β m f hm hf s t h
    cases hms : m s with
    | err c s1 =>
      have ht : t = s1 := by
        rcases h with ⟨a, h⟩ | ⟨c', h⟩
        · simp [Bind.bind, SolanaM.bind, hms] at h
        · simp only [Bind.bind, SolanaM.bind, hms, SvmStep.err.injEq] at h
          exact h.2.symm
      subst ht
      exact hm s t (Or.inr ⟨c, hms⟩)
    | ok a s1 =>
      have h' : (∃ b, f a s1 = .ok b t) ∨ (∃ c, f a s1 = .err c t) := by
        rcases h with ⟨b, h⟩ | ⟨c, h⟩ <;> simp only [Bind.bind, SolanaM.bind, hms] at h
        · exact Or.inl ⟨b, h⟩
        · exact Or.inr ⟨c, h⟩
      exact (hf a s1 t h').trans (hm s s1 (Or.inl ⟨a, hms⟩))
  have framePure : ∀ {α : Type} (a : α), Frame (Pure.pure a : SolanaM α) := by
    intro α a s t h
    rcases h with ⟨b, h⟩ | ⟨c, h⟩ <;> cases h <;> rfl
  have frameFail : ∀ {α : Type} (code : UInt64), Frame (SolanaM.fail code : SolanaM α) := by
    intro α code s t h
    rcases h with ⟨b, h⟩ | ⟨c, h⟩ <;> cases h <;> rfl
  have frameRequire : ∀ (cond : Bool) (code : UInt64), Frame (SolanaM.require cond code) := by
    intro cond code
    unfold SolanaM.require
    cases cond
    · exact frameFail code
    · exact framePure ()
  have frameRawLoadU8 : ∀ (ptr : Ptr), Frame (rawLoadU8 ptr) := by
    intro ptr s t h
    rcases h with ⟨b, h⟩ | ⟨c, h⟩ <;> cases h <;> rfl
  have frameRawLoadU64 : ∀ (ptr : Ptr), Frame (rawLoadU64 ptr) := by
    intro ptr s t h
    rcases h with ⟨b, h⟩ | ⟨c, h⟩ <;> cases h <;> rfl
  have frameIte : ∀ {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α},
      Frame t → Frame e → Frame (if c then t else e) := by
    intro α c _ t e ht he
    by_cases hc : c <;> simp only [hc, ↓reduceIte]
    · exact ht
    · exact he
  -- An 8-byte store whose span lies inside the quota data span.
  have frameStoreAt : ∀ (k v : UInt64), k.toNat + 8 ≤ 72 →
      Frame (rawStoreU64 (base + k) v) := by
    intro k v hk s t h
    have haddr : (base + k).toNat = base.toNat + k.toNat :=
      u64_add_toNat_noWrap (by omega)
    rcases h with ⟨a, h⟩ | ⟨c, h⟩
    · cases h
      exact mem_writeU64_outside_span s (base + k) addr v (by rw [haddr]; omega) (by
        intro hin
        unfold inSpan at hin
        rw [haddr] at hin
        omega)
    · cases h
  have frameWriteData : ∀ (off v : UInt64), off.toNat + 8 ≤ 72 →
      Frame (AccountView.writeDataU64 quota off v) := by
    intro off v hoff
    have heq : quota + (ABI.accDataOffset + off) = base + off := by
      rw [← hbase, AccountView.dataPtr, ← UInt64.add_assoc]
    unfold AccountView.writeDataU64
    rw [heq]
    exact frameStoreAt off v hoff
  have frameCopy : ∀ (src : Ptr), Frame (pubkeyCopy (base + 8) src) := by
    intro src
    unfold pubkeyCopy
    refine frameBind _ _ (frameRawLoadU64 src) fun _ => ?_
    refine frameBind _ _ (frameStoreAt 8 _ (by decide)) fun _ => ?_
    refine frameBind _ _ (frameRawLoadU64 (src + 8)) fun _ => ?_
    rw [show base + 8 + 8 = base + 16 from UInt64.add_assoc base 8 8]
    refine frameBind _ _ (frameStoreAt 16 _ (by decide)) fun _ => ?_
    refine frameBind _ _ (frameRawLoadU64 (src + 16)) fun _ => ?_
    rw [show base + 8 + 16 = base + 24 from UInt64.add_assoc base 8 16]
    refine frameBind _ _ (frameStoreAt 24 _ (by decide)) fun _ => ?_
    refine frameBind _ _ (frameRawLoadU64 (src + 24)) fun _ => ?_
    rw [show base + 8 + 24 = base + 32 from UInt64.add_assoc base 8 24]
    exact frameStoreAt 32 _ (by decide)
  have frameIsSigner : ∀ (acc : AccountView), Frame (AccountView.isSigner acc) := by
    intro acc
    unfold AccountView.isSigner
    exact frameBind _ _ (frameRawLoadU8 _) fun _ => framePure _
  have frameIsWritable : ∀ (acc : AccountView), Frame (AccountView.isWritable acc) := by
    intro acc
    unfold AccountView.isWritable
    exact frameBind _ _ (frameRawLoadU8 _) fun _ => framePure _
  have frameRequireSigner : ∀ (acc : AccountView) (err : UInt64),
      Frame (AccountView.requireSigner acc err) := by
    intro acc err
    unfold AccountView.requireSigner
    exact frameBind _ _ (frameIsSigner acc) fun _ => frameRequire _ _
  have frameRequireWritable : ∀ (acc : AccountView) (err : UInt64),
      Frame (AccountView.requireWritable acc err) := by
    intro acc err
    unfold AccountView.requireWritable
    exact frameBind _ _ (frameIsWritable acc) fun _ => frameRequire _ _
  have frameRequireNonDup : ∀ (acc : AccountView) (err : UInt64),
      Frame (AccountView.requireNonDup acc err) := by
    intro acc err
    unfold AccountView.requireNonDup
    exact frameBind _ _ (frameRawLoadU8 acc) fun _ => frameRequire _ _
  have framePubkeyEq : ∀ (p1 p2 : Ptr), Frame (pubkeyEq p1 p2) := by
    intro p1 p2
    unfold pubkeyEq
    refine frameBind _ _ (frameRawLoadU64 p1) fun _ => ?_
    refine frameBind _ _ (frameRawLoadU64 p2) fun _ => ?_
    refine frameIte _ (framePure _) ?_
    refine frameBind _ _ (frameRawLoadU64 (p1 + 8)) fun _ => ?_
    refine frameBind _ _ (frameRawLoadU64 (p2 + 8)) fun _ => ?_
    refine frameIte _ (framePure _) ?_
    refine frameBind _ _ (frameRawLoadU64 (p1 + 16)) fun _ => ?_
    refine frameBind _ _ (frameRawLoadU64 (p2 + 16)) fun _ => ?_
    refine frameIte _ (framePure _) ?_
    refine frameBind _ _ (frameRawLoadU64 (p1 + 24)) fun _ => ?_
    refine frameBind _ _ (frameRawLoadU64 (p2 + 24)) fun _ => ?_
    exact framePure _
  have frameRequireKeyEq : ∀ (p1 p2 : Ptr) (err : UInt64),
      Frame (requireKeyEq p1 p2 err) := by
    intro p1 p2 err
    unfold requireKeyEq
    exact frameBind _ _ (framePubkeyEq p1 p2) fun _ => frameRequire _ _
  have frameNextCursor : ∀ (acc : AccountView), Frame (AccountView.nextCursor acc) := by
    intro acc
    unfold AccountView.nextCursor
    refine frameBind _ _ (frameRawLoadU8 acc) fun _ => ?_
    refine frameIte _ ?_ (framePure _)
    exact frameBind _ _ (frameRawLoadU64 _) fun _ => framePure _
  have frameSkipAccounts : ∀ (cursor : Ptr) (rem : UInt64),
      Frame (Input.skipAccounts cursor rem) := by
    intro cursor rem
    suffices h : ∀ (n : Nat) (r : UInt64) (c : Ptr), r.toNat = n →
        Frame (Input.skipAccounts c r) from h rem.toNat rem cursor rfl
    intro n
    induction n with
    | zero =>
      intro r c hr
      have hr0 : r = 0 := UInt64.toNat_inj.mp hr
      subst hr0
      unfold Input.skipAccounts
      simp only [↓reduceDIte]
      exact framePure _
    | succ k ih =>
      intro r c hr
      have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
      unfold Input.skipAccounts
      simp only [hne, ↓reduceDIte]
      refine frameBind _ _ (frameNextCursor c) fun nxt => ?_
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hrsub : (r - 1).toNat = k := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
        omega
      exact ih (r - 1) nxt hrsub
  have frameParse2 : Frame (Input.parse2 input) := by
    unfold Input.parse2 Input.numAccounts
    refine frameBind _ _ (frameRawLoadU64 input) fun _ => ?_
    refine frameBind _ _ (frameRequire _ _) fun _ => ?_
    refine frameBind _ _ (frameNextCursor _) fun _ => ?_
    refine frameBind _ _ (frameNextCursor _) fun _ => ?_
    refine frameBind _ _ (frameSkipAccounts _ _) fun _ => ?_
    refine frameBind _ _ (frameRawLoadU64 _) fun _ => ?_
    exact framePure _
  -- The first account returned by parse2 is the quota account.
  have parse2First : ∀ (tuple : AccountView × AccountView × ByteSlice × Ptr) (s s1 : SvmState),
      Input.parse2 input s = .ok tuple s1 → tuple.1 = quota ∧ s1 = s := by
    intro tuple s s1 h
    have hs1 : s1 = s := PureM.parse2 input s tuple s1 h
    unfold Input.parse2 at h
    simp only [bind_ok_iff] at h
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
    cases h
    exact ⟨hquota, hs1⟩
  have frameReserve : ∀ (budget perRequest reserved expected sequence amount : UInt64),
      Frame (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
    intro budget perRequest reserved expected sequence amount s t h
    rcases h with ⟨a, h⟩ | ⟨c, h⟩
    · obtain ⟨total, following⟩ := a
      have ht : t = s := (Foundra.SpendQuota.successfulReservation budget perRequest reserved
        expected sequence amount total following s t h).2.2.2.2.2.2.2
      rw [ht]
    · unfold Foundra.SpendQuota.reserve at h
      split at h
      · cases h; rfl
      · split at h
        · cases h; rfl
        · split at h
          · cases h; rfl
          · split at h
            · cases h; rfl
            · cases h
  have frameInit : ∀ (authority : AccountView) (budget perRequest : UInt64),
      Frame (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
    intro authority budget perRequest
    unfold Foundra.SpendQuota.initializeQuota
    rw [hbase]
    refine frameBind _ _ (frameRequireSigner quota _) fun _ => ?_
    refine frameBind _ _ (frameRawLoadU64 _) fun _ => ?_
    refine frameBind _ _ (frameRequire _ _) fun _ => ?_
    refine frameBind _ _ (frameRequire _ _) fun _ => ?_
    refine frameBind _ _ (frameCopy _) fun _ => ?_
    refine frameBind _ _ (frameWriteData 40 budget (by decide)) fun _ => ?_
    refine frameBind _ _ (frameWriteData 48 perRequest (by decide)) fun _ => ?_
    refine frameBind _ _ (frameWriteData 56 0 (by decide)) fun _ => ?_
    refine frameBind _ _ (frameWriteData 64 1 (by decide)) fun _ => ?_
    exact frameWriteData 0 1 (by decide)
  have frameReserveQuota : ∀ (authority : AccountView) (sequence amount : UInt64),
      Frame (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
    intro authority sequence amount
    unfold Foundra.SpendQuota.reserveQuota
    refine frameBind _ _ (frameRawLoadU64 _) fun _ => ?_
    refine frameBind _ _ (frameRequire _ _) fun _ => ?_
    refine frameBind _ _ (frameRequireKeyEq _ _ _) fun _ => ?_
    refine frameBind _ _ (frameRawLoadU64 _) fun _ => ?_
    refine frameBind _ _ (frameRawLoadU64 _) fun _ => ?_
    refine frameBind _ _ (frameRawLoadU64 _) fun _ => ?_
    refine frameBind _ _ (frameRawLoadU64 _) fun _ => ?_
    refine frameBind _ _ (frameReserve _ _ _ _ _ _) fun p => ?_
    obtain ⟨total, following⟩ := p
    refine frameBind _ _ (frameWriteData 56 total (by decide)) fun _ => ?_
    exact frameWriteData 64 following (by decide)
  -- Entrypoint steps after parse2, with the quota account fixed.
  have frameRest : ∀ (authority : AccountView) (ix : ByteSlice) (programId : Ptr),
      Frame (do
        SolanaM.require (ix.len == 24) Err.invalidInstructionData
        AccountView.requireNonDup quota
        AccountView.requireNonDup authority
        AccountView.requireWritable quota
        AccountView.requireSigner authority
        requireKeyEq (AccountView.ownerPtr quota) programId Err.illegalOwner
        let size ← AccountView.dataLen quota
        SolanaM.require (size == Foundra.SpendQuota.quotaSize) Err.invalidAccountData
        let operation ← loadU64 ix.ptr 0
        let first ← loadU64 ix.ptr 8
        let second ← loadU64 ix.ptr 16
        if operation == 1 then Foundra.SpendQuota.initializeQuota quota authority first second
        else if operation == 2 then Foundra.SpendQuota.reserveQuota quota authority first second
        else SolanaM.fail Err.invalidInstructionData) := by
    intro authority ix programId
    refine frameBind _ _ (frameRequire _ _) fun _ => ?_
    refine frameBind _ _ (frameRequireNonDup quota _) fun _ => ?_
    refine frameBind _ _ (frameRequireNonDup authority _) fun _ => ?_
    refine frameBind _ _ (frameRequireWritable quota _) fun _ => ?_
    refine frameBind _ _ (frameRequireSigner authority _) fun _ => ?_
    refine frameBind _ _ (frameRequireKeyEq _ _ _) fun _ => ?_
    refine frameBind _ _ (frameRawLoadU64 _) fun _ => ?_
    refine frameBind _ _ (frameRequire _ _) fun _ => ?_
    refine frameBind _ _ (frameRawLoadU64 _) fun operation => ?_
    refine frameBind _ _ (frameRawLoadU64 _) fun first => ?_
    refine frameBind _ _ (frameRawLoadU64 _) fun second => ?_
    refine frameIte _ (frameInit authority first second) ?_
    refine frameIte _ (frameReserveQuota authority first second) ?_
    exact frameFail _
  have frameEntrypoint : Frame (Foundra.SpendQuota.entrypoint input) := by
    unfold Foundra.SpendQuota.entrypoint
    refine frameBind _ _ (frameRawLoadU64 input) fun _ => ?_
    refine frameBind _ _ (frameRequire _ _) fun _ => ?_
    intro s t h
    cases hparse : Input.parse2 input s with
    | err c s1 =>
      have ht : t = s1 := by
        rcases h with ⟨a, h⟩ | ⟨c', h⟩
        · simp [Bind.bind, SolanaM.bind, hparse] at h
        · simp only [Bind.bind, SolanaM.bind, hparse, SvmStep.err.injEq] at h
          exact h.2.symm
      subst ht
      exact frameParse2 s t (Or.inr ⟨c, hparse⟩)
    | ok tuple s1 =>
      obtain ⟨hfirst, hs1⟩ := parse2First tuple s s1 hparse
      obtain ⟨q, authority, ix, programId⟩ := tuple
      simp only [] at hfirst
      subst hfirst
      subst hs1
      refine frameRest authority ix programId s1 t ?_
      rcases h with ⟨a, h⟩ | ⟨c, h⟩ <;> simp only [Bind.bind, SolanaM.bind, hparse] at h
      · exact Or.inl ⟨a, h⟩
      · exact Or.inr ⟨c, h⟩
  cases hentry : Foundra.SpendQuota.entrypoint input state with
  | ok u s' =>
    unfold SolanaM.runEntry at accepted
    rw [hentry] at accepted
    cases accepted
    exact frameEntrypoint state result (Or.inl ⟨u, hentry⟩)
  | err c s' =>
    unfold SolanaM.runEntry at accepted
    rw [hentry] at accepted
    cases accepted
    exact frameEntrypoint state result (Or.inr ⟨0, hentry⟩)
