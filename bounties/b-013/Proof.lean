import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

private def StateEqAny {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s s' : SvmState),
    ((∃ a, m s = .ok a s') ∨ (∃ c, m s = .err c s')) → s' = s

private def FrameAny {α : Type} (R : UInt64 → Prop) (m : SolanaM α) : Prop :=
  ∀ (s s' : SvmState) (x : UInt64), ¬ R x →
    ((∃ a, m s = .ok a s') ∨ (∃ c, m s = .err c s')) → s'.mem x = s.mem x

private theorem StateEqAny.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : StateEqAny m) (hf : ∀ a, StateEqAny (f a)) : StateEqAny (m >>= f) := by
  intro s s' h
  cases hms : m s with
  | err c s1 =>
      have hs1 : s1 = s := hm s s1 (Or.inr ⟨c, hms⟩)
      rcases h with ⟨a, hok⟩ | ⟨c', herr⟩
      · change SolanaM.bind m f s = .ok a s' at hok
        unfold SolanaM.bind at hok
        rw [hms] at hok
        cases hok
      · change SolanaM.bind m f s = .err c' s' at herr
        unfold SolanaM.bind at herr
        rw [hms] at herr
        cases herr
        exact hs1
  | ok a s1 =>
      have hs1 : s1 = s := hm s s1 (Or.inl ⟨a, hms⟩)
      rcases h with ⟨b, hok⟩ | ⟨c, herr⟩
      · change SolanaM.bind m f s = .ok b s' at hok
        unfold SolanaM.bind at hok
        rw [hms] at hok
        exact (hf a s1 s' (Or.inl ⟨b, hok⟩)).trans hs1
      · change SolanaM.bind m f s = .err c s' at herr
        unfold SolanaM.bind at herr
        rw [hms] at herr
        exact (hf a s1 s' (Or.inr ⟨c, herr⟩)).trans hs1

private theorem StateEqAny.cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : StateEqAny t) (he : StateEqAny e) : StateEqAny (if b then t else e) := by
  cases b with
  | true => exact ht
  | false => exact he

private theorem StateEqAny.ite {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α}
    (ht : StateEqAny t) (he : StateEqAny e) : StateEqAny (if c then t else e) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]
    exact ht
  · simp only [hc, ↓reduceIte]
    exact he

private theorem stateEqAny_pure {α : Type} (a : α) :
    StateEqAny (Pure.pure a : SolanaM α) := by
  intro s s' h
  rcases h with ⟨b, hok⟩ | ⟨c, herr⟩
  · cases hok
    rfl
  · cases herr

private theorem stateEqAny_solanaPure {α : Type} (a : α) :
    StateEqAny (SolanaM.pure a) := by
  intro s s' h
  rcases h with ⟨b, hok⟩ | ⟨c, herr⟩
  · cases hok
    rfl
  · cases herr

private theorem stateEqAny_fail {α : Type} (code : UInt64) :
    StateEqAny (SolanaM.fail code : SolanaM α) := by
  intro s s' h
  rcases h with ⟨b, hok⟩ | ⟨c, herr⟩
  · cases hok
  · cases herr
    rfl

private theorem stateEqAny_require (cond : Bool) (code : UInt64) :
    StateEqAny (SolanaM.require cond code) := by
  unfold SolanaM.require
  exact StateEqAny.cond cond (stateEqAny_solanaPure ()) (stateEqAny_fail code)

private theorem stateEqAny_rawLoadU8 (ptr : Ptr) :
    StateEqAny (rawLoadU8 ptr) := by
  intro s s' h
  rcases h with ⟨b, hok⟩ | ⟨c, herr⟩
  · cases hok
    rfl
  · cases herr

private theorem stateEqAny_rawLoadU64 (ptr : Ptr) :
    StateEqAny (rawLoadU64 ptr) := by
  intro s s' h
  rcases h with ⟨b, hok⟩ | ⟨c, herr⟩
  · cases hok
    rfl
  · cases herr

private theorem stateEqAny_loadU64 (ptr off : UInt64) :
    StateEqAny (loadU64 ptr off) :=
  stateEqAny_rawLoadU64 (ptr + off)

private theorem stateEqAny_numAccounts (input : Ptr) :
    StateEqAny (Input.numAccounts input) :=
  stateEqAny_rawLoadU64 input

private theorem stateEqAny_nextCursor (acc : AccountView) :
    StateEqAny (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  refine StateEqAny.bind (stateEqAny_rawLoadU8 acc) fun _ =>
    StateEqAny.cond _ ?_ (stateEqAny_pure _)
  exact StateEqAny.bind (stateEqAny_rawLoadU64 _) fun _ => stateEqAny_pure _

private theorem stateEqAny_skipAccounts (cursor : Ptr) (rem : UInt64) :
    StateEqAny (Input.skipAccounts cursor rem) := by
  intro s s' h
  suffices ∀ n : Nat, ∀ (r : UInt64) (c : Ptr) (s s' : SvmState), r.toNat = n →
      ((∃ a, Input.skipAccounts c r s = .ok a s') ∨
        (∃ e, Input.skipAccounts c r s = .err e s')) → s' = s from
    this rem.toNat rem cursor s s' rfl h
  intro n
  induction n with
  | zero =>
      intro r c s s' hr hok
      have hr0 : r = 0 := UInt64.toNat_inj.mp hr
      rw [hr0] at hok
      unfold Input.skipAccounts at hok
      simp only [↓reduceDIte] at hok
      exact stateEqAny_pure c s s' hok
  | succ k ih =>
      intro r c s s' hr hok
      have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
      unfold Input.skipAccounts at hok
      simp only [hne, ↓reduceDIte] at hok
      have hbind : StateEqAny
          (AccountView.nextCursor c >>= fun next => Input.skipAccounts next (r - 1)) := by
        refine StateEqAny.bind (stateEqAny_nextCursor c) fun next => ?_
        intro s1 s2 h2
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hrsub : (r - 1).toNat = k := by
          rw [UInt64.toNat_sub_of_le _ _
            (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
          omega
        exact ih (r - 1) next s1 s2 hrsub h2
      exact hbind s s' hok

private theorem stateEqAny_pubkeyEq (p1 p2 : Ptr) :
    StateEqAny (pubkeyEq p1 p2) := by
  unfold pubkeyEq
  refine StateEqAny.bind (stateEqAny_rawLoadU64 p1) fun _ =>
    StateEqAny.bind (stateEqAny_rawLoadU64 p2) fun _ =>
    StateEqAny.cond _ (stateEqAny_pure _) ?_
  refine StateEqAny.bind (stateEqAny_rawLoadU64 _) fun _ =>
    StateEqAny.bind (stateEqAny_rawLoadU64 _) fun _ =>
    StateEqAny.cond _ (stateEqAny_pure _) ?_
  refine StateEqAny.bind (stateEqAny_rawLoadU64 _) fun _ =>
    StateEqAny.bind (stateEqAny_rawLoadU64 _) fun _ =>
    StateEqAny.cond _ (stateEqAny_pure _) ?_
  exact StateEqAny.bind (stateEqAny_rawLoadU64 _) fun _ =>
    StateEqAny.bind (stateEqAny_rawLoadU64 _) fun _ => stateEqAny_pure _

private theorem stateEqAny_requireKeyEq (p1 p2 : Ptr) (err : UInt64) :
    StateEqAny (requireKeyEq p1 p2 err) :=
  StateEqAny.bind (stateEqAny_pubkeyEq p1 p2) fun _ => stateEqAny_require _ err

private theorem stateEqAny_isSigner (acc : AccountView) :
    StateEqAny (AccountView.isSigner acc) :=
  StateEqAny.bind (stateEqAny_rawLoadU8 _) fun _ => stateEqAny_pure _

private theorem stateEqAny_isWritable (acc : AccountView) :
    StateEqAny (AccountView.isWritable acc) :=
  StateEqAny.bind (stateEqAny_rawLoadU8 _) fun _ => stateEqAny_pure _

private theorem stateEqAny_requireSigner (acc : AccountView) (err : UInt64) :
    StateEqAny (AccountView.requireSigner acc err) :=
  StateEqAny.bind (stateEqAny_isSigner acc) fun _ => stateEqAny_require _ err

private theorem stateEqAny_requireWritable (acc : AccountView) (err : UInt64) :
    StateEqAny (AccountView.requireWritable acc err) :=
  StateEqAny.bind (stateEqAny_isWritable acc) fun _ => stateEqAny_require _ err

private theorem stateEqAny_requireNonDup (acc : AccountView) (err : UInt64) :
    StateEqAny (AccountView.requireNonDup acc err) :=
  StateEqAny.bind (stateEqAny_rawLoadU8 acc) fun _ => stateEqAny_require _ err

private theorem stateEqAny_readDataU64 (acc : AccountView) (off : UInt64) :
    StateEqAny (AccountView.readDataU64 acc off) :=
  stateEqAny_rawLoadU64 _

private theorem stateEqAny_dataLen (acc : AccountView) :
    StateEqAny (AccountView.dataLen acc) :=
  stateEqAny_rawLoadU64 _

private theorem stateEqAny_reserve (budget perRequest reserved expected sequence amount : UInt64) :
    StateEqAny (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
  unfold Foundra.SpendQuota.reserve
  refine StateEqAny.ite _ (stateEqAny_fail _) ?_
  refine StateEqAny.ite _ (stateEqAny_fail _) ?_
  refine StateEqAny.ite _ (stateEqAny_fail _) ?_
  refine StateEqAny.ite _ (stateEqAny_fail _) ?_
  exact stateEqAny_solanaPure _

private theorem FrameAny.bind {α β : Type} {R : UInt64 → Prop}
    {m : SolanaM α} {f : α → SolanaM β}
    (hm : FrameAny R m) (hf : ∀ a, FrameAny R (f a)) : FrameAny R (m >>= f) := by
  intro s s' x hx h
  cases hms : m s with
  | err c s1 =>
      have hframe : s1.mem x = s.mem x := hm s s1 x hx (Or.inr ⟨c, hms⟩)
      rcases h with ⟨a, hok⟩ | ⟨c', herr⟩
      · change SolanaM.bind m f s = .ok a s' at hok
        unfold SolanaM.bind at hok
        rw [hms] at hok
        cases hok
      · change SolanaM.bind m f s = .err c' s' at herr
        unfold SolanaM.bind at herr
        rw [hms] at herr
        cases herr
        exact hframe
  | ok a s1 =>
      have hframe : s1.mem x = s.mem x := hm s s1 x hx (Or.inl ⟨a, hms⟩)
      rcases h with ⟨b, hok⟩ | ⟨c, herr⟩
      · change SolanaM.bind m f s = .ok b s' at hok
        unfold SolanaM.bind at hok
        rw [hms] at hok
        exact (hf a s1 s' x hx (Or.inl ⟨b, hok⟩)).trans hframe
      · change SolanaM.bind m f s = .err c s' at herr
        unfold SolanaM.bind at herr
        rw [hms] at herr
        exact (hf a s1 s' x hx (Or.inr ⟨c, herr⟩)).trans hframe

private theorem FrameAny.cond {α : Type} {R : UInt64 → Prop} (b : Bool)
    {t e : SolanaM α} (ht : FrameAny R t) (he : FrameAny R e) :
    FrameAny R (if b then t else e) := by
  cases b with
  | true => exact ht
  | false => exact he

private theorem frameAny_of_stateEqAny {α : Type} {R : UInt64 → Prop}
    {m : SolanaM α} (h : StateEqAny m) : FrameAny R m := by
  intro s s' x _ hout
  rw [h s s' hout]

private theorem frameAny_writeData (quota : AccountView) (off v : UInt64)
    (hfit : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (hoff : off.toNat + 8 ≤ 72) :
    FrameAny (inSpan (AccountView.dataPtr quota) 72)
      (AccountView.writeDataU64 quota off v) := by
  have haddr : quota + (ABI.accDataOffset + off) =
      AccountView.dataPtr quota + off := by
    unfold AccountView.dataPtr
    exact (u64_add_assoc quota ABI.accDataOffset off).symm
  have htoNat : (quota + (ABI.accDataOffset + off)).toNat =
      (AccountView.dataPtr quota).toNat + off.toNat := by
    rw [haddr]
    exact u64_add_toNat_noWrap (by omega)
  intro s s' x hx hout
  rcases hout with ⟨a, hok⟩ | ⟨c, herr⟩
  · have hw : WritesWithin (inSpan (AccountView.dataPtr quota) 72)
        (AccountView.writeDataU64 quota off v) := by
      refine WritesWithin.weaken (fun y hy => ?_)
        (WritesWithin.writeDataU64 quota off v ?_)
      · have h8 : (8 : UInt64).toNat = 8 := rfl
        have h72 : (72 : UInt64).toNat = 72 := rfl
        unfold inSpan at hy ⊢
        rw [htoNat] at hy
        omega
      · rw [htoNat]
        omega
    exact hw s a s' hok x hx
  · cases herr

private theorem frameAny_pubkeyCopy (quota authority : AccountView)
    (hfit : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    FrameAny (inSpan (AccountView.dataPtr quota) 72)
      (pubkeyCopy (AccountView.dataPtr quota + 8) (AccountView.keyPtr authority)) := by
  have hdst : (AccountView.dataPtr quota + 8).toNat =
      (AccountView.dataPtr quota).toNat + 8 := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by omega), h8]
  intro s s' x hx hout
  rcases hout with ⟨a, hok⟩ | ⟨c, herr⟩
  · have hw : WritesWithin (inSpan (AccountView.dataPtr quota) 72)
        (pubkeyCopy (AccountView.dataPtr quota + 8)
          (AccountView.keyPtr authority)) := by
      refine WritesWithin.weaken (fun y hy => ?_)
        (WritesWithin.pubkeyCopy _ _ ?_)
      · have h32 : (32 : UInt64).toNat = 32 := rfl
        have h72 : (72 : UInt64).toNat = 72 := rfl
        unfold inSpan at hy ⊢
        rw [hdst] at hy
        omega
      · rw [hdst]
        omega
    exact hw s a s' hok x hx
  · unfold pubkeyCopy at herr
    simp only [Bind.bind, SolanaM.bind, rawLoadU64, rawStoreU64] at herr
    cases herr

private theorem frameAny_initQuota (quota authority : AccountView)
    (budget perRequest : UInt64)
    (hfit : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    FrameAny (inSpan (AccountView.dataPtr quota) 72)
      (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota
  refine FrameAny.bind
      (frameAny_of_stateEqAny (stateEqAny_requireSigner quota _)) fun _ =>
    FrameAny.bind
      (frameAny_of_stateEqAny (stateEqAny_readDataU64 quota 0)) fun _ =>
    FrameAny.bind
      (frameAny_of_stateEqAny (stateEqAny_require _ _)) fun _ =>
    FrameAny.bind
      (frameAny_of_stateEqAny (stateEqAny_require _ _)) fun _ =>
    FrameAny.bind (frameAny_pubkeyCopy quota authority hfit) fun _ =>
    FrameAny.bind (frameAny_writeData quota 40 budget hfit (by decide)) fun _ =>
    FrameAny.bind (frameAny_writeData quota 48 perRequest hfit (by decide)) fun _ =>
    FrameAny.bind (frameAny_writeData quota 56 0 hfit (by decide)) fun _ =>
    FrameAny.bind (frameAny_writeData quota 64 1 hfit (by decide)) fun _ =>
    frameAny_writeData quota 0 1 hfit (by decide)

private theorem frameAny_reserveQuota (quota authority : AccountView)
    (sequence amount : UInt64)
    (hfit : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    FrameAny (inSpan (AccountView.dataPtr quota) 72)
      (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  unfold Foundra.SpendQuota.reserveQuota
  refine FrameAny.bind
      (frameAny_of_stateEqAny (stateEqAny_readDataU64 quota 0)) fun _ =>
    FrameAny.bind
      (frameAny_of_stateEqAny (stateEqAny_require _ _)) fun _ =>
    FrameAny.bind
      (frameAny_of_stateEqAny (stateEqAny_requireKeyEq _ _ _)) fun _ =>
    FrameAny.bind
      (frameAny_of_stateEqAny (stateEqAny_readDataU64 quota 40)) fun _ =>
    FrameAny.bind
      (frameAny_of_stateEqAny (stateEqAny_readDataU64 quota 48)) fun _ =>
    FrameAny.bind
      (frameAny_of_stateEqAny (stateEqAny_readDataU64 quota 56)) fun _ =>
    FrameAny.bind
      (frameAny_of_stateEqAny (stateEqAny_readDataU64 quota 64)) fun _ =>
    FrameAny.bind
      (frameAny_of_stateEqAny (stateEqAny_reserve _ _ _ _ _ _)) fun values =>
    FrameAny.bind (frameAny_writeData quota 56 values.1 hfit (by decide)) fun _ =>
    frameAny_writeData quota 64 values.2 hfit (by decide)

private theorem stateEqAny_parse2 (input : Ptr) :
    StateEqAny (Input.parse2 input) := by
  unfold Input.parse2
  refine StateEqAny.bind (stateEqAny_numAccounts input) fun _ =>
    StateEqAny.bind (stateEqAny_require _ _) fun _ =>
    StateEqAny.bind (stateEqAny_nextCursor _) fun _ =>
    StateEqAny.bind (stateEqAny_nextCursor _) fun _ =>
    StateEqAny.bind (stateEqAny_skipAccounts _ _) fun _ =>
    StateEqAny.bind (stateEqAny_rawLoadU64 _) fun _ =>
    stateEqAny_pure _

private theorem frameAny_parse2_bind {R : UInt64 → Prop} (input : Ptr)
    {f : AccountView × AccountView × ByteSlice × Ptr → SolanaM Unit}
    (hf : ∀ (authority : AccountView) (ix : ByteSlice) (programId : Ptr),
      FrameAny R (f (Input.firstAccount input, authority, ix, programId))) :
    FrameAny R (Input.parse2 input >>= f) := by
  intro s s' x hx hout
  cases hparse : Input.parse2 input s with
  | err c s1 =>
      have hs1 : s1 = s := stateEqAny_parse2 input s s1 (Or.inr ⟨c, hparse⟩)
      rcases hout with ⟨a, hok⟩ | ⟨c', herr⟩
      · change SolanaM.bind (Input.parse2 input) f s = .ok a s' at hok
        unfold SolanaM.bind at hok
        rw [hparse] at hok
        cases hok
      · change SolanaM.bind (Input.parse2 input) f s = .err c' s' at herr
        unfold SolanaM.bind at herr
        rw [hparse] at herr
        cases herr
        rw [hs1]
  | ok t s1 =>
      have hs1 : s1 = s := stateEqAny_parse2 input s s1 (Or.inl ⟨t, hparse⟩)
      obtain ⟨authority, ix, programId, ht⟩ :
          ∃ authority ix programId,
            t = (Input.firstAccount input, authority, ix, programId) := by
        have hpeel := hparse
        unfold Input.parse2 at hpeel
        simp only [bind_ok_iff, pure_ok_iff] at hpeel
        obtain ⟨_, _, _, _, _, _, authority, _, _, _, _, _, after, _, _,
          ixLen, _, _, ht, _⟩ := hpeel
        exact ⟨authority, { ptr := after + 8, len := ixLen },
          after + 8 + ixLen, ht⟩
      subst ht
      rcases hout with ⟨a, hok⟩ | ⟨c, herr⟩
      · change SolanaM.bind (Input.parse2 input) f s = .ok a s' at hok
        unfold SolanaM.bind at hok
        rw [hparse] at hok
        exact (hf authority ix programId s1 s' x hx
          (Or.inl ⟨a, hok⟩)).trans (by rw [hs1])
      · change SolanaM.bind (Input.parse2 input) f s = .err c s' at herr
        unfold SolanaM.bind at herr
        rw [hparse] at herr
        exact (hf authority ix programId s1 s' x hx
          (Or.inr ⟨c, herr⟩)).trans (by rw [hs1])

private theorem frameAny_entrypoint (input : Ptr)
    (hfit : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64) :
    FrameAny (inSpan (AccountView.dataPtr (Input.firstAccount input)) 72)
      (Foundra.SpendQuota.entrypoint input) := by
  unfold Foundra.SpendQuota.entrypoint
  refine FrameAny.bind
      (frameAny_of_stateEqAny (stateEqAny_numAccounts input)) fun _ =>
    FrameAny.bind
      (frameAny_of_stateEqAny (stateEqAny_require _ _)) fun _ =>
    frameAny_parse2_bind input fun authority ix programId =>
    FrameAny.bind
      (frameAny_of_stateEqAny (stateEqAny_require _ _)) fun _ =>
    FrameAny.bind
      (frameAny_of_stateEqAny
        (stateEqAny_requireNonDup (Input.firstAccount input) _)) fun _ =>
    FrameAny.bind
      (frameAny_of_stateEqAny (stateEqAny_requireNonDup authority _)) fun _ =>
    FrameAny.bind
      (frameAny_of_stateEqAny
        (stateEqAny_requireWritable (Input.firstAccount input) _)) fun _ =>
    FrameAny.bind
      (frameAny_of_stateEqAny (stateEqAny_requireSigner authority _)) fun _ =>
    FrameAny.bind
      (frameAny_of_stateEqAny (stateEqAny_requireKeyEq _ _ _)) fun _ =>
    FrameAny.bind
      (frameAny_of_stateEqAny
        (stateEqAny_dataLen (Input.firstAccount input))) fun _ =>
    FrameAny.bind
      (frameAny_of_stateEqAny (stateEqAny_require _ _)) fun _ =>
    FrameAny.bind
      (frameAny_of_stateEqAny (stateEqAny_loadU64 _ _)) fun operation =>
    FrameAny.bind
      (frameAny_of_stateEqAny (stateEqAny_loadU64 _ _)) fun first =>
    FrameAny.bind
      (frameAny_of_stateEqAny (stateEqAny_loadU64 _ _)) fun second =>
    FrameAny.cond _
      (frameAny_initQuota (Input.firstAccount input) authority first second hfit)
      (FrameAny.cond _
        (frameAny_reserveQuota (Input.firstAccount input) authority first second hfit)
        (frameAny_of_stateEqAny (stateEqAny_fail _)))

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  have hframe := frameAny_entrypoint input fits
  have hnot : ¬ inSpan (AccountView.dataPtr (Input.firstAccount input)) 72 addr := by
    have h72 : (72 : UInt64).toNat = 72 := rfl
    unfold inSpan
    rcases outside with h | h <;> omega
  have hout : (∃ a, Foundra.SpendQuota.entrypoint input state = .ok a result) ∨
      (∃ c, Foundra.SpendQuota.entrypoint input state = .err c result) := by
    unfold SolanaM.runEntry at accepted
    cases hentry : Foundra.SpendQuota.entrypoint input state with
    | ok a s' =>
        rw [hentry] at accepted
        cases accepted
        exact Or.inl ⟨a, rfl⟩
    | err c s' =>
        rw [hentry] at accepted
        cases accepted
        exact Or.inr ⟨_, rfl⟩
  exact hframe state result addr hnot hout
