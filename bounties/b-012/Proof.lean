import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

private def ErrNe {α : Type} (m : SolanaM α) : Prop :=
  ∀ (c : UInt64) (s s' : SvmState), m s = .err c s' → c ≠ 0

namespace ErrNe

private theorem pure {α : Type} (a : α) : ErrNe (Pure.pure a : SolanaM α) := by
  intro c s s' h
  cases h

private theorem fail {α : Type} (code : UInt64) (hne : code ≠ 0) :
    ErrNe (SolanaM.fail code : SolanaM α) := by
  intro c s s' h
  cases h
  exact hne

private theorem require (cond : Bool) (code : UInt64) (hne : code ≠ 0) :
    ErrNe (SolanaM.require cond code) := by
  unfold SolanaM.require
  cases cond
  · exact fail code hne
  · exact pure ()

private theorem bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : ErrNe m) (hf : ∀ a, ErrNe (f a)) : ErrNe (m >>= f) := by
  intro c s s' h
  cases hm_eq : m s with
  | err c1 s1 =>
    simp only [Bind.bind, SolanaM.bind, hm_eq, SvmStep.err.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hm c1 s s1 hm_eq
  | ok a s1 =>
    apply hf a c s1 s'
    simpa [Bind.bind, SolanaM.bind, hm_eq] using h

private theorem cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : ErrNe t) (he : ErrNe e) : ErrNe (if b then t else e) := by
  cases b
  · simpa using he
  · simpa using ht

private theorem ite {α : Type} (p : Prop) [Decidable p] {t e : SolanaM α}
    (ht : ErrNe t) (he : ErrNe e) : ErrNe (if p then t else e) := by
  by_cases hp : p
  · simpa [hp] using ht
  · simpa [hp] using he

private theorem rawLoadU8 (ptr : Ptr) : ErrNe (LeanSVM.rawLoadU8 ptr) := by
  intro c s s' h
  cases h

private theorem rawLoadU64 (ptr : Ptr) : ErrNe (LeanSVM.rawLoadU64 ptr) := by
  intro c s s' h
  cases h

private theorem rawStoreU64 (ptr v : UInt64) : ErrNe (LeanSVM.rawStoreU64 ptr v) := by
  intro c s s' h
  cases h

private theorem loadU64 (ptr off : UInt64) : ErrNe (LeanSVM.loadU64 ptr off) :=
  rawLoadU64 _

private theorem pubkeyEq (p1 p2 : Ptr) : ErrNe (LeanSVM.pubkeyEq p1 p2) := by
  unfold LeanSVM.pubkeyEq
  refine bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (pure _) ?_
  refine bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (pure _) ?_
  refine bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (pure _) ?_
  exact bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ => pure _

private theorem pubkeyCopy (dst src : Ptr) : ErrNe (LeanSVM.pubkeyCopy dst src) := by
  unfold LeanSVM.pubkeyCopy
  refine bind (rawLoadU64 _) fun _ => bind (rawStoreU64 _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawStoreU64 _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawStoreU64 _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => rawStoreU64 _ _

private theorem requireKeyEq (p1 p2 : Ptr) (err : UInt64) (hne : err ≠ 0) :
    ErrNe (LeanSVM.requireKeyEq p1 p2 err) :=
  bind (pubkeyEq p1 p2) fun _ => require _ err hne

private theorem isSigner (acc : AccountView) : ErrNe (AccountView.isSigner acc) :=
  bind (rawLoadU8 _) fun _ => pure _

private theorem isWritable (acc : AccountView) : ErrNe (AccountView.isWritable acc) :=
  bind (rawLoadU8 _) fun _ => pure _

private theorem requireSigner (acc : AccountView) :
    ErrNe (AccountView.requireSigner acc) :=
  bind (isSigner acc) fun _ => require _ _ (by decide)

private theorem requireWritable (acc : AccountView) :
    ErrNe (AccountView.requireWritable acc) :=
  bind (isWritable acc) fun _ => require _ _ (by decide)

private theorem requireNonDup (acc : AccountView) :
    ErrNe (AccountView.requireNonDup acc) :=
  bind (rawLoadU8 _) fun _ => require _ _ (by decide)

private theorem dataLen (acc : AccountView) : ErrNe (AccountView.dataLen acc) :=
  rawLoadU64 _

private theorem readDataU64 (acc : AccountView) (off : UInt64) :
    ErrNe (AccountView.readDataU64 acc off) :=
  rawLoadU64 _

private theorem writeDataU64 (acc : AccountView) (off v : UInt64) :
    ErrNe (AccountView.writeDataU64 acc off v) :=
  rawStoreU64 _ _

private theorem numAccounts (input : Ptr) : ErrNe (Input.numAccounts input) :=
  rawLoadU64 _

private theorem nextCursor (acc : AccountView) :
    ErrNe (AccountView.nextCursor acc) :=
  bind (rawLoadU8 _) fun _ =>
    cond _ (bind (rawLoadU64 _) fun _ => pure _) (pure _)

private theorem skipAccounts (cursor : Ptr) (rem : UInt64) :
    ErrNe (Input.skipAccounts cursor rem) := by
  suffices ∀ (n : Nat) (r : UInt64) (c : Ptr), r.toNat = n →
      ErrNe (Input.skipAccounts c r) from this rem.toNat rem cursor rfl
  intro n
  induction n with
  | zero =>
    intro r c hr
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    rw [hr0]
    unfold Input.skipAccounts
    simp only [↓reduceDIte]
    exact pure _
  | succ k ih =>
    intro r c hr
    have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
    unfold Input.skipAccounts
    simp only [hne, ↓reduceDIte]
    refine bind (nextCursor c) fun nxt => ?_
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hrsub : (r - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
      omega
    exact ih (r - 1) nxt hrsub

private theorem parse2 (input : Ptr) : ErrNe (Input.parse2 input) := by
  unfold Input.parse2
  refine bind (numAccounts input) fun _ => bind (require _ _ (by decide)) fun _ =>
    bind (nextCursor _) fun _ => bind (nextCursor _) fun _ =>
    bind (skipAccounts _ _) fun _ => bind (rawLoadU64 _) fun _ => pure _

private theorem reserve (budget perRequest reserved expected sequence amount : UInt64) :
    ErrNe (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
  unfold Foundra.SpendQuota.reserve
  refine ite _ (fail _ (by decide)) ?_
  refine ite _ (fail _ (by decide)) ?_
  refine ite _ (fail _ (by decide)) ?_
  refine ite _ (fail _ (by decide)) ?_
  exact pure _

private theorem initializeQuota (quota authority : AccountView) (budget perRequest : UInt64) :
    ErrNe (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota
  refine bind (requireSigner quota) fun _ =>
    bind (readDataU64 quota 0) fun _ =>
    bind (require _ _ (by decide)) fun _ =>
    bind (require _ _ (by decide)) fun _ =>
    bind (pubkeyCopy _ _) fun _ =>
    bind (writeDataU64 quota _ _) fun _ =>
    bind (writeDataU64 quota _ _) fun _ =>
    bind (writeDataU64 quota _ _) fun _ =>
    bind (writeDataU64 quota _ _) fun _ =>
    writeDataU64 quota _ _

private theorem reserveQuota (quota authority : AccountView) (sequence amount : UInt64) :
    ErrNe (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  unfold Foundra.SpendQuota.reserveQuota
  refine bind (readDataU64 quota 0) fun _ =>
    bind (require _ _ (by decide)) fun _ =>
    bind (requireKeyEq _ _ _ (by decide)) fun _ =>
    bind (readDataU64 quota _) fun _ =>
    bind (readDataU64 quota _) fun _ =>
    bind (readDataU64 quota _) fun _ =>
    bind (readDataU64 quota _) fun _ =>
    bind (reserve _ _ _ _ _ _) fun p =>
    bind (writeDataU64 quota Foundra.SpendQuota.reservedOffset p.1) fun _ =>
    writeDataU64 quota Foundra.SpendQuota.sequenceOffset p.2

private theorem entrypoint (input : Ptr) :
    ErrNe (Foundra.SpendQuota.entrypoint input) := by
  unfold Foundra.SpendQuota.entrypoint
  refine bind (numAccounts input) fun _ =>
    bind (require _ _ (by decide)) fun _ =>
    bind (parse2 input) fun p =>
    bind (require _ _ (by decide)) fun _ =>
    bind (requireNonDup p.1) fun _ =>
    bind (requireNonDup p.2.1) fun _ =>
    bind (requireWritable p.1) fun _ =>
    bind (requireSigner p.2.1) fun _ =>
    bind (requireKeyEq (AccountView.ownerPtr p.1) p.2.2.2 _ (by decide)) fun _ =>
    bind (dataLen p.1) fun _ =>
    bind (require _ _ (by decide)) fun _ =>
    bind (loadU64 p.2.2.1.ptr 0) fun _ =>
    bind (loadU64 p.2.2.1.ptr 8) fun first =>
    bind (loadU64 p.2.2.1.ptr 16) fun secondArg =>
    cond _ (initializeQuota p.1 p.2.1 first secondArg)
      (cond _ (reserveQuota p.1 p.2.1 first secondArg) (fail _ (by decide)))

end ErrNe

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  have hok : Foundra.SpendQuota.entrypoint input state = .ok () result := by
    cases hentry : Foundra.SpendQuota.entrypoint input state with
    | err c s' =>
      have hcode : c = 0 := by
        have := accepted
        unfold SolanaM.runEntry at this
        rw [hentry] at this
        exact congrArg Prod.fst this
      exact absurd hcode (ErrNe.entrypoint input c state s' hentry)
    | ok u s' =>
      cases u
      have hs' : s' = result := by
        have := accepted
        unfold SolanaM.runEntry at this
        rw [hentry] at this
        exact congrArg Prod.snd this
      subst hs'
      rfl
  unfold Foundra.SpendQuota.entrypoint at hok
  simp only [bind_ok_iff] at hok
  rcases hok with ⟨count, s1, hcount, u1, s2, hreqCount,
    ⟨quota, auth, ix, programId⟩, s3, hparse, u2, s4, hreqLen,
    u3, s5, hnonDupQ, u4, s6, hnonDupA, u5, s7, hwritable,
    u6, s8, hsigner, u7, s9, howner, size, s10, hsize, u8, s11, hreqSize,
    operation, s12, hoperation, first, s13, hfirst, secondArg, s14, hsecondArg,
    hdispatch⟩
  have hs1 : state = s1 := (PureM.numAccounts input state count s1 hcount).symm
  subst hs1
  have hs2 : state = s2 := ((require_ok_iff _ _ () state s2).mp hreqCount |>.2).symm
  subst hs2
  have hs3 : state = s3 := (PureM.parse2 input state _ s3 hparse).symm
  subst hs3
  have hs4 : state = s4 := ((require_ok_iff _ _ () state s4).mp hreqLen |>.2).symm
  subst hs4
  have hs5 : state = s5 := (PureM.requireNonDup quota _ state () s5 hnonDupQ).symm
  subst hs5
  have hs6 : state = s6 := (PureM.requireNonDup auth _ state () s6 hnonDupA).symm
  subst hs6
  have hs7 : state = s7 := (PureM.requireWritable quota _ state () s7 hwritable).symm
  subst hs7
  have hs8 : state = s8 := (PureM.requireSigner auth _ state () s8 hsigner).symm
  subst hs8
  have hs9 : state = s9 :=
    ((requireKeyEq_ok_iff _ _ _ state s9).mp howner |>.2).symm
  subst hs9
  have hs10 : state = s10 := (PureM.dataLen quota state size s10 hsize).symm
  subst hs10
  have hs11 : state = s11 := ((require_ok_iff _ _ () state s11).mp hreqSize |>.2).symm
  subst hs11
  have hs12 : state = s12 := (PureM.loadU64 ix.ptr 0 state operation s12 hoperation).symm
  subst hs12
  have hs13 : state = s13 := (PureM.loadU64 ix.ptr 8 state first s13 hfirst).symm
  subst hs13
  have hs14 : state = s14 := (PureM.loadU64 ix.ptr 16 state secondArg s14 hsecondArg).symm
  subst hs14
  -- Identify quota and auth from parse2.
  have hquota : quota = Input.firstAccount input ∧ auth = authority := by
    unfold Input.parse2 at hparse
    simp only [bind_ok_iff] at hparse
    rcases hparse with ⟨n, t1, hn, u0, t2, hreqN, acc1, t3, hacc1,
      after1, t4, hafter1, after, t5, hafter, ixLen, t6, hixLen, hpure⟩
    have ht1 : state = t1 := (PureM.numAccounts input state n t1 hn).symm
    subst ht1
    have ht2 : state = t2 := ((require_ok_iff _ _ () state t2).mp hreqN |>.2).symm
    subst ht2
    have hacc1eq : acc1 = authority := by
      rw [second] at hacc1
      cases hacc1
      rfl
    have ht3 : state = t3 := (PureM.nextCursor _ state acc1 t3 hacc1).symm
    subst ht3
    have ht4 : state = t4 := (PureM.nextCursor _ state after1 t4 hafter1).symm
    subst ht4
    have ht5 : state = t5 := (PureM.skipAccounts _ _ state after t5 hafter).symm
    subst ht5
    have ht6 : state = t6 := (PureM.rawLoadU64 _ state ixLen t6 hixLen).symm
    subst ht6
    simp only [pure_ok_iff] at hpure
    obtain ⟨htuple, -⟩ := hpure
    cases htuple
    exact ⟨rfl, hacc1eq⟩
  obtain ⟨rfl, rfl⟩ := hquota
  have hsignerNe : state.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 :=
    (requireSigner_ok_iff auth _ state state).mp hsigner |>.1
  refine ⟨hsignerNe, ?_⟩
  by_cases hop1 : operation == 1
  · rw [ite_eq_left hop1] at hdispatch
    unfold Foundra.SpendQuota.initializeQuota at hdispatch
    simp only [bind_ok_iff] at hdispatch
    rcases hdispatch with ⟨w0, u1, hsignQ, version, u2, hversion, w1, u3, hreqVersion, hrest⟩
    have hu1 : state = u1 := (PureM.requireSigner _ _ state () u1 hsignQ).symm
    subst hu1
    have hversionEq : version = 1 := by
      have hv := hversion
      unfold AccountView.readDataU64 rawLoadU64 at hv
      cases hv
      simpa [AccountView.dataPtr] using initialized
    have hu2 : state = u2 := (PureM.readDataU64 _ 0 state version u2 hversion).symm
    subst hu2
    have hcond := (require_ok_iff _ _ () state u3).mp hreqVersion |>.1
    rw [hversionEq] at hcond
    simp at hcond
  by_cases hop2 : operation == 2
  · rw [ite_eq_right hop1, ite_eq_left hop2] at hdispatch
    unfold Foundra.SpendQuota.reserveQuota at hdispatch
    simp only [bind_ok_iff] at hdispatch
    rcases hdispatch with ⟨version, u1, hversion, w0, u2, hreqVersion,
      w1, u3, hkey, hrest⟩
    have hu1 : state = u1 := (PureM.readDataU64 _ 0 state version u1 hversion).symm
    subst hu1
    have hu2 : state = u2 := ((require_ok_iff _ _ () state u2).mp hreqVersion |>.2).symm
    subst hu2
    exact (requireKeyEq_ok_iff _ _ _ state u3).mp hkey |>.1
  · rw [ite_eq_right hop1, ite_eq_right hop2] at hdispatch
    cases hdispatch
