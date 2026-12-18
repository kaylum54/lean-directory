import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

/-- A computation whose error codes are never `0`, so `runEntry = (0, _)` means success. -/
private def ErrNe {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s : SvmState) (c : UInt64) (s' : SvmState), m s = .err c s' → c ≠ 0

private theorem errNe_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : ErrNe m) (hf : ∀ a, ErrNe (f a)) : ErrNe (m >>= f) := by
  intro s c s' h
  cases hm' : m s with
  | err c' s1 =>
    have h2 : (m >>= f) s = .err c' s1 := by simp [Bind.bind, SolanaM.bind, hm']
    rw [h] at h2
    cases h2
    exact hm s c s' hm'
  | ok a s1 =>
    have h2 : (m >>= f) s = f a s1 := by simp [Bind.bind, SolanaM.bind, hm']
    rw [h2] at h
    exact hf a s1 c s' h

private theorem errNe_never_err {α : Type} {m : SolanaM α}
    (h : ∀ s, ∃ a s', m s = .ok a s') : ErrNe m := by
  intro s c s' hh
  obtain ⟨a, s'', ha⟩ := h s
  rw [ha] at hh
  cases hh

private theorem errNe_pure {α : Type} (a : α) : ErrNe (SolanaM.pure a) :=
  errNe_never_err fun s => ⟨a, s, rfl⟩

private theorem errNe_fail {α : Type} {code : UInt64} (h : code ≠ 0) :
    ErrNe (SolanaM.fail code : SolanaM α) := by
  intro s c s' hh
  simp only [SolanaM.fail, SvmStep.err.injEq] at hh
  rw [← hh.1]
  exact h

private theorem errNe_require {cond : Bool} {code : UInt64} (h : code ≠ 0) :
    ErrNe (SolanaM.require cond code) := by
  intro s c s' hh
  unfold SolanaM.require at hh
  cases cond with
  | true => simp [SolanaM.pure] at hh
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, SolanaM.fail, SvmStep.err.injEq] at hh
    rw [← hh.1]
    exact h

private theorem errNe_ite {α : Type} {c : Prop} [Decidable c] {t e : SolanaM α}
    (ht : ErrNe t) (he : ErrNe e) : ErrNe (if c then t else e) := by
  intro s code s' h
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    exact ht s code s' h
  · simp only [hc, ↓reduceIte] at h
    exact he s code s' h

private theorem errNe_pubkeyEq (p1 p2 : Ptr) : ErrNe (pubkeyEq p1 p2) :=
  errNe_never_err fun s =>
    ⟨decide (readPubkey s p1 = readPubkey s p2), s,
      (pubkeyEq_ok_iff p1 p2 _ s s).mpr ⟨rfl, rfl⟩⟩

private theorem errNe_pubkeyCopy (dst src : Ptr) : ErrNe (pubkeyCopy dst src) := by
  unfold pubkeyCopy
  refine errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun _ =>
    errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun _ =>
    errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun _ =>
    errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun _ =>
    errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun _ =>
    errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun _ =>
    errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun _ =>
    errNe_never_err fun s => ⟨_, _, rfl⟩

private theorem errNe_nextCursor (acc : AccountView) : ErrNe (AccountView.nextCursor acc) :=
  errNe_never_err fun s => ⟨_, s, AccountView.nextCursor_exact acc s⟩

private theorem errNe_skipAccounts (cursor : Ptr) (rem : UInt64) :
    ErrNe (Input.skipAccounts cursor rem) := by
  apply errNe_never_err
  intro s
  obtain ⟨p, hp⟩ : ∃ p, Input.skipAccounts cursor rem s = .ok p s := by
    suffices ∀ (n : Nat) (r : UInt64) (c : Ptr), r.toNat = n →
        ∃ p, Input.skipAccounts c r s = .ok p s from this rem.toNat rem cursor rfl
    intro n
    induction n with
    | zero =>
      intro r c hr
      have hr0 : r = 0 := UInt64.toNat_inj.mp hr
      refine ⟨c, ?_⟩
      rw [hr0]
      unfold Input.skipAccounts
      simp [Pure.pure, SolanaM.pure]
    | succ k ih =>
      intro r c hr
      have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
      obtain ⟨p, hp⟩ : ∃ p, Input.skipAccounts
          (if s.mem c = ABI.nonDupMarker then
            c + ((s.readU64 (c + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
          else c + 8) (r - 1) s = .ok p s := by
        apply ih
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_sub_of_le _ _
          (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
        omega
      refine ⟨p, ?_⟩
      rw [Input.skipAccounts]
      simp only [hne, ↓reduceDIte, Bind.bind, SolanaM.bind, AccountView.nextCursor_exact]
      exact hp

  exact ⟨p, s, hp⟩

private theorem errNe_requireSigner (acc : AccountView) :
    ErrNe (AccountView.requireSigner acc) := by
  unfold AccountView.requireSigner AccountView.isSigner
  exact errNe_bind
    (errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun _ => errNe_pure _)
    fun _ => errNe_require (by decide)

private theorem errNe_requireWritable (acc : AccountView) :
    ErrNe (AccountView.requireWritable acc) := by
  unfold AccountView.requireWritable AccountView.isWritable
  exact errNe_bind
    (errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun _ => errNe_pure _)
    fun _ => errNe_require (by decide)

private theorem errNe_requireNonDup (acc : AccountView) :
    ErrNe (AccountView.requireNonDup acc) := by
  unfold AccountView.requireNonDup
  exact errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩)
    fun _ => errNe_require (by decide)

private theorem errNe_requireKeyEq (p1 p2 : Ptr) (err : UInt64) (h : err ≠ 0) :
    ErrNe (requireKeyEq p1 p2 err) := by
  unfold requireKeyEq
  exact errNe_bind (errNe_pubkeyEq p1 p2) fun _ => errNe_require h

private theorem errNe_parse2 (input : Ptr) : ErrNe (Input.parse2 input) := by
  unfold Input.parse2
  refine errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun _ =>
    errNe_bind (errNe_require (by decide)) fun _ =>
    errNe_bind (errNe_nextCursor _) fun _ =>
    errNe_bind (errNe_nextCursor _) fun _ =>
    errNe_bind (errNe_skipAccounts _ _) fun _ =>
    errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun _ =>
    errNe_pure _

private theorem errNe_reserve (budget perRequest reserved expected sequence amount : UInt64) :
    ErrNe (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
  unfold Foundra.SpendQuota.reserve
  exact errNe_ite (errNe_fail (by decide)) <|
    errNe_ite (errNe_fail (by decide)) <|
    errNe_ite (errNe_fail (by decide)) <|
    errNe_ite (errNe_fail (by decide)) (errNe_pure _)

private theorem errNe_initializeQuota (quota authority : AccountView)
    (budget perRequest : UInt64) :
    ErrNe (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota
  refine errNe_bind (errNe_requireSigner quota) fun _ =>
    errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun _ =>
    errNe_bind (errNe_require (by decide)) fun _ =>
    errNe_bind (errNe_require (by decide)) fun _ =>
    errNe_bind (errNe_pubkeyCopy _ _) fun _ =>
    errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun _ =>
    errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun _ =>
    errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun _ =>
    errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun _ =>
    errNe_never_err fun s => ⟨_, _, rfl⟩

private theorem errNe_reserveQuota (quota authority : AccountView)
    (sequence amount : UInt64) :
    ErrNe (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  unfold Foundra.SpendQuota.reserveQuota
  refine errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun _ =>
    errNe_bind (errNe_require (by decide)) fun _ =>
    errNe_bind (errNe_requireKeyEq _ _ _ (by decide)) fun _ =>
    errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun _ =>
    errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun _ =>
    errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun _ =>
    errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun _ =>
    errNe_bind (errNe_reserve _ _ _ _ _ _) fun ⟨_, _⟩ =>
    errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun _ =>
    errNe_never_err fun s => ⟨_, _, rfl⟩

private theorem errNe_entrypoint (input : Ptr) :
    ErrNe (Foundra.SpendQuota.entrypoint input) := by
  unfold Foundra.SpendQuota.entrypoint
  refine errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun _ =>
    errNe_bind (errNe_require (by decide)) fun _ =>
    errNe_bind (errNe_parse2 input) fun ⟨quota, authority, ix, programId⟩ =>
    errNe_bind (errNe_require (by decide)) fun _ =>
    errNe_bind (errNe_requireNonDup quota) fun _ =>
    errNe_bind (errNe_requireNonDup authority) fun _ =>
    errNe_bind (errNe_requireWritable quota) fun _ =>
    errNe_bind (errNe_requireSigner authority) fun _ =>
    errNe_bind (errNe_requireKeyEq _ _ _ (by decide)) fun _ =>
    errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun _ =>
    errNe_bind (errNe_require (by decide)) fun _ =>
    errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun operation =>
    errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun first =>
    errNe_bind (errNe_never_err fun s => ⟨_, _, rfl⟩) fun secondArg =>
    errNe_ite (errNe_initializeQuota quota authority first secondArg)
      (errNe_ite (errNe_reserveQuota quota authority first secondArg)
        (errNe_fail (by decide)))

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
    cases h : Foundra.SpendQuota.entrypoint input state with
    | ok u s' =>
      have h2 : (0, s') = (0, result) := by
        simpa [SolanaM.runEntry, h] using accepted
      simp only [Prod.mk.injEq, true_and] at h2
      cases u
      rw [h2]
    | err c s' =>
      have h2 : (c, s') = (0, result) := by
        simpa [SolanaM.runEntry, h] using accepted
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact absurd rfl (errNe_entrypoint input state 0 s' h)
  unfold Foundra.SpendQuota.entrypoint at hok
  obtain ⟨count, s1, hstep, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  have hs1 : s1 = state := PureM.eq_state (PureM.numAccounts input) hstep
  rw [hs1] at hok
  obtain ⟨_, s1, hstep, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  have hs1 : s1 = state := PureM.eq_state (PureM.require _ _) hstep
  rw [hs1] at hok
  obtain ⟨⟨quota, auth, ix, programId⟩, s1, hparse, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  have hs1 : s1 = state := PureM.eq_state (PureM.parse2 input) hparse
  rw [hs1] at hok
  -- Identify the two parsed accounts: quota is the first account, auth is the second.
  unfold Input.parse2 at hparse
  obtain ⟨n, s1, hstep, hparse⟩ := (bind_ok_iff _ _ _ _ _).mp hparse
  have hs1 : s1 = state := PureM.eq_state (PureM.numAccounts input) hstep
  rw [hs1] at hparse
  obtain ⟨_, s1, hstep, hparse⟩ := (bind_ok_iff _ _ _ _ _).mp hparse
  have hs1 : s1 = state := PureM.eq_state (PureM.require _ _) hstep
  rw [hs1] at hparse
  obtain ⟨acc1, s1, hacc1, hparse⟩ := (bind_ok_iff _ _ _ _ _).mp hparse
  rw [second] at hacc1
  cases hacc1
  obtain ⟨after1, s1, hstep, hparse⟩ := (bind_ok_iff _ _ _ _ _).mp hparse
  have hs1 : s1 = state := PureM.eq_state (PureM.nextCursor _) hstep
  rw [hs1] at hparse
  obtain ⟨after, s1, hstep, hparse⟩ := (bind_ok_iff _ _ _ _ _).mp hparse
  have hs1 : s1 = state := PureM.eq_state (PureM.skipAccounts _ _) hstep
  rw [hs1] at hparse
  obtain ⟨ixLen, s1, hstep, hparse⟩ := (bind_ok_iff _ _ _ _ _).mp hparse
  have hs1 : s1 = state := PureM.eq_state (PureM.rawLoadU64 _) hstep
  rw [hs1] at hparse
  simp only [Pure.pure, SolanaM.pure, SvmStep.ok.injEq, Prod.mk.injEq] at hparse
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, -⟩ := hparse
  -- Peel the entrypoint checks; every step before dispatch preserves the state.
  obtain ⟨_, s1, hstep, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  have hs1 : s1 = state := PureM.eq_state (PureM.require _ _) hstep
  rw [hs1] at hok
  obtain ⟨_, s1, hstep, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  have hs1 : s1 = state := PureM.eq_state (PureM.requireNonDup _ _) hstep
  rw [hs1] at hok
  obtain ⟨_, s1, hstep, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  have hs1 : s1 = state := PureM.eq_state (PureM.requireNonDup _ _) hstep
  rw [hs1] at hok
  obtain ⟨_, s1, hstep, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  have hs1 : s1 = state := PureM.eq_state (PureM.requireWritable _ _) hstep
  rw [hs1] at hok
  obtain ⟨_, s1, hsign, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  have hs1 : s1 = state := PureM.eq_state (PureM.requireSigner _ _) hsign
  rw [hs1] at hok hsign
  have signer : state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 :=
    ((requireSigner_ok_iff authority _ state state).mp hsign).1
  obtain ⟨_, s1, hstep, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  have hs1 : s1 = state := PureM.eq_state (PureM.requireKeyEq _ _ _) hstep
  rw [hs1] at hok
  obtain ⟨size, s1, hstep, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  have hs1 : s1 = state := PureM.eq_state (PureM.dataLen _) hstep
  rw [hs1] at hok
  obtain ⟨_, s1, hstep, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  have hs1 : s1 = state := PureM.eq_state (PureM.require _ _) hstep
  rw [hs1] at hok
  obtain ⟨operation, s1, hstep, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  have hs1 : s1 = state := PureM.eq_state (PureM.loadU64 _ _) hstep
  rw [hs1] at hok
  obtain ⟨first, s1, hstep, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  have hs1 : s1 = state := PureM.eq_state (PureM.loadU64 _ _) hstep
  rw [hs1] at hok
  obtain ⟨secondArg, s1, hstep, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  have hs1 : s1 = state := PureM.eq_state (PureM.loadU64 _ _) hstep
  rw [hs1] at hok
  by_cases hop1 : (operation == 1) = true
  · simp only [hop1, ↓reduceIte] at hok
    -- Initialize cannot succeed on an initialized quota.
    have hrej := Foundra.SpendQuota.initializeQuotaRejectsInitialized
      (Input.firstAccount input) authority first secondArg state (by
        rw [initialized]
        decide)
    have hrun : SolanaM.runEntry
        (Foundra.SpendQuota.initializeQuota (Input.firstAccount input) authority
          first secondArg) state = (0, result) := by
      simp [SolanaM.runEntry, hok]
    rw [hrun] at hrej
    exact absurd rfl hrej.1
  by_cases hop2 : (operation == 2) = true
  · simp only [hop1, hop2, ↓reduceIte] at hok
    unfold Foundra.SpendQuota.reserveQuota at hok
    obtain ⟨version, s1, hstep, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
    have hs1 : s1 = state := PureM.eq_state (PureM.readDataU64 _ _) hstep
    rw [hs1] at hok
    obtain ⟨_, s1, hstep, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
    have hs1 : s1 = state := PureM.eq_state (PureM.require _ _) hstep
    rw [hs1] at hok
    obtain ⟨_, s1, hkey, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
    have keyEq : readPubkey state
        (AccountView.dataPtr (Input.firstAccount input) +
          Foundra.SpendQuota.authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) :=
      ((requireKeyEq_ok_iff _ _ _ state s1).mp hkey).1
    exact ⟨signer, keyEq⟩
  · simp [hop1, hop2, SolanaM.fail] at hok
