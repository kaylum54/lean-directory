import FoundraSpendQuota

namespace Foundra.SpendQuota.B013Proof

open LeanSVM LeanSVM.Verify

private def NonZeroErr {α : Type} (m : SolanaM α) : Prop :=
  ∀ s e s', m s = .err e s' → e ≠ 0

private theorem nze_pure {α : Type} (a : α) : NonZeroErr (Pure.pure a : SolanaM α) := by
  intro s e s' h; cases h

private theorem nze_solanaPure {α : Type} (a : α) : NonZeroErr (SolanaM.pure a) := by
  intro s e s' h; cases h

private theorem nze_fail {α : Type} {c : UInt64} (hc : c ≠ 0) : NonZeroErr (SolanaM.fail c : SolanaM α) := by
  intro s e s' h; cases h; exact hc

private theorem nze_require {cond : Bool} {c : UInt64} (hc : c ≠ 0) : NonZeroErr (SolanaM.require cond c) := by
  intro s e s' h
  unfold SolanaM.require at h
  cases cond
  · cases h; exact hc
  · cases h

private theorem nze_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : NonZeroErr m) (hf : ∀ a, NonZeroErr (f a)) : NonZeroErr (m >>= f) := by
  intro s e s' h
  change SolanaM.bind m f s = .err e s' at h
  unfold SolanaM.bind at h
  cases hm_eq : m s with
  | err e1 s1 => rw [hm_eq] at h; cases h; exact hm s e s' hm_eq
  | ok a s1 => rw [hm_eq] at h; exact hf a s1 e s' h

private theorem nze_ite {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α}
    (ht : c → NonZeroErr t) (he : ¬ c → NonZeroErr e) : NonZeroErr (if c then t else e) := by
  intro s code s' h
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact ht hc s code s' h
  · simp only [hc, ↓reduceIte] at h; exact he hc s code s' h

private theorem nze_cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : b = true → NonZeroErr t) (he : b = false → NonZeroErr e) : NonZeroErr (if b then t else e) :=
  nze_ite (b = true) ht (fun h => he (Bool.eq_false_iff.mpr h))

private theorem nze_rawLoadU8 (p : Ptr) : NonZeroErr (rawLoadU8 p) := by
  intro s e s' h; cases h

private theorem nze_rawLoadU64 (p : Ptr) : NonZeroErr (rawLoadU64 p) := by
  intro s e s' h; cases h

private theorem nze_rawStoreU64 (p v : UInt64) : NonZeroErr (rawStoreU64 p v) := by
  intro s e s' h; cases h

private theorem nze_loadU64 (p off : UInt64) : NonZeroErr (loadU64 p off) :=
  nze_rawLoadU64 (p + off)

private theorem nze_pubkeyEq (p1 p2 : Ptr) : NonZeroErr (pubkeyEq p1 p2) := by
  unfold pubkeyEq
  refine nze_bind (nze_rawLoadU64 _) fun _ => nze_bind (nze_rawLoadU64 _) fun _ =>
    nze_cond _ (fun _ => nze_pure _) fun _ =>
    nze_bind (nze_rawLoadU64 _) fun _ => nze_bind (nze_rawLoadU64 _) fun _ =>
    nze_cond _ (fun _ => nze_pure _) fun _ =>
    nze_bind (nze_rawLoadU64 _) fun _ => nze_bind (nze_rawLoadU64 _) fun _ =>
    nze_cond _ (fun _ => nze_pure _) fun _ =>
    nze_bind (nze_rawLoadU64 _) fun _ => nze_bind (nze_rawLoadU64 _) fun _ => nze_pure _

private theorem nze_pubkeyCopy (dst src : Ptr) : NonZeroErr (pubkeyCopy dst src) := by
  unfold pubkeyCopy
  refine nze_bind (nze_rawLoadU64 _) fun _ => nze_bind (nze_rawStoreU64 _ _) fun _ =>
    nze_bind (nze_rawLoadU64 _) fun _ => nze_bind (nze_rawStoreU64 _ _) fun _ =>
    nze_bind (nze_rawLoadU64 _) fun _ => nze_bind (nze_rawStoreU64 _ _) fun _ =>
    nze_bind (nze_rawLoadU64 _) fun _ => nze_rawStoreU64 _ _

private theorem nze_requireKeyEq (p1 p2 err : UInt64) (hc : err ≠ 0) : NonZeroErr (requireKeyEq p1 p2 err) :=
  nze_bind (nze_pubkeyEq p1 p2) fun _ => nze_require hc

private theorem nze_nextCursor (acc : AccountView) : NonZeroErr (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  exact nze_bind (nze_rawLoadU8 _) fun _ =>
    nze_cond _ (fun _ => nze_bind (nze_rawLoadU64 _) fun _ => nze_pure _) (fun _ => nze_pure _)

private theorem nze_skipAccounts (c : Ptr) (rem : UInt64) : NonZeroErr (Input.skipAccounts c rem) := by
  intro s e s' h
  suffices ∀ n : Nat, ∀ (r : UInt64) (cur : Ptr), r.toNat = n →
      Input.skipAccounts cur r s = .err e s' → e ≠ 0 from
    this rem.toNat rem c rfl h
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
    | err e1 s1 => rw [hnc] at hok; cases hok; exact nze_nextCursor cur s e s' hnc
    | ok nxt s1 =>
      rw [hnc] at hok
      have hs1 : s1 = s := PureM.nextCursor cur s nxt s1 hnc
      rw [hs1] at hok
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hrsub : (r - 1).toNat = k := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega
      exact ih (r - 1) nxt hrsub hok

private theorem nze_parse2 (input : Ptr) : NonZeroErr (Input.parse2 input) := by
  unfold Input.parse2 Input.numAccounts
  exact nze_bind (nze_rawLoadU64 _) fun _ =>
    nze_bind (nze_require (by decide)) fun _ =>
    nze_bind (nze_nextCursor _) fun _ =>
    nze_bind (nze_nextCursor _) fun _ =>
    nze_bind (nze_skipAccounts _ _) fun _ =>
    nze_bind (nze_rawLoadU64 _) fun _ => nze_pure _

private theorem nze_reserve (budget perRequest reserved expected sequence amount : UInt64) :
    NonZeroErr (reserve budget perRequest reserved expected sequence amount) := by
  unfold reserve
  exact nze_ite _ (fun _ => nze_fail (by decide)) fun _ =>
    nze_ite _ (fun _ => nze_fail (by decide)) fun _ =>
    nze_ite _ (fun _ => nze_fail (by decide)) fun _ =>
    nze_ite _ (fun _ => nze_fail (by decide)) fun _ =>
    nze_solanaPure _

private theorem nze_initializeQuota (quota authority : AccountView) (budget perRequest : UInt64) :
    NonZeroErr (initializeQuota quota authority budget perRequest) := by
  unfold initializeQuota AccountView.requireSigner AccountView.isSigner AccountView.readDataU64 AccountView.writeDataU64
  exact nze_bind (nze_bind (nze_bind (nze_rawLoadU8 _) fun _ => nze_pure _) fun _ => nze_require (by decide)) fun _ =>
    nze_bind (nze_rawLoadU64 _) fun _ =>
    nze_bind (nze_require (by decide)) fun _ =>
    nze_bind (nze_require (by decide)) fun _ =>
    nze_bind (nze_pubkeyCopy _ _) fun _ =>
    nze_bind (nze_rawStoreU64 _ _) fun _ =>
    nze_bind (nze_rawStoreU64 _ _) fun _ =>
    nze_bind (nze_rawStoreU64 _ _) fun _ =>
    nze_bind (nze_rawStoreU64 _ _) fun _ =>
    nze_rawStoreU64 _ _

private theorem nze_reserveQuota (quota authority : AccountView) (sequence amount : UInt64) :
    NonZeroErr (reserveQuota quota authority sequence amount) := by
  unfold reserveQuota AccountView.readDataU64 AccountView.writeDataU64
  exact nze_bind (nze_rawLoadU64 _) fun _ =>
    nze_bind (nze_require (by decide)) fun _ =>
    nze_bind (nze_requireKeyEq _ _ _ (by decide)) fun _ =>
    nze_bind (nze_rawLoadU64 _) fun _ =>
    nze_bind (nze_rawLoadU64 _) fun _ =>
    nze_bind (nze_rawLoadU64 _) fun _ =>
    nze_bind (nze_rawLoadU64 _) fun _ =>
    nze_bind (nze_reserve _ _ _ _ _ _) fun _ =>
    nze_bind (nze_rawStoreU64 _ _) fun _ =>
    nze_rawStoreU64 _ _

private theorem nze_entrypoint (input : Ptr) : NonZeroErr (entrypoint input) := by
  unfold entrypoint Input.numAccounts AccountView.requireNonDup AccountView.requireWritable
    AccountView.requireSigner AccountView.isWritable AccountView.isSigner AccountView.dataLen
  exact nze_bind (nze_rawLoadU64 _) fun _ =>
    nze_bind (nze_require (by decide)) fun _ =>
    nze_bind (nze_parse2 input) fun _ =>
    nze_bind (nze_require (by decide)) fun _ =>
    nze_bind (nze_bind (nze_rawLoadU8 _) fun _ => nze_require (by decide)) fun _ =>
    nze_bind (nze_bind (nze_rawLoadU8 _) fun _ => nze_require (by decide)) fun _ =>
    nze_bind (nze_bind (nze_bind (nze_rawLoadU8 _) fun _ => nze_pure _) fun _ => nze_require (by decide)) fun _ =>
    nze_bind (nze_bind (nze_bind (nze_rawLoadU8 _) fun _ => nze_pure _) fun _ => nze_require (by decide)) fun _ =>
    nze_bind (nze_requireKeyEq _ _ _ (by decide)) fun _ =>
    nze_bind (nze_rawLoadU64 _) fun _ =>
    nze_bind (nze_require (by decide)) fun _ =>
    nze_bind (nze_loadU64 _ _) fun _ =>
    nze_bind (nze_loadU64 _ _) fun _ =>
    nze_bind (nze_loadU64 _ _) fun _ =>
    nze_cond _ (fun _ => nze_initializeQuota _ _ _ _) fun _ =>
    nze_cond _ (fun _ => nze_reserveQuota _ _ _ _) fun _ =>
    nze_fail (by decide)

private theorem entrypoint_ok_of_runEntry (input : Ptr) (state result : SvmState)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    entrypoint input state = .ok () result := by
  unfold SolanaM.runEntry at accepted
  cases h : entrypoint input state with
  | ok u s' =>
    rw [h] at accepted
    cases accepted
    cases u
    rfl
  | err code s' =>
    rw [h] at accepted
    have h0 : code = 0 := congrArg Prod.fst accepted
    exact absurd h0 (nze_entrypoint input state code s' h)

private theorem pure_reserve (budget perRequest reserved expected sequence amount : UInt64) :
    PureM (reserve budget perRequest reserved expected sequence amount) := by
  unfold reserve
  exact PureM.ite _ (fun _ => PureM.fail _) fun _ =>
    PureM.ite _ (fun _ => PureM.fail _) fun _ =>
    PureM.ite _ (fun _ => PureM.fail _) fun _ =>
    PureM.ite _ (fun _ => PureM.fail _) fun _ =>
    PureM.solanaPure _

private theorem writeDataU64_within (quota : AccountView) (off v : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (hoff : off.toNat + 8 ≤ 72) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72) (AccountView.writeDataU64 quota off v) := by
  unfold AccountView.writeDataU64
  rw [← UInt64.add_assoc]
  change WritesWithin (inSpan (AccountView.dataPtr quota) 72) (rawStoreU64 (AccountView.dataPtr quota + off) v)
  have hadd : (AccountView.dataPtr quota + off).toNat = (AccountView.dataPtr quota).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have h8 : (AccountView.dataPtr quota + off).toNat + 8 ≤ 2 ^ 64 := by omega
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h72n : (72 : UInt64).toNat = 72 := rfl
  exact WritesWithin.weaken (fun x hx => by
    unfold inSpan at hx ⊢
    rw [h8n, hadd] at hx
    rw [h72n]
    omega) (WritesWithin.rawStoreU64 (AccountView.dataPtr quota + off) v h8)

private theorem initializeQuota_within (quota authority : AccountView) (budget perRequest : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72) (initializeQuota quota authority budget perRequest) := by
  unfold initializeQuota
  have hauthOff : authorityOffset.toNat = 8 := rfl
  have hauthAdd : (AccountView.dataPtr quota + authorityOffset).toNat = (AccountView.dataPtr quota).toNat + 8 := by
    rw [u64_add_toNat_noWrap (by rw [hauthOff]; omega), hauthOff]
  have hauthFits : (AccountView.dataPtr quota + authorityOffset).toNat + 32 ≤ 2 ^ 64 := by omega
  have h32n : (32 : UInt64).toNat = 32 := rfl
  have h72n : (72 : UInt64).toNat = 72 := rfl
  have hpk : WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (pubkeyCopy (AccountView.dataPtr quota + authorityOffset) (AccountView.keyPtr authority)) :=
    WritesWithin.weaken (fun x hx => by
      unfold inSpan at hx ⊢
      rw [h32n, hauthAdd] at hx
      rw [h72n]
      omega) (WritesWithin.pubkeyCopy _ _ hauthFits)
  exact WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.requireSigner quota)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota 0)) fun _ =>
    WritesWithin.bind (WritesWithin.require _ _ _) fun _ =>
    WritesWithin.bind (WritesWithin.require _ _ _) fun _ =>
    WritesWithin.bind hpk fun _ =>
    WritesWithin.bind (writeDataU64_within quota budgetOffset budget fits (by decide)) fun _ =>
    WritesWithin.bind (writeDataU64_within quota perRequestOffset perRequest fits (by decide)) fun _ =>
    WritesWithin.bind (writeDataU64_within quota reservedOffset 0 fits (by decide)) fun _ =>
    WritesWithin.bind (writeDataU64_within quota sequenceOffset 1 fits (by decide)) fun _ =>
    writeDataU64_within quota 0 1 fits (by decide)

private theorem reserveQuota_within (quota authority : AccountView) (sequence amount : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72) (reserveQuota quota authority sequence amount) := by
  unfold reserveQuota
  exact WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota 0)) fun _ =>
    WritesWithin.bind (WritesWithin.require _ _ _) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.requireKeyEq _ _ _)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota budgetOffset)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota perRequestOffset)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota reservedOffset)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota sequenceOffset)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (pure_reserve _ _ _ _ _ _)) fun _ =>
    WritesWithin.bind (writeDataU64_within quota reservedOffset _ fits (by decide)) fun _ =>
    writeDataU64_within quota sequenceOffset _ fits (by decide)

private theorem parse2_firstAccount (input : Ptr) (quota authority : AccountView) (ix : ByteSlice)
    (programId : Ptr) (s s' : SvmState)
    (h : Input.parse2 input s = .ok (quota, authority, ix, programId) s') :
    quota = Input.firstAccount input ∧ s' = s := by
  have hs : s' = s := PureM.parse2 input s _ s' h
  unfold Input.parse2 at h
  simp only [bind_ok_iff] at h
  rcases h with ⟨n, s1, _, _, s2, _, acc1, s3, _, after1, s4, _, after, s5, _, ixLen, s6, _, hret⟩
  simp only [pure_ok_iff, Prod.mk.injEq] at hret
  exact ⟨hret.1.1, hs⟩

end Foundra.SpendQuota.B013Proof

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  have hok := Foundra.SpendQuota.B013Proof.entrypoint_ok_of_runEntry input state result accepted
  unfold entrypoint at hok
  simp only [bind_ok_iff] at hok
  rcases hok with ⟨count, s1, h1, _, s2, h2, ⟨quota, authority, ix, programId⟩, s3, h3,
    _, s4, h4, _, s5, h5, _, s6, h6, _, s7, h7, _, s8, h8, _, s9, h9, size, s10, h10,
    _, s11, h11, op, s12, h12, first, s13, h13, second, s14, h14, hrest⟩
  have e1 := PureM.numAccounts input state count s1 h1; subst s1
  have e2 := PureM.require _ _ state () s2 h2; subst s2
  have ⟨hquota, e3⟩ := Foundra.SpendQuota.B013Proof.parse2_firstAccount input quota authority ix programId state s3 h3
  subst s3; subst quota
  have e4 := PureM.require _ _ state () s4 h4; subst s4
  have e5 := PureM.requireNonDup _ _ state () s5 h5; subst s5
  have e6 := PureM.requireNonDup _ _ state () s6 h6; subst s6
  have e7 := PureM.requireWritable _ _ state () s7 h7; subst s7
  have e8 := PureM.requireSigner _ _ state () s8 h8; subst s8
  have e9 := PureM.requireKeyEq _ _ _ state () s9 h9; subst s9
  have e10 := PureM.dataLen _ state size s10 h10; subst s10
  have e11 := PureM.require _ _ state () s11 h11; subst s11
  have e12 := PureM.loadU64 _ _ state op s12 h12; subst s12
  have e13 := PureM.loadU64 _ _ state first s13 h13; subst s13
  have e14 := PureM.loadU64 _ _ state second s14 h14; subst s14
  have h72n : (72 : UInt64).toNat = 72 := rfl
  have hout : ¬ inSpan (AccountView.dataPtr (Input.firstAccount input)) 72 addr := by
    unfold inSpan
    rw [h72n]
    omega
  by_cases hop1 : (op == 1) = true
  · simp only [hop1, ↓reduceIte] at hrest
    exact WritesWithin.readU8_outside
      (Foundra.SpendQuota.B013Proof.initializeQuota_within (Input.firstAccount input) authority first second fits)
      hrest hout
  · simp only [hop1, Bool.false_eq_true, ↓reduceIte] at hrest
    by_cases hop2 : (op == 2) = true
    · simp only [hop2, ↓reduceIte] at hrest
      exact WritesWithin.readU8_outside
        (Foundra.SpendQuota.B013Proof.reserveQuota_within (Input.firstAccount input) authority first second fits)
        hrest hout
    · simp only [hop2, Bool.false_eq_true, ↓reduceIte, fail_ok_iff] at hrest
