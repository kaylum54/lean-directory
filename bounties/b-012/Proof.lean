import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

namespace Foundra.SpendQuota

private theorem parse2_second (input authority : Ptr) (state : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (quota acc : AccountView) (ix : ByteSlice) (pid : Ptr) (s' : SvmState)
    (h : Input.parse2 input state = .ok (quota, acc, ix, pid) s') :
    s' = state ∧ quota = Input.firstAccount input ∧ acc = authority := by
  have hs' : s' = state := PureM.eq_state (PureM.parse2 input) h
  unfold Input.parse2 at h
  rw [bind_ok_iff] at h
  rcases h with ⟨n, s1, hn, h⟩
  unfold Input.numAccounts at hn
  simp only [rawLoadU64_ok_iff] at hn
  obtain ⟨hcountv, hs1⟩ := hn
  subst hcountv
  rw [hs1] at h
  rw [bind_ok_iff] at h
  rcases h with ⟨_, s2, hreq, h⟩
  rw [require_ok_iff] at hreq
  obtain ⟨_, hs2⟩ := hreq
  rw [hs2] at h
  rw [bind_ok_iff] at h
  rcases h with ⟨a1, s3, hn1, h⟩
  rw [second] at hn1
  cases hn1
  rw [bind_ok_iff] at h
  rcases h with ⟨a2, s4, hn2, h⟩
  have hs4 : s4 = state := PureM.eq_state (PureM.nextCursor authority) hn2
  rw [hs4] at h
  rw [bind_ok_iff] at h
  rcases h with ⟨after, s5, hskip, h⟩
  have hs5 : s5 = state := PureM.eq_state (PureM.skipAccounts _ _) hskip
  rw [hs5] at h
  rw [bind_ok_iff] at h
  rcases h with ⟨ixLen, s6, hlen, h⟩
  simp only [rawLoadU64_ok_iff] at hlen
  obtain ⟨hlenv, hs6⟩ := hlen
  subst hlenv
  rw [hs6] at h
  simp only [pure_ok_iff] at h
  obtain ⟨hprod, hs'eq⟩ := h
  obtain ⟨rfl, rfl, _, _⟩ := hprod
  exact ⟨hs', rfl, rfl⟩

private theorem requireSigner_reads (acc : AccountView) (err : UInt64) (s s' : SvmState)
    (u : Unit) (h : requireSigner acc err s = .ok u s') :
    s.readU8 (acc + ABI.accIsSignerOffset) ≠ 0 := by
  unfold requireSigner AccountView.requireSigner AccountView.isSigner at h
  rw [bind_ok_iff] at h
  rcases h with ⟨okb, s1, his, hreq⟩
  rw [bind_ok_iff] at his
  rcases his with ⟨b, s0, hload, hpure⟩
  simp only [rawLoadU8_ok_iff] at hload
  obtain ⟨rfl, rfl⟩ := hload
  simp only [pure_ok_iff] at hpure
  obtain ⟨rfl, rfl⟩ := hpure
  rw [require_ok_iff] at hreq
  obtain ⟨hcond, _⟩ := hreq
  exact bne_iff_ne.mp hcond

private theorem reserveStep (quota authority : AccountView) (sequence amount : UInt64)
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

private theorem entrypoint_ok (input authority : Ptr) (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (h : entrypoint input state = .ok () result) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  unfold entrypoint at h
  rw [bind_ok_iff] at h
  rcases h with ⟨count, s1, hcount, h⟩
  unfold Input.numAccounts at hcount
  simp only [rawLoadU64_ok_iff] at hcount
  obtain ⟨hcountv, hs1⟩ := hcount
  subst hcountv
  rw [hs1] at h
  rw [bind_ok_iff] at h
  rcases h with ⟨_, s2, hreq, h⟩
  rw [require_ok_iff] at hreq
  obtain ⟨_, hs2⟩ := hreq
  rw [hs2] at h
  rw [bind_ok_iff] at h
  rcases h with ⟨p, s3, hp, h⟩
  rcases p with ⟨quota, auth, ix, pid⟩
  have hs3 : s3 = state := PureM.eq_state (PureM.parse2 input) hp
  rw [hs3] at h
  obtain ⟨_, hquota, hauth⟩ :=
    parse2_second input authority state second quota auth ix pid s3 hp
  dsimp only at h
  rw [bind_ok_iff] at h
  rcases h with ⟨u1, s4, hlen, h⟩
  rw [require_ok_iff] at hlen
  obtain ⟨_, hs4⟩ := hlen
  rw [hs4] at h
  rw [bind_ok_iff] at h
  rcases h with ⟨u2, s5, hndq, h⟩
  have hs5 : s5 = state := PureM.eq_state (PureM.requireNonDup quota Err.invalidAccountData) hndq
  rw [hs5] at h
  rw [bind_ok_iff] at h
  rcases h with ⟨u3, s6, hnda, h⟩
  have hs6 : s6 = state := PureM.eq_state (PureM.requireNonDup auth Err.invalidAccountData) hnda
  rw [hs6] at h
  rw [bind_ok_iff] at h
  rcases h with ⟨u4, s7, hwq, h⟩
  have hs7 : s7 = state := PureM.eq_state (PureM.requireWritable quota Err.invalidAccountData) hwq
  rw [hs7] at h
  rw [bind_ok_iff] at h
  rcases h with ⟨u5, s8, hsig, h⟩
  have hsigner := requireSigner_reads auth Err.missingRequiredSignature state s8 u5 hsig
  have hs8 : s8 = state := PureM.eq_state (PureM.requireSigner auth Err.missingRequiredSignature) hsig
  rw [hs8] at h
  rw [bind_ok_iff] at h
  rcases h with ⟨u6, s9, hkey, h⟩
  have hs9 : s9 = state :=
    PureM.eq_state (PureM.requireKeyEq (AccountView.ownerPtr quota) pid Err.illegalOwner) hkey
  rw [hs9] at h
  rw [bind_ok_iff] at h
  rcases h with ⟨size, s10, hsize, h⟩
  unfold AccountView.dataLen at hsize
  simp only [rawLoadU64_ok_iff] at hsize
  obtain ⟨hsizev, hs10⟩ := hsize
  subst hsizev
  rw [hs10] at h
  rw [bind_ok_iff] at h
  rcases h with ⟨u7, s11, hsizeReq, h⟩
  rw [require_ok_iff] at hsizeReq
  obtain ⟨_, hs11⟩ := hsizeReq
  rw [hs11] at h
  rw [bind_ok_iff] at h
  rcases h with ⟨operation, s12, hop, h⟩
  simp only [loadU64_ok_iff] at hop
  obtain ⟨hopv, hs12⟩ := hop
  rw [hs12] at h
  rw [bind_ok_iff] at h
  rcases h with ⟨first, s13, hfirst, h⟩
  simp only [loadU64_ok_iff] at hfirst
  obtain ⟨hfirstv, hs13⟩ := hfirst
  rw [hs13] at h
  rw [bind_ok_iff] at h
  rcases h with ⟨secondv, s14, hsecond, h⟩
  simp only [loadU64_ok_iff] at hsecond
  obtain ⟨hsecondv, hs14⟩ := hsecond
  rw [hs14] at h
  have hbase : state.readU64 (AccountView.dataPtr quota) = 1 := by
    rw [hquota]; exact initialized
  by_cases op1 : (operation == 1) = true
  · simp only [op1, ↓reduceIte] at h
    have hrej := initializeQuotaRejectsInitialized quota auth first secondv state (by rw [hbase]; decide)
    have runs : SolanaM.runEntry (initializeQuota quota auth first secondv) state = (0, result) := by
      unfold SolanaM.runEntry; rw [h]
    rw [runs] at hrej
    exact absurd rfl hrej.1
  · have op1f : (operation == 1) = false := Bool.eq_false_iff.mpr op1
    simp only [op1f, Bool.false_eq_true, ↓reduceIte] at h
    by_cases op2 : (operation == 2) = true
    · simp only [op2, ↓reduceIte] at h
      have step := reserveStep quota auth first secondv state
      rw [step] at h
      simp only [hbase, ne_eq, not_true_eq_false, ↓reduceIte] at h
      by_cases hne : readPubkey state (AccountView.dataPtr quota + authorityOffset) ≠
          readPubkey state (AccountView.keyPtr auth)
      · simp only [hne, ↓reduceIte, SolanaM.fail] at h
        cases h
      · have hkeyeq : readPubkey state (AccountView.dataPtr quota + authorityOffset) =
            readPubkey state (AccountView.keyPtr auth) := Classical.byContradiction fun h => hne h
        rw [hquota, hauth] at hkeyeq
        rw [hauth] at hsigner
        exact ⟨hsigner, hkeyeq⟩
    · have op2f : (operation == 2) = false := Bool.eq_false_iff.mpr op2
      simp only [op2f, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
      cases h

private def NoZero {α : Type} (m : SolanaM α) : Prop :=
  ∀ s c s', m s = .err c s' → c ≠ 0

private theorem bind_err_cases {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {code : UInt64} {s s' : SvmState} (h : (m >>= f) s = .err code s') :
    (m s = .err code s') ∨ ∃ a s1, m s = .ok a s1 ∧ f a s1 = .err code s' := by
  change SolanaM.bind m f s = .err code s' at h
  unfold SolanaM.bind at h
  cases hm : m s with
  | err c st =>
    rw [hm] at h
    injection h with hc hs
    subst hc
    subst hs
    exact Or.inl rfl
  | ok a st =>
    rw [hm] at h
    exact Or.inr ⟨a, st, rfl, h⟩

private theorem noZero_rawLoadU8 (p : Ptr) : NoZero (rawLoadU8 p) := by
  intro s c s' h; simp [rawLoadU8] at h

private theorem noZero_rawLoadU64 (p : Ptr) : NoZero (rawLoadU64 p) := by
  intro s c s' h; simp [rawLoadU64] at h

private theorem noZero_rawStoreU64 (p v : UInt64) : NoZero (rawStoreU64 p v) := by
  intro s c s' h; simp [rawStoreU64] at h

private theorem noZero_pure {α : Type} (a : α) : NoZero (SolanaM.pure a) := by
  intro s c s' h; simp [SolanaM.pure] at h

private theorem noZero_fail {α : Type} (err : UInt64) (hk : err ≠ 0) :
    NoZero (SolanaM.fail err : SolanaM α) := by
  intro s c s' h
  unfold SolanaM.fail at h
  injection h with hc _
  subst hc
  exact hk

private theorem noZero_require (cond : Bool) (err : UInt64) (hk : err ≠ 0) :
    NoZero (SolanaM.require cond err) := by
  intro s c s' h
  unfold SolanaM.require at h
  by_cases hc : cond = true
  · simp only [hc, ↓reduceIte, SolanaM.pure] at h
    injection h
  · have hcf : cond = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
    injection h with hc' _
    subst hc'
    exact hk

private theorem noZero_isSigner (acc : AccountView) : NoZero (AccountView.isSigner acc) := by
  intro s c s' h
  unfold AccountView.isSigner at h
  simp [Bind.bind, SolanaM.bind, SolanaM.pure, Pure.pure, rawLoadU8] at h

private theorem noZero_isWritable (acc : AccountView) : NoZero (AccountView.isWritable acc) := by
  intro s c s' h
  unfold AccountView.isWritable at h
  simp [Bind.bind, SolanaM.bind, SolanaM.pure, Pure.pure, rawLoadU8] at h

private theorem noZero_requireSigner (acc : AccountView) (err : UInt64) (hk : err ≠ 0) :
    NoZero (AccountView.requireSigner acc err) := by
  intro s c s' h
  unfold AccountView.requireSigner at h
  rcases bind_err_cases h with hbad | ⟨okb, s1, hs, h⟩
  · exact noZero_isSigner acc s c s' hbad
  · exact noZero_require okb err hk s1 c s' h

private theorem noZero_requireWritable (acc : AccountView) (err : UInt64) (hk : err ≠ 0) :
    NoZero (AccountView.requireWritable acc err) := by
  intro s c s' h
  unfold AccountView.requireWritable at h
  rcases bind_err_cases h with hbad | ⟨okb, s1, hs, h⟩
  · exact noZero_isWritable acc s c s' hbad
  · exact noZero_require okb err hk s1 c s' h

private theorem noZero_requireNonDup (acc : AccountView) (err : UInt64) (hk : err ≠ 0) :
    NoZero (AccountView.requireNonDup acc err) := by
  intro s c s' h
  unfold AccountView.requireNonDup at h
  rcases bind_err_cases h with hbad | ⟨okb, s1, hs, h⟩
  · exact noZero_rawLoadU8 acc s c s' hbad
  · exact noZero_require (okb == ABI.nonDupMarker) err hk s1 c s' h

private theorem noZero_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : NoZero m) (hf : ∀ a, NoZero (f a)) : NoZero (m >>= f) := by
  intro s c s' h
  rcases bind_err_cases h with hbad | ⟨a, s1, hmok, hfok⟩
  · exact hm s c s' hbad
  · exact hf a s1 c s' hfok

private theorem noZero_ite {α : Type} (P : Prop) [Decidable P] {t e : SolanaM α}
    (ht : P → NoZero t) (he : ¬ P → NoZero e) : NoZero (if P then t else e) := by
  intro s c s' h
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h; exact ht hp s c s' h
  · simp only [hp, ↓reduceIte] at h; exact he hp s c s' h

private theorem noZero_pubkeyEq (p1 p2 : Ptr) : NoZero (pubkeyEq p1 p2) := by
  unfold pubkeyEq
  refine noZero_bind (noZero_rawLoadU64 p1) ?_
  intro a0
  refine noZero_bind (noZero_rawLoadU64 p2) ?_
  intro b0
  apply noZero_ite
  · intro _; exact noZero_pure false
  · intro _
    refine noZero_bind (noZero_rawLoadU64 (p1 + 8)) ?_
    intro a1
    refine noZero_bind (noZero_rawLoadU64 (p2 + 8)) ?_
    intro b1
    apply noZero_ite
    · intro _; exact noZero_pure false
    · intro _
      refine noZero_bind (noZero_rawLoadU64 (p1 + 16)) ?_
      intro a2
      refine noZero_bind (noZero_rawLoadU64 (p2 + 16)) ?_
      intro b2
      apply noZero_ite
      · intro _; exact noZero_pure false
      · intro _
        refine noZero_bind (noZero_rawLoadU64 (p1 + 24)) ?_
        intro a3
        refine noZero_bind (noZero_rawLoadU64 (p2 + 24)) ?_
        intro b3
        exact noZero_pure (a3 == b3)

private theorem noZero_requireKeyEq (p1 p2 : Ptr) (err : UInt64) (hk : err ≠ 0) :
    NoZero (requireKeyEq p1 p2 err) := by
  intro s c s' h
  unfold requireKeyEq at h
  rcases bind_err_cases h with hbad | ⟨okb, s1, hs, h⟩
  · exact noZero_pubkeyEq p1 p2 s c s' hbad
  · exact noZero_require okb err hk s1 c s' h

private theorem noZero_nextCursor (acc : AccountView) : NoZero (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  refine noZero_bind (noZero_rawLoadU8 acc) ?_
  intro dup
  apply noZero_ite
  · intro _
    refine noZero_bind (noZero_rawLoadU64 (acc + ABI.accDataLenOffset)) ?_
    intro dlen
    exact noZero_pure _
  · intro _
    exact noZero_pure _

private theorem noZero_loadU64 (ptr : Ptr) (off : UInt64) : NoZero (loadU64 ptr off) :=
  noZero_rawLoadU64 (ptr + off)

private theorem noZero_dataLen (acc : AccountView) : NoZero (AccountView.dataLen acc) :=
  noZero_rawLoadU64 (acc + ABI.accDataLenOffset)

private theorem noZero_readDataU64 (acc : AccountView) (off : UInt64) :
    NoZero (AccountView.readDataU64 acc off) :=
  noZero_rawLoadU64 (acc + (ABI.accDataOffset + off))

private theorem noZero_writeDataU64 (acc : AccountView) (off v : UInt64) :
    NoZero (AccountView.writeDataU64 acc off v) :=
  noZero_rawStoreU64 (acc + (ABI.accDataOffset + off)) v

private theorem noZero_skipAccounts (cursor : Ptr) (rem : UInt64) :
    NoZero (Input.skipAccounts cursor rem) := by
  intro s c s' h
  suffices ∀ n (r : UInt64) (cur : Ptr), r.toNat = n →
      Input.skipAccounts cur r s = .err c s' → c ≠ 0 from this rem.toNat rem cursor rfl h
  intro n
  induction n with
  | zero =>
    intro r cur hr hh
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    subst hr0
    unfold Input.skipAccounts at hh
    simp [Pure.pure, SolanaM.pure] at hh
  | succ k ih =>
    intro r cur hr hh
    have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
    unfold Input.skipAccounts at hh
    simp only [hne, ↓reduceDIte, Bind.bind, SolanaM.bind] at hh
    cases hn : AccountView.nextCursor cur s with
    | err e st =>
      rw [hn] at hh
      have heq : c = e := by
        injection hh with he _
        exact he.symm
      rw [heq]
      exact noZero_nextCursor cur s e st hn
    | ok nxt st1 =>
      rw [hn] at hh
      have hst : st1 = s := PureM.eq_state (PureM.nextCursor cur) hn
      subst hst
      have hsub : (r - 1).toNat = k := by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]; omega
      exact ih (r - 1) nxt hsub hh

private theorem noZero_parse2 (input : Ptr) : NoZero (Input.parse2 input) := by
  intro s c s' h
  unfold Input.parse2 at h
  rcases bind_err_cases h with hbad | ⟨n, s1, hnum, h⟩
  · exact noZero_rawLoadU64 input s c s' hbad
  · have hs1 : s1 = s := PureM.eq_state (PureM.numAccounts input) hnum
    rw [hs1] at h
    rcases bind_err_cases h with hbad | ⟨u, s2, hreq, h⟩
    · exact noZero_require (n >= 2) Err.notEnoughAccountKeys (by decide) s c s' hbad
    · have hs2 : s2 = s := PureM.eq_state (PureM.require (n >= 2) Err.notEnoughAccountKeys) hreq
      rw [hs2] at h
      dsimp only at h
      rcases bind_err_cases h with hbad | ⟨a1, s3, hn1, h⟩
      · exact noZero_nextCursor (Input.firstAccount input) s c s' hbad
      · have hs3 : s3 = s := PureM.eq_state (PureM.nextCursor _) hn1
        rw [hs3] at h
        rcases bind_err_cases h with hbad | ⟨a2, s4, hn2, h⟩
        · exact noZero_nextCursor a1 s c s' hbad
        · have hs4 : s4 = s := PureM.eq_state (PureM.nextCursor a1) hn2
          rw [hs4] at h
          rcases bind_err_cases h with hbad | ⟨after, s5, hskip, h⟩
          · exact noZero_skipAccounts a2 (n - 2) s c s' hbad
          · have hs5 : s5 = s := PureM.eq_state (PureM.skipAccounts _ _) hskip
            rw [hs5] at h
            rcases bind_err_cases h with hbad | ⟨ixLen, s6, hlen, h⟩
            · exact noZero_rawLoadU64 after s c s' hbad
            · have hs6 : s6 = s := PureM.eq_state (PureM.rawLoadU64 after) hlen
              rw [hs6] at h
              exact noZero_pure _ s c s' h

private theorem noZero_reserve (budget perRequest reserved expected sequence amount : UInt64) :
    NoZero (reserve budget perRequest reserved expected sequence amount) := by
  intro s c s' h
  unfold reserve at h
  by_cases h1 : sequence ≠ expected
  · rw [if_pos h1] at h
    simp only [SolanaM.fail] at h
    injection h with hc _
    subst hc
    decide
  · rw [if_neg h1] at h
    by_cases h2 : amount = 0 ∨ perRequest < amount
    · rw [if_pos h2] at h
      simp only [SolanaM.fail] at h
      injection h with hc _
      subst hc
      decide
    · rw [if_neg h2] at h
      by_cases h3 : reserved + amount < reserved ∨ expected + 1 ≤ expected
      · rw [if_pos h3] at h
        simp only [SolanaM.fail] at h
        injection h with hc _
        subst hc
        decide
      · rw [if_neg h3] at h
        by_cases h4 : budget < reserved + amount
        · rw [if_pos h4] at h
          simp only [SolanaM.fail] at h
          injection h with hc _
          subst hc
          decide
        · rw [if_neg h4] at h
          simp only [SolanaM.pure] at h
          cases h

private theorem noZero_reserveQuota (quota authority : AccountView) (sequence amount : UInt64) :
    NoZero (reserveQuota quota authority sequence amount) := by
  intro s c s' h
  have step := reserveStep quota authority sequence amount s
  rw [step] at h
  by_cases hinit : s.readU64 (AccountView.dataPtr quota) = 1
  · rw [if_neg (by intro hc; exact hc hinit)] at h
    by_cases hkey : readPubkey s (AccountView.dataPtr quota + authorityOffset) =
        readPubkey s (AccountView.keyPtr authority)
    · rw [if_neg (by intro hc; exact hc hkey)] at h
      cases hout : reserve (s.readU64 (AccountView.dataPtr quota + budgetOffset))
          (s.readU64 (AccountView.dataPtr quota + perRequestOffset))
          (s.readU64 (AccountView.dataPtr quota + reservedOffset))
          (s.readU64 (AccountView.dataPtr quota + sequenceOffset)) sequence amount s with
      | err code next =>
        rw [hout] at h
        injection h with hc hs
        subst hc
        subst hs
        exact noZero_reserve _ _ _ _ sequence amount s code next hout
      | ok values next =>
        rw [hout] at h
        cases h
    · rw [if_pos hkey] at h
      injection h with hc _
      subst hc
      decide
  · rw [if_pos hinit] at h
    injection h with hc _
    subst hc
    decide

private theorem entrypoint_not_err_zero (input authority : Ptr) (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (h : entrypoint input state = .err 0 result) : False := by
  unfold entrypoint at h
  rcases bind_err_cases h with hbad | ⟨count, s1, hnum, h⟩
  · exact (noZero_rawLoadU64 input state 0 result hbad) rfl
  · have hs1 : s1 = state := PureM.eq_state (PureM.numAccounts input) hnum
    rw [hs1] at h
    rcases bind_err_cases h with hbad | ⟨u1, s2, hreq, h⟩
    · exact (noZero_require (count == 2) Err.invalidArgument (by decide) state 0 result hbad) rfl
    · have hs2 : s2 = state := PureM.eq_state (PureM.require _ _) hreq
      rw [hs2] at h
      rcases bind_err_cases h with hbad | ⟨p, s3, hp, h⟩
      · exact (noZero_parse2 input state 0 result hbad) rfl
      · rcases p with ⟨quota, auth, ix, pid⟩
        have hs3 : s3 = state := PureM.eq_state (PureM.parse2 input) hp
        rw [hs3] at h
        obtain ⟨_, hquota, hauth⟩ :=
          parse2_second input authority state second quota auth ix pid s3 hp
        dsimp only at h
        rcases bind_err_cases h with hbad | ⟨u2, s4, hlen, h⟩
        · exact (noZero_require (ix.len == 24) Err.invalidInstructionData (by decide) state 0 result hbad) rfl
        · have hs4 : s4 = state := PureM.eq_state (PureM.require _ _) hlen
          rw [hs4] at h
          rcases bind_err_cases h with hbad | ⟨u3, s5, hndq, h⟩
          · exact (noZero_requireNonDup quota Err.invalidAccountData (by decide) state 0 result hbad) rfl
          · have hs5 : s5 = state :=
              PureM.eq_state (PureM.requireNonDup quota Err.invalidAccountData) hndq
            rw [hs5] at h
            rcases bind_err_cases h with hbad | ⟨u4, s6, hnda, h⟩
            · exact (noZero_requireNonDup auth Err.invalidAccountData (by decide) state 0 result hbad) rfl
            · have hs6 : s6 = state :=
                PureM.eq_state (PureM.requireNonDup auth Err.invalidAccountData) hnda
              rw [hs6] at h
              rcases bind_err_cases h with hbad | ⟨u5, s7, hwq, h⟩
              · exact (noZero_requireWritable quota Err.invalidAccountData (by decide) state 0 result hbad) rfl
              · have hs7 : s7 = state :=
                  PureM.eq_state (PureM.requireWritable quota Err.invalidAccountData) hwq
                rw [hs7] at h
                rcases bind_err_cases h with hbad | ⟨u6, s8, hsig, h⟩
                · exact (noZero_requireSigner auth Err.missingRequiredSignature (by decide) state 0 result hbad) rfl
                · have hs8 : s8 = state :=
                    PureM.eq_state (PureM.requireSigner auth Err.missingRequiredSignature) hsig
                  rw [hs8] at h
                  rcases bind_err_cases h with hbad | ⟨u7, s9, hkey, h⟩
                  · exact (noZero_requireKeyEq (AccountView.ownerPtr quota) pid Err.illegalOwner (by decide) state 0 result hbad) rfl
                  · have hs9 : s9 = state :=
                      PureM.eq_state (PureM.requireKeyEq (AccountView.ownerPtr quota) pid Err.illegalOwner) hkey
                    rw [hs9] at h
                    rcases bind_err_cases h with hbad | ⟨size, s10, hsize, h⟩
                    · exact (noZero_dataLen quota state 0 result hbad) rfl
                    · have hs10 : s10 = state :=
                        PureM.eq_state (PureM.dataLen quota) hsize
                      rw [hs10] at h
                      rcases bind_err_cases h with hbad | ⟨u8, s11, hsizeReq, h⟩
                      · exact (noZero_require (size == quotaSize) Err.invalidAccountData (by decide) state 0 result hbad) rfl
                      · have hs11 : s11 = state := PureM.eq_state (PureM.require _ _) hsizeReq
                        rw [hs11] at h
                        rcases bind_err_cases h with hbad | ⟨operation, s12, hop, h⟩
                        · exact (noZero_loadU64 ix.ptr 0 state 0 result hbad) rfl
                        · have hs12 : s12 = state :=
                            PureM.eq_state (PureM.loadU64 ix.ptr 0) hop
                          rw [hs12] at h
                          rcases bind_err_cases h with hbad | ⟨first, s13, hfirst, h⟩
                          · exact (noZero_loadU64 ix.ptr 8 state 0 result hbad) rfl
                          · have hs13 : s13 = state :=
                              PureM.eq_state (PureM.loadU64 ix.ptr 8) hfirst
                            rw [hs13] at h
                            rcases bind_err_cases h with hbad | ⟨secondv, s14, hsecond, h⟩
                            · exact (noZero_loadU64 ix.ptr 16 state 0 result hbad) rfl
                            · have hs14 : s14 = state :=
                                PureM.eq_state (PureM.loadU64 ix.ptr 16) hsecond
                              rw [hs14] at h
                              have hbase : state.readU64 (AccountView.dataPtr quota) = 1 := by
                                rw [hquota]; exact initialized
                              by_cases op1 : (operation == 1) = true
                              · simp only [op1, ↓reduceIte] at h
                                have hrej := initializeQuotaRejectsInitialized quota auth first secondv state
                                  (by rw [hbase]; decide)
                                have runs : SolanaM.runEntry (initializeQuota quota auth first secondv) state =
                                    (0, result) := by
                                  unfold SolanaM.runEntry; rw [h]
                                rw [runs] at hrej
                                exact hrej.1 rfl
                              · have op1f : (operation == 1) = false := Bool.eq_false_iff.mpr op1
                                simp only [op1f, Bool.false_eq_true, ↓reduceIte] at h
                                by_cases op2 : (operation == 2) = true
                                · simp only [op2, ↓reduceIte] at h
                                  exact (noZero_reserveQuota quota auth first secondv state 0 result h) rfl
                                · have op2f : (operation == 2) = false := Bool.eq_false_iff.mpr op2
                                  simp only [op2f, Bool.false_eq_true, ↓reduceIte] at h
                                  exact (noZero_fail Err.invalidInstructionData (by decide) state 0 result h) rfl

end Foundra.SpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  unfold SolanaM.runEntry at accepted
  cases hrun : entrypoint input state with
  | err code s =>
    simp only [hrun] at accepted
    have hcode : code = 0 := congrArg Prod.fst accepted
    have hres : s = result := congrArg Prod.snd accepted
    rw [hcode, hres] at hrun
    exact (Foundra.SpendQuota.entrypoint_not_err_zero input authority state result second initialized hrun).elim
  | ok u s =>
    simp only [hrun] at accepted
    obtain ⟨_, rfl⟩ := accepted
    cases u
    exact Foundra.SpendQuota.entrypoint_ok input authority state result second initialized hrun
