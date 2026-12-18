import FoundraSpendQuota

private def b013_StatePred {α : Type} (P : LeanSVM.SvmState → Prop) : LeanSVM.SvmStep α → Prop
  | .ok _ s' => P s'
  | .err _ s' => P s'

private theorem b013_bind_StatePred {α β : Type} {P : LeanSVM.SvmState → Prop}
    {m : LeanSVM.SolanaM α} {f : α → LeanSVM.SolanaM β} {s : LeanSVM.SvmState}
    (hm : b013_StatePred P (m s))
    (hf : ∀ a s', P s' → b013_StatePred P (f a s')) :
    b013_StatePred P ((m >>= f) s) := by
  change b013_StatePred P (LeanSVM.SolanaM.bind m f s)
  unfold LeanSVM.SolanaM.bind
  cases h : m s with
  | ok a s' =>
    rw [h] at hm
    exact hf a s' hm
  | err e s' =>
    rw [h] at hm
    exact hm

private theorem b013_readU8_writeU8_ne (s : LeanSVM.SvmState) (p addr : UInt64) (v : UInt8)
    (h : addr ≠ p) :
    (s.writeU8 p v).readU8 addr = s.readU8 addr := by
  simp [LeanSVM.SvmState.readU8, LeanSVM.SvmState.writeU8, h]

private theorem b013_readU8_writeU64_outside (s : LeanSVM.SvmState) (base off val addr : UInt64)
    (hfits : base.toNat + 72 ≤ 2 ^ 64)
    (hoff : off.toNat + 8 ≤ 72)
    (hout : addr.toNat < base.toNat ∨ base.toNat + 72 ≤ addr.toNat) :
    (s.writeU64 (base + off) val).readU8 addr = s.readU8 addr := by
  have hne : ∀ k : UInt64, k.toNat < 8 → addr ≠ base + off + k := by
    intro k hk heq
    have h1 : (base + off + k).toNat = base.toNat + off.toNat + k.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_add]
      have hbo : (base.toNat + off.toNat) % 2 ^ 64 = base.toNat + off.toNat :=
        Nat.mod_eq_of_lt (by omega)
      rw [hbo]
      exact Nat.mod_eq_of_lt (by omega)
    have h2 : addr.toNat = base.toNat + off.toNat + k.toNat := by
      rw [heq, h1]
    omega
  unfold LeanSVM.SvmState.writeU64 LeanSVM.SvmState.writeU32 LeanSVM.SvmState.writeU16
  dsimp only
  rw [b013_readU8_writeU8_ne _ _ _ _ (by rw [UInt64.add_assoc, UInt64.add_assoc]; exact hne 7 (by decide))]
  rw [b013_readU8_writeU8_ne _ _ _ _ (by rw [UInt64.add_assoc]; exact hne 6 (by decide))]
  rw [b013_readU8_writeU8_ne _ _ _ _ (by rw [UInt64.add_assoc]; exact hne 5 (by decide))]
  rw [b013_readU8_writeU8_ne _ _ _ _ (hne 4 (by decide))]
  rw [b013_readU8_writeU8_ne _ _ _ _ (by rw [UInt64.add_assoc]; exact hne 3 (by decide))]
  rw [b013_readU8_writeU8_ne _ _ _ _ (hne 2 (by decide))]
  rw [b013_readU8_writeU8_ne _ _ _ _ (hne 1 (by decide))]
  rw [b013_readU8_writeU8_ne _ _ _ _ (by simpa using hne 0 (by decide))]

private theorem b013_rawLoadU8_pres (P : LeanSVM.SvmState → Prop) (p : LeanSVM.Ptr)
    (s : LeanSVM.SvmState) (hs : P s) :
    b013_StatePred P (LeanSVM.rawLoadU8 p s) := by
  simpa [LeanSVM.rawLoadU8, b013_StatePred] using hs

private theorem b013_rawLoadU64_pres (P : LeanSVM.SvmState → Prop) (p : LeanSVM.Ptr)
    (s : LeanSVM.SvmState) (hs : P s) :
    b013_StatePred P (LeanSVM.rawLoadU64 p s) := by
  simpa [LeanSVM.rawLoadU64, b013_StatePred] using hs

private theorem b013_require_pres (P : LeanSVM.SvmState → Prop) (c : Bool) (e : UInt64)
    (s : LeanSVM.SvmState) (hs : P s) :
    b013_StatePred P (LeanSVM.SolanaM.require c e s) := by
  cases c <;> simpa [LeanSVM.SolanaM.require, LeanSVM.SolanaM.fail, Pure.pure,
    LeanSVM.SolanaM.pure, b013_StatePred] using hs

private theorem b013_requireSigner_pres (P : LeanSVM.SvmState → Prop) (acc : LeanSVM.AccountView)
    (e : UInt64) (s : LeanSVM.SvmState) (hs : P s) :
    b013_StatePred P (LeanSVM.AccountView.requireSigner acc e s) := by
  unfold LeanSVM.AccountView.requireSigner LeanSVM.AccountView.isSigner
  apply b013_bind_StatePred
  · apply b013_bind_StatePred (b013_rawLoadU8_pres P _ s hs); intro b s1 hs1
    simpa [Pure.pure, LeanSVM.SolanaM.pure, b013_StatePred] using hs1
  intro ok s2 hs2
  exact b013_require_pres P ok e s2 hs2

private theorem b013_requireWritable_pres (P : LeanSVM.SvmState → Prop) (acc : LeanSVM.AccountView)
    (e : UInt64) (s : LeanSVM.SvmState) (hs : P s) :
    b013_StatePred P (LeanSVM.AccountView.requireWritable acc e s) := by
  unfold LeanSVM.AccountView.requireWritable LeanSVM.AccountView.isWritable
  apply b013_bind_StatePred
  · apply b013_bind_StatePred (b013_rawLoadU8_pres P _ s hs); intro b s1 hs1
    simpa [Pure.pure, LeanSVM.SolanaM.pure, b013_StatePred] using hs1
  intro ok s2 hs2
  exact b013_require_pres P ok e s2 hs2

private theorem b013_requireNonDup_pres (P : LeanSVM.SvmState → Prop) (acc : LeanSVM.AccountView)
    (e : UInt64) (s : LeanSVM.SvmState) (hs : P s) :
    b013_StatePred P (LeanSVM.AccountView.requireNonDup acc e s) := by
  unfold LeanSVM.AccountView.requireNonDup
  apply b013_bind_StatePred (b013_rawLoadU8_pres P _ s hs); intro b s1 hs1
  exact b013_require_pres P _ e s1 hs1

private theorem b013_pubkeyEq_pres (P : LeanSVM.SvmState → Prop) (p1 p2 : LeanSVM.Ptr)
    (s : LeanSVM.SvmState) (hs : P s) :
    b013_StatePred P (LeanSVM.pubkeyEq p1 p2 s) := by
  unfold LeanSVM.pubkeyEq
  apply b013_bind_StatePred (b013_rawLoadU64_pres P _ s hs); intro a0 s1 hs1
  apply b013_bind_StatePred (b013_rawLoadU64_pres P _ s1 hs1); intro b0 s2 hs2
  split
  · simpa [Pure.pure, LeanSVM.SolanaM.pure, b013_StatePred] using hs2
  · apply b013_bind_StatePred (b013_rawLoadU64_pres P _ s2 hs2); intro a1 s3 hs3
    apply b013_bind_StatePred (b013_rawLoadU64_pres P _ s3 hs3); intro b1 s4 hs4
    split
    · simpa [Pure.pure, LeanSVM.SolanaM.pure, b013_StatePred] using hs4
    · apply b013_bind_StatePred (b013_rawLoadU64_pres P _ s4 hs4); intro a2 s5 hs5
      apply b013_bind_StatePred (b013_rawLoadU64_pres P _ s5 hs5); intro b2 s6 hs6
      split
      · simpa [Pure.pure, LeanSVM.SolanaM.pure, b013_StatePred] using hs6
      · apply b013_bind_StatePred (b013_rawLoadU64_pres P _ s6 hs6); intro a3 s7 hs7
        apply b013_bind_StatePred (b013_rawLoadU64_pres P _ s7 hs7); intro b3 s8 hs8
        simpa [Pure.pure, LeanSVM.SolanaM.pure, b013_StatePred] using hs8

private theorem b013_requireKeyEq_pres (P : LeanSVM.SvmState → Prop) (p1 p2 : LeanSVM.Ptr)
    (e : UInt64) (s : LeanSVM.SvmState) (hs : P s) :
    b013_StatePred P (LeanSVM.requireKeyEq p1 p2 e s) := by
  unfold LeanSVM.requireKeyEq
  apply b013_bind_StatePred (b013_pubkeyEq_pres P p1 p2 s hs)
  intro eq s1 hs1
  exact b013_require_pres P eq e s1 hs1

private theorem b013_nextCursor_eq (acc : LeanSVM.AccountView) (s : LeanSVM.SvmState) :
    ∃ p, LeanSVM.AccountView.nextCursor acc s = .ok p s := by
  unfold LeanSVM.AccountView.nextCursor
  simp only [LeanSVM.rawLoadU8, Bind.bind, LeanSVM.SolanaM.bind, Pure.pure]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

private theorem b013_skipAccounts_eq (cursor remaining : UInt64) (s : LeanSVM.SvmState) :
    ∃ p, LeanSVM.Input.skipAccounts cursor remaining s = .ok p s := by
  by_cases hne : remaining = 0
  · unfold LeanSVM.Input.skipAccounts
    simp [hne, Pure.pure, LeanSVM.SolanaM.pure]
  · unfold LeanSVM.Input.skipAccounts
    simp only [hne, ↓reduceDIte]
    obtain ⟨next, hnext⟩ := b013_nextCursor_eq cursor s
    obtain ⟨p, hp⟩ := b013_skipAccounts_eq next (remaining - 1) s
    refine ⟨p, ?_⟩
    change LeanSVM.SolanaM.bind (LeanSVM.AccountView.nextCursor cursor)
      (fun next => LeanSVM.Input.skipAccounts next (remaining - 1)) s = .ok p s
    unfold LeanSVM.SolanaM.bind
    rw [hnext]
    exact hp
termination_by remaining.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < remaining.toNat := by
    have hnz : remaining.toNat ≠ 0 := fun hz => hne (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (remaining - 1).toNat < remaining.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

private theorem b013_parse2_spec (input : LeanSVM.Ptr) (s : LeanSVM.SvmState) :
    match LeanSVM.Input.parse2 input s with
    | .ok res s' => res.1 = LeanSVM.Input.firstAccount input ∧ s' = s
    | .err _ s' => s' = s := by
  unfold LeanSVM.Input.parse2 LeanSVM.Input.numAccounts
  simp only [LeanSVM.rawLoadU64, Bind.bind, LeanSVM.SolanaM.bind,
    LeanSVM.SolanaM.require, Pure.pure]
  by_cases hge : s.readU64 input ≥ 2
  · simp only [hge, decide_true, ↓reduceIte, LeanSVM.SolanaM.pure]
    obtain ⟨acc1, h1⟩ := b013_nextCursor_eq (LeanSVM.Input.firstAccount input) s
    rw [h1]; dsimp only
    obtain ⟨after1, h2⟩ := b013_nextCursor_eq acc1 s
    rw [h2]; dsimp only
    obtain ⟨after, h3⟩ := b013_skipAccounts_eq after1 (s.readU64 input - 2) s
    rw [h3]; dsimp only
    exact ⟨rfl, rfl⟩
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, LeanSVM.SolanaM.fail]

private theorem b013_reserve_pres (P : LeanSVM.SvmState → Prop)
    (budget perRequest reserved expected sequence amount : UInt64)
    (s : LeanSVM.SvmState) (hs : P s) :
    b013_StatePred P (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount s) := by
  unfold Foundra.SpendQuota.reserve
  split
  · simpa [LeanSVM.SolanaM.fail, b013_StatePred] using hs
  · split
    · simpa [LeanSVM.SolanaM.fail, b013_StatePred] using hs
    · split
      · simpa [LeanSVM.SolanaM.fail, b013_StatePred] using hs
      · split
        · simpa [LeanSVM.SolanaM.fail, b013_StatePred] using hs
        · simpa [LeanSVM.SolanaM.pure, b013_StatePred] using hs

private theorem b013_writeDataU64_pres (quota off val addr : UInt64) (orig s : LeanSVM.SvmState)
    (hfits : (LeanSVM.AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (hoff : off.toNat + 8 ≤ 72)
    (hout : addr.toNat < (LeanSVM.AccountView.dataPtr quota).toNat ∨
      (LeanSVM.AccountView.dataPtr quota).toNat + 72 ≤ addr.toNat)
    (hs : s.readU8 addr = orig.readU8 addr) :
    b013_StatePred (fun s' => s'.readU8 addr = orig.readU8 addr)
      (LeanSVM.AccountView.writeDataU64 quota off val s) := by
  unfold LeanSVM.AccountView.writeDataU64 LeanSVM.rawStoreU64
  change (s.writeU64 (quota + (LeanSVM.ABI.accDataOffset + off)) val).readU8 addr = orig.readU8 addr
  rw [← UInt64.add_assoc]
  change (s.writeU64 (LeanSVM.AccountView.dataPtr quota + off) val).readU8 addr = orig.readU8 addr
  rw [b013_readU8_writeU64_outside s (LeanSVM.AccountView.dataPtr quota) off val addr hfits hoff hout]
  exact hs

private theorem b013_pubkeyCopy_pres (quota src addr : UInt64) (orig s : LeanSVM.SvmState)
    (hfits : (LeanSVM.AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (hout : addr.toNat < (LeanSVM.AccountView.dataPtr quota).toNat ∨
      (LeanSVM.AccountView.dataPtr quota).toNat + 72 ≤ addr.toNat)
    (hs : s.readU8 addr = orig.readU8 addr) :
    b013_StatePred (fun s' => s'.readU8 addr = orig.readU8 addr)
      (LeanSVM.pubkeyCopy (LeanSVM.AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset) src s) := by
  let P := fun s' : LeanSVM.SvmState => s'.readU8 addr = orig.readU8 addr
  let base := LeanSVM.AccountView.dataPtr quota
  have hstore : ∀ (off val : UInt64) (st : LeanSVM.SvmState),
      off.toNat + 8 ≤ 72 → P st → b013_StatePred P (LeanSVM.rawStoreU64 (base + off) val st) := by
    intro off val st hoff hst
    unfold LeanSVM.rawStoreU64
    change (st.writeU64 (base + off) val).readU8 addr = orig.readU8 addr
    rw [b013_readU8_writeU64_outside st base off val addr hfits hoff hout]
    exact hst
  unfold LeanSVM.pubkeyCopy
  apply b013_bind_StatePred (b013_rawLoadU64_pres P _ s hs); intro w0 s1 hs1
  apply b013_bind_StatePred (hstore 8 w0 s1 (by decide) hs1); intro _ s2 hs2
  apply b013_bind_StatePred (b013_rawLoadU64_pres P _ s2 hs2); intro w1 s3 hs3
  apply b013_bind_StatePred
    (by rw [UInt64.add_assoc]; exact hstore 16 w1 s3 (by decide) hs3); intro _ s4 hs4
  apply b013_bind_StatePred (b013_rawLoadU64_pres P _ s4 hs4); intro w2 s5 hs5
  apply b013_bind_StatePred
    (by rw [UInt64.add_assoc]; exact hstore 24 w2 s5 (by decide) hs5); intro _ s6 hs6
  apply b013_bind_StatePred (b013_rawLoadU64_pres P _ s6 hs6); intro w3 s7 hs7
  rw [UInt64.add_assoc]
  exact hstore 32 w3 s7 (by decide) hs7

private theorem b013_initializeQuota_pres (quota authority : LeanSVM.AccountView)
    (budget perRequest addr : UInt64) (orig s : LeanSVM.SvmState)
    (hfits : (LeanSVM.AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (hout : addr.toNat < (LeanSVM.AccountView.dataPtr quota).toNat ∨
      (LeanSVM.AccountView.dataPtr quota).toNat + 72 ≤ addr.toNat)
    (hs : s.readU8 addr = orig.readU8 addr) :
    b013_StatePred (fun s' => s'.readU8 addr = orig.readU8 addr)
      (Foundra.SpendQuota.initializeQuota quota authority budget perRequest s) := by
  let P := fun s' : LeanSVM.SvmState => s'.readU8 addr = orig.readU8 addr
  unfold Foundra.SpendQuota.initializeQuota
  apply b013_bind_StatePred (b013_requireSigner_pres P quota _ s hs); intro _ s1 hs1
  apply b013_bind_StatePred (b013_rawLoadU64_pres P _ s1 hs1); intro ver s2 hs2
  apply b013_bind_StatePred (b013_require_pres P _ _ s2 hs2); intro _ s3 hs3
  apply b013_bind_StatePred (b013_require_pres P _ _ s3 hs3); intro _ s4 hs4
  apply b013_bind_StatePred (b013_pubkeyCopy_pres quota _ addr orig s4 hfits hout hs4); intro _ s5 hs5
  apply b013_bind_StatePred (b013_writeDataU64_pres quota Foundra.SpendQuota.budgetOffset budget addr orig s5 hfits (by decide) hout hs5); intro _ s6 hs6
  apply b013_bind_StatePred (b013_writeDataU64_pres quota Foundra.SpendQuota.perRequestOffset perRequest addr orig s6 hfits (by decide) hout hs6); intro _ s7 hs7
  apply b013_bind_StatePred (b013_writeDataU64_pres quota Foundra.SpendQuota.reservedOffset 0 addr orig s7 hfits (by decide) hout hs7); intro _ s8 hs8
  apply b013_bind_StatePred (b013_writeDataU64_pres quota Foundra.SpendQuota.sequenceOffset 1 addr orig s8 hfits (by decide) hout hs8); intro _ s9 hs9
  exact b013_writeDataU64_pres quota 0 1 addr orig s9 hfits (by decide) hout hs9

private theorem b013_reserveQuota_pres (quota authority : LeanSVM.AccountView)
    (sequence amount addr : UInt64) (orig s : LeanSVM.SvmState)
    (hfits : (LeanSVM.AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (hout : addr.toNat < (LeanSVM.AccountView.dataPtr quota).toNat ∨
      (LeanSVM.AccountView.dataPtr quota).toNat + 72 ≤ addr.toNat)
    (hs : s.readU8 addr = orig.readU8 addr) :
    b013_StatePred (fun s' => s'.readU8 addr = orig.readU8 addr)
      (Foundra.SpendQuota.reserveQuota quota authority sequence amount s) := by
  let P := fun s' : LeanSVM.SvmState => s'.readU8 addr = orig.readU8 addr
  unfold Foundra.SpendQuota.reserveQuota
  apply b013_bind_StatePred (b013_rawLoadU64_pres P _ s hs); intro ver s1 hs1
  apply b013_bind_StatePred (b013_require_pres P _ _ s1 hs1); intro _ s2 hs2
  apply b013_bind_StatePred (b013_requireKeyEq_pres P _ _ _ s2 hs2); intro _ s3 hs3
  apply b013_bind_StatePred (b013_rawLoadU64_pres P _ s3 hs3); intro budget s4 hs4
  apply b013_bind_StatePred (b013_rawLoadU64_pres P _ s4 hs4); intro perRequest s5 hs5
  apply b013_bind_StatePred (b013_rawLoadU64_pres P _ s5 hs5); intro reserved s6 hs6
  apply b013_bind_StatePred (b013_rawLoadU64_pres P _ s6 hs6); intro expected s7 hs7
  apply b013_bind_StatePred (b013_reserve_pres P budget perRequest reserved expected sequence amount s7 hs7)
  intro vals s8 hs8
  apply b013_bind_StatePred (b013_writeDataU64_pres quota Foundra.SpendQuota.reservedOffset vals.1 addr orig s8 hfits (by decide) hout hs8); intro _ s9 hs9
  exact b013_writeDataU64_pres quota Foundra.SpendQuota.sequenceOffset vals.2 addr orig s9 hfits (by decide) hout hs9

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  let P := fun s' : SvmState => s'.readU8 addr = state.readU8 addr
  have hEntry : b013_StatePred P (entrypoint input state) := by
    unfold entrypoint
    apply b013_bind_StatePred (b013_rawLoadU64_pres P _ state rfl); intro count s1 hs1
    apply b013_bind_StatePred (b013_require_pres P _ _ s1 hs1); intro _ s2 hs2
    change b013_StatePred P (SolanaM.bind (Input.parse2 input) _ s2)
    unfold SolanaM.bind
    have hparse := b013_parse2_spec input s2
    cases hp : Input.parse2 input s2 with
    | err e s3 =>
      rw [hp] at hparse
      subst hparse
      exact hs2
    | ok parsed s3 =>
      rw [hp] at hparse
      obtain ⟨hquota, hs3eq⟩ := hparse
      rw [hs3eq]
      rcases parsed with ⟨quota, authority, ix, programId⟩
      dsimp only at hquota
      subst hquota
      dsimp only
      apply b013_bind_StatePred (b013_require_pres P _ _ s2 hs2); intro _ s3 hs3
      apply b013_bind_StatePred (b013_requireNonDup_pres P _ _ s3 hs3); intro _ s4 hs4
      apply b013_bind_StatePred (b013_requireNonDup_pres P _ _ s4 hs4); intro _ s5 hs5
      apply b013_bind_StatePred (b013_requireWritable_pres P _ _ s5 hs5); intro _ s6 hs6
      apply b013_bind_StatePred (b013_requireSigner_pres P _ _ s6 hs6); intro _ s7 hs7
      apply b013_bind_StatePred (b013_requireKeyEq_pres P _ _ _ s7 hs7); intro _ s8 hs8
      apply b013_bind_StatePred (b013_rawLoadU64_pres P _ s8 hs8); intro size s9 hs9
      apply b013_bind_StatePred (b013_require_pres P _ _ s9 hs9); intro _ s10 hs10
      apply b013_bind_StatePred (b013_rawLoadU64_pres P _ s10 hs10); intro op s11 hs11
      apply b013_bind_StatePred (b013_rawLoadU64_pres P _ s11 hs11); intro first s12 hs12
      apply b013_bind_StatePred (b013_rawLoadU64_pres P _ s12 hs12); intro second s13 hs13
      split
      · exact b013_initializeQuota_pres (Input.firstAccount input) authority first second addr state s13 fits outside hs13
      · split
        · exact b013_reserveQuota_pres (Input.firstAccount input) authority first second addr state s13 fits outside hs13
        · simpa [SolanaM.fail, b013_StatePred] using hs13
  unfold SolanaM.runEntry at accepted
  cases hm : entrypoint input state with
  | ok u s' =>
    rw [hm] at accepted hEntry
    cases accepted
    exact hEntry
  | err e s' =>
    rw [hm] at accepted hEntry
    cases accepted
    exact hEntry
