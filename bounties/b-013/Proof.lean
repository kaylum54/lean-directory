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

/-- Frame property: a successful run changes no byte outside `[base, base+72)`. -/
private def Frame (base : UInt64) {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s s' : SvmState) (a : α), m s = .ok a s' →
    ∀ addr : UInt64, addr.toNat < base.toNat ∨ base.toNat + 72 ≤ addr.toNat →
      s'.readU8 addr = s.readU8 addr

private theorem frame_pure (base : UInt64) {α : Type} (a : α) :
    Frame base (Pure.pure a : SolanaM α) := by
  intro s s' b h addr _
  have hs : s' = s := ((pure_ok_iff a b s s').mp h).2
  rw [hs]

private theorem frame_fail (base : UInt64) {α : Type} (c : UInt64) :
    Frame base (SolanaM.fail c : SolanaM α) := by
  intro s s' b h addr _
  cases h

private theorem frame_require (base : UInt64) (cond : Bool) (c : UInt64) :
    Frame base (SolanaM.require cond c) := by
  intro s s' b h addr _
  have hs : s' = s := ((require_ok_iff cond c b s s').mp h).2
  rw [hs]

private theorem frame_rawLoadU8 (base : UInt64) (ptr : Ptr) :
    Frame base (rawLoadU8 ptr) := by
  intro s s' b h addr _
  have hs : s' = s := ((rawLoadU8_ok_iff ptr b s s').mp h).2
  rw [hs]

private theorem frame_rawLoadU64 (base : UInt64) (ptr : Ptr) :
    Frame base (rawLoadU64 ptr) := by
  intro s s' b h addr _
  have hs : s' = s := ((rawLoadU64_ok_iff ptr b s s').mp h).2
  rw [hs]

private theorem frame_bind (base : UInt64) {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : Frame base m) (hf : ∀ a, Frame base (f a)) : Frame base (m >>= f) := by
  intro s s' b h addr hout
  rcases (bind_ok_iff m f b s s').mp h with ⟨a, s1, hm', hf'⟩
  rw [hf a s1 s' b hf' addr hout, hm s s1 a hm' addr hout]

private theorem frame_ite (base : UInt64) {α : Type} {c : Prop} [Decidable c] {m n : SolanaM α}
    (hm : Frame base m) (hn : Frame base n) : Frame base (if c then m else n) := by
  intro s s' b h addr hout
  by_cases hc : c <;> simp [hc] at h
  · exact hm s s' b h addr hout
  · exact hn s s' b h addr hout

/-- Byte frame for `writeU64`, allowing the write to end exactly at `2^64`. -/
private theorem mem_writeU64_outside_le (s : SvmState) (a x v : UInt64)
    (ha : a.toNat + 8 ≤ 2 ^ 64)
    (hd : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) :
    (s.writeU64 a v).mem x = s.mem x := by
  have hne : ∀ k : UInt64, k.toNat < 8 → x ≠ a + k := by
    intro k hk heq
    have hak : (a + k).toNat = a.toNat + k.toNat := by
      rw [UInt64.toNat_add]
      exact Nat.mod_eq_of_lt (by omega)
    have hx : x.toNat = a.toNat + k.toNat := by rw [heq, hak]
    omega
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only
  have c7 : (x == a + 4 + 2 + 1) = false := by
    rw [show a + 4 + 2 + 1 = a + 7 by
      rw [UInt64.add_assoc, UInt64.add_assoc]; rfl]
    exact beq_eq_false_iff_ne.mpr (hne 7 (by decide))
  have c6 : (x == a + 4 + 2) = false := by
    rw [show a + 4 + 2 = a + 6 by rw [UInt64.add_assoc]; rfl]
    exact beq_eq_false_iff_ne.mpr (hne 6 (by decide))
  have c5 : (x == a + 4 + 1) = false := by
    rw [show a + 4 + 1 = a + 5 by rw [UInt64.add_assoc]; rfl]
    exact beq_eq_false_iff_ne.mpr (hne 5 (by decide))
  have c4 : (x == a + 4) = false :=
    beq_eq_false_iff_ne.mpr (hne 4 (by decide))
  have c3 : (x == a + 2 + 1) = false := by
    rw [show a + 2 + 1 = a + 3 by rw [UInt64.add_assoc]; rfl]
    exact beq_eq_false_iff_ne.mpr (hne 3 (by decide))
  have c2 : (x == a + 2) = false :=
    beq_eq_false_iff_ne.mpr (hne 2 (by decide))
  have c1 : (x == a + 1) = false :=
    beq_eq_false_iff_ne.mpr (hne 1 (by decide))
  have c0 : (x == a) = false := by
    rw [show a = a + 0 by simp]
    exact beq_eq_false_iff_ne.mpr (hne 0 (by decide))
  simp [c7, c6, c5, c4, c3, c2, c1, c0]

private theorem frame_rawStoreU64 (base ptr : UInt64) (v : UInt64)
    (hlo : base.toNat ≤ ptr.toNat) (hhi : ptr.toNat + 8 ≤ base.toNat + 72)
    (hfits : base.toNat + 72 ≤ 2 ^ 64) :
    Frame base (rawStoreU64 ptr v) := by
  intro s s' b h addr hout
  have hs : s' = s.writeU64 ptr v := (rawStoreU64_ok_iff ptr v b s s').mp h
  rw [hs]
  show (s.writeU64 ptr v).mem addr = s.mem addr
  apply mem_writeU64_outside_le
  · omega
  · omega

/-- A `writeDataU64` at a small offset writes inside the 72-byte quota span. -/
private theorem frame_writeDataU64 (quota : AccountView) (off v : UInt64)
    (hoff : off.toNat + 8 ≤ 72)
    (hfits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    Frame (AccountView.dataPtr quota) (AccountView.writeDataU64 quota off v) := by
  have hptr : quota + (ABI.accDataOffset + off) = AccountView.dataPtr quota + off := by
    unfold AccountView.dataPtr
    rw [UInt64.add_assoc]
  have htoNat : (AccountView.dataPtr quota + off).toNat =
      (AccountView.dataPtr quota).toNat + off.toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  unfold AccountView.writeDataU64
  rw [hptr]
  apply frame_rawStoreU64
  · omega
  · omega
  · exact hfits

private theorem frame_requireSigner (base : UInt64) (acc : AccountView) (err : UInt64) :
    Frame base (AccountView.requireSigner acc err) := by
  unfold AccountView.requireSigner AccountView.isSigner
  apply frame_bind _ (frame_bind _ (frame_rawLoadU8 base _) (fun _ => frame_pure base _))
  intro _
  exact frame_require base _ _

private theorem frame_pubkeyEq (base : UInt64) (p1 p2 : Ptr) :
    Frame base (pubkeyEq p1 p2) := by
  unfold pubkeyEq
  apply frame_bind _ (frame_rawLoadU64 base _); intro a0
  apply frame_bind _ (frame_rawLoadU64 base _); intro b0
  apply frame_ite
  · exact frame_pure base _
  · apply frame_bind _ (frame_rawLoadU64 base _); intro a1
    apply frame_bind _ (frame_rawLoadU64 base _); intro b1
    apply frame_ite
    · exact frame_pure base _
    · apply frame_bind _ (frame_rawLoadU64 base _); intro a2
      apply frame_bind _ (frame_rawLoadU64 base _); intro b2
      apply frame_ite
      · exact frame_pure base _
      · apply frame_bind _ (frame_rawLoadU64 base _); intro a3
        apply frame_bind _ (frame_rawLoadU64 base _); intro b3
        exact frame_pure base _

private theorem frame_requireKeyEq (base : UInt64) (p1 p2 : Ptr) (err : UInt64) :
    Frame base (requireKeyEq p1 p2 err) := by
  unfold requireKeyEq
  apply frame_bind _ (frame_pubkeyEq base _ _)
  intro _
  exact frame_require base _ _

/-- `pubkeyCopy` into `base + 8` writes only inside the 72-byte span. -/
private theorem frame_pubkeyCopy (base : UInt64) (src : Ptr)
    (hfits : base.toNat + 72 ≤ 2 ^ 64) :
    Frame base (pubkeyCopy (base + Foundra.SpendQuota.authorityOffset) src) := by
  have hstore : ∀ (k v : UInt64), k.toNat + 8 ≤ 64 →
      Frame base (rawStoreU64 (base + Foundra.SpendQuota.authorityOffset + k) v) := by
    intro k v hk
    have hptr : base + Foundra.SpendQuota.authorityOffset + k =
        base + (8 + k) := by
      show base + 8 + k = base + (8 + k)
      rw [UInt64.add_assoc]
    have htoNat : (base + (8 + k)).toNat = base.toNat + (8 + k.toNat) := by
      have h8k : (8 + k).toNat = 8 + k.toNat := by
        rw [UInt64.toNat_add]
        exact Nat.mod_eq_of_lt (by
          have hk' := k.toNat_lt
          have h8 : (8 : UInt64).toNat = 8 := rfl
          omega)
      rw [UInt64.toNat_add, h8k]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hptr]
    apply frame_rawStoreU64
    · omega
    · omega
    · exact hfits
  unfold pubkeyCopy
  refine frame_bind _ (frame_rawLoadU64 base _) (fun w0 => ?_)
  refine frame_bind _ ?_ (fun _ => ?_)
  · have h := hstore 0 w0 (by decide)
    simpa using h
  refine frame_bind _ (frame_rawLoadU64 base _) (fun w1 => ?_)
  refine frame_bind _ ?_ (fun _ => ?_)
  · have h := hstore 8 w1 (by decide)
    simpa using h
  refine frame_bind _ (frame_rawLoadU64 base _) (fun w2 => ?_)
  refine frame_bind _ ?_ (fun _ => ?_)
  · have h := hstore 16 w2 (by decide)
    simpa using h
  refine frame_bind _ (frame_rawLoadU64 base _) (fun w3 => ?_)
  have h := hstore 24 w3 (by decide)
  simpa using h

private theorem frame_reserve (base : UInt64)
    (budget perRequest reserved expected sequence amount : UInt64) :
    Frame base (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
  unfold Foundra.SpendQuota.reserve
  dsimp only
  apply frame_ite
  · exact frame_fail base _
  · apply frame_ite
    · exact frame_fail base _
    · apply frame_ite
      · exact frame_fail base _
      · apply frame_ite
        · exact frame_fail base _
        · exact frame_pure base _

private theorem frame_initializeQuota (quota authority : AccountView)
    (budget perRequest : UInt64)
    (hfits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    Frame (AccountView.dataPtr quota)
      (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota
  apply frame_bind _ (frame_requireSigner _ _ _); intro _
  apply frame_bind _ (frame_rawLoadU64 _ _); intro version
  apply frame_bind _ (frame_require _ _ _); intro _
  apply frame_bind _ (frame_require _ _ _); intro _
  apply frame_bind _ (frame_pubkeyCopy _ _ hfits); intro _
  apply frame_bind _ (frame_writeDataU64 quota _ _ (by decide) hfits); intro _
  apply frame_bind _ (frame_writeDataU64 quota _ _ (by decide) hfits); intro _
  apply frame_bind _ (frame_writeDataU64 quota _ _ (by decide) hfits); intro _
  apply frame_bind _ (frame_writeDataU64 quota _ _ (by decide) hfits); intro _
  exact frame_writeDataU64 quota _ _ (by decide) hfits

private theorem frame_reserveQuota (quota authority : AccountView)
    (sequence amount : UInt64)
    (hfits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    Frame (AccountView.dataPtr quota)
      (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  unfold Foundra.SpendQuota.reserveQuota
  apply frame_bind _ (frame_rawLoadU64 _ _); intro version
  apply frame_bind _ (frame_require _ _ _); intro _
  apply frame_bind _ (frame_requireKeyEq _ _ _ _); intro _
  apply frame_bind _ (frame_rawLoadU64 _ _); intro budget
  apply frame_bind _ (frame_rawLoadU64 _ _); intro perRequest
  apply frame_bind _ (frame_rawLoadU64 _ _); intro reserved
  apply frame_bind _ (frame_rawLoadU64 _ _); intro expected
  apply frame_bind _ (frame_reserve _ _ _ _ _ _ _); intro values
  obtain ⟨total, following⟩ := values
  apply frame_bind _ (frame_writeDataU64 quota _ _ (by decide) hfits); intro _
  exact frame_writeDataU64 quota _ _ (by decide) hfits

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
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
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨count, s1, hcount, hok⟩
  try dsimp only at hok
  have hs1 : state = s1 := by
    have hcount' : rawLoadU64 input state = .ok count s1 := hcount
    exact ((rawLoadU64_ok_iff _ _ _ _).mp hcount').2.symm
  subst hs1
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, s2, hreq, hok⟩
  have hs2 : state = s2 := ((require_ok_iff _ _ _ _ _).mp hreq |>.2).symm
  subst hs2
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨⟨quota, auth, ix, programId⟩, s3, hparse, hok⟩
  try dsimp only at hok
  obtain ⟨hs3, hquota, -⟩ := parse2_ok_elim hparse
  have hs3' : state = s3 := hs3.symm
  subst hs3'
  subst hquota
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
  have hs8 : state = s8 := ((requireSigner_ok_iff _ _ _ _).mp hsigner |>.2).symm
  subst hs8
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
  by_cases hop1 : operation == 1
  · rw [ite_eq_left hop1] at hok
    exact frame_initializeQuota (Input.firstAccount input) auth first secondArg fits
      state result () hok addr outside
  · by_cases hop2 : operation == 2
    · rw [ite_eq_right hop1, ite_eq_left hop2] at hok
      exact frame_reserveQuota (Input.firstAccount input) auth first secondArg fits
        state result () hok addr outside
    · rw [ite_eq_right hop1, ite_eq_right hop2] at hok
      simp [SolanaM.fail] at hok
