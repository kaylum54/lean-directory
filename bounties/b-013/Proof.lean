import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

namespace Foundra.SpendQuota

private def NoZeroErr {α : Type} (m : SolanaM α) : Prop :=
  ∀ s c s', m s = .err c s' → c ≠ 0

private def Safe {α : Type} (R : UInt64 → Prop) (m : SolanaM α) : Prop :=
  WritesWithin R m ∧ NoZeroErr m

private theorem nze_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : NoZeroErr m) (hf : ∀ a, NoZeroErr (f a)) : NoZeroErr (m >>= f) := by
  intro s c s' h
  change SolanaM.bind m f s = .err c s' at h
  unfold SolanaM.bind at h
  cases hm_eq : m s with
  | err e st =>
    rw [hm_eq] at h
    simp only [SvmStep.err.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact hm s e st hm_eq
  | ok a st =>
    rw [hm_eq] at h
    exact hf a st c s' h

private theorem safe_bind {α β : Type} {R : UInt64 → Prop} {m : SolanaM α} {f : α → SolanaM β}
    (hm : Safe R m) (hf : ∀ a, Safe R (f a)) : Safe R (m >>= f) :=
  ⟨WritesWithin.bind hm.1 (fun a => (hf a).1), nze_bind hm.2 (fun a => (hf a).2)⟩

private theorem safe_of_pureM {α : Type} {R : UInt64 → Prop} {m : SolanaM α}
    (hp : PureM m) (hn : NoZeroErr m) : Safe R m :=
  ⟨WritesWithin.of_pureM_any R hp, hn⟩

private theorem safe_fail {α : Type} (R : UInt64 → Prop) (code : UInt64) (h : code ≠ 0) :
    Safe R (SolanaM.fail code : SolanaM α) :=
  ⟨WritesWithin.fail R code, by
    intro s c s' hc
    unfold SolanaM.fail at hc
    cases hc
    exact h⟩

private theorem nze_pure {α : Type} (a : α) : NoZeroErr (SolanaM.pure a) := by
  intro s c s' h
  unfold SolanaM.pure at h
  cases h

private theorem nze_require (cond : Bool) (code : UInt64) (h : code ≠ 0) :
    NoZeroErr (SolanaM.require cond code) := by
  intro s c s' hc
  unfold SolanaM.require at hc
  cases cond with
  | true => simp [SolanaM.pure] at hc
  | false =>
    unfold SolanaM.fail at hc
    cases hc
    exact h

private theorem nze_ite {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α}
    (ht : c → NoZeroErr t) (he : ¬ c → NoZeroErr e) : NoZeroErr (if c then t else e) := by
  intro s code s' h
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact ht hc s code s' h
  · simp only [hc, ↓reduceIte] at h; exact he hc s code s' h

private theorem safe_ite {α : Type} {R : UInt64 → Prop} (c : Prop) [Decidable c]
    {t e : SolanaM α} (ht : c → Safe R t) (he : ¬ c → Safe R e) :
    Safe R (if c then t else e) :=
  ⟨WritesWithin.ite c (fun hc => (ht hc).1) (fun hc => (he hc).1),
   nze_ite c (fun hc => (ht hc).2) (fun hc => (he hc).2)⟩

private theorem safe_cond {α : Type} {R : UInt64 → Prop} (b : Bool) {t e : SolanaM α}
    (ht : b = true → Safe R t) (he : b = false → Safe R e) :
    Safe R (if b then t else e) :=
  ⟨WritesWithin.cond b (fun hb => (ht hb).1) (fun hb => (he hb).1),
   by
     intro s c s' h
     cases b with
     | true => simp only [↓reduceIte] at h; exact (ht rfl).2 s c s' h
     | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact (he rfl).2 s c s' h⟩

private theorem nze_rawLoadU8 (ptr : Ptr) : NoZeroErr (rawLoadU8 ptr) := by
  intro s c s' h; unfold rawLoadU8 at h; cases h

private theorem nze_rawLoadU64 (ptr : Ptr) : NoZeroErr (rawLoadU64 ptr) := by
  intro s c s' h; unfold rawLoadU64 at h; cases h

private theorem nze_rawStoreU64 (ptr v : UInt64) : NoZeroErr (rawStoreU64 ptr v) := by
  intro s c s' h; unfold rawStoreU64 at h; cases h

private theorem pubkeyEq_nze (p1 p2 : Ptr) : NoZeroErr (pubkeyEq p1 p2) := by
  intro s c s' h
  rw [(pubkeyEq_ok_iff p1 p2 (decide (readPubkey s p1 = readPubkey s p2)) s s).mpr ⟨rfl, rfl⟩] at h
  cases h

private theorem isSigner_nze (acc : AccountView) : NoZeroErr (AccountView.isSigner acc) := by
  intro s c s' h
  unfold AccountView.isSigner rawLoadU8 at h
  simp only [Bind.bind, SolanaM.bind] at h
  cases h

private theorem isWritable_nze (acc : AccountView) : NoZeroErr (AccountView.isWritable acc) := by
  intro s c s' h
  unfold AccountView.isWritable rawLoadU8 at h
  simp only [Bind.bind, SolanaM.bind] at h
  cases h

private theorem requireSigner_nze (acc : AccountView) (err : UInt64) (herr : err ≠ 0) :
    NoZeroErr (AccountView.requireSigner acc err) := by
  unfold AccountView.requireSigner
  apply nze_bind (isSigner_nze acc)
  intro b
  exact nze_require b err herr

private theorem requireWritable_nze (acc : AccountView) (err : UInt64) (herr : err ≠ 0) :
    NoZeroErr (AccountView.requireWritable acc err) := by
  unfold AccountView.requireWritable
  apply nze_bind (isWritable_nze acc)
  intro b
  exact nze_require b err herr

private theorem requireNonDup_nze (acc : AccountView) (err : UInt64) (herr : err ≠ 0) :
    NoZeroErr (AccountView.requireNonDup acc err) := by
  unfold AccountView.requireNonDup
  apply nze_bind (nze_rawLoadU8 acc)
  intro b
  exact nze_require _ err herr

private theorem requireKeyEq_nze (p1 p2 : Ptr) (err : UInt64) (herr : err ≠ 0) :
    NoZeroErr (requireKeyEq p1 p2 err) := by
  unfold requireKeyEq
  apply nze_bind (pubkeyEq_nze p1 p2)
  intro b
  exact nze_require b err herr

private theorem dataLen_nze (acc : AccountView) : NoZeroErr (AccountView.dataLen acc) := by
  unfold AccountView.dataLen
  exact nze_rawLoadU64 _

private theorem readDataU64_nze (acc : AccountView) (off : UInt64) :
    NoZeroErr (AccountView.readDataU64 acc off) := by
  unfold AccountView.readDataU64
  exact nze_rawLoadU64 _

private theorem loadU64_nze (ptr off : UInt64) : NoZeroErr (loadU64 ptr off) := by
  unfold loadU64
  exact nze_rawLoadU64 (ptr + off)

private theorem numAccounts_nze (input : Ptr) : NoZeroErr (Input.numAccounts input) := by
  unfold Input.numAccounts
  exact nze_rawLoadU64 input

private theorem nextCursor_nze (acc : AccountView) : NoZeroErr (AccountView.nextCursor acc) := by
  intro s c s' h
  rw [AccountView.nextCursor_exact acc s] at h
  cases h

private theorem skipAccounts_nze (cursor : Ptr) (rem : UInt64) (s : SvmState) :
    ∀ c s', Input.skipAccounts cursor rem s ≠ .err c s' := by
  suffices ∀ n : Nat, ∀ (r : UInt64) (c : Ptr), r.toNat = n →
      ∀ e st, Input.skipAccounts c r s ≠ .err e st from
    this rem.toNat rem cursor rfl
  intro n
  induction n with
  | zero =>
    intro r c hr e st h
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    rw [hr0] at h
    unfold Input.skipAccounts at h
    simp only [↓reduceDIte, Pure.pure, SolanaM.pure] at h
    cases h
  | succ k ih =>
    intro r c hr e st h
    have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
    unfold Input.skipAccounts at h
    simp only [hne, ↓reduceDIte, Bind.bind, SolanaM.bind] at h
    rw [AccountView.nextCursor_exact] at h
    dsimp only at h
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hrsub : (r - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]; omega
    exact ih (r - 1) _ hrsub e st h

private theorem skipAccounts_noZeroErr (cursor : Ptr) (rem : UInt64) :
    NoZeroErr (Input.skipAccounts cursor rem) := by
  intro s c s' h
  exact False.elim (skipAccounts_nze cursor rem s c s' h)

private theorem parse2_nze (input : Ptr) : NoZeroErr (Input.parse2 input) := by
  unfold Input.parse2
  apply nze_bind (numAccounts_nze input)
  intro n
  apply nze_bind (nze_require (n >= 2) Err.notEnoughAccountKeys (by decide))
  intro _
  apply nze_bind (nextCursor_nze (Input.firstAccount input))
  intro acc1
  apply nze_bind (nextCursor_nze acc1)
  intro after1
  apply nze_bind (skipAccounts_noZeroErr after1 (n - 2))
  intro after
  apply nze_bind (nze_rawLoadU64 after)
  intro ixLen
  exact nze_pure _

private theorem dataPtr_add (quota : AccountView) (off : UInt64) :
    quota + (ABI.accDataOffset + off) = AccountView.dataPtr quota + off := by
  unfold AccountView.dataPtr
  exact (UInt64.add_assoc quota ABI.accDataOffset off).symm

private theorem dataPtr_add_toNat {quota : AccountView} {off : UInt64}
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (hoff : off.toNat + 8 ≤ 72) :
    (AccountView.dataPtr quota + off).toNat =
      (AccountView.dataPtr quota).toNat + off.toNat := by
  apply u64_add_toNat_noWrap
  have h := UInt64.toNat_lt off
  omega

private theorem writeDataU64_writesWithin (quota : AccountView) (off v : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (hoff : off.toNat + 8 ≤ 72) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (AccountView.writeDataU64 quota off v) := by
  have hbase := dataPtr_add quota off
  have hno := dataPtr_add_toNat fits hoff
  have hfit : (quota + (ABI.accDataOffset + off)).toNat + 8 ≤ 2 ^ 64 := by
    rw [hbase, hno]; omega
  refine WritesWithin.weaken ?_ (WritesWithin.writeDataU64 quota off v hfit)
  intro x hx
  rw [hbase] at hx
  unfold inSpan at hx ⊢
  rw [hno] at hx
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  omega

private theorem pubkeyCopy_writesWithin (quota authority : AccountView)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (pubkeyCopy (AccountView.dataPtr quota + authorityOffset) (AccountView.keyPtr authority)) := by
  have h8 : authorityOffset.toNat = 8 := rfl
  have hdst : (AccountView.dataPtr quota + authorityOffset).toNat =
      (AccountView.dataPtr quota).toNat + 8 := by
    rw [u64_add_toNat_noWrap (by omega), h8]
  have hfit : (AccountView.dataPtr quota + authorityOffset).toNat + 32 ≤ 2 ^ 64 := by
    rw [hdst]; omega
  refine WritesWithin.weaken ?_ (WritesWithin.pubkeyCopy
    (AccountView.dataPtr quota + authorityOffset) (AccountView.keyPtr authority) hfit)
  intro x hx
  unfold inSpan at hx ⊢
  rw [hdst] at hx
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  omega

private theorem pubkeyCopy_nze (dst src : Ptr) : NoZeroErr (pubkeyCopy dst src) := by
  intro s c s' h
  unfold pubkeyCopy rawLoadU64 rawStoreU64 at h
  simp only [Bind.bind, SolanaM.bind] at h
  cases h

private theorem safe_writeDataU64 (quota : AccountView) (off v : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (hoff : off.toNat + 8 ≤ 72) :
    Safe (inSpan (AccountView.dataPtr quota) 72) (AccountView.writeDataU64 quota off v) :=
  ⟨writeDataU64_writesWithin quota off v fits hoff, nze_rawStoreU64 _ _⟩

private theorem reserve_pure (budget perRequest reserved expected sequence amount : UInt64) :
    PureM (reserve budget perRequest reserved expected sequence amount) := by
  unfold reserve
  dsimp only
  split
  · exact PureM.fail _
  · split
    · exact PureM.fail _
    · split
      · exact PureM.fail _
      · split
        · exact PureM.fail _
        · exact PureM.solanaPure _

private theorem reserve_nze (budget perRequest reserved expected sequence amount : UInt64) :
    NoZeroErr (reserve budget perRequest reserved expected sequence amount) := by
  intro s c s' h
  unfold reserve at h
  split at h
  · unfold SolanaM.fail at h; cases h; decide
  · split at h
    · unfold SolanaM.fail at h; cases h; decide
    · split at h
      · unfold SolanaM.fail at h; cases h; decide
      · split at h
        · unfold SolanaM.fail at h; cases h; decide
        · unfold SolanaM.pure at h; cases h

private theorem reserveQuota_safe (quota authority : AccountView) (sequence amount : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    Safe (inSpan (AccountView.dataPtr quota) 72)
      (reserveQuota quota authority sequence amount) := by
  unfold reserveQuota
  apply safe_bind
  · exact safe_of_pureM (PureM.readDataU64 quota 0) (readDataU64_nze quota 0)
  · intro version
    apply safe_bind
    · exact safe_of_pureM (PureM.require _ Err.uninitializedAccount)
        (nze_require _ _ (by decide))
    · intro _
      apply safe_bind
      · exact safe_of_pureM
          (PureM.requireKeyEq (AccountView.dataPtr quota + authorityOffset)
            (AccountView.keyPtr authority) Err.incorrectProgramId)
          (requireKeyEq_nze _ _ _ (by decide))
      · intro _
        apply safe_bind
        · exact safe_of_pureM (PureM.readDataU64 quota budgetOffset)
            (readDataU64_nze quota budgetOffset)
        · intro budget
          apply safe_bind
          · exact safe_of_pureM (PureM.readDataU64 quota perRequestOffset)
              (readDataU64_nze quota perRequestOffset)
          · intro perRequest
            apply safe_bind
            · exact safe_of_pureM (PureM.readDataU64 quota reservedOffset)
                (readDataU64_nze quota reservedOffset)
            · intro reserved
              apply safe_bind
              · exact safe_of_pureM (PureM.readDataU64 quota sequenceOffset)
                  (readDataU64_nze quota sequenceOffset)
              · intro expected
                apply safe_bind
                · exact safe_of_pureM (reserve_pure budget perRequest reserved expected sequence amount)
                    (reserve_nze budget perRequest reserved expected sequence amount)
                · intro outcome
                  rcases outcome with ⟨total, following⟩
                  apply safe_bind
                  · exact safe_writeDataU64 quota reservedOffset total fits (by decide)
                  · intro _
                    exact safe_writeDataU64 quota sequenceOffset following fits (by decide)

private theorem initializeQuota_safe (quota authority : AccountView) (budget perRequest : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    Safe (inSpan (AccountView.dataPtr quota) 72)
      (initializeQuota quota authority budget perRequest) := by
  unfold initializeQuota
  apply safe_bind
  · exact safe_of_pureM (PureM.requireSigner quota)
      (requireSigner_nze quota Err.missingRequiredSignature (by decide))
  · intro _
    apply safe_bind
    · exact safe_of_pureM (PureM.readDataU64 quota 0) (readDataU64_nze quota 0)
    · intro version
      apply safe_bind
      · exact safe_of_pureM (PureM.require _ Err.accountAlreadyInitialized)
          (nze_require _ _ (by decide))
      · intro _
        apply safe_bind
        · exact safe_of_pureM (PureM.require _ Err.invalidArgument)
            (nze_require _ _ (by decide))
        · intro _
          apply safe_bind
          · exact ⟨pubkeyCopy_writesWithin quota authority fits, pubkeyCopy_nze _ _⟩
          · intro _
            apply safe_bind
            · exact safe_writeDataU64 quota budgetOffset budget fits (by decide)
            · intro _
              apply safe_bind
              · exact safe_writeDataU64 quota perRequestOffset perRequest fits (by decide)
              · intro _
                apply safe_bind
                · exact safe_writeDataU64 quota reservedOffset 0 fits (by decide)
                · intro _
                  apply safe_bind
                  · exact safe_writeDataU64 quota sequenceOffset 1 fits (by decide)
                  · intro _
                    exact safe_writeDataU64 quota 0 1 fits (by decide)

private theorem safe_bind_pure_value {α β : Type} {R : UInt64 → Prop}
    {m : SolanaM α} {f : α → SolanaM β}
    (hm : PureM m) (hn : NoZeroErr m) (Q : α → Prop)
    (hQ : ∀ s a s1, m s = .ok a s1 → Q a)
    (hf : ∀ a, Q a → Safe R (f a)) :
    Safe R (m >>= f) := by
  constructor
  · intro s b s' hok
    rcases (bind_ok_iff m f b s s').mp hok with ⟨a, s1, h1, h2⟩
    have hs1 : s1 = s := hm s a s1 h1
    have hQa := hQ s a s1 h1
    rw [hs1] at h2
    exact (hf a hQa).1 s b s' h2
  · intro s c s' h
    change SolanaM.bind m f s = .err c s' at h
    unfold SolanaM.bind at h
    cases hm_eq : m s with
    | err e st =>
      rw [hm_eq] at h
      simp only [SvmStep.err.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact hn s e st hm_eq
    | ok a st =>
      rw [hm_eq] at h
      exact (hf a (hQ s a st hm_eq)).2 st c s' h

private theorem parse2_fst (input : Ptr) (s : SvmState) (q : AccountView) (a : AccountView)
    (ix : ByteSlice) (pid : Ptr) (s' : SvmState)
    (h : Input.parse2 input s = .ok (q, a, ix, pid) s') :
    q = Input.firstAccount input := by
  unfold Input.parse2 at h
  simp only [bind_ok_iff, rawLoadU64_ok_iff, require_ok_iff, pure_ok_iff] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hret, _⟩
  exact congrArg Prod.fst hret

private theorem entrypoint_safe (input : Ptr)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64) :
    Safe (inSpan (AccountView.dataPtr (Input.firstAccount input)) 72) (entrypoint input) := by
  unfold entrypoint
  apply safe_bind
  · exact safe_of_pureM (PureM.numAccounts input) (numAccounts_nze input)
  · intro count
    apply safe_bind
    · exact safe_of_pureM (PureM.require (count == 2) Err.invalidArgument)
        (nze_require _ _ (by decide))
    · intro _
      apply safe_bind_pure_value (PureM.parse2 input) (parse2_nze input)
        (fun t => t.1 = Input.firstAccount input)
        (fun s t s1 h => parse2_fst input s t.1 t.2.1 t.2.2.1 t.2.2.2 s1 h)
      intro t ht
      rcases t with ⟨quota, authority, ix, programId⟩
      dsimp only at ht ⊢
      subst quota
      apply safe_bind
      · exact safe_of_pureM (PureM.require (ix.len == 24) Err.invalidInstructionData)
          (nze_require _ _ (by decide))
      · intro _
        apply safe_bind
        · exact safe_of_pureM (PureM.requireNonDup _) (requireNonDup_nze _ _ (by decide))
        · intro _
          apply safe_bind
          · exact safe_of_pureM (PureM.requireNonDup _) (requireNonDup_nze _ _ (by decide))
          · intro _
            apply safe_bind
            · exact safe_of_pureM (PureM.requireWritable _)
                (requireWritable_nze _ _ (by decide))
            · intro _
              apply safe_bind
              · exact safe_of_pureM (PureM.requireSigner _)
                  (requireSigner_nze _ _ (by decide))
              · intro _
                apply safe_bind
                · exact safe_of_pureM
                    (PureM.requireKeyEq (AccountView.ownerPtr _) programId Err.illegalOwner)
                    (requireKeyEq_nze _ _ _ (by decide))
                · intro _
                  apply safe_bind
                  · exact safe_of_pureM (PureM.dataLen _) (dataLen_nze _)
                  · intro size
                    apply safe_bind
                    · exact safe_of_pureM (PureM.require (size == quotaSize) Err.invalidAccountData)
                        (nze_require _ _ (by decide))
                    · intro _
                      apply safe_bind
                      · exact safe_of_pureM (PureM.loadU64 ix.ptr 0) (loadU64_nze _ _)
                      · intro operation
                        apply safe_bind
                        · exact safe_of_pureM (PureM.loadU64 ix.ptr 8) (loadU64_nze _ _)
                        · intro first
                          apply safe_bind
                          · exact safe_of_pureM (PureM.loadU64 ix.ptr 16) (loadU64_nze _ _)
                          · intro second
                            apply safe_cond (operation == 1)
                            · intro _
                              exact initializeQuota_safe _ authority first second fits
                            · intro _
                              apply safe_cond (operation == 2)
                              · intro _
                                exact reserveQuota_safe _ authority first second fits
                              · intro _
                                exact safe_fail _ Err.invalidInstructionData (by decide)

theorem entrypoint_writes_only_quota_data_aux (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  have hs := entrypoint_safe input fits
  have hnotR : ¬ inSpan (AccountView.dataPtr (Input.firstAccount input)) 72 addr := by
    unfold inSpan
    have h72 : (72 : UInt64).toNat = 72 := rfl
    omega
  cases h : entrypoint input state with
  | ok u s' =>
    cases u
    have hres : result = s' := by
      unfold SolanaM.runEntry at accepted
      rw [h] at accepted
      exact (congrArg Prod.snd accepted).symm
    rw [hres]
    exact WritesWithin.readU8_outside hs.1 h hnotR
  | err c s' =>
    unfold SolanaM.runEntry at accepted
    rw [h] at accepted
    have hc : c = 0 := congrArg Prod.fst accepted
    exact (hs.2 state c s' h hc).elim

end Foundra.SpendQuota

open LeanSVM LeanSVM.Verify Foundra.SpendQuota in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr :=
  Foundra.SpendQuota.entrypoint_writes_only_quota_data_aux input state result fits accepted addr outside
