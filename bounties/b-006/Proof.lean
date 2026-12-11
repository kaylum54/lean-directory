import ProtectedTransfer

open LeanSVM ProtectedTransfer ProtectedTransfer.Verify

namespace B006

theorem u32b0 (b0 b1 b2 b3 : UInt8) :
    ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)) >>> 0).toUInt8 = b0 := by
  apply UInt8.toBitVec_inj.mp; ext i hi; simp (disch := omega) <;> grind
theorem u32b8 (b0 b1 b2 b3 : UInt8) :
    ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)) >>> 8).toUInt8 = b1 := by
  apply UInt8.toBitVec_inj.mp; ext i hi; simp (disch := omega) <;> grind
theorem u32b16 (b0 b1 b2 b3 : UInt8) :
    ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)) >>> 16).toUInt8 = b2 := by
  apply UInt8.toBitVec_inj.mp; ext i hi; simp (disch := omega) <;> grind
theorem u32b24 (b0 b1 b2 b3 : UInt8) :
    ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)) >>> 24).toUInt8 = b3 := by
  apply UInt8.toBitVec_inj.mp; ext i hi; simp (disch := omega) <;> grind
theorem u64lo0 (x y : UInt32) : ((x.toUInt64 ||| (y.toUInt64 <<< 32)) >>> 0).toUInt8 = (x >>> 0).toUInt8 := by
  apply UInt8.toBitVec_inj.mp; ext i hi; simp (disch := omega) <;> grind
theorem u64lo8 (x y : UInt32) : ((x.toUInt64 ||| (y.toUInt64 <<< 32)) >>> 8).toUInt8 = (x >>> 8).toUInt8 := by
  apply UInt8.toBitVec_inj.mp; ext i hi; simp (disch := omega) <;> grind
theorem u64lo16 (x y : UInt32) : ((x.toUInt64 ||| (y.toUInt64 <<< 32)) >>> 16).toUInt8 = (x >>> 16).toUInt8 := by
  apply UInt8.toBitVec_inj.mp; ext i hi; simp (disch := omega) <;> grind
theorem u64lo24 (x y : UInt32) : ((x.toUInt64 ||| (y.toUInt64 <<< 32)) >>> 24).toUInt8 = (x >>> 24).toUInt8 := by
  apply UInt8.toBitVec_inj.mp; ext i hi; simp (disch := omega) <;> grind
theorem u64hi32 (x y : UInt32) : ((x.toUInt64 ||| (y.toUInt64 <<< 32)) >>> 32).toUInt8 = (y >>> 0).toUInt8 := by
  apply UInt8.toBitVec_inj.mp; ext i hi; simp (disch := omega) <;> grind
theorem u64hi40 (x y : UInt32) : ((x.toUInt64 ||| (y.toUInt64 <<< 32)) >>> 40).toUInt8 = (y >>> 8).toUInt8 := by
  apply UInt8.toBitVec_inj.mp; ext i hi; simp (disch := omega) <;> grind
theorem u64hi48 (x y : UInt32) : ((x.toUInt64 ||| (y.toUInt64 <<< 32)) >>> 48).toUInt8 = (y >>> 16).toUInt8 := by
  apply UInt8.toBitVec_inj.mp; ext i hi; simp (disch := omega) <;> grind
theorem u64hi56 (x y : UInt32) : ((x.toUInt64 ||| (y.toUInt64 <<< 32)) >>> 56).toUInt8 = (y >>> 24).toUInt8 := by
  apply UInt8.toBitVec_inj.mp; ext i hi; simp (disch := omega) <;> grind

/-- Byte `j` (little-endian) of a `readU64`. -/
theorem readU8_of_readU64 (s : SvmState) (a j : UInt64) (hj : j < 8) :
    s.readU8 (a + j) = ((s.readU64 a) >>> (j * 8)).toUInt8 := by
  have hj8 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
    have h1 : j.toNat < 8 := by
      have := UInt64.lt_iff_toNat_lt.mp hj
      simpa using this
    simp only [← UInt64.toNat_inj]
    show j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨
      j.toNat = 4 ∨ j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7
    omega
  rcases hj8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show s.readU8 (a + 0) = ((s.readU64 a) >>> 0).toUInt8
    simp only [SvmState.readU64, SvmState.readU32, SvmState.readU8]
    rw [u64lo0, u32b0] <;> simp [UInt64.add_assoc]
  · show s.readU8 (a + 1) = ((s.readU64 a) >>> 8).toUInt8
    simp only [SvmState.readU64, SvmState.readU32, SvmState.readU8]
    rw [u64lo8, u32b8] <;> simp [UInt64.add_assoc]
  · show s.readU8 (a + 2) = ((s.readU64 a) >>> 16).toUInt8
    simp only [SvmState.readU64, SvmState.readU32, SvmState.readU8]
    rw [u64lo16, u32b16] <;> simp [UInt64.add_assoc]
  · show s.readU8 (a + 3) = ((s.readU64 a) >>> 24).toUInt8
    simp only [SvmState.readU64, SvmState.readU32, SvmState.readU8]
    rw [u64lo24, u32b24] <;> simp [UInt64.add_assoc]
  · show s.readU8 (a + 4) = ((s.readU64 a) >>> 32).toUInt8
    simp only [SvmState.readU64, SvmState.readU32, SvmState.readU8]
    rw [u64hi32, u32b0] <;> simp [UInt64.add_assoc]
  · show s.readU8 (a + 5) = ((s.readU64 a) >>> 40).toUInt8
    simp only [SvmState.readU64, SvmState.readU32, SvmState.readU8]
    rw [u64hi40, u32b8] <;> simp [UInt64.add_assoc]
  · show s.readU8 (a + 6) = ((s.readU64 a) >>> 48).toUInt8
    simp only [SvmState.readU64, SvmState.readU32, SvmState.readU8]
    rw [u64hi48, u32b16] <;> simp [UInt64.add_assoc]
  · show s.readU8 (a + 7) = ((s.readU64 a) >>> 56).toUInt8
    simp only [SvmState.readU64, SvmState.readU32, SvmState.readU8]
    rw [u64hi56, u32b24] <;> simp [UInt64.add_assoc]

/-- Equal `readU64` chunks give equal bytes. -/
theorem bytes_of_readU64_eq {s : SvmState} {p q : UInt64}
    (h : s.readU64 p = s.readU64 q) (j : UInt64) (hj : j < 8) :
    s.readU8 (p + j) = s.readU8 (q + j) := by
  rw [readU8_of_readU64 s p j hj, readU8_of_readU64 s q j hj, h]

/-- `pubkeyEq` never mutates state, and `true` means all 32 bytes agree. -/
theorem pubkeyEq_ok {p1 p2 : Ptr} {b : Bool} {s s' : SvmState}
    (h : pubkeyEq p1 p2 s = .ok b s') :
    s' = s ∧ (b = true → ∀ k : UInt64, k < 32 → s.readU8 (p1 + k) = s.readU8 (p2 + k)) := by
  unfold pubkeyEq at h
  obtain ⟨a0, s1, h1, h⟩ := bind_ok h
  simp only [rawLoadU64, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨b0, s1, h1, h⟩ := bind_ok h
  simp only [rawLoadU64, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  by_cases hc0 : s.readU64 p1 = s.readU64 p2
  · simp only [hc0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨a1, s1, h1, h⟩ := bind_ok h
    simp only [rawLoadU64, SvmStep.ok.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨b1, s1, h1, h⟩ := bind_ok h
    simp only [rawLoadU64, SvmStep.ok.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    by_cases hc1 : s.readU64 (p1 + 8) = s.readU64 (p2 + 8)
    · simp only [hc1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨a2, s1, h1, h⟩ := bind_ok h
      simp only [rawLoadU64, SvmStep.ok.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨b2, s1, h1, h⟩ := bind_ok h
      simp only [rawLoadU64, SvmStep.ok.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      by_cases hc2 : s.readU64 (p1 + 16) = s.readU64 (p2 + 16)
      · simp only [hc2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨a3, s1, h1, h⟩ := bind_ok h
        simp only [rawLoadU64, SvmStep.ok.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨b3, s1, h1, h⟩ := bind_ok h
        simp only [rawLoadU64, SvmStep.ok.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨hb, rfl⟩ := pure_ok h
        refine ⟨rfl, fun hbtrue k hk => ?_⟩
        have hk32 : k.toNat < 32 := by
          have := UInt64.lt_iff_toNat_lt.mp hk
          simpa using this
        have hchunk : k = 8 * (k / 8) + k % 8 := by
          rw [← UInt64.toNat_inj]
          simp [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod]
          omega
        have hmod : k % 8 < 8 := UInt64.mod_lt _ (by decide)
        have hdiv : k / 8 = 0 ∨ k / 8 = 1 ∨ k / 8 = 2 ∨ k / 8 = 3 := by
          simp only [← UInt64.toNat_inj, UInt64.toNat_div]
          show k.toNat / 8 = 0 ∨ k.toNat / 8 = 1 ∨ k.toNat / 8 = 2 ∨ k.toNat / 8 = 3
          omega
        have key : ∀ (c : UInt64), s'.readU64 (p1 + c) = s'.readU64 (p2 + c) →
            s'.readU8 (p1 + (c + k % 8)) = s'.readU8 (p2 + (c + k % 8)) := by
          intro c hc
          have e1 : p1 + (c + k % 8) = (p1 + c) + k % 8 := by
            rw [← UInt64.toNat_inj]; simp [UInt64.toNat_add]; omega
          have e2 : p2 + (c + k % 8) = (p2 + c) + k % 8 := by
            rw [← UInt64.toNat_inj]; simp [UInt64.toNat_add]; omega
          rw [e1, e2]
          exact bytes_of_readU64_eq hc _ hmod
        have ek : k = (8 * (k / 8)) + k % 8 := hchunk
        rw [ek]
        rcases hdiv with hd | hd | hd | hd <;> rw [hd] at *
        · simpa using key 0 (by simpa using hc0)
        · have := key 8 hc1; simpa using this
        · have := key 16 hc2; simpa using this
        · have hc3 : s'.readU64 (p1 + 24) = s'.readU64 (p2 + 24) := by
            have : (s'.readU64 (p1 + 24) == s'.readU64 (p2 + 24)) = true := hb.trans hbtrue
            exact beq_iff_eq.mp this
          have := key 24 hc3; simpa using this
      · have hne : (s.readU64 (p1 + 16) != s.readU64 (p2 + 16)) = true := by
          simp [bne, hc2]
        rw [if_pos hne] at h
        obtain ⟨hb, rfl⟩ := pure_ok h
        exact ⟨rfl, fun hbtrue => absurd hbtrue (by simp [hb])⟩
    · have hne : (s.readU64 (p1 + 8) != s.readU64 (p2 + 8)) = true := by
        simp [bne, hc1]
      rw [if_pos hne] at h
      obtain ⟨hb, rfl⟩ := pure_ok h
      exact ⟨rfl, fun hbtrue => absurd hbtrue (by simp [hb])⟩
  · have hne : (s.readU64 p1 != s.readU64 p2) = true := by
      simp [bne, hc0]
    rw [if_pos hne] at h
    obtain ⟨hb, rfl⟩ := pure_ok h
    exact ⟨rfl, fun hbtrue => absurd hbtrue (by simp [hb])⟩

/-- A raw load never mutates state. -/
theorem rawLoadU8_ok {p : Ptr} {v : UInt8} {s s' : SvmState}
    (h : rawLoadU8 p s = .ok v s') : v = s.readU8 p ∧ s' = s := by
  simp only [rawLoadU8, SvmStep.ok.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem rawLoadU64_ok {p : Ptr} {v : UInt64} {s s' : SvmState}
    (h : rawLoadU64 p s = .ok v s') : v = s.readU64 p ∧ s' = s := by
  simp only [rawLoadU64, SvmStep.ok.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- `require (← m) e` where `m` is a pure read: state is preserved. -/
theorem require_read_ok {m : SolanaM Bool} {e : UInt64} {s s' : SvmState}
    (hm : ∀ (b : Bool) (t : SvmState), m s = .ok b t → t = s)
    (h : (do let b ← m; SolanaM.require b e) s = .ok () s') : s' = s := by
  obtain ⟨b, s1, h1, h2⟩ := bind_ok h
  have := hm b s1 h1
  subst this
  exact (require_ok h2).2


theorem isWritable_ok {acc : AccountView} {b : Bool} {s s' : SvmState}
    (h : AccountView.isWritable acc s = .ok b s') : s' = s := by
  unfold AccountView.isWritable at h
  obtain ⟨v, s1, h1, h2⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := rawLoadU8_ok h1
  exact (pure_ok h2).2

/-- The (private) `checkVault` body, expanded: it only reads, so state is preserved.
    Applied to the real `checkVault` component by definitional unfolding. -/
theorem checkVault_expanded_ok {vault progId : Ptr} {s s' : SvmState}
    (h : (do
      AccountView.requireNonDup vault
      SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
      SolanaM.require ((← AccountView.dataLen vault) == vSize) Err.invalidAccountData
      SolanaM.require ((← AccountView.readDataU64 vault offMagic) == magic)
        Err.uninitializedAccount) s = .ok () s') : s' = s := by
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  have hs1 : s1 = s := ((AccountView.requireNonDup_ok_iff vault _ s s1).mp h1).2
  rw [hs1] at h
  obtain ⟨b, s2, h2, h⟩ := bind_ok h
  have hs2 : s2 = s := isWritable_ok h2
  rw [hs2] at h
  obtain ⟨_, s3, h3, h⟩ := bind_ok h
  have hs3 : s3 = s := (require_ok h3).2
  rw [hs3] at h
  obtain ⟨b, s4, h4, h⟩ := bind_ok h
  have hs4 : s4 = s := (pubkeyEq_ok h4).1
  rw [hs4] at h
  obtain ⟨_, s5, h5, h⟩ := bind_ok h
  have hs5 : s5 = s := (require_ok h5).2
  rw [hs5] at h
  obtain ⟨len, s6, h6, h⟩ := bind_ok h
  have hs6 : s6 = s := by
    unfold AccountView.dataLen at h6
    exact (rawLoadU64_ok h6).2
  rw [hs6] at h
  obtain ⟨_, s7, h7, h⟩ := bind_ok h
  have hs7 : s7 = s := (require_ok h7).2
  rw [hs7] at h
  obtain ⟨mg, s8, h8, h⟩ := bind_ok h
  have hs8 : s8 = s := by
    unfold AccountView.readDataU64 at h8
    exact (rawLoadU64_ok h8).2
  rw [hs8] at h
  exact (require_ok h).2

/-- The (private) `settle` body, expanded, for cancel/reclaim: success forces
    `senderOk = true`, via `payoutStep_ok`. Applied by definitional unfolding. -/
theorem settle_expanded_ok {vault sender : Ptr} {op : UInt8} {senderOk : Bool}
    {s s' : SvmState} (hop : op = opCancel ∨ op = opReclaim)
    (h : (do
      let now ← (do
        let buf ← stackAlloc 40
        let rc ← getClock buf
        SolanaM.require (rc == 0) Err.unsupportedSysvar
        loadU64 buf 32)
      let releaseAt ← AccountView.readDataU64 vault offRelAt
      let amount ← AccountView.readDataU64 vault offAmount
      let lam ← AccountView.lamports vault
      let (r, sd) ← payoutStep op senderOk now releaseAt amount lam
      AccountView.writeDataU64 vault offMagic 0
      AccountView.setLamports vault 0
      (do
        let bal ← AccountView.lamports sender
        let nb ← checkedAdd64 bal r
        AccountView.setLamports sender nb)
      (do
        let bal ← AccountView.lamports sender
        let nb ← checkedAdd64 bal sd
        AccountView.setLamports sender nb)) s = .ok () s') :
    senderOk = true := by
  obtain ⟨now, s1, -, h⟩ := bind_ok h
  obtain ⟨releaseAt, s2, -, h⟩ := bind_ok h
  obtain ⟨amount, s3, -, h⟩ := bind_ok h
  obtain ⟨lam, s4, -, h⟩ := bind_ok h
  obtain ⟨⟨r, sd⟩, s5, hpay, -⟩ := bind_ok h
  obtain ⟨-, -, hc | hc | hc⟩ := payoutStep_ok hpay
  · exact hc.2.1
  · rcases hop with rfl | rfl
    · exact absurd hc.2.1 (by decide)
    · exact absurd hc.2.1 (by decide)
  · exact hc.2.2.2.1

end B006

open LeanSVM in
theorem ProtectedTransfer.cancel_ok_only_if_stored_sender_signed (sender progId : Ptr)
    (op : UInt8) (s s' : SvmState) (hop : op = opCancel ∨ op = opReclaim)
    (h : cancel sender progId op s = .ok () s') :
    s.readU8 (sender + ABI.accIsSignerOffset) ≠ 0 ∧
    ∃ vault : Ptr, AccountView.nextCursor sender s = .ok vault s ∧
      ∀ k : UInt64, k < 32 →
        s.readU8 (AccountView.dataPtr vault + offSender + k) =
          s.readU8 (AccountView.keyPtr sender + k) := by
  unfold cancel at h
  obtain ⟨vault, s1, hnc, h⟩ := bind_ok h
  have hs1 : s1 = s := by
    have hcopy := hnc
    rw [AccountView.nextCursor_exact] at hcopy
    simp only [SvmStep.ok.injEq] at hcopy
    exact hcopy.2.symm
  rw [hs1] at h hnc
  obtain ⟨_, s2, hnd, h⟩ := bind_ok h
  have hs2 : s2 = s := ((AccountView.requireNonDup_ok_iff sender _ s s2).mp hnd).2
  rw [hs2] at h
  obtain ⟨_, s3, hcv, h⟩ := bind_ok h
  have hs3 : s3 = s := B006.checkVault_expanded_ok hcv
  rw [hs3] at h
  obtain ⟨w, s4, hw, h⟩ := bind_ok h
  have hs4 : s4 = s := B006.isWritable_ok hw
  rw [hs4] at h
  obtain ⟨_, s5, hr, h⟩ := bind_ok h
  have hs5 : s5 = s := (require_ok hr).2
  rw [hs5] at h
  obtain ⟨isSender, s6, hpk, h⟩ := bind_ok h
  obtain ⟨hs6, hbytes⟩ := B006.pubkeyEq_ok hpk
  rw [hs6] at h
  obtain ⟨signed, s7, hsg, h⟩ := bind_ok h
  have hsigned : signed = (s.readU8 (sender + ABI.accIsSignerOffset) != 0) ∧ s7 = s := by
    unfold AccountView.isSigner at hsg
    obtain ⟨byte, s8, hb1, hb2⟩ := bind_ok hsg
    obtain ⟨hbyte, hs8⟩ := B006.rawLoadU8_ok hb1
    rw [hs8] at hb2
    obtain ⟨hbool, hs7⟩ := pure_ok hb2
    exact ⟨by rw [← hbool, hbyte], hs7⟩
  obtain ⟨hsigned_eq, hs7⟩ := hsigned
  rw [hs7] at h
  have hok : (isSender && signed) = true := B006.settle_expanded_ok hop h
  rw [Bool.and_eq_true] at hok
  obtain ⟨hisSender, hsigned_true⟩ := hok
  constructor
  · intro hz
    rw [hsigned_eq, hz] at hsigned_true
    simp at hsigned_true
  · exact ⟨vault, hnc, hbytes hisSender⟩

