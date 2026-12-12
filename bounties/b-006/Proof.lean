import ProtectedTransfer

open LeanSVM
open ProtectedTransfer.Verify

private theorem bv_pack8_getElem (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 8) (i : Nat) (hi : i < 8) :
    let lo : BitVec 32 :=
      a0.setWidth 32 ||| (a1.setWidth 32 <<< 8) ||| (a2.setWidth 32 <<< 16) ||| (a3.setWidth 32 <<< 24)
    let hi32 : BitVec 32 :=
      a4.setWidth 32 ||| (a5.setWidth 32 <<< 8) ||| (a6.setWidth 32 <<< 16) ||| (a7.setWidth 32 <<< 24)
    let w : BitVec 64 := lo.setWidth 64 ||| (hi32.setWidth 64 <<< 32)
    w[i] = a0[i] ∧
    w[i + 8] = a1[i] ∧
    w[i + 16] = a2[i] ∧
    w[i + 24] = a3[i] ∧
    w[i + 32] = a4[i] ∧
    w[i + 40] = a5[i] ∧
    w[i + 48] = a6[i] ∧
    w[i + 56] = a7[i] := by
  intro lo hi32 w
  dsimp only [w, lo, hi32]
  have h0 : ¬(i + 8 < 8) := by omega
  have h1 : ¬(i + 16 < 8) := by omega
  have h2 : ¬(i + 24 < 8) := by omega
  have h3 : ¬(i + 32 < 8) := by omega
  have h4 : ¬(i + 40 < 8) := by omega
  have h5 : ¬(i + 48 < 8) := by omega
  have h6 : ¬(i + 56 < 8) := by omega
  have h32_0 : i < 32 := by omega
  have h32_1 : i + 8 < 32 := by omega
  have h32_2 : i + 16 < 32 := by omega
  have h32_3 : i + 24 < 32 := by omega
  have h32_4 : ¬(i + 32 < 32) := by omega
  have h32_5 : ¬(i + 40 < 32) := by omega
  have h32_6 : ¬(i + 48 < 32) := by omega
  have h32_7 : ¬(i + 56 < 32) := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, hi, h32_0,
          show i < 16 by omega, show i < 24 by omega]
  · simp [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, hi, h0, h32_1,
          show i + 8 < 16 by omega, show i + 8 < 24 by omega]
  · simp [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, hi, h1, h32_2,
          show ¬(i + 16 < 16) by omega, show i + 16 < 24 by omega]
  · simp [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, hi, h2, h32_3,
          show ¬(i + 24 < 24) by omega]
  · simp [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, hi, h32_4, h32_0,
          show i < 16 by omega, show i < 24 by omega, show i + 32 - 32 = i by omega]
  · simp [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, hi, h32_5, h32_1,
          show i + 40 - 32 = i + 8 by omega, h0, show i + 8 < 16 by omega, show i + 8 < 24 by omega]
  · simp [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, hi, h32_6, h32_2,
          show i + 48 - 32 = i + 16 by omega, h1, show ¬(i + 16 < 16) by omega, show i + 16 < 24 by omega]
  · simp [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, hi, h32_7, h32_3,
          show i + 56 - 32 = i + 24 by omega, h2, show ¬(i + 24 < 24) by omega]

private theorem readU64_toBitVec (s : SvmState) (p : Ptr) :
    (s.readU64 p).toBitVec =
      (((s.mem p).toBitVec.setWidth 32 ||| ((s.mem (p + 1)).toBitVec.setWidth 32 <<< 8) |||
        ((s.mem (p + 2)).toBitVec.setWidth 32 <<< 16) ||| ((s.mem (p + 3)).toBitVec.setWidth 32 <<< 24)).setWidth 64) |||
      ((((s.mem (p + 4)).toBitVec.setWidth 32 ||| ((s.mem (p + 4 + 1)).toBitVec.setWidth 32 <<< 8) |||
        ((s.mem (p + 4 + 2)).toBitVec.setWidth 32 <<< 16) ||| ((s.mem (p + 4 + 3)).toBitVec.setWidth 32 <<< 24)).setWidth 64) <<< 32) := by
  unfold SvmState.readU64 SvmState.readU32
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
             UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32]
  rfl

private theorem readU64_eq_byte (s : SvmState) (p q : Ptr)
    (h : s.readU64 p = s.readU64 q) :
    ∀ k : UInt64, k < 8 → s.readU8 (p + k) = s.readU8 (q + k) := by
  have h1 : ∀ a b c : UInt64, a + b + c = a + (b + c) := fun a b c => UInt64.add_assoc a b c
  have hbits : ∀ (k : Nat) (hk : k < 8),
      (s.readU64 p).toBitVec = (s.readU64 q).toBitVec →
      s.readU8 (p + UInt64.ofNat k) = s.readU8 (q + UInt64.ofNat k) := by
    intro k hk heq
    rw [readU64_toBitVec s p, readU64_toBitVec s q] at heq
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hp := bv_pack8_getElem
      (s.mem p).toBitVec (s.mem (p + 1)).toBitVec (s.mem (p + 2)).toBitVec (s.mem (p + 3)).toBitVec
      (s.mem (p + 4)).toBitVec (s.mem (p + 4 + 1)).toBitVec (s.mem (p + 4 + 2)).toBitVec (s.mem (p + 4 + 3)).toBitVec i hi
    have hq := bv_pack8_getElem
      (s.mem q).toBitVec (s.mem (q + 1)).toBitVec (s.mem (q + 2)).toBitVec (s.mem (q + 3)).toBitVec
      (s.mem (q + 4)).toBitVec (s.mem (q + 4 + 1)).toBitVec (s.mem (q + 4 + 2)).toBitVec (s.mem (q + 4 + 3)).toBitVec i hi
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have ht := congrArg (fun v : BitVec 64 => v[i]) heq
      rw [hp.1, hq.1] at ht; simpa [SvmState.readU8] using ht
    · have ht := congrArg (fun v : BitVec 64 => v[i + 8]) heq
      rw [hp.2.1, hq.2.1] at ht; simpa [SvmState.readU8] using ht
    · have ht := congrArg (fun v : BitVec 64 => v[i + 16]) heq
      rw [hp.2.2.1, hq.2.2.1] at ht; simpa [SvmState.readU8] using ht
    · have ht := congrArg (fun v : BitVec 64 => v[i + 24]) heq
      rw [hp.2.2.2.1, hq.2.2.2.1] at ht; simpa [SvmState.readU8] using ht
    · have ht := congrArg (fun v : BitVec 64 => v[i + 32]) heq
      rw [hp.2.2.2.2.1, hq.2.2.2.2.1] at ht; simpa [SvmState.readU8] using ht
    · have ht := congrArg (fun v : BitVec 64 => v[i + 40]) heq
      rw [hp.2.2.2.2.2.1, hq.2.2.2.2.2.1, h1, h1] at ht; simpa [SvmState.readU8] using ht
    · have ht := congrArg (fun v : BitVec 64 => v[i + 48]) heq
      rw [hp.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.1, h1, h1] at ht; simpa [SvmState.readU8] using ht
    · have ht := congrArg (fun v : BitVec 64 => v[i + 56]) heq
      rw [hp.2.2.2.2.2.2.2, hq.2.2.2.2.2.2.2, h1, h1] at ht; simpa [SvmState.readU8] using ht
  intro k hk
  have hk' : k.toNat < 8 := by
    have := UInt64.lt_iff_toNat_lt.mp hk
    simpa using this
  have hkn : UInt64.ofNat k.toNat = k := UInt64.ofNat_toNat
  rw [← hkn]
  exact hbits k.toNat hk' (congrArg UInt64.toBitVec h)

private theorem rawLoadU8_ok {p : Ptr} {v : UInt8} {s s1 : SvmState}
    (h : rawLoadU8 p s = .ok v s1) : v = s.readU8 p ∧ s1 = s := by
  unfold rawLoadU8 at h; cases h; exact ⟨rfl, rfl⟩

private theorem rawLoadU64_ok {p : Ptr} {v : UInt64} {s s1 : SvmState}
    (h : rawLoadU64 p s = .ok v s1) : v = s.readU64 p ∧ s1 = s := by
  unfold rawLoadU64 at h; cases h; exact ⟨rfl, rfl⟩

private theorem nextCursor_state {acc : AccountView} {v : Ptr} {s s1 : SvmState}
    (h : AccountView.nextCursor acc s = .ok v s1) : s1 = s := by
  unfold AccountView.nextCursor at h
  obtain ⟨dup, s0, h0, h1⟩ := bind_ok h
  obtain ⟨_, hs0⟩ := rawLoadU8_ok h0; subst hs0
  by_cases hd : (dup == ABI.nonDupMarker) = true
  · simp only [hd, ite_true] at h1
    obtain ⟨dlen, s2, h2, h3⟩ := bind_ok h1
    obtain ⟨_, hs2⟩ := rawLoadU64_ok h2; subst hs2
    exact (pure_ok h3).2
  · simp only [hd] at h1
    exact (pure_ok h1).2

private theorem requireNonDup_state {acc : AccountView} {err : UInt64} {u : Unit} {s s1 : SvmState}
    (h : AccountView.requireNonDup acc err s = .ok u s1) : s1 = s := by
  unfold AccountView.requireNonDup at h
  obtain ⟨_, s0, h0, h1⟩ := bind_ok h
  obtain ⟨_, hs0⟩ := rawLoadU8_ok h0; subst hs0
  exact (require_ok h1).2

private theorem isWritable_state {acc : AccountView} {b : Bool} {s s1 : SvmState}
    (h : AccountView.isWritable acc s = .ok b s1) : s1 = s := by
  unfold AccountView.isWritable at h
  obtain ⟨_, s0, h0, h1⟩ := bind_ok h
  obtain ⟨_, hs0⟩ := rawLoadU8_ok h0; subst hs0
  exact (pure_ok h1).2

private theorem isSigner_ok {acc : AccountView} {b : Bool} {s s1 : SvmState}
    (h : AccountView.isSigner acc s = .ok b s1) :
    b = (s.readU8 (acc + ABI.accIsSignerOffset) != 0) ∧ s1 = s := by
  unfold AccountView.isSigner at h
  obtain ⟨v, s0, h0, h1⟩ := bind_ok h
  obtain ⟨hv, hs0⟩ := rawLoadU8_ok h0; subst hs0; subst hv
  obtain ⟨hb, hs1⟩ := pure_ok h1
  exact ⟨hb.symm, hs1⟩

private theorem pubkeyEq_ok {p1 p2 : Ptr} {b : Bool} {s s1 : SvmState}
    (h : pubkeyEq p1 p2 s = .ok b s1) :
    s1 = s ∧ (b = true →
      s.readU64 p1 = s.readU64 p2 ∧
      s.readU64 (p1 + 8) = s.readU64 (p2 + 8) ∧
      s.readU64 (p1 + 16) = s.readU64 (p2 + 16) ∧
      s.readU64 (p1 + 24) = s.readU64 (p2 + 24)) := by
  unfold pubkeyEq at h
  obtain ⟨a0, t0, ha0, h⟩ := bind_ok h; obtain ⟨ha0v, ht0⟩ := rawLoadU64_ok ha0; rw [ht0] at h; rw [ha0v] at h
  obtain ⟨b0, t1, hb0, h⟩ := bind_ok h; obtain ⟨hb0v, ht1⟩ := rawLoadU64_ok hb0; rw [ht1] at h; rw [hb0v] at h
  by_cases hc0 : (s.readU64 p1 != s.readU64 p2) = true
  · simp only [hc0, ite_true] at h
    obtain ⟨hb, hs1⟩ := pure_ok h
    exact ⟨hs1, fun ht => by rw [← hb] at ht; cases ht⟩
  · simp only [hc0] at h
    have heq0 : s.readU64 p1 = s.readU64 p2 := by simpa using hc0
    obtain ⟨a1, t2, ha1, h⟩ := bind_ok h; obtain ⟨ha1v, ht2⟩ := rawLoadU64_ok ha1; rw [ht2] at h; rw [ha1v] at h
    obtain ⟨b1, t3, hb1, h⟩ := bind_ok h; obtain ⟨hb1v, ht3⟩ := rawLoadU64_ok hb1; rw [ht3] at h; rw [hb1v] at h
    by_cases hc1 : (s.readU64 (p1 + 8) != s.readU64 (p2 + 8)) = true
    · simp only [hc1, ite_true] at h
      obtain ⟨hb, hs1⟩ := pure_ok h
      exact ⟨hs1, fun ht => by rw [← hb] at ht; cases ht⟩
    · simp only [hc1] at h
      have heq1 : s.readU64 (p1 + 8) = s.readU64 (p2 + 8) := by simpa using hc1
      obtain ⟨a2, t4, ha2, h⟩ := bind_ok h; obtain ⟨ha2v, ht4⟩ := rawLoadU64_ok ha2; rw [ht4] at h; rw [ha2v] at h
      obtain ⟨b2, t5, hb2, h⟩ := bind_ok h; obtain ⟨hb2v, ht5⟩ := rawLoadU64_ok hb2; rw [ht5] at h; rw [hb2v] at h
      by_cases hc2 : (s.readU64 (p1 + 16) != s.readU64 (p2 + 16)) = true
      · simp only [hc2, ite_true] at h
        obtain ⟨hb, hs1⟩ := pure_ok h
        exact ⟨hs1, fun ht => by rw [← hb] at ht; cases ht⟩
      · simp only [hc2] at h
        have heq2 : s.readU64 (p1 + 16) = s.readU64 (p2 + 16) := by simpa using hc2
        obtain ⟨a3, t6, ha3, h⟩ := bind_ok h; obtain ⟨ha3v, ht6⟩ := rawLoadU64_ok ha3; rw [ht6] at h; rw [ha3v] at h
        obtain ⟨b3, t7, hb3, h⟩ := bind_ok h; obtain ⟨hb3v, ht7⟩ := rawLoadU64_ok hb3; rw [ht7] at h; rw [hb3v] at h
        obtain ⟨hb, hs1⟩ := pure_ok h
        refine ⟨hs1, fun ht => ?_⟩
        rw [← hb] at ht
        exact ⟨heq0, heq1, heq2, by simpa using ht⟩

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
  obtain ⟨vault, s1, hv, h1⟩ := bind_ok h
  have hs1 : s1 = s := nextCursor_state hv
  rw [hs1] at hv h1
  obtain ⟨_, s2, hnd, h2⟩ := bind_ok h1
  have hs2 : s2 = s := requireNonDup_state hnd
  rw [hs2] at h2
  obtain ⟨_, s3, hcv, h3⟩ := bind_ok h2
  change (do
    AccountView.requireNonDup vault
    SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen vault) == vSize) Err.invalidAccountData
    SolanaM.require ((← AccountView.readDataU64 vault offMagic) == magic) Err.uninitializedAccount) s = .ok () s3 at hcv
  obtain ⟨_, c1, hc1, hcv⟩ := bind_ok hcv; rw [requireNonDup_state hc1] at hcv
  obtain ⟨_, c2, hc2, hcv⟩ := bind_ok hcv; rw [isWritable_state hc2] at hcv
  obtain ⟨_, c3, hc3, hcv⟩ := bind_ok hcv; rw [(require_ok hc3).2] at hcv
  obtain ⟨_, c4, hc4, hcv⟩ := bind_ok hcv; rw [(pubkeyEq_ok hc4).1] at hcv
  obtain ⟨_, c5, hc5, hcv⟩ := bind_ok hcv; rw [(require_ok hc5).2] at hcv
  obtain ⟨_, c6, hc6, hcv⟩ := bind_ok hcv; rw [(rawLoadU64_ok hc6).2] at hcv
  obtain ⟨_, c7, hc7, hcv⟩ := bind_ok hcv; rw [(require_ok hc7).2] at hcv
  obtain ⟨_, c8, hc8, hcv⟩ := bind_ok hcv; rw [(rawLoadU64_ok hc8).2] at hcv
  have hs3 : s3 = s := (require_ok hcv).2
  rw [hs3] at h3
  obtain ⟨_, s4, hw, h4⟩ := bind_ok h3; rw [isWritable_state hw] at h4
  obtain ⟨_, s5, hreqw, h5⟩ := bind_ok h4; rw [(require_ok hreqw).2] at h5
  obtain ⟨isSender, s6, hpk, h6⟩ := bind_ok h5
  obtain ⟨hs6, hpkEq⟩ := pubkeyEq_ok hpk
  rw [hs6] at h6
  obtain ⟨signed, s7, hsig, hsettle⟩ := bind_ok h6
  obtain ⟨hsigEq, hs7⟩ := isSigner_ok hsig
  rw [hs7] at hsettle
  change (do
    let now ← (do
      let buf ← stackAlloc 40
      let rc ← getClock buf
      SolanaM.require (rc == 0) Err.unsupportedSysvar
      loadU64 buf 32)
    let releaseAt ← AccountView.readDataU64 vault offRelAt
    let amount ← AccountView.readDataU64 vault offAmount
    let lam ← AccountView.lamports vault
    let (r, sd) ← payoutStep op (isSender && signed) now releaseAt amount lam
    AccountView.writeDataU64 vault offMagic 0
    AccountView.setLamports vault 0
    (do let bal ← AccountView.lamports sender; let nb ← checkedAdd64 bal r; AccountView.setLamports sender nb)
    (do let bal ← AccountView.lamports sender; let nb ← checkedAdd64 bal sd; AccountView.setLamports sender nb)) s = .ok () s' at hsettle
  obtain ⟨now, t1, _, hsettle⟩ := bind_ok hsettle
  obtain ⟨rel, t2, _, hsettle⟩ := bind_ok hsettle
  obtain ⟨amt, t3, _, hsettle⟩ := bind_ok hsettle
  obtain ⟨lam, t4, _, hsettle⟩ := bind_ok hsettle
  obtain ⟨⟨r, sd⟩, t5, hpayout, _⟩ := bind_ok hsettle
  have hok : (isSender && signed) = true := by
    obtain ⟨_, _, hc | hr | hq⟩ := payoutStep_ok hpayout
    · exact hc.2.1
    · rcases hop with rfl | rfl
      · exact absurd rfl hr.1
      · exact absurd hr.2.1 (by decide)
    · exact hq.2.2.2.1
  have hisSender : isSender = true := (Bool.and_eq_true _ _).mp hok |>.1
  have hsigned : signed = true := (Bool.and_eq_true _ _).mp hok |>.2
  refine ⟨?_, vault, hv, ?_⟩
  · rw [hsigned] at hsigEq
    simpa using hsigEq.symm
  · obtain ⟨h0, h1, h2, h3⟩ := hpkEq hisSender
    intro k hk
    have hkn : k.toNat < 32 := by
      have := UInt64.lt_iff_toNat_lt.mp hk; simpa using this
    have shift_eq : ∀ (off : UInt64) (ho : off.toNat ≤ k.toNat) (hd : k.toNat - off.toNat < 8),
        s.readU64 (AccountView.dataPtr vault + offSender + off) = s.readU64 (AccountView.keyPtr sender + off) →
        s.readU8 (AccountView.dataPtr vault + offSender + k) = s.readU8 (AccountView.keyPtr sender + k) := by
      intro off ho hd hword
      have hle : off ≤ k := UInt64.le_iff_toNat_le.mpr ho
      have hsub : k - off < 8 := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le k off hle]
        simpa using hd
      have hadd : ∀ p : Ptr, p + off + (k - off) = p + k := fun p => by
        rw [UInt64.add_assoc]; congr 1
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, UInt64.toNat_sub_of_le k off hle]
        have := k.toNat_lt_size
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      simpa [hadd] using readU64_eq_byte s _ _ hword (k - off) hsub
    by_cases hk8 : k.toNat < 8
    · exact readU64_eq_byte s _ _ h0 k (UInt64.lt_iff_toNat_lt.mpr (by simpa using hk8))
    · by_cases hk16 : k.toNat < 16
      · exact shift_eq 8 (by change 8 ≤ k.toNat; omega) (by change k.toNat - 8 < 8; omega) h1
      · by_cases hk24 : k.toNat < 24
        · exact shift_eq 16 (by change 16 ≤ k.toNat; omega) (by change k.toNat - 16 < 8; omega) h2
        · exact shift_eq 24 (by change 24 ≤ k.toNat; omega) (by change k.toNat - 24 < 8; omega) h3
