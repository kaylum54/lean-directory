import ProtectedTransfer

open LeanSVM

theorem b006_rawLoadU8_ok {p : Ptr} {s s' : SvmState} {b : UInt8}
    (h : rawLoadU8 p s = .ok b s') : b = s.readU8 p ∧ s' = s := by
  unfold rawLoadU8 at h
  cases h
  exact ⟨rfl, rfl⟩

theorem b006_rawLoadU64_ok {p : Ptr} {s s' : SvmState} {b : UInt64}
    (h : rawLoadU64 p s = .ok b s') : b = s.readU64 p ∧ s' = s := by
  unfold rawLoadU64 at h
  cases h
  exact ⟨rfl, rfl⟩

theorem b006_isSigner_ok {acc : Ptr} {s s' : SvmState} {b : Bool}
    (h : AccountView.isSigner acc s = .ok b s') :
    b = (s.readU8 (acc + ABI.accIsSignerOffset) != 0) ∧ s' = s := by
  unfold AccountView.isSigner at h
  obtain ⟨x, s1, h1, h2⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨hx, rfl⟩ := b006_rawLoadU8_ok h1
  obtain ⟨hb, rfl⟩ := ProtectedTransfer.Verify.pure_ok h2
  exact ⟨by rw [← hb, hx], rfl⟩

theorem b006_isWritable_ok {acc : Ptr} {s s' : SvmState} {b : Bool}
    (h : AccountView.isWritable acc s = .ok b s') : s' = s := by
  unfold AccountView.isWritable at h
  obtain ⟨x, s1, h1, h2⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨-, rfl⟩ := b006_rawLoadU8_ok h1
  obtain ⟨-, rfl⟩ := ProtectedTransfer.Verify.pure_ok h2
  rfl

theorem b006_or_bytes (a b c d : Nat) (ha : a < 256) (hb : b < 256)
    (hc : c < 256) :
    (a ||| b <<< 8 ||| c <<< 16 ||| d <<< 24) =
      a + 256 * b + 65536 * c + 16777216 * d := by
  have h1 : (a ||| b <<< 8) = a + 256 * b := by
    have h := Nat.two_pow_add_eq_or_of_lt (i := 8) ha b
    have hs : b <<< 8 = 2^8 * b := by simp [Nat.shiftLeft_eq, Nat.mul_comm]
    rw [Nat.or_comm a (b <<< 8), hs, ← h]
    omega
  have hlt : a ||| b <<< 8 < 65536 := by rw [h1]; omega
  have h2 : (a ||| b <<< 8 ||| c <<< 16) = a + 256 * b + 65536 * c := by
    have h := Nat.two_pow_add_eq_or_of_lt (i := 16) hlt c
    have hs : c <<< 16 = 2^16 * c := by simp [Nat.shiftLeft_eq, Nat.mul_comm]
    rw [Nat.or_comm (a ||| b <<< 8) (c <<< 16), hs, ← h, h1]
    omega
  have hlt2 : a ||| b <<< 8 ||| c <<< 16 < 16777216 := by rw [h2]; omega
  have h := Nat.two_pow_add_eq_or_of_lt (i := 24) hlt2 d
  have hs : d <<< 24 = 2^24 * d := by simp [Nat.shiftLeft_eq, Nat.mul_comm]
  rw [Nat.or_comm (a ||| b <<< 8 ||| c <<< 16) (d <<< 24), hs, ← h, h2]
  omega

theorem b006_mod_shift (a n : Nat) (ha : a < 256) (hn : n ≤ 24) :
    (a <<< n) % 2 ^ 32 = a <<< n := by
  apply Nat.mod_eq_of_lt
  have h2 : 2 ^ n ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) hn
  simp only [Nat.shiftLeft_eq]
  have h3 : a * 2 ^ n ≤ 255 * 2 ^ 24 := Nat.mul_le_mul (by omega) h2
  omega

theorem b006_u8_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  cases a with | ofBitVec a => cases b with | ofBitVec b =>
    have h' : a = b := BitVec.eq_of_toNat_eq h
    subst h'
    rfl

theorem b006_word_bytes_pure (x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 : UInt8)
    (hw : ((x0.toUInt32 ||| x1.toUInt32 <<< 8 ||| x2.toUInt32 <<< 16 |||
              x3.toUInt32 <<< 24).toUInt64 |||
          ((x4.toUInt32 ||| x5.toUInt32 <<< 8 ||| x6.toUInt32 <<< 16 |||
              x7.toUInt32 <<< 24).toUInt64 <<< 32)) =
        ((y0.toUInt32 ||| y1.toUInt32 <<< 8 ||| y2.toUInt32 <<< 16 |||
              y3.toUInt32 <<< 24).toUInt64 |||
          ((y4.toUInt32 ||| y5.toUInt32 <<< 8 ||| y6.toUInt32 <<< 16 |||
              y7.toUInt32 <<< 24).toUInt64 <<< 32))) :
    x0 = y0 ∧ x1 = y1 ∧ x2 = y2 ∧ x3 = y3 ∧ x4 = y4 ∧ x5 = y5 ∧ x6 = y6 ∧ x7 = y7 := by
  have h := congrArg UInt64.toNat hw
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_or,
    UInt32.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt8.toNat_toUInt32,
    show UInt32.toNat 8 = 8 from rfl, show UInt32.toNat 16 = 16 from rfl,
    show UInt32.toNat 24 = 24 from rfl, show UInt64.toNat 32 = 32 from rfl] at h
  simp only [show (8 % 32) = 8 from rfl, show (16 % 32) = 16 from rfl,
    show (24 % 32) = 24 from rfl, show (32 % 64) = 32 from rfl] at h
  have hx0 : x0.toNat < 256 := x0.toNat_lt
  have hx1 : x1.toNat < 256 := x1.toNat_lt
  have hx2 : x2.toNat < 256 := x2.toNat_lt
  have hx3 : x3.toNat < 256 := x3.toNat_lt
  have hx4 : x4.toNat < 256 := x4.toNat_lt
  have hx5 : x5.toNat < 256 := x5.toNat_lt
  have hx6 : x6.toNat < 256 := x6.toNat_lt
  have hx7 : x7.toNat < 256 := x7.toNat_lt
  have hy0 : y0.toNat < 256 := y0.toNat_lt
  have hy1 : y1.toNat < 256 := y1.toNat_lt
  have hy2 : y2.toNat < 256 := y2.toNat_lt
  have hy3 : y3.toNat < 256 := y3.toNat_lt
  have hy4 : y4.toNat < 256 := y4.toNat_lt
  have hy5 : y5.toNat < 256 := y5.toNat_lt
  have hy6 : y6.toNat < 256 := y6.toNat_lt
  have hy7 : y7.toNat < 256 := y7.toNat_lt
  simp only [b006_mod_shift _ 8 hx1 (by decide), b006_mod_shift _ 16 hx2 (by decide),
    b006_mod_shift _ 24 hx3 (by decide), b006_mod_shift _ 8 hx5 (by decide),
    b006_mod_shift _ 16 hx6 (by decide), b006_mod_shift _ 24 hx7 (by decide),
    b006_mod_shift _ 8 hy1 (by decide), b006_mod_shift _ 16 hy2 (by decide),
    b006_mod_shift _ 24 hy3 (by decide), b006_mod_shift _ 8 hy5 (by decide),
    b006_mod_shift _ 16 hy6 (by decide), b006_mod_shift _ 24 hy7 (by decide)] at h
  rw [b006_or_bytes _ _ _ _ x0.toNat_lt x1.toNat_lt x2.toNat_lt,
    b006_or_bytes _ _ _ _ x4.toNat_lt x5.toNat_lt x6.toNat_lt,
    b006_or_bytes _ _ _ _ y0.toNat_lt y1.toNat_lt y2.toNat_lt,
    b006_or_bytes _ _ _ _ y4.toNat_lt y5.toNat_lt y6.toNat_lt] at h
  have hmodx : ((x4.toNat + 256 * x5.toNat + 65536 * x6.toNat +
        16777216 * x7.toNat) <<< 32) % 2 ^ 64 =
      (x4.toNat + 256 * x5.toNat + 65536 * x6.toNat +
        16777216 * x7.toNat) <<< 32 := by
    apply Nat.mod_eq_of_lt
    simp only [Nat.shiftLeft_eq]
    omega
  have hmody : ((y4.toNat + 256 * y5.toNat + 65536 * y6.toNat +
        16777216 * y7.toNat) <<< 32) % 2 ^ 64 =
      (y4.toNat + 256 * y5.toNat + 65536 * y6.toNat +
        16777216 * y7.toNat) <<< 32 := by
    apply Nat.mod_eq_of_lt
    simp only [Nat.shiftLeft_eq]
    omega
  rw [hmodx, hmody] at h
  have hlox : x0.toNat + 256 * x1.toNat + 65536 * x2.toNat +
      16777216 * x3.toNat < 2 ^ 32 := by omega
  have hloy : y0.toNat + 256 * y1.toNat + 65536 * y2.toNat +
      16777216 * y3.toNat < 2 ^ 32 := by omega
  have horx := Nat.two_pow_add_eq_or_of_lt (i := 32) hlox
    (x4.toNat + 256 * x5.toNat + 65536 * x6.toNat + 16777216 * x7.toNat)
  have hory := Nat.two_pow_add_eq_or_of_lt (i := 32) hloy
    (y4.toNat + 256 * y5.toNat + 65536 * y6.toNat + 16777216 * y7.toNat)
  have hsx : (x4.toNat + 256 * x5.toNat + 65536 * x6.toNat +
        16777216 * x7.toNat) <<< 32 =
      2 ^ 32 * (x4.toNat + 256 * x5.toNat + 65536 * x6.toNat +
        16777216 * x7.toNat) := by
    simp [Nat.shiftLeft_eq, Nat.mul_comm]
  have hsy : (y4.toNat + 256 * y5.toNat + 65536 * y6.toNat +
        16777216 * y7.toNat) <<< 32 =
      2 ^ 32 * (y4.toNat + 256 * y5.toNat + 65536 * y6.toNat +
        16777216 * y7.toNat) := by
    simp [Nat.shiftLeft_eq, Nat.mul_comm]
  rw [Nat.or_comm _ ((x4.toNat + 256 * x5.toNat + 65536 * x6.toNat +
      16777216 * x7.toNat) <<< 32), hsx, ← horx,
    Nat.or_comm _ ((y4.toNat + 256 * y5.toNat + 65536 * y6.toNat +
      16777216 * y7.toNat) <<< 32), hsy, ← hory] at h
  refine ⟨b006_u8_eq ?_, b006_u8_eq ?_, b006_u8_eq ?_, b006_u8_eq ?_,
    b006_u8_eq ?_, b006_u8_eq ?_, b006_u8_eq ?_, b006_u8_eq ?_⟩ <;> omega

theorem b006_word_byte {s : SvmState} {a b k : UInt64} (hk : k < 8)
    (hw : s.readU64 a = s.readU64 b) : s.mem (a + k) = s.mem (b + k) := by
  have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
    grind
  unfold SvmState.readU64 SvmState.readU32 at hw
  have e0 : ∀ x : UInt64, x + 0 = x := fun x => by grind
  have e5 : ∀ x : UInt64, x + 4 + 1 = x + 5 := fun x => by grind
  have e6 : ∀ x : UInt64, x + 4 + 2 = x + 6 := fun x => by grind
  have e7 : ∀ x : UInt64, x + 4 + 3 = x + 7 := fun x => by grind
  simp only [e0, e5, e6, e7] at hw
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := b006_word_bytes_pure _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
  rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [e0, e0]; exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

theorem b006_pubkeyEq_ok {p1 p2 : Ptr} {s s' : SvmState} {b : Bool}
    (h : pubkeyEq p1 p2 s = .ok b s') :
    s' = s ∧ (b = true → ∀ k : UInt64, k < 32 → s.readU8 (p1 + k) = s.readU8 (p2 + k)) := by
  simp only [pubkeyEq, rawLoadU64, Bind.bind, SolanaM.bind] at h
  by_cases h0 : s.readU64 p1 = s.readU64 p2
  · have h0b : (s.readU64 p1 != s.readU64 p2) = false := by simp [h0]
    simp only [h0b, Bool.false_eq_true, ↓reduceIte] at h
    simp only [rawLoadU64, Bind.bind, SolanaM.bind] at h
    by_cases h1e : s.readU64 (p1 + 8) = s.readU64 (p2 + 8)
    · have h1b : (s.readU64 (p1 + 8) != s.readU64 (p2 + 8)) = false := by simp [h1e]
      simp only [h1b, Bool.false_eq_true, ↓reduceIte] at h
      simp only [rawLoadU64, Bind.bind, SolanaM.bind] at h
      by_cases h2e : s.readU64 (p1 + 16) = s.readU64 (p2 + 16)
      · have h2b : (s.readU64 (p1 + 16) != s.readU64 (p2 + 16)) = false := by simp [h2e]
        simp only [h2b, Bool.false_eq_true, ↓reduceIte] at h
        simp only [rawLoadU64, Bind.bind, SolanaM.bind, SolanaM.pure] at h
        cases h
        refine ⟨rfl, fun hbtrue k hk => ?_⟩
        have h3e : s.readU64 (p1 + 24) = s.readU64 (p2 + 24) := by
          have hb : (s.readU64 (p1 + 24) == s.readU64 (p2 + 24)) = true := hbtrue
          exact beq_iff_eq.mp hb
        have hq : k / 8 = 0 ∨ k / 8 = 1 ∨ k / 8 = 2 ∨ k / 8 = 3 := by grind
        have hr : k % 8 < 8 := by grind
        show s.mem (p1 + k) = s.mem (p2 + k)
        rcases hq with hq | hq | hq | hq
        · have e1 : p1 + k = p1 + k % 8 := by grind
          have e2 : p2 + k = p2 + k % 8 := by grind
          rw [e1, e2]
          exact b006_word_byte hr h0
        · have e1 : p1 + k = (p1 + 8) + k % 8 := by grind
          have e2 : p2 + k = (p2 + 8) + k % 8 := by grind
          rw [e1, e2]
          exact b006_word_byte hr h1e
        · have e1 : p1 + k = (p1 + 16) + k % 8 := by grind
          have e2 : p2 + k = (p2 + 16) + k % 8 := by grind
          rw [e1, e2]
          exact b006_word_byte hr h2e
        · have e1 : p1 + k = (p1 + 24) + k % 8 := by grind
          have e2 : p2 + k = (p2 + 24) + k % 8 := by grind
          rw [e1, e2]
          exact b006_word_byte hr h3e
      · have h2b : (s.readU64 (p1 + 16) != s.readU64 (p2 + 16)) = true := by simp [h2e]
        simp only [h2b, ↓reduceIte, SolanaM.pure] at h
        cases h
        exact ⟨rfl, fun hbtrue => by cases hbtrue⟩
    · have h1b : (s.readU64 (p1 + 8) != s.readU64 (p2 + 8)) = true := by simp [h1e]
      simp only [h1b, ↓reduceIte, SolanaM.pure] at h
      cases h
      exact ⟨rfl, fun hbtrue => by cases hbtrue⟩
  · have h0b : (s.readU64 p1 != s.readU64 p2) = true := by simp [h0]
    simp only [h0b, ↓reduceIte, SolanaM.pure] at h
    cases h
    exact ⟨rfl, fun hbtrue => by cases hbtrue⟩

set_option maxHeartbeats 2000000 in
open LeanSVM in
theorem ProtectedTransfer.cancel_ok_only_if_stored_sender_signed (sender progId : Ptr)
    (op : UInt8) (s s' : SvmState) (hop : op = opCancel ∨ op = opReclaim)
    (h : cancel sender progId op s = .ok () s') :
    s.readU8 (sender + ABI.accIsSignerOffset) ≠ 0 ∧
    ∃ vault : Ptr, AccountView.nextCursor sender s = .ok vault s ∧
      ∀ k : UInt64, k < 32 →
        s.readU8 (AccountView.dataPtr vault + offSender + k) =
          s.readU8 (AccountView.keyPtr sender + k) := by
  unfold ProtectedTransfer.cancel at h
  obtain ⟨vault, s1, hnext, h⟩ :=
    ProtectedTransfer.Verify.bind_ok (m := AccountView.nextCursor sender) h
  have hs1 : s1 = s := by
    rw [AccountView.nextCursor_exact] at hnext
    cases hnext
    rfl
  rw [hs1] at h hnext
  obtain ⟨u, s2, hnd, h⟩ :=
    ProtectedTransfer.Verify.bind_ok (m := AccountView.requireNonDup sender) h
  obtain ⟨-, hs2⟩ := (AccountView.requireNonDup_ok_iff sender _ s s2).mp hnd
  rw [hs2] at h
  obtain ⟨u, s3, hcv, h⟩ := ProtectedTransfer.Verify.bind_ok h
  have hcv' : (do
      AccountView.requireNonDup vault
      SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
      SolanaM.require ((← AccountView.dataLen vault) == ProtectedTransfer.vSize)
        Err.invalidAccountData
      SolanaM.require
        ((← AccountView.readDataU64 vault ProtectedTransfer.offMagic) ==
          ProtectedTransfer.magic)
        Err.uninitializedAccount) s = .ok u s3 := hcv
  obtain ⟨u, t1, hc1, hcv'⟩ :=
    ProtectedTransfer.Verify.bind_ok (m := AccountView.requireNonDup vault) hcv'
  obtain ⟨-, ht1⟩ := (AccountView.requireNonDup_ok_iff vault _ s t1).mp hc1
  rw [ht1] at hcv'
  obtain ⟨w, t2, hc2a, hcv'⟩ :=
    ProtectedTransfer.Verify.bind_ok (m := AccountView.isWritable vault) hcv'
  have ht2 := b006_isWritable_ok hc2a
  rw [ht2] at hcv'
  obtain ⟨u, t3, hc2b, hcv'⟩ := ProtectedTransfer.Verify.bind_ok
    (m := SolanaM.require w Err.invalidAccountData) hcv'
  obtain ⟨-, ht3⟩ := ProtectedTransfer.Verify.require_ok hc2b
  rw [ht3] at hcv'
  obtain ⟨w, t4, hc3a, hcv'⟩ := ProtectedTransfer.Verify.bind_ok
    (m := pubkeyEq (AccountView.ownerPtr vault) progId) hcv'
  obtain ⟨ht4, -⟩ := b006_pubkeyEq_ok hc3a
  rw [ht4] at hcv'
  obtain ⟨u, t5, hc3b, hcv'⟩ := ProtectedTransfer.Verify.bind_ok
    (m := SolanaM.require w Err.illegalOwner) hcv'
  obtain ⟨-, ht5⟩ := ProtectedTransfer.Verify.require_ok hc3b
  rw [ht5] at hcv'
  obtain ⟨w, t6, hc4a, hcv'⟩ :=
    ProtectedTransfer.Verify.bind_ok (m := AccountView.dataLen vault) hcv'
  unfold AccountView.dataLen at hc4a
  obtain ⟨-, ht6⟩ := b006_rawLoadU64_ok hc4a
  rw [ht6] at hcv'
  obtain ⟨u, t7, hc4b, hcv'⟩ := ProtectedTransfer.Verify.bind_ok
    (m := SolanaM.require (w == ProtectedTransfer.vSize)
      Err.invalidAccountData) hcv'
  obtain ⟨-, ht7⟩ := ProtectedTransfer.Verify.require_ok hc4b
  rw [ht7] at hcv'
  obtain ⟨w, t8, hc5a, hc5b⟩ := ProtectedTransfer.Verify.bind_ok
    (m := AccountView.readDataU64 vault ProtectedTransfer.offMagic) hcv'
  unfold AccountView.readDataU64 at hc5a
  obtain ⟨-, ht8⟩ := b006_rawLoadU64_ok hc5a
  rw [ht8] at hc5b
  obtain ⟨-, hs3⟩ := ProtectedTransfer.Verify.require_ok hc5b
  rw [hs3] at h
  obtain ⟨w, t9, hwa, h⟩ :=
    ProtectedTransfer.Verify.bind_ok (m := AccountView.isWritable sender) h
  have ht9 := b006_isWritable_ok hwa
  rw [ht9] at h
  obtain ⟨u, s4, hwb, h⟩ := ProtectedTransfer.Verify.bind_ok
    (m := SolanaM.require w Err.invalidAccountData) h
  obtain ⟨-, hs4⟩ := ProtectedTransfer.Verify.require_ok hwb
  rw [hs4] at h
  obtain ⟨isSender, s5, hpk, h⟩ := ProtectedTransfer.Verify.bind_ok
    (m := pubkeyEq (AccountView.dataPtr vault + ProtectedTransfer.offSender)
      (AccountView.keyPtr sender)) h
  obtain ⟨hs5, hbytes⟩ := b006_pubkeyEq_ok hpk
  rw [hs5] at h
  obtain ⟨signed, s6, hsign, h⟩ :=
    ProtectedTransfer.Verify.bind_ok (m := AccountView.isSigner sender) h
  obtain ⟨hsigned, hs6⟩ := b006_isSigner_ok hsign
  rw [hs6] at h
  have hsettle : (do
      let now ← (do
        let buf ← stackAlloc 40
        let rc ← getClock buf
        SolanaM.require (rc == 0) Err.unsupportedSysvar
        loadU64 buf 32)
      let releaseAt ← AccountView.readDataU64 vault ProtectedTransfer.offRelAt
      let amount ← AccountView.readDataU64 vault ProtectedTransfer.offAmount
      let lam ← AccountView.lamports vault
      let (r, sd) ← ProtectedTransfer.payoutStep op (isSender && signed)
        now releaseAt amount lam
      AccountView.writeDataU64 vault ProtectedTransfer.offMagic 0
      AccountView.setLamports vault 0
      (do
        let bal ← AccountView.lamports sender
        let nb ← checkedAdd64 bal r
        AccountView.setLamports sender nb)
      (do
        let bal ← AccountView.lamports sender
        let nb ← checkedAdd64 bal sd
        AccountView.setLamports sender nb)) s = .ok () s' := h
  obtain ⟨now, t10, -, hsettle⟩ := ProtectedTransfer.Verify.bind_ok
    (m := do
      let buf ← stackAlloc 40
      let rc ← getClock buf
      SolanaM.require (rc == 0) Err.unsupportedSysvar
      loadU64 buf 32) hsettle
  obtain ⟨releaseAt, t11, -, hsettle⟩ := ProtectedTransfer.Verify.bind_ok
    (m := AccountView.readDataU64 vault ProtectedTransfer.offRelAt) hsettle
  obtain ⟨amount, t12, -, hsettle⟩ := ProtectedTransfer.Verify.bind_ok
    (m := AccountView.readDataU64 vault ProtectedTransfer.offAmount) hsettle
  obtain ⟨lam, t13, -, hsettle⟩ := ProtectedTransfer.Verify.bind_ok
    (m := AccountView.lamports vault) hsettle
  obtain ⟨⟨r, sd⟩, t14, hpayout, -⟩ := ProtectedTransfer.Verify.bind_ok
    (m := ProtectedTransfer.payoutStep op (isSender && signed)
      now releaseAt amount lam) hsettle
  obtain ⟨-, -, hcase | hcase | hcase⟩ :=
    ProtectedTransfer.Verify.payoutStep_ok hpayout
  · have hok : (isSender && signed) = true := hcase.2.1
    have hboth : isSender = true ∧ signed = true := by
      simpa using hok
    refine ⟨?_, vault, hnext, fun k hk => hbytes hboth.1 k hk⟩
    rw [hboth.2] at hsigned
    have hne : (s.readU8 (sender + ABI.accIsSignerOffset) != 0) = true := hsigned.symm
    simp at hne
    exact hne
  · rcases hop with hop | hop
    · exact absurd hop hcase.1
    · rw [hop] at hcase
      exact absurd hcase.2.1 (by decide)
  · have hok : (isSender && signed) = true := hcase.2.2.2.1
    have hboth : isSender = true ∧ signed = true := by
      simpa using hok
    refine ⟨?_, vault, hnext, fun k hk => hbytes hboth.1 k hk⟩
    rw [hboth.2] at hsigned
    have hne : (s.readU8 (sender + ABI.accIsSignerOffset) != 0) = true := hsigned.symm
    simp at hne
    exact hne
