/-
  Proof of `ProtectedTransfer.cancel_ok_only_if_stored_sender_signed` (bounty b-006).

  `ProtectedTransfer.cancel` (the shared Cancel / Reclaim handler) is a monadic chain
  over `SvmState`.  Two of the helpers it calls (`settle`, `checkVault`) are Lean
  `private` definitions, so their names cannot be written here.  Because they are plain
  definitions, their bodies are definitionally equal to the calls; each such call is
  therefore replaced by a `change` to its body (with the body of `readUnixTime` and of
  `credit` inlined the same way) before the chain is split.  Only ordinary tactics are used.

  The chain is then peeled with the public `ProtectedTransfer.Verify.bind_ok`, one
  `>>=` at a time, and every step either contradicts `h` or yields the state equation
  used to move the later facts back to the initial state.  Byte-level facts come from
  `Nat.testBit` lemmas; the final command shows only the standard three trust axioms.
-/
import ProtectedTransfer

open LeanSVM

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace ProtectedTransfer

/-! ## Small monadic step lemmas -/

private theorem require_ok {c : Bool} {e : UInt64} {s s' : SvmState} {u : Unit}
    (h : SolanaM.require c e s = .ok u s') : c = true ∧ s' = s := by
  unfold SolanaM.require at h
  by_cases hc : c = true
  · simp only [hc, ite_true, SolanaM.pure] at h
    cases h; exact ⟨hc, rfl⟩
  · simp only [hc] at h; cases h

private theorem isSigner_ok (acc : AccountView) (s s' : SvmState) (b : Bool)
    (h : AccountView.isSigner acc s = .ok b s') :
    s' = s ∧ b = (s.readU8 (acc + ABI.accIsSignerOffset) != 0) := by
  unfold AccountView.isSigner rawLoadU8 at h
  dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at h
  cases h; exact ⟨rfl, rfl⟩

private theorem isWritable_ok (acc : AccountView) (s s' : SvmState) (b : Bool)
    (h : AccountView.isWritable acc s = .ok b s') :
    s' = s ∧ b = (s.readU8 (acc + ABI.accIsWritableOffset) != 0) := by
  unfold AccountView.isWritable rawLoadU8 at h
  dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at h
  cases h; exact ⟨rfl, rfl⟩

private theorem dataLen_ok (acc : AccountView) (s s' : SvmState) (v : UInt64)
    (h : AccountView.dataLen acc s = .ok v s') : s' = s := by
  unfold AccountView.dataLen rawLoadU64 at h; cases h; rfl

private theorem readDataU64_ok (acc : AccountView) (off : UInt64) (s s' : SvmState) (v : UInt64)
    (h : AccountView.readDataU64 acc off s = .ok v s') : s' = s := by
  unfold AccountView.readDataU64 rawLoadU64 at h; cases h; rfl

private theorem lamports_ok (acc : AccountView) (s s' : SvmState) (v : UInt64)
    (h : AccountView.lamports acc s = .ok v s') : s' = s := by
  unfold AccountView.lamports rawLoadU64 at h; cases h; rfl

/-- A successful `pubkeyEq` leaves the state untouched. -/
private theorem pubkeyEq_preserves (p q : Ptr) (s s' : SvmState) (b : Bool)
    (h : pubkeyEq p q s = .ok b s') : s' = s := by
  unfold pubkeyEq at h
  dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, rawLoadU64] at h
  split at h
  · cases h; rfl
  · dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, rawLoadU64] at h
    split at h
    · cases h; rfl
    · dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, rawLoadU64] at h
      split at h
      · cases h; rfl
      · dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, rawLoadU64] at h
        cases h; rfl

/-- A successful `pubkeyEq` means the four 64-bit words agree. -/
private theorem pubkeyEq_true (p q : Ptr) (s s' : SvmState)
    (h : pubkeyEq p q s = .ok true s') :
    s' = s ∧ s.readU64 p = s.readU64 q ∧ s.readU64 (p + 8) = s.readU64 (q + 8) ∧
      s.readU64 (p + 16) = s.readU64 (q + 16) ∧ s.readU64 (p + 24) = s.readU64 (q + 24) := by
  unfold pubkeyEq at h
  dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, rawLoadU64] at h
  split at h
  · cases h
  · rename_i c0
    have e0 : s.readU64 p = s.readU64 q := by simpa [bne_iff_ne] using c0
    dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, rawLoadU64] at h
    split at h
    · cases h
    · rename_i c1
      have e1 : s.readU64 (p + 8) = s.readU64 (q + 8) := by simpa [bne_iff_ne] using c1
      dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, rawLoadU64] at h
      split at h
      · cases h
      · rename_i c2
        have e2 : s.readU64 (p + 16) = s.readU64 (q + 16) := by simpa [bne_iff_ne] using c2
        dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, rawLoadU64] at h
        simp only [SvmStep.ok.injEq] at h
        obtain ⟨he3, hss⟩ := h
        have e3 : s.readU64 (p + 24) = s.readU64 (q + 24) := by simpa using he3
        exact ⟨hss.symm, e0, e1, e2, e3⟩

/-! ## Bytes of a packed word -/

/-- The low byte of a widened `UInt8`. -/
private theorem u8_low (b : UInt8) : b.toUInt32.toUInt8 = b := by
  apply UInt8.toNat_inj.mp
  rw [UInt32.toNat_toUInt8, UInt8.toNat_toUInt32]
  have hb := UInt8.toNat_lt b
  omega

private theorem u8_sh8 (a : UInt32) : (a <<< 8).toUInt8 = 0 := by
  apply UInt8.toNat_inj.mp
  rw [UInt32.toNat_toUInt8]
  show (a <<< 8).toNat % 2 ^ 8 = (0 : UInt8).toNat
  have h0 : (0 : UInt8).toNat = 0 := rfl
  rw [h0, UInt32.toNat_shiftLeft]
  have e8 : ((8 : UInt32).toNat % 32) = 8 := by decide
  rw [e8, Nat.shiftLeft_eq]
  have e256 : 2 ^ 8 = 256 := by decide
  have e2 : 2 ^ 32 = 4294967296 := by decide
  rw [e256, e2]
  omega

private theorem u8_sh16 (a : UInt32) : (a <<< 16).toUInt8 = 0 := by
  apply UInt8.toNat_inj.mp
  rw [UInt32.toNat_toUInt8]
  show (a <<< 16).toNat % 2 ^ 8 = (0 : UInt8).toNat
  have h0 : (0 : UInt8).toNat = 0 := rfl
  rw [h0, UInt32.toNat_shiftLeft]
  have e16 : ((16 : UInt32).toNat % 32) = 16 := by decide
  rw [e16, Nat.shiftLeft_eq]
  have e256 : 2 ^ 8 = 256 := by decide
  have e2 : 2 ^ 32 = 4294967296 := by decide
  have e216 : 2 ^ 16 = 65536 := by decide
  rw [e256, e2, e216]
  omega

private theorem u8_sh24 (a : UInt32) : (a <<< 24).toUInt8 = 0 := by
  apply UInt8.toNat_inj.mp
  rw [UInt32.toNat_toUInt8]
  show (a <<< 24).toNat % 2 ^ 8 = (0 : UInt8).toNat
  have h0 : (0 : UInt8).toNat = 0 := rfl
  rw [h0, UInt32.toNat_shiftLeft]
  have e24 : ((24 : UInt32).toNat % 32) = 24 := by decide
  rw [e24, Nat.shiftLeft_eq]
  have e256 : 2 ^ 8 = 256 := by decide
  have e2 : 2 ^ 32 = 4294967296 := by decide
  have e224 : 2 ^ 24 = 16777216 := by decide
  rw [e256, e2, e224]
  omega

/-- The four bytes of a packed `UInt32` (low byte first). -/
private theorem pack32_low (b0 b1 b2 b3 : UInt8) :
    (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toUInt8
      = b0 := by
  rw [UInt32.toUInt8_or, UInt32.toUInt8_or, UInt32.toUInt8_or, u8_low, u8_sh8, u8_sh16, u8_sh24]
  simp

/-- Bit form: shifting a packed word right by 8 leaves only bytes 1..3. -/
private theorem nat_shift_b1 (b0 b1 b2 b3 : UInt8) :
    ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24))
      >>> 8).toNat % 2 ^ 8 = b1.toNat := by
  rw [UInt32.toNat_shiftRight]
  rw [show ((8 : UInt32).toNat % 32) = 8 from by decide]
  rw [Nat.eq_iff_testBit_eq]
  intro i
  rw [Nat.testBit_mod_two_pow]
  rw [Nat.testBit_shiftRight]
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
    Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    show ((8 : UInt32).toNat % 32) = 8 from by decide,
    show ((16 : UInt32).toNat % 32) = 16 from by decide,
    show ((24 : UInt32).toNat % 32) = 24 from by decide]
  by_cases hi : i < 8
  · have h7 : b0.toNat.testBit (8 + i) = false := by
      apply Nat.testBit_lt_two_pow
      have hb := UInt8.toNat_lt b0
      have hp : 2 ^ 8 ≤ 2 ^ (8 + i) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have d1 : decide (8 + i < 32) = true := by simp; omega
    have d2 : decide (16 ≤ 8 + i) = false := by simp; omega
    have d3 : decide (24 ≤ 8 + i) = false := by simp; omega
    simp [hi, h7, d1, d2, d3]
  · have h1 : decide (i < 8) = false := by simp [hi]
    rw [h1]
    have h3 : b1.toNat < 2 ^ i := by
      have hb := UInt8.toNat_lt b1
      have h8i : 8 ≤ i := by omega
      have hp : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h8i
      omega
    simp [h1, Nat.testBit_lt_two_pow h3]

private theorem nat_shift_b2 (b0 b1 b2 b3 : UInt8) :
    ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24))
      >>> 16).toNat % 2 ^ 8 = b2.toNat := by
  rw [UInt32.toNat_shiftRight]
  rw [show ((16 : UInt32).toNat % 32) = 16 from by decide]
  rw [Nat.eq_iff_testBit_eq]
  intro i
  rw [Nat.testBit_mod_two_pow]
  rw [Nat.testBit_shiftRight]
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
    Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    show ((8 : UInt32).toNat % 32) = 8 from by decide,
    show ((16 : UInt32).toNat % 32) = 16 from by decide,
    show ((24 : UInt32).toNat % 32) = 24 from by decide]
  by_cases hi : i < 8
  · have h5 : b0.toNat.testBit (16 + i) = false := by
      apply Nat.testBit_lt_two_pow
      have hb := UInt8.toNat_lt b0
      have hp : 2 ^ 8 ≤ 2 ^ (16 + i) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h6 : b1.toNat.testBit (16 + i - 8) = false := by
      apply Nat.testBit_lt_two_pow
      have hb := UInt8.toNat_lt b1
      have hp : 2 ^ 8 ≤ 2 ^ (16 + i - 8) := by
        apply Nat.pow_le_pow_right (by decide)
        omega
      omega
    have d1 : decide (16 + i < 32) = true := by simp; omega
    have d2 : decide (8 ≤ 16 + i) = true := by simp; omega
    have d3 : decide (24 ≤ 16 + i) = false := by simp; omega
    simp [hi, h5, h6, d1, d2, d3]
  · have h1 : decide (i < 8) = false := by simp [hi]
    rw [h1]
    have h3 : b2.toNat < 2 ^ i := by
      have hb := UInt8.toNat_lt b2
      have h8i : 8 ≤ i := by omega
      have hp : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h8i
      omega
    simp [h1, Nat.testBit_lt_two_pow h3]

private theorem nat_shift_b3 (b0 b1 b2 b3 : UInt8) :
    ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24))
      >>> 24).toNat % 2 ^ 8 = b3.toNat := by
  rw [UInt32.toNat_shiftRight]
  rw [show ((24 : UInt32).toNat % 32) = 24 from by decide]
  rw [Nat.eq_iff_testBit_eq]
  intro i
  rw [Nat.testBit_mod_two_pow]
  rw [Nat.testBit_shiftRight]
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
    Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    show ((8 : UInt32).toNat % 32) = 8 from by decide,
    show ((16 : UInt32).toNat % 32) = 16 from by decide,
    show ((24 : UInt32).toNat % 32) = 24 from by decide]
  by_cases hi : i < 8
  · have h5 : b0.toNat.testBit (24 + i) = false := by
      apply Nat.testBit_lt_two_pow
      have hb := UInt8.toNat_lt b0
      have hp : 2 ^ 8 ≤ 2 ^ (24 + i) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h6 : b1.toNat.testBit (24 + i - 8) = false := by
      apply Nat.testBit_lt_two_pow
      have hb := UInt8.toNat_lt b1
      have hp : 2 ^ 8 ≤ 2 ^ (24 + i - 8) := by
        apply Nat.pow_le_pow_right (by decide)
        omega
      omega
    have h7 : b2.toNat.testBit (24 + i - 16) = false := by
      apply Nat.testBit_lt_two_pow
      have hb := UInt8.toNat_lt b2
      have hp : 2 ^ 8 ≤ 2 ^ (24 + i - 16) := by
        apply Nat.pow_le_pow_right (by decide)
        omega
      omega
    have d1 : decide (24 + i < 32) = true := by simp; omega
    have d2 : decide (8 ≤ 24 + i) = true := by simp; omega
    have d3 : decide (16 ≤ 24 + i) = true := by simp; omega
    simp [hi, h5, h6, h7, d1, d2, d3]
  · have h1 : decide (i < 8) = false := by simp [hi]
    rw [h1]
    have h3 : b3.toNat < 2 ^ i := by
      have hb := UInt8.toNat_lt b3
      have h8i : 8 ≤ i := by omega
      have hp : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h8i
      omega
    simp [h1, Nat.testBit_lt_two_pow h3]

private theorem bytes32_eq_b1 (b0 b1 b2 b3 : UInt8) :
    ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24))
      >>> 8).toUInt8 = b1 := by
  apply UInt8.toNat_inj.mp
  rw [UInt32.toNat_toUInt8]
  exact nat_shift_b1 b0 b1 b2 b3

private theorem bytes32_eq_b2 (b0 b1 b2 b3 : UInt8) :
    ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24))
      >>> 16).toUInt8 = b2 := by
  apply UInt8.toNat_inj.mp
  rw [UInt32.toNat_toUInt8]
  exact nat_shift_b2 b0 b1 b2 b3

private theorem bytes32_eq_b3 (b0 b1 b2 b3 : UInt8) :
    ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24))
      >>> 24).toUInt8 = b3 := by
  apply UInt8.toNat_inj.mp
  rw [UInt32.toNat_toUInt8]
  exact nat_shift_b3 b0 b1 b2 b3

/-- The low half of a packed `UInt64`. -/
private theorem nat_lo (lo hi : UInt32) :
    (lo.toUInt64 ||| (hi.toUInt64 <<< 32)).toNat % 2 ^ 32 = lo.toNat := by
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64,
    UInt32.toNat_toUInt64]
  rw [show ((32 : UInt64).toNat % 64) = 32 from by decide]
  rw [Nat.eq_iff_testBit_eq]
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi32 : i < 32
  · have h2 : decide (i ≥ 32) = false := by simp [hi32]
    simp [hi32, h2]
  · have h1 : decide (i < 32) = false := by simp [hi32]
    rw [h1]
    have h3 : lo.toNat < 2 ^ i := by
      have hb := UInt32.toNat_lt lo
      have h32 : 32 ≤ i := by omega
      have hp : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h32
      omega
    simp [h1, Nat.testBit_lt_two_pow h3]

/-- The high half of a packed `UInt64`. -/
private theorem nat_hi (lo hi : UInt32) :
    ((lo.toUInt64 ||| (hi.toUInt64 <<< 32)) >>> 32).toNat % 2 ^ 32 = hi.toNat := by
  rw [UInt64.toNat_shiftRight]
  rw [show ((32 : UInt64).toNat % 64) = 32 from by decide]
  rw [Nat.eq_iff_testBit_eq]
  intro i
  rw [Nat.testBit_mod_two_pow]
  rw [Nat.testBit_shiftRight]
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64,
    UInt32.toNat_toUInt64]
  rw [show ((32 : UInt64).toNat % 64) = 32 from by decide]
  rw [Nat.testBit_or]
  by_cases hi32 : i < 32
  · rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    have h4 : lo.toNat.testBit (32 + i) = false := by
      apply Nat.testBit_lt_two_pow
      have hb := UInt32.toNat_lt lo
      have hp : 2 ^ 32 ≤ 2 ^ (32 + i) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have d : decide (32 + i < 64) = true := by simp; omega
    simp [hi32, h4, d]
  · have h1 : decide (i < 32) = false := by simp [hi32]
    rw [h1]
    have h3 : hi.toNat < 2 ^ i := by
      have hb := UInt32.toNat_lt hi
      have h32 : 32 ≤ i := by omega
      have hp : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h32
      omega
    simp [h1, Nat.testBit_lt_two_pow h3]

private theorem pack64_lo (lo hi : UInt32) :
    (lo.toUInt64 ||| (hi.toUInt64 <<< 32)).toUInt32 = lo := by
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32]
  exact nat_lo lo hi

private theorem pack64_hi (lo hi : UInt32) :
    ((lo.toUInt64 ||| (hi.toUInt64 <<< 32)) >>> 32).toUInt32 = hi := by
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32]
  exact nat_hi lo hi

/-- Two packed `UInt32` values determine their four bytes. -/
private theorem pack32 (x0 x1 x2 x3 y0 y1 y2 y3 : UInt8)
    (h : (x0.toUInt32 ||| (x1.toUInt32 <<< 8) ||| (x2.toUInt32 <<< 16) ||| (x3.toUInt32 <<< 24))
       = (y0.toUInt32 ||| (y1.toUInt32 <<< 8) ||| (y2.toUInt32 <<< 16) ||| (y3.toUInt32 <<< 24))) :
    x0 = y0 ∧ x1 = y1 ∧ x2 = y2 ∧ x3 = y3 := by
  have h8 : (x0.toUInt32 ||| (x1.toUInt32 <<< 8) ||| (x2.toUInt32 <<< 16) |||
      (x3.toUInt32 <<< 24)) >>> 8
      = (y0.toUInt32 ||| (y1.toUInt32 <<< 8) ||| (y2.toUInt32 <<< 16) |||
        (y3.toUInt32 <<< 24)) >>> 8 := by rw [h]
  have h16 : (x0.toUInt32 ||| (x1.toUInt32 <<< 8) ||| (x2.toUInt32 <<< 16) |||
      (x3.toUInt32 <<< 24)) >>> 16
      = (y0.toUInt32 ||| (y1.toUInt32 <<< 8) ||| (y2.toUInt32 <<< 16) |||
        (y3.toUInt32 <<< 24)) >>> 16 := by rw [h]
  have h24 : (x0.toUInt32 ||| (x1.toUInt32 <<< 8) ||| (x2.toUInt32 <<< 16) |||
      (x3.toUInt32 <<< 24)) >>> 24
      = (y0.toUInt32 ||| (y1.toUInt32 <<< 8) ||| (y2.toUInt32 <<< 16) |||
        (y3.toUInt32 <<< 24)) >>> 24 := by rw [h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← pack32_low x0 x1 x2 x3, h, pack32_low y0 y1 y2 y3]
  · rw [← bytes32_eq_b1 x0 x1 x2 x3, h8, bytes32_eq_b1 y0 y1 y2 y3]
  · rw [← bytes32_eq_b2 x0 x1 x2 x3, h16, bytes32_eq_b2 y0 y1 y2 y3]
  · rw [← bytes32_eq_b3 x0 x1 x2 x3, h24, bytes32_eq_b3 y0 y1 y2 y3]

private theorem pack64 (lo hi lo' hi' : UInt32)
    (h : (lo.toUInt64 ||| (hi.toUInt64 <<< 32)) = (lo'.toUInt64 ||| (hi'.toUInt64 <<< 32))) :
    lo = lo' ∧ hi = hi' := by
  have h32 : (lo.toUInt64 ||| (hi.toUInt64 <<< 32)) >>> 32
      = (lo'.toUInt64 ||| (hi'.toUInt64 <<< 32)) >>> 32 := by rw [h]
  refine ⟨?_, ?_⟩
  · rw [← pack64_lo lo hi, h, pack64_lo lo' hi']
  · rw [← pack64_hi lo hi, h32, pack64_hi lo' hi']

/-- Two equal `UInt32` reads give the same four bytes. -/
private theorem bytes_of_u32 (s : SvmState) (p q : Ptr) (h : s.readU32 p = s.readU32 q) :
    s.readU8 p = s.readU8 q ∧ s.readU8 (p + 1) = s.readU8 (q + 1) ∧
      s.readU8 (p + 2) = s.readU8 (q + 2) ∧ s.readU8 (p + 3) = s.readU8 (q + 3) := by
  have hh : ((s.mem p).toUInt32 ||| ((s.mem (p + 1)).toUInt32 <<< 8) |||
        ((s.mem (p + 2)).toUInt32 <<< 16) ||| ((s.mem (p + 3)).toUInt32 <<< 24))
      = ((s.mem q).toUInt32 ||| ((s.mem (q + 1)).toUInt32 <<< 8) |||
        ((s.mem (q + 2)).toUInt32 <<< 16) ||| ((s.mem (q + 3)).toUInt32 <<< 24)) := by
    simpa only [SvmState.readU32, SvmState.readU8] using h
  have hb := pack32 (s.mem p) (s.mem (p + 1)) (s.mem (p + 2)) (s.mem (p + 3))
    (s.mem q) (s.mem (q + 1)) (s.mem (q + 2)) (s.mem (q + 3)) hh
  simpa only [SvmState.readU8] using hb

/-- The two `UInt32` halves of equal `UInt64` reads agree. -/
private theorem halves_of_u64 (s : SvmState) (p q : Ptr) (h : s.readU64 p = s.readU64 q) :
    s.readU32 p = s.readU32 q ∧ s.readU32 (p + 4) = s.readU32 (q + 4) := by
  have hh : ((s.readU32 p).toUInt64 ||| ((s.readU32 (p + 4)).toUInt64 <<< 32))
      = ((s.readU32 q).toUInt64 ||| ((s.readU32 (q + 4)).toUInt64 <<< 32)) := by
    simpa only [SvmState.readU64] using h
  exact pack64 _ _ _ _ hh

/-- Re-index an offset: `p + (b + d) = (p + b) + d`. -/
private theorem add_off (p : Ptr) (n b d : UInt64) (h : n = b + d) :
    p + n = (p + b) + d := by
  rw [h]
  exact (UInt64.add_assoc p b d).symm

/-- One 64-bit word equality gives the eight matching bytes. -/
private theorem word_bytes (s : SvmState) (p q : Ptr) (h : s.readU64 p = s.readU64 q) :
    s.readU8 p = s.readU8 q ∧ s.readU8 (p + 1) = s.readU8 (q + 1) ∧
      s.readU8 (p + 2) = s.readU8 (q + 2) ∧ s.readU8 (p + 3) = s.readU8 (q + 3) ∧
      s.readU8 (p + 4) = s.readU8 (q + 4) ∧ s.readU8 (p + 5) = s.readU8 (q + 5) ∧
      s.readU8 (p + 6) = s.readU8 (q + 6) ∧ s.readU8 (p + 7) = s.readU8 (q + 7) := by
  obtain ⟨hlo, hhi⟩ := halves_of_u64 s p q h
  obtain ⟨a0, a1, a2, a3⟩ := bytes_of_u32 s p q hlo
  obtain ⟨b0, b1, b2, b3⟩ := bytes_of_u32 s (p + 4) (q + 4) hhi
  refine ⟨a0, a1, a2, a3, ?_, ?_, ?_, ?_⟩
  · exact b0
  · rw [add_off p 5 4 1 (by decide), add_off q 5 4 1 (by decide)]
    exact b1
  · rw [add_off p 6 4 2 (by decide), add_off q 6 4 2 (by decide)]
    exact b2
  · rw [add_off p 7 4 3 (by decide), add_off q 7 4 3 (by decide)]
    exact b3

/-- Four consecutive equal 64-bit words give equal bytes at all 32 offsets. -/
private theorem bytes32 (s : SvmState) (a b : Ptr)
    (h0 : s.readU64 a = s.readU64 b) (h1 : s.readU64 (a + 8) = s.readU64 (b + 8))
    (h2 : s.readU64 (a + 16) = s.readU64 (b + 16)) (h3 : s.readU64 (a + 24) = s.readU64 (b + 24)) :
    ∀ k : UInt64, k < 32 → s.readU8 (a + k) = s.readU8 (b + k) := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩ := word_bytes s a b h0
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := word_bytes s (a + 8) (b + 8) h1
  obtain ⟨j0, j1, j2, j3, j4, j5, j6, j7⟩ := word_bytes s (a + 16) (b + 16) h2
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7⟩ := word_bytes s (a + 24) (b + 24) h3
  have e9 : s.readU8 (a + 9) = s.readU8 (b + 9) := by
    rw [add_off a 9 8 1 (by decide), add_off b 9 8 1 (by decide)]
    exact g1
  have e10 : s.readU8 (a + 10) = s.readU8 (b + 10) := by
    rw [add_off a 10 8 2 (by decide), add_off b 10 8 2 (by decide)]
    exact g2
  have e11 : s.readU8 (a + 11) = s.readU8 (b + 11) := by
    rw [add_off a 11 8 3 (by decide), add_off b 11 8 3 (by decide)]
    exact g3
  have e12 : s.readU8 (a + 12) = s.readU8 (b + 12) := by
    rw [add_off a 12 8 4 (by decide), add_off b 12 8 4 (by decide)]
    exact g4
  have e13 : s.readU8 (a + 13) = s.readU8 (b + 13) := by
    rw [add_off a 13 8 5 (by decide), add_off b 13 8 5 (by decide)]
    exact g5
  have e14 : s.readU8 (a + 14) = s.readU8 (b + 14) := by
    rw [add_off a 14 8 6 (by decide), add_off b 14 8 6 (by decide)]
    exact g6
  have e15 : s.readU8 (a + 15) = s.readU8 (b + 15) := by
    rw [add_off a 15 8 7 (by decide), add_off b 15 8 7 (by decide)]
    exact g7
  have e17 : s.readU8 (a + 17) = s.readU8 (b + 17) := by
    rw [add_off a 17 16 1 (by decide), add_off b 17 16 1 (by decide)]
    exact j1
  have e18 : s.readU8 (a + 18) = s.readU8 (b + 18) := by
    rw [add_off a 18 16 2 (by decide), add_off b 18 16 2 (by decide)]
    exact j2
  have e19 : s.readU8 (a + 19) = s.readU8 (b + 19) := by
    rw [add_off a 19 16 3 (by decide), add_off b 19 16 3 (by decide)]
    exact j3
  have e20 : s.readU8 (a + 20) = s.readU8 (b + 20) := by
    rw [add_off a 20 16 4 (by decide), add_off b 20 16 4 (by decide)]
    exact j4
  have e21 : s.readU8 (a + 21) = s.readU8 (b + 21) := by
    rw [add_off a 21 16 5 (by decide), add_off b 21 16 5 (by decide)]
    exact j5
  have e22 : s.readU8 (a + 22) = s.readU8 (b + 22) := by
    rw [add_off a 22 16 6 (by decide), add_off b 22 16 6 (by decide)]
    exact j6
  have e23 : s.readU8 (a + 23) = s.readU8 (b + 23) := by
    rw [add_off a 23 16 7 (by decide), add_off b 23 16 7 (by decide)]
    exact j7
  have e25 : s.readU8 (a + 25) = s.readU8 (b + 25) := by
    rw [add_off a 25 24 1 (by decide), add_off b 25 24 1 (by decide)]
    exact i1
  have e26 : s.readU8 (a + 26) = s.readU8 (b + 26) := by
    rw [add_off a 26 24 2 (by decide), add_off b 26 24 2 (by decide)]
    exact i2
  have e27 : s.readU8 (a + 27) = s.readU8 (b + 27) := by
    rw [add_off a 27 24 3 (by decide), add_off b 27 24 3 (by decide)]
    exact i3
  have e28 : s.readU8 (a + 28) = s.readU8 (b + 28) := by
    rw [add_off a 28 24 4 (by decide), add_off b 28 24 4 (by decide)]
    exact i4
  have e29 : s.readU8 (a + 29) = s.readU8 (b + 29) := by
    rw [add_off a 29 24 5 (by decide), add_off b 29 24 5 (by decide)]
    exact i5
  have e30 : s.readU8 (a + 30) = s.readU8 (b + 30) := by
    rw [add_off a 30 24 6 (by decide), add_off b 30 24 6 (by decide)]
    exact i6
  have e31 : s.readU8 (a + 31) = s.readU8 (b + 31) := by
    rw [add_off a 31 24 7 (by decide), add_off b 31 24 7 (by decide)]
    exact i7
  intro k hk
  have hkn : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
  have hd : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨
      k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 ∨ k.toNat = 8 ∨ k.toNat = 9 ∨
      k.toNat = 10 ∨ k.toNat = 11 ∨ k.toNat = 12 ∨ k.toNat = 13 ∨ k.toNat = 14 ∨
      k.toNat = 15 ∨ k.toNat = 16 ∨ k.toNat = 17 ∨ k.toNat = 18 ∨ k.toNat = 19 ∨
      k.toNat = 20 ∨ k.toNat = 21 ∨ k.toNat = 22 ∨ k.toNat = 23 ∨ k.toNat = 24 ∨
      k.toNat = 25 ∨ k.toNat = 26 ∨ k.toNat = 27 ∨ k.toNat = 28 ∨ k.toNat = 29 ∨
      k.toNat = 30 ∨ k.toNat = 31 := by omega
  rcases hd with h0' | h1' | h2' | h3' | h4' | h5' | h6' | h7' | h8' | h9' | h10' |
    h11' | h12' | h13' | h14' | h15' | h16' | h17' | h18' | h19' | h20' | h21' |
    h22' | h23' | h24' | h25' | h26' | h27' | h28' | h29' | h30' | h31'
  · have hk0 : k = 0 := by apply UInt64.toNat_inj.mp; rw [h0']; decide
    rw [hk0, UInt64.add_zero, UInt64.add_zero]
    exact f0
  · have hk1 : k = 1 := by apply UInt64.toNat_inj.mp; rw [h1']; decide
    rw [hk1]; exact f1
  · have hk1 : k = 2 := by apply UInt64.toNat_inj.mp; rw [h2']; decide
    rw [hk1]; exact f2
  · have hk1 : k = 3 := by apply UInt64.toNat_inj.mp; rw [h3']; decide
    rw [hk1]; exact f3
  · have hk1 : k = 4 := by apply UInt64.toNat_inj.mp; rw [h4']; decide
    rw [hk1]; exact f4
  · have hk1 : k = 5 := by apply UInt64.toNat_inj.mp; rw [h5']; decide
    rw [hk1]; exact f5
  · have hk1 : k = 6 := by apply UInt64.toNat_inj.mp; rw [h6']; decide
    rw [hk1]; exact f6
  · have hk1 : k = 7 := by apply UInt64.toNat_inj.mp; rw [h7']; decide
    rw [hk1]; exact f7
  · have hk1 : k = 8 := by apply UInt64.toNat_inj.mp; rw [h8']; decide
    rw [hk1]; exact g0
  · have hk1 : k = 9 := by apply UInt64.toNat_inj.mp; rw [h9']; decide
    rw [hk1]; exact e9
  · have hk1 : k = 10 := by apply UInt64.toNat_inj.mp; rw [h10']; decide
    rw [hk1]; exact e10
  · have hk1 : k = 11 := by apply UInt64.toNat_inj.mp; rw [h11']; decide
    rw [hk1]; exact e11
  · have hk1 : k = 12 := by apply UInt64.toNat_inj.mp; rw [h12']; decide
    rw [hk1]; exact e12
  · have hk1 : k = 13 := by apply UInt64.toNat_inj.mp; rw [h13']; decide
    rw [hk1]; exact e13
  · have hk1 : k = 14 := by apply UInt64.toNat_inj.mp; rw [h14']; decide
    rw [hk1]; exact e14
  · have hk1 : k = 15 := by apply UInt64.toNat_inj.mp; rw [h15']; decide
    rw [hk1]; exact e15
  · have hk1 : k = 16 := by apply UInt64.toNat_inj.mp; rw [h16']; decide
    rw [hk1]; exact j0
  · have hk1 : k = 17 := by apply UInt64.toNat_inj.mp; rw [h17']; decide
    rw [hk1]; exact e17
  · have hk1 : k = 18 := by apply UInt64.toNat_inj.mp; rw [h18']; decide
    rw [hk1]; exact e18
  · have hk1 : k = 19 := by apply UInt64.toNat_inj.mp; rw [h19']; decide
    rw [hk1]; exact e19
  · have hk1 : k = 20 := by apply UInt64.toNat_inj.mp; rw [h20']; decide
    rw [hk1]; exact e20
  · have hk1 : k = 21 := by apply UInt64.toNat_inj.mp; rw [h21']; decide
    rw [hk1]; exact e21
  · have hk1 : k = 22 := by apply UInt64.toNat_inj.mp; rw [h22']; decide
    rw [hk1]; exact e22
  · have hk1 : k = 23 := by apply UInt64.toNat_inj.mp; rw [h23']; decide
    rw [hk1]; exact e23
  · have hk1 : k = 24 := by apply UInt64.toNat_inj.mp; rw [h24']; decide
    rw [hk1]; exact i0
  · have hk1 : k = 25 := by apply UInt64.toNat_inj.mp; rw [h25']; decide
    rw [hk1]; exact e25
  · have hk1 : k = 26 := by apply UInt64.toNat_inj.mp; rw [h26']; decide
    rw [hk1]; exact e26
  · have hk1 : k = 27 := by apply UInt64.toNat_inj.mp; rw [h27']; decide
    rw [hk1]; exact e27
  · have hk1 : k = 28 := by apply UInt64.toNat_inj.mp; rw [h28']; decide
    rw [hk1]; exact e28
  · have hk1 : k = 29 := by apply UInt64.toNat_inj.mp; rw [h29']; decide
    rw [hk1]; exact e29
  · have hk1 : k = 30 := by apply UInt64.toNat_inj.mp; rw [h30']; decide
    rw [hk1]; exact e30
  · have hk1 : k = 31 := by apply UInt64.toNat_inj.mp; rw [h31']; decide
    rw [hk1]; exact e31

/-- A successful payout in Cancel or Reclaim mode requires the sender's signature. -/
private theorem payoutStep_ok_flag {op : UInt8} {ok : Bool} {now rel amt lam r sd : UInt64}
    {s s' : SvmState} (hop : op = opCancel ∨ op = opReclaim)
    (h : payoutStep op ok now rel amt lam s = .ok (r, sd) s') : ok = true := by
  obtain ⟨_, _, hc | hc | hc⟩ := ProtectedTransfer.Verify.payoutStep_ok h
  · exact hc.2.1
  · obtain ⟨hne, hop', _⟩ := hc
    rcases hop with h | h <;> rw [h] at hop' <;> exact absurd hop' (by decide)
  · exact hc.2.2.2.1

end ProtectedTransfer

open ProtectedTransfer

/-! ## The main theorem -/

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
  -- 1. the sender's account view
  obtain ⟨vault, s1, h1, h2⟩ := ProtectedTransfer.Verify.bind_ok h
  have e1 : s1 = s := by
    have hx := AccountView.nextCursor_exact sender s
    rw [h1] at hx
    simp only [SvmStep.ok.injEq] at hx
    exact hx.2
  cases e1
  -- 2. no duplicate accounts
  obtain ⟨_, s2, h3, h4⟩ := ProtectedTransfer.Verify.bind_ok h2
  have e2 : s2 = s :=
    ((AccountView.requireNonDup_ok_iff sender Err.invalidAccountData s s2).mp h3).2
  cases e2
  -- 3. checkVault, with its body inlined
  obtain ⟨v3, s3, h5, h6⟩ := ProtectedTransfer.Verify.bind_ok h4
  change (do
    AccountView.requireNonDup vault
    SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen vault) == vSize) Err.invalidAccountData
    SolanaM.require ((← AccountView.readDataU64 vault offMagic) == magic)
      Err.uninitializedAccount) s = SvmStep.ok v3 s3 at h5
  -- 3a
  obtain ⟨_, t1, c1, c2⟩ := ProtectedTransfer.Verify.bind_ok h5
  have d1 : t1 = s :=
    ((AccountView.requireNonDup_ok_iff vault Err.invalidAccountData s t1).mp c1).2
  cases d1
  -- 3b
  obtain ⟨w1, t2, c3, c4⟩ := ProtectedTransfer.Verify.bind_ok c2
  have d2 : t2 = s := (isWritable_ok vault s t2 w1 c3).1
  cases d2
  -- 3c
  obtain ⟨_, t3, c5, c6⟩ := ProtectedTransfer.Verify.bind_ok c4
  have d3 : t3 = s := (require_ok c5).2
  cases d3
  -- 3d
  obtain ⟨own, t4, c7, c8⟩ := ProtectedTransfer.Verify.bind_ok c6
  have d4 : t4 = s := pubkeyEq_preserves _ _ s t4 own c7
  cases d4
  -- 3e
  obtain ⟨_, t5, c9, c10⟩ := ProtectedTransfer.Verify.bind_ok c8
  have d5 : t5 = s := (require_ok c9).2
  cases d5
  -- 3f
  obtain ⟨dl, t6, c11, c12⟩ := ProtectedTransfer.Verify.bind_ok c10
  have d6 : t6 = s := dataLen_ok vault s t6 dl c11
  cases d6
  -- 3g
  obtain ⟨_, t7, c13, c14⟩ := ProtectedTransfer.Verify.bind_ok c12
  have d7 : t7 = s := (require_ok c13).2
  cases d7
  -- 3h
  obtain ⟨mg, t8, c15, c16⟩ := ProtectedTransfer.Verify.bind_ok c14
  have d8 : t8 = s := readDataU64_ok vault offMagic s t8 mg c15
  cases d8
  -- 3i: the last step of the vault check, so the chain continues in `h6`
  have d9 : s3 = s := (require_ok c16).2
  cases d9
  -- 4. the sender is writable
  obtain ⟨w2, t10, c19, c20⟩ := ProtectedTransfer.Verify.bind_ok h6
  have d10 : t10 = s := (isWritable_ok sender s t10 w2 c19).1
  cases d10
  -- 5.
  obtain ⟨_, t11, c21, c22⟩ := ProtectedTransfer.Verify.bind_ok c20
  have d11 : t11 = s := (require_ok c21).2
  cases d11
  -- 6. the vault stores the sender's key
  obtain ⟨isSender, t12, c23, c24⟩ := ProtectedTransfer.Verify.bind_ok c22
  have d12 : t12 = s := pubkeyEq_preserves _ _ s t12 isSender c23
  cases d12
  -- 7. the sender signed
  obtain ⟨signed, t13, c25, c26⟩ := ProtectedTransfer.Verify.bind_ok c24
  obtain ⟨d13, hsl⟩ := isSigner_ok sender s t13 signed c25
  cases d13
  -- 8. settle, with the bodies of readUnixTime and credit inlined
  change (do
    let now ← (do
      let buf ← stackAlloc 40
      let rc ← getClock buf
      SolanaM.require (rc == 0) Err.unsupportedSysvar
      loadU64 buf 32)
    let rel ← AccountView.readDataU64 vault offRelAt
    let amt ← AccountView.readDataU64 vault offAmount
    let lam ← AccountView.lamports vault
    let (rr, sd) ← payoutStep op (isSender && signed) now rel amt lam
    AccountView.writeDataU64 vault offMagic 0
    AccountView.setLamports vault 0
    (do
      let bal ← AccountView.lamports sender
      let nb ← checkedAdd64 bal rr
      AccountView.setLamports sender nb)
    (do
      let bal ← AccountView.lamports sender
      let nb ← checkedAdd64 bal sd
      AccountView.setLamports sender nb)) s = SvmStep.ok () s' at c26
  -- 8a: the clock read (one bind on its own)
  obtain ⟨now, u1, g1, g2⟩ := ProtectedTransfer.Verify.bind_ok c26
  -- 8b
  obtain ⟨rel, u2, _, g4⟩ := ProtectedTransfer.Verify.bind_ok g2
  -- 8c
  obtain ⟨amt, u3, _, g6⟩ := ProtectedTransfer.Verify.bind_ok g4
  -- 8d
  obtain ⟨lam, u4, _, g8⟩ := ProtectedTransfer.Verify.bind_ok g6
  -- 8e: the payout decides the flag
  obtain ⟨p, u5, g9, _⟩ := ProtectedTransfer.Verify.bind_ok g8
  have hflag : (isSender && signed) = true := payoutStep_ok_flag hop g9
  -- 9. the flag forces both halves to be true
  have hsigned : signed = true := by
    revert hflag
    cases isSender <;> cases signed <;> simp
  have his : isSender = true := by
    revert hflag
    cases isSender <;> cases signed <;> simp
  have hb : (s.readU8 (sender + ABI.accIsSignerOffset) != 0) = true := by
    rw [← hsl, hsigned]
  have hsign : s.readU8 (sender + ABI.accIsSignerOffset) ≠ 0 := by
    simpa using hb
  -- 10. the stored sender bytes match the sender's key
  rw [his] at c23
  obtain ⟨_, w0, w1, w2, w3⟩ :=
    pubkeyEq_true (AccountView.dataPtr vault + offSender) (AccountView.keyPtr sender) s s c23
  refine ⟨hsign, vault, ?_, ?_⟩
  · exact h1
  · exact bytes32 s (AccountView.dataPtr vault + offSender)
      (AccountView.keyPtr sender) w0 w1 w2 w3

