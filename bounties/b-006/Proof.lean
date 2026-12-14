import ProtectedTransfer

namespace B006

open LeanSVM

/-! ### Bit-level helpers: equal `UInt64` words have equal bytes -/

theorem sh8 : ((8 : UInt32).toBitVec % 32).toNat = 8 := by decide
theorem sh16 : ((16 : UInt32).toBitVec % 32).toNat = 16 := by decide
theorem sh24 : ((24 : UInt32).toBitVec % 32).toNat = 24 := by decide
theorem sh32 : ((32 : UInt64).toBitVec % 64).toNat = 32 := by decide

theorem addr_assoc (a x y : UInt64) : a + x + y = a + (x + y) := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_add, BitVec.add_assoc]

theorem addr_41 (a : UInt64) : a + 4 + 1 = a + 5 := by
  rw [addr_assoc]; rfl

theorem addr_42 (a : UInt64) : a + 4 + 2 = a + 6 := by
  rw [addr_assoc]; rfl

theorem addr_43 (a : UInt64) : a + 4 + 3 = a + 7 := by
  rw [addr_assoc]; rfl

theorem addr_shift (p k c : UInt64) : p + c + (k - c) = p + k := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub, BitVec.add_assoc]
  rw [BitVec.add_comm (p.toBitVec), BitVec.add_comm (c.toBitVec)]
  rw [BitVec.sub_add_cancel, BitVec.add_comm]

/-- The `simp` set that turns a `getLsbD` of a `readU64` into its byte bits. -/
theorem byte0 (s : SvmState) (a b : UInt64) (h : s.readU64 a = s.readU64 b) :
    s.mem a = s.mem b := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hc := congrArg (fun v : UInt64 => v.toBitVec.getLsbD i) h
  simp only [SvmState.readU64, SvmState.readU32, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt32.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq', BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, sh8, sh16, sh24, sh32] at hc
  have c1 : i < 64 := by omega
  have c2 : i < 32 := by omega
  have c3 : i < 8 := by omega
  have c4 : i < 16 := by omega
  have c5 : i < 24 := by omega
  simp only [c1, c2, c3, c4, c5, decide_true, Bool.true_and, Bool.not_true, Bool.false_and,
    Bool.and_false, Bool.or_false] at hc
  exact hc

theorem byte1 (s : SvmState) (a b : UInt64) (h : s.readU64 a = s.readU64 b) :
    s.mem (a + 1) = s.mem (b + 1) := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hc := congrArg (fun v : UInt64 => v.toBitVec.getLsbD (i + 8)) h
  have za : (s.mem a).toBitVec.getLsbD (i + 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have zb : (s.mem b).toBitVec.getLsbD (i + 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  simp only [SvmState.readU64, SvmState.readU32, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt32.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq', BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, sh8, sh16, sh24, sh32] at hc
  have r1 : i + 8 - 8 = i := by omega
  have g1 : i + 8 < 64 := by omega
  have g2 : i + 8 < 32 := by omega
  have g3 : ¬ (i + 8 < 8) := by omega
  have g4 : i + 8 < 16 := by omega
  have g5 : i + 8 < 24 := by omega
  have g6 : i < 32 := by omega
  simp only [r1, g1, g2, g3, g4, g5, g6, za, zb, decide_true, decide_false, Bool.true_and,
    Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false, Bool.or_false,
    Bool.false_or] at hc
  exact hc

theorem byte2 (s : SvmState) (a b : UInt64) (h : s.readU64 a = s.readU64 b) :
    s.mem (a + 2) = s.mem (b + 2) := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hc := congrArg (fun v : UInt64 => v.toBitVec.getLsbD (i + 16)) h
  have za0 : (s.mem a).toBitVec.getLsbD (i + 16) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have zb0 : (s.mem b).toBitVec.getLsbD (i + 16) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have za1 : (s.mem (a + 1)).toBitVec.getLsbD (i + 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have zb1 : (s.mem (b + 1)).toBitVec.getLsbD (i + 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  simp only [SvmState.readU64, SvmState.readU32, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt32.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq', BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, sh8, sh16, sh24, sh32] at hc
  have r1 : i + 16 - 8 = i + 8 := by omega
  have r2 : i + 16 - 16 = i := by omega
  have g1 : i + 16 < 64 := by omega
  have g2 : i + 16 < 32 := by omega
  have g3 : ¬ (i + 16 < 8) := by omega
  have g4 : ¬ (i + 16 < 16) := by omega
  have g5 : i + 16 < 24 := by omega
  have g6 : i < 32 := by omega
  have g7 : i + 8 < 32 := by omega
  simp only [r1, r2, g1, g2, g3, g4, g5, g6, g7, za0, zb0, za1, zb1, decide_true, decide_false,
    Bool.true_and, Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false, Bool.or_false,
    Bool.false_or] at hc
  exact hc

theorem byte3 (s : SvmState) (a b : UInt64) (h : s.readU64 a = s.readU64 b) :
    s.mem (a + 3) = s.mem (b + 3) := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hc := congrArg (fun v : UInt64 => v.toBitVec.getLsbD (i + 24)) h
  have za0 : (s.mem a).toBitVec.getLsbD (i + 24) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have zb0 : (s.mem b).toBitVec.getLsbD (i + 24) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have za1 : (s.mem (a + 1)).toBitVec.getLsbD (i + 16) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have zb1 : (s.mem (b + 1)).toBitVec.getLsbD (i + 16) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have za2 : (s.mem (a + 2)).toBitVec.getLsbD (i + 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have zb2 : (s.mem (b + 2)).toBitVec.getLsbD (i + 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  simp only [SvmState.readU64, SvmState.readU32, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt32.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq', BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, sh8, sh16, sh24, sh32] at hc
  have r1 : i + 24 - 8 = i + 16 := by omega
  have r2 : i + 24 - 16 = i + 8 := by omega
  have r3 : i + 24 - 24 = i := by omega
  have g1 : i + 24 < 64 := by omega
  have g2 : i + 24 < 32 := by omega
  have g3 : ¬ (i + 24 < 8) := by omega
  have g4 : ¬ (i + 24 < 16) := by omega
  have g5 : ¬ (i + 24 < 24) := by omega
  have g6 : i < 32 := by omega
  have g7 : i + 8 < 32 := by omega
  have g8 : i + 16 < 32 := by omega
  simp only [r1, r2, r3, g1, g2, g3, g4, g5, g6, g7, g8, za0, zb0, za1, zb1, za2, zb2, decide_true,
    decide_false, Bool.true_and, Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false,
    Bool.or_false, Bool.false_or] at hc
  exact hc

theorem byte4 (s : SvmState) (a b : UInt64) (h : s.readU64 a = s.readU64 b) :
    s.mem (a + 4) = s.mem (b + 4) := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hc := congrArg (fun v : UInt64 => v.toBitVec.getLsbD (i + 32)) h
  simp only [SvmState.readU64, SvmState.readU32, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt32.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq', BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, sh8, sh16, sh24, sh32] at hc
  have r1 : i + 32 - 32 = i := by omega
  have g1 : i + 32 < 64 := by omega
  have g2 : ¬ (i + 32 < 32) := by omega
  have g3 : i < 64 := by omega
  have g4 : i < 32 := by omega
  have g5 : i < 8 := by omega
  have g6 : i < 16 := by omega
  have g7 : i < 24 := by omega
  simp only [r1, g1, g2, g3, g4, g5, g6, g7, decide_true, decide_false, Bool.true_and,
    Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false, Bool.or_false,
    Bool.false_or] at hc
  exact hc

theorem byte5 (s : SvmState) (a b : UInt64) (h : s.readU64 a = s.readU64 b) :
    s.mem (a + 5) = s.mem (b + 5) := by
  rw [← addr_41 a, ← addr_41 b]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hc := congrArg (fun v : UInt64 => v.toBitVec.getLsbD (i + 40)) h
  have za : (s.mem (a + 4)).toBitVec.getLsbD (i + 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have zb : (s.mem (b + 4)).toBitVec.getLsbD (i + 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  simp only [SvmState.readU64, SvmState.readU32, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt32.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq', BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, sh8, sh16, sh24, sh32] at hc
  have r1 : i + 40 - 32 = i + 8 := by omega
  have r2 : i + 8 - 8 = i := by omega
  have g1 : i + 40 < 64 := by omega
  have g2 : ¬ (i + 40 < 32) := by omega
  have g3 : i + 8 < 64 := by omega
  have g4 : i + 8 < 32 := by omega
  have g5 : ¬ (i + 8 < 8) := by omega
  have g6 : i + 8 < 16 := by omega
  have g7 : i + 8 < 24 := by omega
  have g8 : i < 32 := by omega
  simp only [r1, r2, g1, g2, g3, g4, g5, g6, g7, g8, za, zb, decide_true, decide_false,
    Bool.true_and, Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false, Bool.or_false,
    Bool.false_or] at hc
  exact hc

theorem byte6 (s : SvmState) (a b : UInt64) (h : s.readU64 a = s.readU64 b) :
    s.mem (a + 6) = s.mem (b + 6) := by
  rw [← addr_42 a, ← addr_42 b]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hc := congrArg (fun v : UInt64 => v.toBitVec.getLsbD (i + 48)) h
  have za0 : (s.mem (a + 4)).toBitVec.getLsbD (i + 16) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have zb0 : (s.mem (b + 4)).toBitVec.getLsbD (i + 16) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have za1 : (s.mem (a + 4 + 1)).toBitVec.getLsbD (i + 8) = false :=
    BitVec.getLsbD_of_ge _ _ (by omega)
  have zb1 : (s.mem (b + 4 + 1)).toBitVec.getLsbD (i + 8) = false :=
    BitVec.getLsbD_of_ge _ _ (by omega)
  simp only [SvmState.readU64, SvmState.readU32, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt32.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq', BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, sh8, sh16, sh24, sh32] at hc
  have r1 : i + 48 - 32 = i + 16 := by omega
  have r2 : i + 16 - 8 = i + 8 := by omega
  have r3 : i + 16 - 16 = i := by omega
  have g1 : i + 48 < 64 := by omega
  have g2 : ¬ (i + 48 < 32) := by omega
  have g3 : i + 16 < 64 := by omega
  have g4 : i + 16 < 32 := by omega
  have g5 : ¬ (i + 16 < 8) := by omega
  have g6 : ¬ (i + 16 < 16) := by omega
  have g7 : i + 16 < 24 := by omega
  have g8 : i < 32 := by omega
  have g9 : i + 8 < 32 := by omega
  simp only [r1, r2, r3, g1, g2, g3, g4, g5, g6, g7, g8, g9, za0, zb0, za1, zb1, decide_true,
    decide_false, Bool.true_and, Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false,
    Bool.or_false, Bool.false_or] at hc
  exact hc

theorem byte7 (s : SvmState) (a b : UInt64) (h : s.readU64 a = s.readU64 b) :
    s.mem (a + 7) = s.mem (b + 7) := by
  rw [← addr_43 a, ← addr_43 b]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hc := congrArg (fun v : UInt64 => v.toBitVec.getLsbD (i + 56)) h
  have za0 : (s.mem (a + 4)).toBitVec.getLsbD (i + 24) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have zb0 : (s.mem (b + 4)).toBitVec.getLsbD (i + 24) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have za1 : (s.mem (a + 4 + 1)).toBitVec.getLsbD (i + 16) = false :=
    BitVec.getLsbD_of_ge _ _ (by omega)
  have zb1 : (s.mem (b + 4 + 1)).toBitVec.getLsbD (i + 16) = false :=
    BitVec.getLsbD_of_ge _ _ (by omega)
  have za2 : (s.mem (a + 4 + 2)).toBitVec.getLsbD (i + 8) = false :=
    BitVec.getLsbD_of_ge _ _ (by omega)
  have zb2 : (s.mem (b + 4 + 2)).toBitVec.getLsbD (i + 8) = false :=
    BitVec.getLsbD_of_ge _ _ (by omega)
  simp only [SvmState.readU64, SvmState.readU32, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt32.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq', BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, sh8, sh16, sh24, sh32] at hc
  have r1 : i + 56 - 32 = i + 24 := by omega
  have r2 : i + 24 - 8 = i + 16 := by omega
  have r3 : i + 24 - 16 = i + 8 := by omega
  have r4 : i + 24 - 24 = i := by omega
  have g1 : i + 56 < 64 := by omega
  have g2 : ¬ (i + 56 < 32) := by omega
  have g3 : i + 24 < 64 := by omega
  have g4 : i + 24 < 32 := by omega
  have g5 : ¬ (i + 24 < 8) := by omega
  have g6 : ¬ (i + 24 < 16) := by omega
  have g7 : ¬ (i + 24 < 24) := by omega
  have g8 : i < 32 := by omega
  have g9 : i + 8 < 32 := by omega
  have g10 : i + 16 < 32 := by omega
  simp only [r1, r2, r3, r4, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, za0, zb0, za1, zb1, za2, zb2,
    decide_true, decide_false, Bool.true_and, Bool.not_true, Bool.not_false, Bool.false_and,
    Bool.and_false, Bool.or_false, Bool.false_or] at hc
  exact hc

theorem lt8_cases (j : UInt64) (h : j < 8) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
  rw [UInt64.lt_iff_toNat_lt] at h
  simp only [← UInt64.toNat_inj]
  simp only [UInt64.toNat_ofNat] at *
  omega

/-- Equal words give equal bytes, for every in-word offset. -/
theorem bytes8 (s : SvmState) (a b : UInt64) (h : s.readU64 a = s.readU64 b) (j : UInt64)
    (hj : j < 8) : s.readU8 (a + j) = s.readU8 (b + j) := by
  simp only [SvmState.readU8]
  rcases lt8_cases j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using byte0 s a b h
  · exact byte1 s a b h
  · exact byte2 s a b h
  · exact byte3 s a b h
  · exact byte4 s a b h
  · exact byte5 s a b h
  · exact byte6 s a b h
  · exact byte7 s a b h

/-! ### `pubkeyEq` -/

theorem pubkeyEq_true (p q : Ptr) (s s2 : SvmState) (h : pubkeyEq p q s = .ok true s2) :
    s2 = s ∧ s.readU64 p = s.readU64 q ∧ s.readU64 (p + 8) = s.readU64 (q + 8) ∧
      s.readU64 (p + 16) = s.readU64 (q + 16) ∧ s.readU64 (p + 24) = s.readU64 (q + 24) := by
  unfold pubkeyEq at h
  by_cases h0 : s.readU64 p = s.readU64 q
  · have e0 : (s.readU64 p != s.readU64 q) = false := by simp [h0]
    by_cases h1 : s.readU64 (p + 8) = s.readU64 (q + 8)
    · have e1 : (s.readU64 (p + 8) != s.readU64 (q + 8)) = false := by simp [h1]
      by_cases h2 : s.readU64 (p + 16) = s.readU64 (q + 16)
      · have e2 : (s.readU64 (p + 16) != s.readU64 (q + 16)) = false := by simp [h2]
        simp only [Bind.bind, SolanaM.bind, rawLoadU64, Pure.pure, SolanaM.pure, e0, e1, e2,
          Bool.false_eq_true, ↓reduceIte, SvmStep.ok.injEq] at h
        exact ⟨h.2.symm, h0, h1, h2, by simpa using h.1⟩
      · have e2 : (s.readU64 (p + 16) != s.readU64 (q + 16)) = true := by simp [h2]
        simp only [Bind.bind, SolanaM.bind, rawLoadU64, Pure.pure, SolanaM.pure, e0, e1, e2,
          Bool.false_eq_true, ↓reduceIte, SvmStep.ok.injEq] at h
        exact h.1.elim
    · have e1 : (s.readU64 (p + 8) != s.readU64 (q + 8)) = true := by simp [h1]
      simp only [Bind.bind, SolanaM.bind, rawLoadU64, Pure.pure, SolanaM.pure, e0, e1,
        Bool.false_eq_true, ↓reduceIte, SvmStep.ok.injEq] at h
      exact h.1.elim
  · have e0 : (s.readU64 p != s.readU64 q) = true := by simp [h0]
    simp only [Bind.bind, SolanaM.bind, rawLoadU64, Pure.pure, SolanaM.pure, e0,
      ↓reduceIte, SvmStep.ok.injEq] at h
    exact absurd h.1 (by decide)

theorem sub_window (k c : UInt64) (h1 : c ≤ k) (h2 : k < c + 8) (hc : c.toNat + 8 ≤ 32)
    (hk : k < 32) : k - c < 8 := by
  rw [UInt64.le_iff_toNat_le] at h1
  rw [UInt64.lt_iff_toNat_lt] at h2 hk ⊢
  rw [UInt64.toNat_sub]
  rw [UInt64.toNat_add] at h2
  simp only [UInt64.toNat_ofNat] at *
  omega

theorem bytes32 (p q : Ptr) (s s2 : SvmState) (h : pubkeyEq p q s = .ok true s2) (k : UInt64)
    (hk : k < 32) : s.readU8 (p + k) = s.readU8 (q + k) := by
  obtain ⟨-, w0, w1, w2, w3⟩ := pubkeyEq_true p q s s2 h
  by_cases c1 : k < 8
  · simpa using bytes8 s p q w0 k c1
  · by_cases c2 : k < 16
    · have hle : (8 : UInt64) ≤ k := by
        rw [UInt64.le_iff_toNat_le]
        rw [UInt64.lt_iff_toNat_lt] at c1
        simp only [UInt64.toNat_ofNat] at *
        omega
      have hlt : k - 8 < 8 := sub_window k 8 hle (by simpa using c2) (by decide) hk
      have := bytes8 s (p + 8) (q + 8) w1 (k - 8) hlt
      rwa [addr_shift p k 8, addr_shift q k 8] at this
    · by_cases c3 : k < 24
      · have hle : (16 : UInt64) ≤ k := by
          rw [UInt64.le_iff_toNat_le]
          rw [UInt64.lt_iff_toNat_lt] at c2
          simp only [UInt64.toNat_ofNat] at *
          omega
        have hlt : k - 16 < 8 := sub_window k 16 hle (by simpa using c3) (by decide) hk
        have := bytes8 s (p + 16) (q + 16) w2 (k - 16) hlt
        rwa [addr_shift p k 16, addr_shift q k 16] at this
      · have hle : (24 : UInt64) ≤ k := by
          rw [UInt64.le_iff_toNat_le]
          rw [UInt64.lt_iff_toNat_lt] at c3
          simp only [UInt64.toNat_ofNat] at *
          omega
        have hlt : k - 24 < 8 := sub_window k 24 hle (by simpa using hk) (by decide) hk
        have := bytes8 s (p + 24) (q + 24) w3 (k - 24) hlt
        rwa [addr_shift p k 24, addr_shift q k 24] at this

/-! ### Reading the signer flag -/

theorem isSigner_ok (acc : Ptr) (s s2 : SvmState) (v : Bool)
    (h : AccountView.isSigner acc s = .ok v s2) :
    s2 = s ∧ v = (s.readU8 (acc + ABI.accIsSignerOffset) != 0) := by
  unfold AccountView.isSigner at h
  simp only [Bind.bind, SolanaM.bind, rawLoadU8, Pure.pure, SolanaM.pure, SvmStep.ok.injEq] at h
  exact ⟨h.2.symm, h.1.symm⟩

theorem isWritable_pure (acc : Ptr) (s s2 : SvmState) (v : Bool)
    (h : AccountView.isWritable acc s = .ok v s2) : s2 = s := by
  unfold AccountView.isWritable at h
  simp only [Bind.bind, SolanaM.bind, rawLoadU8, Pure.pure, SolanaM.pure, SvmStep.ok.injEq] at h
  exact h.2.symm

theorem load64_pure (p : Ptr) (s s2 : SvmState) (v : UInt64) (h : rawLoadU64 p s = .ok v s2) :
    s2 = s ∧ v = s.readU64 p := by
  simp only [rawLoadU64, SvmStep.ok.injEq] at h
  exact ⟨h.2.symm, h.1.symm⟩

theorem pubkeyEq_pure (p q : Ptr) (s s2 : SvmState) (v : Bool) (h : pubkeyEq p q s = .ok v s2) :
    s2 = s := by
  unfold pubkeyEq at h
  by_cases h0 : s.readU64 p = s.readU64 q
  · have e0 : (s.readU64 p != s.readU64 q) = false := by simp [h0]
    by_cases h1 : s.readU64 (p + 8) = s.readU64 (q + 8)
    · have e1 : (s.readU64 (p + 8) != s.readU64 (q + 8)) = false := by simp [h1]
      by_cases h2 : s.readU64 (p + 16) = s.readU64 (q + 16)
      · have e2 : (s.readU64 (p + 16) != s.readU64 (q + 16)) = false := by simp [h2]
        simp only [Bind.bind, SolanaM.bind, rawLoadU64, Pure.pure, SolanaM.pure, e0, e1, e2,
          Bool.false_eq_true, ↓reduceIte, SvmStep.ok.injEq] at h
        exact h.2.symm
      · have e2 : (s.readU64 (p + 16) != s.readU64 (q + 16)) = true := by simp [h2]
        simp only [Bind.bind, SolanaM.bind, rawLoadU64, Pure.pure, SolanaM.pure, e0, e1, e2,
          Bool.false_eq_true, ↓reduceIte, SvmStep.ok.injEq] at h
        exact h.2.symm
    · have e1 : (s.readU64 (p + 8) != s.readU64 (q + 8)) = true := by simp [h1]
      simp only [Bind.bind, SolanaM.bind, rawLoadU64, Pure.pure, SolanaM.pure, e0, e1,
        Bool.false_eq_true, ↓reduceIte, SvmStep.ok.injEq] at h
      exact h.2.symm
  · have e0 : (s.readU64 p != s.readU64 q) = true := by simp [h0]
    simp only [Bind.bind, SolanaM.bind, rawLoadU64, Pure.pure, SolanaM.pure, e0,
      ↓reduceIte, SvmStep.ok.injEq] at h
    exact h.2.symm

/-! ### The private helpers of the program, inlined -/

theorem checkVault_pure (vault progId : Ptr) (s s2 : SvmState)
    (h : (do
            AccountView.requireNonDup vault
            SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
            SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
            SolanaM.require ((← AccountView.dataLen vault) == ProtectedTransfer.vSize)
              Err.invalidAccountData
            SolanaM.require ((← AccountView.readDataU64 vault ProtectedTransfer.offMagic) ==
              ProtectedTransfer.magic) Err.uninitializedAccount) s = .ok () s2) :
    s2 = s := by
  obtain ⟨_, s1, h1, h2⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨-, rfl⟩ := (AccountView.requireNonDup_ok_iff _ _ _ _).mp h1
  obtain ⟨_, s2a, h3, h4⟩ := ProtectedTransfer.Verify.bind_ok h2
  obtain rfl := isWritable_pure _ _ _ _ h3
  obtain ⟨_, s2b, h5, h6⟩ := ProtectedTransfer.Verify.bind_ok h4
  obtain ⟨-, rfl⟩ := ProtectedTransfer.Verify.require_ok h5
  obtain ⟨_, s2c, h7, h8⟩ := ProtectedTransfer.Verify.bind_ok h6
  obtain rfl := pubkeyEq_pure _ _ _ _ _ h7
  obtain ⟨_, s2d, h9, h10⟩ := ProtectedTransfer.Verify.bind_ok h8
  obtain ⟨-, rfl⟩ := ProtectedTransfer.Verify.require_ok h9
  obtain ⟨_, s2e, h11, h12⟩ := ProtectedTransfer.Verify.bind_ok h10
  obtain ⟨rfl, -⟩ := load64_pure _ _ _ _ h11
  obtain ⟨_, s2f, h13, h14⟩ := ProtectedTransfer.Verify.bind_ok h12
  obtain ⟨-, rfl⟩ := ProtectedTransfer.Verify.require_ok h13
  obtain ⟨_, s2g, h15, h16⟩ := ProtectedTransfer.Verify.bind_ok h14
  obtain ⟨rfl, -⟩ := load64_pure _ _ _ _ h15
  obtain ⟨-, rfl⟩ := ProtectedTransfer.Verify.require_ok h16
  rfl

theorem settle_senderOk (vault toRecip toSender : Ptr) (op : UInt8) (senderOk : Bool)
    (s s' : SvmState) (hop : op = ProtectedTransfer.opCancel ∨ op = ProtectedTransfer.opReclaim)
    (h : (do
            let now ← (do
              let buf ← stackAlloc 40
              let rc ← getClock buf
              SolanaM.require (rc == 0) Err.unsupportedSysvar
              loadU64 buf 32)
            let releaseAt ← AccountView.readDataU64 vault ProtectedTransfer.offRelAt
            let amount ← AccountView.readDataU64 vault ProtectedTransfer.offAmount
            let lam ← AccountView.lamports vault
            let (r, sd) ← ProtectedTransfer.payoutStep op senderOk now releaseAt amount lam
            AccountView.writeDataU64 vault ProtectedTransfer.offMagic 0
            AccountView.setLamports vault 0
            (do
              let bal ← AccountView.lamports toRecip
              let nb ← checkedAdd64 bal r
              AccountView.setLamports toRecip nb)
            (do
              let bal ← AccountView.lamports toSender
              let nb ← checkedAdd64 bal sd
              AccountView.setLamports toSender nb)) s = .ok () s') :
    senderOk = true := by
  obtain ⟨now, s1, -, h2⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨rel, s2, -, h3⟩ := ProtectedTransfer.Verify.bind_ok h2
  obtain ⟨amt, s3, -, h4⟩ := ProtectedTransfer.Verify.bind_ok h3
  obtain ⟨lam, s4, -, h5⟩ := ProtectedTransfer.Verify.bind_ok h4
  obtain ⟨pr, s5, h6, -⟩ := ProtectedTransfer.Verify.bind_ok h5
  obtain ⟨r, sd⟩ := pr
  obtain ⟨-, -, c | c | c⟩ := ProtectedTransfer.Verify.payoutStep_ok h6
  · exact c.2.1
  · rcases hop with rfl | rfl
    · exact absurd rfl c.1
    · exact absurd c.2.1 (by decide)
  · exact c.2.2.2.1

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
  unfold ProtectedTransfer.cancel at h
  obtain ⟨vault, s1, h1, h2⟩ := ProtectedTransfer.Verify.bind_ok h
  have hnc : AccountView.nextCursor sender s = .ok vault s1 := h1
  rw [AccountView.nextCursor_exact] at h1
  injection h1 with hv hs
  have hs' : s1 = s := hs.symm
  rw [hs'] at hnc h2
  obtain ⟨_, t1, ha, hb⟩ := ProtectedTransfer.Verify.bind_ok h2
  obtain ⟨-, e1⟩ := (AccountView.requireNonDup_ok_iff _ _ _ _).mp ha
  rw [e1] at hb
  obtain ⟨_, t2, hc1, hd⟩ := ProtectedTransfer.Verify.bind_ok hb
  have e2 : t2 = s := B006.checkVault_pure vault progId _ _ hc1
  rw [e2] at hd
  obtain ⟨_, t3, he, hf⟩ := ProtectedTransfer.Verify.bind_ok hd
  have e3 : t3 = s := B006.isWritable_pure _ _ _ _ he
  rw [e3] at hf
  obtain ⟨_, t4, hg, hh⟩ := ProtectedTransfer.Verify.bind_ok hf
  obtain ⟨-, e4⟩ := ProtectedTransfer.Verify.require_ok hg
  rw [e4] at hh
  obtain ⟨isSender, t5, hi, hj⟩ := ProtectedTransfer.Verify.bind_ok hh
  have e5 : t5 = s := B006.pubkeyEq_pure _ _ _ _ _ hi
  rw [e5] at hi hj
  obtain ⟨signed, t6, hk, hl⟩ := ProtectedTransfer.Verify.bind_ok hj
  obtain ⟨e6, hsig⟩ := B006.isSigner_ok _ _ _ _ hk
  rw [e6] at hl
  have hok : (isSender && signed) = true :=
    B006.settle_senderOk vault sender sender op (isSender && signed) _ _ hop hl
  obtain ⟨hs1, hs2⟩ := Bool.and_eq_true_iff.mp hok
  refine ⟨?_, vault, hnc, ?_⟩
  · have hb0 : (s.readU8 (sender + ABI.accIsSignerOffset) != 0) = true := by
      rw [← hsig]; exact hs2
    simpa using hb0
  · intro k hk32
    exact B006.bytes32 _ _ s s (hs1 ▸ hi) k hk32
