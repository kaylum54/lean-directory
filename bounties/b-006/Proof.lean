import ProtectedTransfer

namespace B006

open Lean Meta Elab Tactic in
/-- Delta-expands the private helpers of `ProtectedTransfer.Program` (`checkVault`, `settle`,
    `readUnixTime`, `credit`) in hypothesis `h`. Only unfolds definitions; the kernel checks the result. -/
elab "unfold_program_private " h:ident : tactic => withMainContext do
  let isTarget (n : Name) : Bool :=
    isPrivateName n && n.toString.startsWith "_private.ProtectedTransfer.Program."
  let fvarId ← getFVarId h
  let ty ← instantiateMVars (← fvarId.getType)
  let ty' ← deltaExpand ty isTarget
  liftMetaTactic1 fun g => g.replaceLocalDeclDefEq fvarId ty'

open LeanSVM ProtectedTransfer.Verify

theorem rd8 {β : Type} {p : Ptr} {f : UInt8 → SolanaM β} {s s' : SvmState} {b : β}
    (h : (rawLoadU8 p >>= f) s = .ok b s') : f (s.readU8 p) s = .ok b s' := by
  obtain ⟨a, s1, h1, h2⟩ := bind_ok h
  simp only [rawLoadU8, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  exact h2

theorem rd64 {β : Type} {p : Ptr} {f : UInt64 → SolanaM β} {s s' : SvmState} {b : β}
    (h : (rawLoadU64 p >>= f) s = .ok b s') : f (s.readU64 p) s = .ok b s' := by
  obtain ⟨a, s1, h1, h2⟩ := bind_ok h
  simp only [rawLoadU64, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  exact h2

theorem nextCursor_ok (acc : AccountView) (s : SvmState) :
    ∃ v, AccountView.nextCursor acc s = .ok v s := by
  unfold AccountView.nextCursor
  simp only [bind, SolanaM.bind, rawLoadU8, rawLoadU64, pure, SolanaM.pure]
  split <;> exact ⟨_, rfl⟩

theorem nextCursor_state {acc v : AccountView} {s s1 : SvmState}
    (h : AccountView.nextCursor acc s = .ok v s1) : s1 = s := by
  obtain ⟨w, hw⟩ := nextCursor_ok acc s
  rw [hw] at h
  cases h
  rfl

/-- `pubkeyEq` only reads, and a `true` answer means all four 8-byte words match. -/
theorem pubkeyEq_ok {p q : Ptr} {s s' : SvmState} {b : Bool}
    (h : pubkeyEq p q s = .ok b s') :
    s' = s ∧ (b = true → s.readU64 p = s.readU64 q ∧ s.readU64 (p + 8) = s.readU64 (q + 8) ∧
      s.readU64 (p + 16) = s.readU64 (q + 16) ∧ s.readU64 (p + 24) = s.readU64 (q + 24)) := by
  unfold pubkeyEq at h
  have h := rd64 h
  have h := rd64 h
  try dsimp only at h
  by_cases e0 : s.readU64 p = s.readU64 q
  · simp only [e0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    have h := rd64 h
    have h := rd64 h
    try dsimp only at h
    by_cases e1 : s.readU64 (p + 8) = s.readU64 (q + 8)
    · simp only [e1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      have h := rd64 h
      have h := rd64 h
      try dsimp only at h
      by_cases e2 : s.readU64 (p + 16) = s.readU64 (q + 16)
      · simp only [e2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        have h := rd64 h
        have h := rd64 h
        have h := pure_ok h
        obtain ⟨hb, rfl⟩ := h
        refine ⟨rfl, fun hbt => ⟨e0, e1, e2, ?_⟩⟩
        subst hb
        simpa using hbt
      · simp only [bne_iff_ne, ne_eq, e2, not_false_eq_true, ↓reduceIte] at h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        simp
    · simp only [bne_iff_ne, ne_eq, e1, not_false_eq_true, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := pure_ok h
      simp
  · simp only [bne_iff_ne, ne_eq, e0, not_false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    simp

/-- The little-endian word `readU64` builds from eight bytes. -/
def W (x0 x1 x2 x3 x4 x5 x6 x7 : UInt8) : UInt64 :=
  (x0.toUInt32 ||| x1.toUInt32 <<< 8 ||| x2.toUInt32 <<< 16 ||| x3.toUInt32 <<< 24).toUInt64 |||
    (x4.toUInt32 ||| x5.toUInt32 <<< 8 ||| x6.toUInt32 <<< 16 ||| x7.toUInt32 <<< 24).toUInt64 <<< 32

theorem readU64_eq_W (s : SvmState) (a : UInt64) :
    s.readU64 a = W (s.mem a) (s.mem (a + 1)) (s.mem (a + 2)) (s.mem (a + 3)) (s.mem (a + 4))
      (s.mem (a + 5)) (s.mem (a + 6)) (s.mem (a + 7)) := by
  simp only [SvmState.readU64, SvmState.readU32, W, UInt64.add_assoc]
  rfl

/-- Bit `8 * i + j` of the word is bit `j` of byte `i`. -/
theorem W_bits (x0 x1 x2 x3 x4 x5 x6 x7 : UInt8) (j : Nat) (hj : j < 8) :
    (W x0 x1 x2 x3 x4 x5 x6 x7).toBitVec.getLsbD j = x0.toBitVec.getLsbD j ∧
    (W x0 x1 x2 x3 x4 x5 x6 x7).toBitVec.getLsbD (8 + j) = x1.toBitVec.getLsbD j ∧
    (W x0 x1 x2 x3 x4 x5 x6 x7).toBitVec.getLsbD (16 + j) = x2.toBitVec.getLsbD j ∧
    (W x0 x1 x2 x3 x4 x5 x6 x7).toBitVec.getLsbD (24 + j) = x3.toBitVec.getLsbD j ∧
    (W x0 x1 x2 x3 x4 x5 x6 x7).toBitVec.getLsbD (32 + j) = x4.toBitVec.getLsbD j ∧
    (W x0 x1 x2 x3 x4 x5 x6 x7).toBitVec.getLsbD (40 + j) = x5.toBitVec.getLsbD j ∧
    (W x0 x1 x2 x3 x4 x5 x6 x7).toBitVec.getLsbD (48 + j) = x6.toBitVec.getLsbD j ∧
    (W x0 x1 x2 x3 x4 x5 x6 x7).toBitVec.getLsbD (56 + j) = x7.toBitVec.getLsbD j := by
  rcases j with _|_|_|_|_|_|_|_|n
  all_goals try (exfalso; omega)
  all_goals
    simp only [W, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
      UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
      BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft,
      BitVec.toNat_umod, UInt32.toNat_toBitVec, UInt64.toNat_toBitVec]
    simp

/-- Equal words have equal bytes. -/
theorem W_inj {x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 : UInt8}
    (h : W x0 x1 x2 x3 x4 x5 x6 x7 = W y0 y1 y2 y3 y4 y5 y6 y7) :
    x0 = y0 ∧ x1 = y1 ∧ x2 = y2 ∧ x3 = y3 ∧ x4 = y4 ∧ x5 = y5 ∧ x6 = y6 ∧ x7 = y7 := by
  have hb : ∀ j, j < 8 → _ := fun j hj => And.intro (W_bits x0 x1 x2 x3 x4 x5 x6 x7 j hj)
    (W_bits y0 y1 y2 y3 y4 y5 y6 y7 j hj)
  rw [h] at hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj;
     obtain ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7⟩, ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩⟩ := hb j hj
     first
     | exact a0.symm.trans b0 | exact a1.symm.trans b1 | exact a2.symm.trans b2
     | exact a3.symm.trans b3 | exact a4.symm.trans b4 | exact a5.symm.trans b5
     | exact a6.symm.trans b6 | exact a7.symm.trans b7)

/-- Equal 8-byte words have equal bytes, at normalised addresses. -/
theorem word_bytes {s : SvmState} {a b : UInt64} (h : s.readU64 a = s.readU64 b) :
    s.mem a = s.mem b ∧ s.mem (a + 1) = s.mem (b + 1) ∧ s.mem (a + 2) = s.mem (b + 2) ∧
    s.mem (a + 3) = s.mem (b + 3) ∧ s.mem (a + 4) = s.mem (b + 4) ∧ s.mem (a + 5) = s.mem (b + 5) ∧
    s.mem (a + 6) = s.mem (b + 6) ∧ s.mem (a + 7) = s.mem (b + 7) := by
  rw [readU64_eq_W, readU64_eq_W] at h
  exact W_inj h

theorem ld64 {p : Ptr} {s t : SvmState} {v : UInt64} (h : rawLoadU64 p s = .ok v t) :
    v = s.readU64 p ∧ t = s := by
  simp only [rawLoadU64, SvmStep.ok.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem nonDup_ok {acc : AccountView} {e : UInt64} {s t : SvmState} {u : Unit}
    (h : AccountView.requireNonDup acc e s = .ok u t) : t = s := by
  unfold AccountView.requireNonDup at h
  exact (require_ok (rd8 h)).2

theorem isWritable_ok {acc : AccountView} {s t : SvmState} {v : Bool}
    (h : AccountView.isWritable acc s = .ok v t) : t = s := by
  unfold AccountView.isWritable at h
  have h1 := rd8 h
  exact (pure_ok h1).2

theorem isSigner_ok {acc : AccountView} {s t : SvmState} {v : Bool}
    (h : AccountView.isSigner acc s = .ok v t) :
    v = (s.readU8 (acc + ABI.accIsSignerOffset) != 0) ∧ t = s := by
  unfold AccountView.isSigner at h
  have h1 := rd8 h
  have := pure_ok h1
  exact ⟨this.1.symm, this.2⟩

/-- Four equal words give 32 equal bytes. -/
theorem key_bytes {s : SvmState} {p q : UInt64}
    (h0 : s.readU64 p = s.readU64 q) (h1 : s.readU64 (p + 8) = s.readU64 (q + 8))
    (h2 : s.readU64 (p + 16) = s.readU64 (q + 16)) (h3 : s.readU64 (p + 24) = s.readU64 (q + 24)) :
    ∀ k : UInt64, k < 32 → s.readU8 (p + k) = s.readU8 (q + k) := by
  intro k hk
  have w0 := word_bytes h0
  have w1 := word_bytes h1
  have w2 := word_bytes h2
  have w3 := word_bytes h3
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at w1 w2 w3
  obtain ⟨n, hn⟩ : ∃ n, k.toNat = n := ⟨_, rfl⟩
  have hk' : n < 32 := by rw [← hn]; exact UInt64.lt_iff_toNat_lt.mp hk
  have hkn : k = UInt64.ofNat n := by rw [← hn]; simp
  subst hkn
  simp only [SvmState.readU8]
  rcases n with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|n
  all_goals try (exfalso; omega)
  all_goals simp only [Nat.reduceAdd, UInt64.reduceOfNat, UInt64.add_zero] at hk ⊢
  all_goals first
    | exact w0.1 | exact w0.2.1 | exact w0.2.2.1 | exact w0.2.2.2.1 | exact w0.2.2.2.2.1
    | exact w0.2.2.2.2.2.1 | exact w0.2.2.2.2.2.2.1 | exact w0.2.2.2.2.2.2.2
    | exact w1.1 | exact w1.2.1 | exact w1.2.2.1 | exact w1.2.2.2.1 | exact w1.2.2.2.2.1
    | exact w1.2.2.2.2.2.1 | exact w1.2.2.2.2.2.2.1 | exact w1.2.2.2.2.2.2.2
    | exact w2.1 | exact w2.2.1 | exact w2.2.2.1 | exact w2.2.2.2.1 | exact w2.2.2.2.2.1
    | exact w2.2.2.2.2.2.1 | exact w2.2.2.2.2.2.2.1 | exact w2.2.2.2.2.2.2.2
    | exact w3.1 | exact w3.2.1 | exact w3.2.2.1 | exact w3.2.2.2.1 | exact w3.2.2.2.2.1
    | exact w3.2.2.2.2.2.1 | exact w3.2.2.2.2.2.2.1 | exact w3.2.2.2.2.2.2.2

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
  -- vault ← nextCursor sender
  obtain ⟨vault, s1, hnc, k1⟩ := Verify.bind_ok h
  obtain rfl := B006.nextCursor_state hnc
  -- requireNonDup sender
  obtain ⟨_, s2, g2, k2⟩ := Verify.bind_ok k1
  obtain rfl := B006.nonDup_ok g2
  -- checkVault vault progId (reads only)
  obtain ⟨_, s3, g3, k3⟩ := Verify.bind_ok k2
  unfold_program_private g3
  have hs3 : s3 = s2 := by
    unfold AccountView.dataLen AccountView.readDataU64 at g3
    obtain ⟨_, t1, g, c1⟩ := Verify.bind_ok g3
    obtain rfl := B006.nonDup_ok g
    obtain ⟨_, t2, g, c2⟩ := Verify.bind_ok c1
    obtain rfl := B006.isWritable_ok g
    obtain ⟨_, t3, g, c3⟩ := Verify.bind_ok c2
    obtain ⟨-, rfl⟩ := Verify.require_ok g
    obtain ⟨_, t4, g, c4⟩ := Verify.bind_ok c3
    obtain rfl := (B006.pubkeyEq_ok g).1
    obtain ⟨_, t5, g, c5⟩ := Verify.bind_ok c4
    obtain ⟨-, rfl⟩ := Verify.require_ok g
    obtain ⟨_, t6, g, c6⟩ := Verify.bind_ok c5
    obtain ⟨-, rfl⟩ := B006.ld64 g
    obtain ⟨_, t7, g, c7⟩ := Verify.bind_ok c6
    obtain ⟨-, rfl⟩ := Verify.require_ok g
    obtain ⟨_, t8, g, c8⟩ := Verify.bind_ok c7
    obtain ⟨-, rfl⟩ := B006.ld64 g
    exact (Verify.require_ok c8).2
  subst hs3
  -- require (← isWritable sender)
  obtain ⟨_, s4, g4, k4⟩ := Verify.bind_ok k3
  obtain rfl := B006.isWritable_ok g4
  obtain ⟨_, s5, g5, k5⟩ := Verify.bind_ok k4
  obtain ⟨-, rfl⟩ := Verify.require_ok g5
  -- isSender ← pubkeyEq (stored sender) (sender key)
  obtain ⟨isSender, s6, g6, k6⟩ := Verify.bind_ok k5
  obtain ⟨rfl, hkey⟩ := B006.pubkeyEq_ok g6
  -- signed ← isSigner sender
  obtain ⟨signed, s7, g7, k7⟩ := Verify.bind_ok k6
  obtain ⟨hsig, rfl⟩ := B006.isSigner_ok g7
  -- settle: payoutStep needs (isSender && signed) for cancel and reclaim
  unfold_program_private k7
  obtain ⟨now, u1, -, k8⟩ := Verify.bind_ok k7
  obtain ⟨rel, u2, -, k9⟩ := Verify.bind_ok k8
  obtain ⟨amt, u3, -, k10⟩ := Verify.bind_ok k9
  obtain ⟨lam, u4, -, k11⟩ := Verify.bind_ok k10
  obtain ⟨pay, u5, gp, -⟩ := Verify.bind_ok k11
  have hok : (isSender && signed) = true := by
    rcases hop with rfl | rfl
    · exact (Verify.cancel_requires_sender gp).1
    · exact (Verify.reclaim_requires_sender_and_delay gp).1
  rw [Bool.and_eq_true] at hok
  obtain ⟨hS, hG⟩ := hok
  obtain ⟨e0, e1, e2, e3⟩ := hkey hS
  refine ⟨?_, vault, hnc, B006.key_bytes e0 e1 e2 e3⟩
  rw [hsig] at hG
  simpa using hG

