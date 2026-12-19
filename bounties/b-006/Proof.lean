import ProtectedTransfer

/-!
Proof for Lean Directory bounty b-006 (noventia-protected-transfer):
the cancel/reclaim handler succeeds only if the stored sender signed.

`cancel` (Program.lean:161) reads the vault slot after the sender,
checks the vault, then computes `isSender` (stored sender key equals the
sender slot key, via `pubkeyEq`) and `signed` (the sender slot's signer
byte), and passes `isSender && signed` to the private `settle`, which
feeds it to `payoutStep` as `senderOk`.  For both `opCancel` and
`opReclaim`, `payoutStep` requires `senderOk`, so success forces both
flags true.  Every check before `settle` is read-only, so the signer
byte and the 32 stored-sender bytes already match in the initial state.
-/

open LeanSVM
open ProtectedTransfer

namespace B006Aux

/-- A successful `pubkeyEq` returning `true` means all four 8-byte chunks
    of the two 32-byte keys agree, and the state is unchanged.
    (Adapted from the b-017 preparation lemmas for the same repo.) -/
theorem pubkeyEq_true_chunks {p1 p2 : Ptr} {s s' : SvmState}
    (h : pubkeyEq p1 p2 s = .ok true s') :
    s' = s ∧
      s.readU64 p1 = s.readU64 p2 ∧
      s.readU64 (p1 + 8) = s.readU64 (p2 + 8) ∧
      s.readU64 (p1 + 16) = s.readU64 (p2 + 16) ∧
      s.readU64 (p1 + 24) = s.readU64 (p2 + 24) := by
  unfold pubkeyEq at h
  obtain ⟨a0, s₁, ha0, h⟩ := Verify.bind_ok h
  unfold rawLoadU64 at ha0; cases ha0
  obtain ⟨b0, s₂, hb0, h⟩ := Verify.bind_ok h
  unfold rawLoadU64 at hb0; cases hb0
  by_cases h0 : s.readU64 p1 = s.readU64 p2
  · have hne : (s.readU64 p1 != s.readU64 p2) = false := by simp [h0]
    rw [hne] at h
    obtain ⟨a1, s₃, ha1, h⟩ := Verify.bind_ok h
    unfold rawLoadU64 at ha1; cases ha1
    obtain ⟨b1, s₄, hb1, h⟩ := Verify.bind_ok h
    unfold rawLoadU64 at hb1; cases hb1
    by_cases h1 : s.readU64 (p1 + 8) = s.readU64 (p2 + 8)
    · have hne1 : (s.readU64 (p1 + 8) != s.readU64 (p2 + 8)) = false := by
        simp [h1]
      rw [hne1] at h
      obtain ⟨a2, s₅, ha2, h⟩ := Verify.bind_ok h
      unfold rawLoadU64 at ha2; cases ha2
      obtain ⟨b2, s₆, hb2, h⟩ := Verify.bind_ok h
      unfold rawLoadU64 at hb2; cases hb2
      by_cases h2 : s.readU64 (p1 + 16) = s.readU64 (p2 + 16)
      · have hne2 : (s.readU64 (p1 + 16) != s.readU64 (p2 + 16)) = false := by
          simp [h2]
        rw [hne2] at h
        obtain ⟨a3, s₇, ha3, h⟩ := Verify.bind_ok h
        unfold rawLoadU64 at ha3; cases ha3
        obtain ⟨b3, s₈, hb3, h⟩ := Verify.bind_ok h
        unfold rawLoadU64 at hb3; cases hb3
        obtain ⟨hbeq, hs⟩ := Verify.pure_ok h
        exact ⟨hs, h0, h1, h2, beq_iff_eq.mp hbeq⟩
      · have hne2 : (s.readU64 (p1 + 16) != s.readU64 (p2 + 16)) = true := by
          simp [h2]
        rw [hne2] at h
        simp only [↓reduceIte, Pure.pure, SolanaM.pure] at h
        cases h
    · have hne1 : (s.readU64 (p1 + 8) != s.readU64 (p2 + 8)) = true := by
        simp [h1]
      rw [hne1] at h
      simp only [↓reduceIte, Pure.pure, SolanaM.pure] at h
      cases h
  · have hne : (s.readU64 p1 != s.readU64 p2) = true := by simp [h0]
    rw [hne] at h
    simp only [↓reduceIte, Pure.pure, SolanaM.pure] at h
    cases h

/-- `pubkeyEq` never changes the state, whatever it returns. -/
theorem pubkeyEq_state {p1 p2 : Ptr} {b : Bool} {s s' : SvmState}
    (h : pubkeyEq p1 p2 s = .ok b s') : s' = s := by
  unfold pubkeyEq at h
  obtain ⟨a0, s₁, ha0, h⟩ := Verify.bind_ok h
  unfold rawLoadU64 at ha0; cases ha0
  obtain ⟨b0, s₂, hb0, h⟩ := Verify.bind_ok h
  unfold rawLoadU64 at hb0; cases hb0
  by_cases h0 : s.readU64 p1 = s.readU64 p2
  · rw [show (s.readU64 p1 != s.readU64 p2) = false by simp [h0]] at h
    obtain ⟨a1, s₃, ha1, h⟩ := Verify.bind_ok h
    unfold rawLoadU64 at ha1; cases ha1
    obtain ⟨b1, s₄, hb1, h⟩ := Verify.bind_ok h
    unfold rawLoadU64 at hb1; cases hb1
    by_cases h1 : s.readU64 (p1 + 8) = s.readU64 (p2 + 8)
    · rw [show (s.readU64 (p1 + 8) != s.readU64 (p2 + 8)) = false by
        simp [h1]] at h
      obtain ⟨a2, s₅, ha2, h⟩ := Verify.bind_ok h
      unfold rawLoadU64 at ha2; cases ha2
      obtain ⟨b2, s₆, hb2, h⟩ := Verify.bind_ok h
      unfold rawLoadU64 at hb2; cases hb2
      by_cases h2 : s.readU64 (p1 + 16) = s.readU64 (p2 + 16)
      · rw [show (s.readU64 (p1 + 16) != s.readU64 (p2 + 16)) = false by
          simp [h2]] at h
        obtain ⟨a3, s₇, ha3, h⟩ := Verify.bind_ok h
        unfold rawLoadU64 at ha3; cases ha3
        obtain ⟨b3, s₈, hb3, h⟩ := Verify.bind_ok h
        unfold rawLoadU64 at hb3; cases hb3
        exact (Verify.pure_ok h).2
      · rw [show (s.readU64 (p1 + 16) != s.readU64 (p2 + 16)) = true by
          simp [h2]] at h
        simp only [↓reduceIte, Pure.pure, SolanaM.pure] at h
        cases h; rfl
    · rw [show (s.readU64 (p1 + 8) != s.readU64 (p2 + 8)) = true by
        simp [h1]] at h
      simp only [↓reduceIte, Pure.pure, SolanaM.pure] at h
      cases h; rfl
  · rw [show (s.readU64 p1 != s.readU64 p2) = true by simp [h0]] at h
    simp only [↓reduceIte, Pure.pure, SolanaM.pure] at h
    cases h; rfl

theorem isWritable_state {acc : AccountView} {b : Bool} {s s' : SvmState}
    (h : AccountView.isWritable acc s = .ok b s') : s' = s := by
  unfold AccountView.isWritable rawLoadU8 at h
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at h
  cases h; rfl

theorem isSigner_ok {acc : AccountView} {b : Bool} {s s' : SvmState}
    (h : AccountView.isSigner acc s = .ok b s') :
    s' = s ∧ b = (s.readU8 (acc + ABI.accIsSignerOffset) != 0) := by
  unfold AccountView.isSigner rawLoadU8 at h
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at h
  cases h
  exact ⟨rfl, rfl⟩

theorem dataLen_state {acc : AccountView} {n : UInt64} {s s' : SvmState}
    (h : AccountView.dataLen acc s = .ok n s') : s' = s := by
  unfold AccountView.dataLen rawLoadU64 at h
  cases h; rfl

theorem readDataU64_state {acc : AccountView} {off n : UInt64}
    {s s' : SvmState}
    (h : AccountView.readDataU64 acc off s = .ok n s') : s' = s := by
  unfold AccountView.readDataU64 rawLoadU64 at h
  cases h; rfl

theorem requireNonDup_state {acc : AccountView} {s s' : SvmState}
    (h : (AccountView.requireNonDup acc) s = .ok () s') : s' = s :=
  ((AccountView.requireNonDup_ok_iff acc _ s s').mp h).2

theorem nextCursor_state {acc nxt : AccountView} {s s' : SvmState}
    (h : AccountView.nextCursor acc s = .ok nxt s') : s' = s := by
  rw [AccountView.nextCursor_exact] at h
  cases h
  rfl

theorem u64_add_assoc (a b c : UInt64) : a + b + c = a + (b + c) := by
  apply UInt64.toNat_inj.mp
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  simp only [UInt64.toNat_add]
  omega

/-- Bits of a byte above bit 7 are zero. -/
theorem byte_testBit_high (a : UInt8) (j : Nat) (hj : 8 ≤ j) :
    a.toNat.testBit j = false := by
  have h1 : (2 : Nat) ^ 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
  have hlt : a.toNat < 2 ^ j := by have := a.toNat_lt; omega
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]

/-- Byte `j` of a little-endian `readU64`, bit by bit. -/
theorem byte_testBit (s : SvmState) (p : Ptr) (j i : Nat)
    (hj : j < 8) (hi : i < 8) :
    (s.readU8 (p + UInt64.ofNat j)).toNat.testBit i =
      (s.readU64 p).toNat.testBit (8 * j + i) := by
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨
      j = 7 := by omega
  have hic : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 := by omega
  rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hic with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [SvmState.readU64, SvmState.readU32, SvmState.readU8,
      UInt64.toNat_or, UInt32.toNat_or, UInt64.toNat_shiftLeft,
      UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt32.toNat_toUInt64,
      show (UInt32.toNat 8 % 32) = 8 from rfl,
      show (UInt32.toNat 16 % 32) = 16 from rfl,
      show (UInt32.toNat 24 % 32) = 24 from rfl,
      show (UInt64.toNat 32 % 64) = 32 from rfl] <;>
    simp only [Nat.testBit_or, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft] <;>
    simp [byte_testBit_high,
      show ∀ a : UInt64, a + 4 + 1 = a + 5 from
        fun a => by rw [u64_add_assoc, show (4 : UInt64) + 1 = 5 from by decide],
      show ∀ a : UInt64, a + 4 + 2 = a + 6 from
        fun a => by rw [u64_add_assoc, show (4 : UInt64) + 2 = 6 from by decide],
      show ∀ a : UInt64, a + 4 + 3 = a + 7 from
        fun a => by rw [u64_add_assoc, show (4 : UInt64) + 3 = 7 from by decide]]

/-- Equal 8-byte chunks have equal bytes. -/
theorem byte_eq_of_readU64_eq {s : SvmState} {p q : Ptr}
    (h : s.readU64 p = s.readU64 q) (j : Nat) (hj : j < 8) :
    s.readU8 (p + UInt64.ofNat j) = s.readU8 (q + UInt64.ofNat j) := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · rw [byte_testBit s p j i hj hi, byte_testBit s q j i hj hi, h]
  · have hi8 : 8 ≤ i := by omega
    rw [byte_testBit_high _ i hi8, byte_testBit_high _ i hi8]

/-- For Cancel and Reclaim, `payoutStep` requires the `senderOk` flag. -/
theorem payoutStep_ok_senderOk {op : UInt8} {b : Bool}
    {now rel amt lam : UInt64} {t t' : SvmState} {r : UInt64 × UInt64}
    (h : payoutStep op b now rel amt lam t = .ok r t')
    (hop : op = opCancel ∨ op = opReclaim) : b = true := by
  unfold payoutStep at h
  obtain ⟨_, t1, _, h⟩ := Verify.bind_ok h
  rcases hop with rfl | rfl
  · rw [ite_eq_left (by decide : (opCancel == opCancel) = true)] at h
    obtain ⟨_, t2, hreq, -⟩ := Verify.bind_ok h
    exact (Verify.require_ok hreq).1
  · rw [ite_eq_right (by decide : ¬ (opReclaim == opCancel) = true),
      ite_eq_right (by decide : ¬ (opReclaim == opRelease) = true),
      ite_eq_left (by decide : (opReclaim == opReclaim) = true)] at h
    obtain ⟨_, t2, hreq, -⟩ := Verify.bind_ok h
    exact (Verify.require_ok hreq).1

end B006Aux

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
  obtain ⟨vault, s1, hvault, h⟩ := Verify.bind_ok h
  obtain ⟨_, s2, hnd, h⟩ := Verify.bind_ok h
  -- checkVault vault progId (private; body via definitional `change`)
  obtain ⟨_, s3, hcv, h⟩ := Verify.bind_ok h
  change (do
    AccountView.requireNonDup vault
    SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId)
      Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen vault) == vSize)
      Err.invalidAccountData
    SolanaM.require ((← AccountView.readDataU64 vault offMagic) == magic)
      Err.uninitializedAccount) s2 = .ok () s3 at hcv
  obtain ⟨_, t1, ht1, hcv⟩ := Verify.bind_ok hcv
  obtain ⟨_, t2, ht2, hcv⟩ := Verify.bind_ok hcv
  obtain ⟨_, t3, ht3, hcv⟩ := Verify.bind_ok hcv
  obtain ⟨_, t4, ht4, hcv⟩ := Verify.bind_ok hcv
  obtain ⟨_, t5, ht5, hcv⟩ := Verify.bind_ok hcv
  obtain ⟨_, t6, ht6, hcv⟩ := Verify.bind_ok hcv
  obtain ⟨_, t7, ht7, hcv⟩ := Verify.bind_ok hcv
  obtain ⟨_, t8, ht8, hcv⟩ := Verify.bind_ok hcv
  have hcv_state : s3 = s2 := by
    rw [(Verify.require_ok hcv).2, B006Aux.readDataU64_state ht8,
      (Verify.require_ok ht7).2, B006Aux.dataLen_state ht6,
      (Verify.require_ok ht5).2, B006Aux.pubkeyEq_state ht4,
      (Verify.require_ok ht3).2, B006Aux.isWritable_state ht2,
      B006Aux.requireNonDup_state ht1]
  -- require (isWritable sender)
  obtain ⟨_, s4, hw, h⟩ := Verify.bind_ok h
  obtain ⟨_, s5, hwr, h⟩ := Verify.bind_ok h
  -- isSender ← pubkeyEq storedSender sender.key
  obtain ⟨isSender, s6, hpk, h⟩ := Verify.bind_ok h
  -- signed ← isSigner sender
  obtain ⟨signed, s7, hsign, h⟩ := Verify.bind_ok h
  -- settle vault sender sender op (isSender && signed): invert its
  -- binds directly; the payoutStep step forces the flag
  obtain ⟨now, u1, _, h⟩ := Verify.bind_ok h
  obtain ⟨releaseAt, u2, _, h⟩ := Verify.bind_ok h
  obtain ⟨amount, u3, _, h⟩ := Verify.bind_ok h
  obtain ⟨lam, u4, _, h⟩ := Verify.bind_ok h
  obtain ⟨⟨r, s_⟩, u5, hpay, -⟩ := Verify.bind_ok h
  have hok : (isSender && signed) = true :=
    B006Aux.payoutStep_ok_senderOk hpay hop
  obtain ⟨hisSender, hsigned⟩ := Bool.and_eq_true_iff.mp hok
  -- every check before settle is read-only: s7 = s
  have hs1 : s1 = s := B006Aux.nextCursor_state hvault
  have hs5 : s5 = s := by
    rw [(Verify.require_ok hwr).2, B006Aux.isWritable_state hw, hcv_state,
      B006Aux.requireNonDup_state hnd, hs1]
  have hs6 : s6 = s := by
    rw [B006Aux.pubkeyEq_state hpk, hs5]
  -- signer byte in the initial state
  obtain ⟨hsign_state, hsign_val⟩ := B006Aux.isSigner_ok hsign
  rw [hs6] at hsign_val
  have hsigner : s.readU8 (sender + ABI.accIsSignerOffset) ≠ 0 := by
    intro hz
    rw [hz] at hsign_val
    simp [hsigned] at hsign_val
  -- stored sender key chunks in the initial state
  rw [hs5, hisSender] at hpk
  obtain ⟨-, c0, c1, c2, c3⟩ := B006Aux.pubkeyEq_true_chunks hpk
  refine ⟨hsigner, vault, ?_, ?_⟩
  · rw [hs1] at hvault
    exact hvault
  · intro k hk
    have hk32 : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
    have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by
      have hkn : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 ∨ k.toNat = 8 ∨ k.toNat = 9 ∨ k.toNat = 10 ∨ k.toNat = 11 ∨ k.toNat = 12 ∨ k.toNat = 13 ∨ k.toNat = 14 ∨ k.toNat = 15 ∨ k.toNat = 16 ∨ k.toNat = 17 ∨ k.toNat = 18 ∨ k.toNat = 19 ∨ k.toNat = 20 ∨ k.toNat = 21 ∨ k.toNat = 22 ∨ k.toNat = 23 ∨ k.toNat = 24 ∨ k.toNat = 25 ∨ k.toNat = 26 ∨ k.toNat = 27 ∨ k.toNat = 28 ∨ k.toNat = 29 ∨ k.toNat = 30 ∨ k.toNat = 31 := by omega
      rcases hkn with h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h | h <;>
        first
          | (left; exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; left; exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; left; exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; left;
              exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; left;
              exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; left;
              exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; left;
              exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; left;
              exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; right; left;
              exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; right; right;
              left; exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; right; right;
              right; left; exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; right; right;
              right; right; left; exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; right; right;
              right; right; right; left;
              exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; right; right;
              right; right; right; right; left;
              exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; left;
              exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; left;
              exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; right; left;
              exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; right; right; left;
              exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; right; right; right;
              left; exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; right; right; right;
              right; left; exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; right; right; right;
              right; right; left; exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; right; right; right;
              right; right; right; left;
              exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; right; right; right;
              right; right; right; right; left;
              exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; left;
              exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; left;
              exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; right; left;
              exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; right; right; left;
              exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; right; right; right;
              left; exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; right; right; right;
              right; left; exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; right; right; right;
              right; right; left; exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; right; right; right;
              right; right; right; left;
              exact UInt64.toNat_inj.mp (by rw [h]; rfl))
          | (right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; right; right; right;
              right; right; right; right; right; right; right; right; right;
              right; right; right; right;
              exact UInt64.toNat_inj.mp (by rw [h]; rfl))
    rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have e := B006Aux.byte_eq_of_readU64_eq c0 0 (by omega)
      rwa [show UInt64.ofNat 0 = (0 : UInt64) from by decide] at e
    · have e := B006Aux.byte_eq_of_readU64_eq c0 1 (by omega)
      rwa [show UInt64.ofNat 1 = (1 : UInt64) from by decide] at e
    · have e := B006Aux.byte_eq_of_readU64_eq c0 2 (by omega)
      rwa [show UInt64.ofNat 2 = (2 : UInt64) from by decide] at e
    · have e := B006Aux.byte_eq_of_readU64_eq c0 3 (by omega)
      rwa [show UInt64.ofNat 3 = (3 : UInt64) from by decide] at e
    · have e := B006Aux.byte_eq_of_readU64_eq c0 4 (by omega)
      rwa [show UInt64.ofNat 4 = (4 : UInt64) from by decide] at e
    · have e := B006Aux.byte_eq_of_readU64_eq c0 5 (by omega)
      rwa [show UInt64.ofNat 5 = (5 : UInt64) from by decide] at e
    · have e := B006Aux.byte_eq_of_readU64_eq c0 6 (by omega)
      rwa [show UInt64.ofNat 6 = (6 : UInt64) from by decide] at e
    · have e := B006Aux.byte_eq_of_readU64_eq c0 7 (by omega)
      rwa [show UInt64.ofNat 7 = (7 : UInt64) from by decide] at e
    · have e := B006Aux.byte_eq_of_readU64_eq c1 0 (by omega)
      simp only [show UInt64.ofNat 0 = (0 : UInt64) from by decide,
        show ∀ a : UInt64, a + 8 + 0 = a + 8 from
          fun a => by rw [B006Aux.u64_add_assoc,
            show (8 : UInt64) + 0 = 8 from by decide]] at e
      exact e
    · simp only [show ∀ a : UInt64, a + 9 = a + 8 + 1 from
        fun a => by rw [show (9 : UInt64) = 8 + 1 from by decide,
          ← B006Aux.u64_add_assoc]]
      have e := B006Aux.byte_eq_of_readU64_eq c1 1 (by omega)
      rwa [show UInt64.ofNat 1 = (1 : UInt64) from by decide] at e
    · simp only [show ∀ a : UInt64, a + 10 = a + 8 + 2 from
        fun a => by rw [show (10 : UInt64) = 8 + 2 from by decide,
          ← B006Aux.u64_add_assoc]]
      have e := B006Aux.byte_eq_of_readU64_eq c1 2 (by omega)
      rwa [show UInt64.ofNat 2 = (2 : UInt64) from by decide] at e
    · simp only [show ∀ a : UInt64, a + 11 = a + 8 + 3 from
        fun a => by rw [show (11 : UInt64) = 8 + 3 from by decide,
          ← B006Aux.u64_add_assoc]]
      have e := B006Aux.byte_eq_of_readU64_eq c1 3 (by omega)
      rwa [show UInt64.ofNat 3 = (3 : UInt64) from by decide] at e
    · simp only [show ∀ a : UInt64, a + 12 = a + 8 + 4 from
        fun a => by rw [show (12 : UInt64) = 8 + 4 from by decide,
          ← B006Aux.u64_add_assoc]]
      have e := B006Aux.byte_eq_of_readU64_eq c1 4 (by omega)
      rwa [show UInt64.ofNat 4 = (4 : UInt64) from by decide] at e
    · simp only [show ∀ a : UInt64, a + 13 = a + 8 + 5 from
        fun a => by rw [show (13 : UInt64) = 8 + 5 from by decide,
          ← B006Aux.u64_add_assoc]]
      have e := B006Aux.byte_eq_of_readU64_eq c1 5 (by omega)
      rwa [show UInt64.ofNat 5 = (5 : UInt64) from by decide] at e
    · simp only [show ∀ a : UInt64, a + 14 = a + 8 + 6 from
        fun a => by rw [show (14 : UInt64) = 8 + 6 from by decide,
          ← B006Aux.u64_add_assoc]]
      have e := B006Aux.byte_eq_of_readU64_eq c1 6 (by omega)
      rwa [show UInt64.ofNat 6 = (6 : UInt64) from by decide] at e
    · simp only [show ∀ a : UInt64, a + 15 = a + 8 + 7 from
        fun a => by rw [show (15 : UInt64) = 8 + 7 from by decide,
          ← B006Aux.u64_add_assoc]]
      have e := B006Aux.byte_eq_of_readU64_eq c1 7 (by omega)
      rwa [show UInt64.ofNat 7 = (7 : UInt64) from by decide] at e
    · have e := B006Aux.byte_eq_of_readU64_eq c2 0 (by omega)
      simp only [show UInt64.ofNat 0 = (0 : UInt64) from by decide,
        show ∀ a : UInt64, a + 16 + 0 = a + 16 from
          fun a => by rw [B006Aux.u64_add_assoc,
            show (16 : UInt64) + 0 = 16 from by decide]] at e
      exact e
    · simp only [show ∀ a : UInt64, a + 17 = a + 16 + 1 from
        fun a => by rw [show (17 : UInt64) = 16 + 1 from by decide,
          ← B006Aux.u64_add_assoc]]
      have e := B006Aux.byte_eq_of_readU64_eq c2 1 (by omega)
      rwa [show UInt64.ofNat 1 = (1 : UInt64) from by decide] at e
    · simp only [show ∀ a : UInt64, a + 18 = a + 16 + 2 from
        fun a => by rw [show (18 : UInt64) = 16 + 2 from by decide,
          ← B006Aux.u64_add_assoc]]
      have e := B006Aux.byte_eq_of_readU64_eq c2 2 (by omega)
      rwa [show UInt64.ofNat 2 = (2 : UInt64) from by decide] at e
    · simp only [show ∀ a : UInt64, a + 19 = a + 16 + 3 from
        fun a => by rw [show (19 : UInt64) = 16 + 3 from by decide,
          ← B006Aux.u64_add_assoc]]
      have e := B006Aux.byte_eq_of_readU64_eq c2 3 (by omega)
      rwa [show UInt64.ofNat 3 = (3 : UInt64) from by decide] at e
    · simp only [show ∀ a : UInt64, a + 20 = a + 16 + 4 from
        fun a => by rw [show (20 : UInt64) = 16 + 4 from by decide,
          ← B006Aux.u64_add_assoc]]
      have e := B006Aux.byte_eq_of_readU64_eq c2 4 (by omega)
      rwa [show UInt64.ofNat 4 = (4 : UInt64) from by decide] at e
    · simp only [show ∀ a : UInt64, a + 21 = a + 16 + 5 from
        fun a => by rw [show (21 : UInt64) = 16 + 5 from by decide,
          ← B006Aux.u64_add_assoc]]
      have e := B006Aux.byte_eq_of_readU64_eq c2 5 (by omega)
      rwa [show UInt64.ofNat 5 = (5 : UInt64) from by decide] at e
    · simp only [show ∀ a : UInt64, a + 22 = a + 16 + 6 from
        fun a => by rw [show (22 : UInt64) = 16 + 6 from by decide,
          ← B006Aux.u64_add_assoc]]
      have e := B006Aux.byte_eq_of_readU64_eq c2 6 (by omega)
      rwa [show UInt64.ofNat 6 = (6 : UInt64) from by decide] at e
    · simp only [show ∀ a : UInt64, a + 23 = a + 16 + 7 from
        fun a => by rw [show (23 : UInt64) = 16 + 7 from by decide,
          ← B006Aux.u64_add_assoc]]
      have e := B006Aux.byte_eq_of_readU64_eq c2 7 (by omega)
      rwa [show UInt64.ofNat 7 = (7 : UInt64) from by decide] at e
    · have e := B006Aux.byte_eq_of_readU64_eq c3 0 (by omega)
      simp only [show UInt64.ofNat 0 = (0 : UInt64) from by decide,
        show ∀ a : UInt64, a + 24 + 0 = a + 24 from
          fun a => by rw [B006Aux.u64_add_assoc,
            show (24 : UInt64) + 0 = 24 from by decide]] at e
      exact e
    · simp only [show ∀ a : UInt64, a + 25 = a + 24 + 1 from
        fun a => by rw [show (25 : UInt64) = 24 + 1 from by decide,
          ← B006Aux.u64_add_assoc]]
      have e := B006Aux.byte_eq_of_readU64_eq c3 1 (by omega)
      rwa [show UInt64.ofNat 1 = (1 : UInt64) from by decide] at e
    · simp only [show ∀ a : UInt64, a + 26 = a + 24 + 2 from
        fun a => by rw [show (26 : UInt64) = 24 + 2 from by decide,
          ← B006Aux.u64_add_assoc]]
      have e := B006Aux.byte_eq_of_readU64_eq c3 2 (by omega)
      rwa [show UInt64.ofNat 2 = (2 : UInt64) from by decide] at e
    · simp only [show ∀ a : UInt64, a + 27 = a + 24 + 3 from
        fun a => by rw [show (27 : UInt64) = 24 + 3 from by decide,
          ← B006Aux.u64_add_assoc]]
      have e := B006Aux.byte_eq_of_readU64_eq c3 3 (by omega)
      rwa [show UInt64.ofNat 3 = (3 : UInt64) from by decide] at e
    · simp only [show ∀ a : UInt64, a + 28 = a + 24 + 4 from
        fun a => by rw [show (28 : UInt64) = 24 + 4 from by decide,
          ← B006Aux.u64_add_assoc]]
      have e := B006Aux.byte_eq_of_readU64_eq c3 4 (by omega)
      rwa [show UInt64.ofNat 4 = (4 : UInt64) from by decide] at e
    · simp only [show ∀ a : UInt64, a + 29 = a + 24 + 5 from
        fun a => by rw [show (29 : UInt64) = 24 + 5 from by decide,
          ← B006Aux.u64_add_assoc]]
      have e := B006Aux.byte_eq_of_readU64_eq c3 5 (by omega)
      rwa [show UInt64.ofNat 5 = (5 : UInt64) from by decide] at e
    · simp only [show ∀ a : UInt64, a + 30 = a + 24 + 6 from
        fun a => by rw [show (30 : UInt64) = 24 + 6 from by decide,
          ← B006Aux.u64_add_assoc]]
      have e := B006Aux.byte_eq_of_readU64_eq c3 6 (by omega)
      rwa [show UInt64.ofNat 6 = (6 : UInt64) from by decide] at e
    · simp only [show ∀ a : UInt64, a + 31 = a + 24 + 7 from
        fun a => by rw [show (31 : UInt64) = 24 + 7 from by decide,
          ← B006Aux.u64_add_assoc]]
      have e := B006Aux.byte_eq_of_readU64_eq c3 7 (by omega)
      rwa [show UInt64.ofNat 7 = (7 : UInt64) from by decide] at e
