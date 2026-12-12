import ProtectedTransfer

open LeanSVM

-- Helper: 32-byte equality from four equal little-endian u64 loads.
namespace ProtectedTransfer.B006.Gen


def rd32 (m : UInt64 → UInt8) (addr : UInt64) : UInt32 :=
  let b0 := (m addr).toUInt32
  let b1 := (m (addr + 1)).toUInt32
  let b2 := (m (addr + 2)).toUInt32
  let b3 := (m (addr + 3)).toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

def rd64 (m : UInt64 → UInt8) (addr : UInt64) : UInt64 :=
  let lo := (rd32 m addr).toUInt64
  let hi := (rd32 m (addr + 4)).toUInt64
  lo ||| (hi <<< 32)

def pack (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toUInt64 |||
  ((b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24)).toUInt64 <<< 32)

theorem pack_byte (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (pack b0 b1 b2 b3 b4 b5 b6 b7).toUInt8 = b0 ∧
    (pack b0 b1 b2 b3 b4 b5 b6 b7 >>> 8).toUInt8 = b1 ∧
    (pack b0 b1 b2 b3 b4 b5 b6 b7 >>> 16).toUInt8 = b2 ∧
    (pack b0 b1 b2 b3 b4 b5 b6 b7 >>> 24).toUInt8 = b3 ∧
    (pack b0 b1 b2 b3 b4 b5 b6 b7 >>> 32).toUInt8 = b4 ∧
    (pack b0 b1 b2 b3 b4 b5 b6 b7 >>> 40).toUInt8 = b5 ∧
    (pack b0 b1 b2 b3 b4 b5 b6 b7 >>> 48).toUInt8 = b6 ∧
    (pack b0 b1 b2 b3 b4 b5 b6 b7 >>> 56).toUInt8 = b7 := by
  unfold pack
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply UInt8.toBitVec_inj.mp
    ext i hi
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
      UInt32.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
      UInt64.toBitVec_toUInt8, BitVec.getElem_setWidth]
    rcases i with _|_|_|_|_|_|_|_|i <;>
      simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight] <;> omega

theorem pack_inj {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : UInt8}
    (h : pack a0 a1 a2 a3 a4 a5 a6 a7 = pack b0 b1 b2 b3 b4 b5 b6 b7) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 := by
  have ha := pack_byte a0 a1 a2 a3 a4 a5 a6 a7
  have hb := pack_byte b0 b1 b2 b3 b4 b5 b6 b7
  rw [h] at ha
  obtain ⟨a0', a1', a2', a3', a4', a5', a6', a7'⟩ := ha
  obtain ⟨b0', b1', b2', b3', b4', b5', b6', b7'⟩ := hb
  exact ⟨a0'.symm.trans b0', a1'.symm.trans b1', a2'.symm.trans b2', a3'.symm.trans b3',
    a4'.symm.trans b4', a5'.symm.trans b5', a6'.symm.trans b6', a7'.symm.trans b7'⟩

theorem add_add (p : UInt64) (a b : UInt64) : p + a + b = p + (a + b) := UInt64.add_assoc _ _ _

theorem rd64_eq_pack (m : UInt64 → UInt8) (p : UInt64) :
    rd64 m p = pack (m p) (m (p + 1)) (m (p + 2)) (m (p + 3)) (m (p + 4)) (m (p + 5))
      (m (p + 6)) (m (p + 7)) := by
  simp only [rd64, rd32, pack, add_add]
  rfl

/-- Equal 64-bit little-endian loads have equal bytes. -/
theorem rd64_eq_bytes (m : UInt64 → UInt8) (p q : UInt64) (h : rd64 m p = rd64 m q) :
    ∀ j : Nat, j < 8 → m (p + UInt64.ofNat j) = m (q + UInt64.ofNat j) := by
  rw [rd64_eq_pack, rd64_eq_pack] at h
  have h' := pack_inj h
  have hp0 : p + UInt64.ofNat 0 = p := by simp
  have hq0 : q + UInt64.ofNat 0 = q := by simp
  intro j hj
  rcases j with _|_|_|_|_|_|_|_|j
  · rw [hp0, hq0]; exact h'.1
  · exact h'.2.1
  · exact h'.2.2.1
  · exact h'.2.2.2.1
  · exact h'.2.2.2.2.1
  · exact h'.2.2.2.2.2.1
  · exact h'.2.2.2.2.2.2.1
  · exact h'.2.2.2.2.2.2.2
  · omega

/-- Four equal 64-bit loads at offsets 0, 8, 16, 24 give 32 equal bytes. -/
theorem rd64x4_eq_bytes (m : UInt64 → UInt8) (p q : UInt64)
    (h0 : rd64 m p = rd64 m q) (h1 : rd64 m (p + 8) = rd64 m (q + 8))
    (h2 : rd64 m (p + 16) = rd64 m (q + 16)) (h3 : rd64 m (p + 24) = rd64 m (q + 24)) :
    ∀ k : UInt64, k < 32 → m (p + k) = m (q + k) := by
  intro k hk
  have hk' : k.toNat < 32 := hk
  have key : ∀ (o : UInt64) (j : Nat), k = o + UInt64.ofNat j →
      m (p + o + UInt64.ofNat j) = m (q + o + UInt64.ofNat j) → m (p + k) = m (q + k) := by
    intro o j he hm; rw [he, ← add_add, ← add_add]; exact hm
  have hk_eq : ∀ (c : Nat), c ≤ k.toNat → k = (UInt64.ofNat c) + UInt64.ofNat (k.toNat - c) := by
    intro c hc
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
    have : k.toNat < 2 ^ 64 := k.toNat_lt
    rw [Nat.mod_eq_of_lt (a := c) (by omega), Nat.mod_eq_of_lt (a := k.toNat - c) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  by_cases a : k.toNat < 8
  · exact key 0 k.toNat (hk_eq 0 (by omega))
      (by simpa using rd64_eq_bytes m p q h0 k.toNat a)
  by_cases b : k.toNat < 16
  · exact key 8 (k.toNat - 8) (hk_eq 8 (by omega)) (rd64_eq_bytes m _ _ h1 _ (by omega))
  by_cases c : k.toNat < 24
  · exact key 16 (k.toNat - 16) (hk_eq 16 (by omega)) (rd64_eq_bytes m _ _ h2 _ (by omega))
  · exact key 24 (k.toNat - 24) (hk_eq 24 (by omega)) (rd64_eq_bytes m _ _ h3 _ (by omega))

end ProtectedTransfer.B006.Gen

namespace ProtectedTransfer.B006

-- Mirrors of the private helpers of `ProtectedTransfer.Program` (definitionally equal; used via `change`).
def myCheckVault (vault : AccountView) (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup vault
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) == vSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 vault offMagic) == magic) Err.uninitializedAccount

theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s' : SvmState} {b : β}
    (h : (m >>= f) s = .ok b s') : ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' := by
  simp only [Bind.bind, SolanaM.bind] at h
  cases hm : m s with
  | ok a s1 => rw [hm] at h; exact ⟨a, s1, rfl, h⟩
  | err c s1 => rw [hm] at h; cases h

theorem require_ok {c : Bool} {e : UInt64} {s s' : SvmState} {u : Unit}
    (h : SolanaM.require c e s = .ok u s') : c = true ∧ s' = s := by
  unfold SolanaM.require at h
  by_cases hc : c = true
  · simp only [hc, ite_true, SolanaM.pure] at h
    cases h; exact ⟨hc, rfl⟩
  · simp only [hc] at h
    cases h

theorem readU64_eq (s : SvmState) (p : UInt64) : s.readU64 p = Gen.rd64 s.mem p := rfl

theorem nextCursor_ok {a v : Ptr} {s s' : SvmState} (h : AccountView.nextCursor a s = .ok v s') :
    s' = s := by
  unfold AccountView.nextCursor at h
  simp only [Bind.bind, SolanaM.bind, rawLoadU8, Pure.pure] at h
  split at h <;> cases h <;> rfl

theorem requireNonDup_ok {a : Ptr} {e : UInt64} {u : Unit} {s s' : SvmState}
    (h : AccountView.requireNonDup a e s = .ok u s') : s' = s := by
  unfold AccountView.requireNonDup at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  simp only [rawLoadU8] at h1; cases h1
  exact (require_ok h2).2

theorem isWritable_ok {a : Ptr} {b : Bool} {s s' : SvmState}
    (h : AccountView.isWritable a s = .ok b s') : s' = s := by
  unfold AccountView.isWritable at h
  simp only [Bind.bind, SolanaM.bind, rawLoadU8, Pure.pure, SolanaM.pure] at h
  cases h; rfl

theorem isSigner_ok {a : Ptr} {b : Bool} {s s' : SvmState}
    (h : AccountView.isSigner a s = .ok b s') : s' = s ∧ b = (s.readU8 (a + ABI.accIsSignerOffset) != 0) := by
  unfold AccountView.isSigner at h
  simp only [Bind.bind, SolanaM.bind, rawLoadU8, Pure.pure, SolanaM.pure] at h
  cases h; exact ⟨rfl, rfl⟩

theorem rawLoadU64_ok {p v : UInt64} {s s' : SvmState} (h : rawLoadU64 p s = .ok v s') :
    v = s.readU64 p ∧ s' = s := by
  simp only [rawLoadU64] at h; cases h; exact ⟨rfl, rfl⟩

theorem pubkeyEq_ok {p q : Ptr} {b : Bool} {s s' : SvmState} (h : pubkeyEq p q s = .ok b s') :
    s' = s ∧ (b = true → ∀ k : UInt64, k < 32 → s.readU8 (p + k) = s.readU8 (q + k)) := by
  unfold pubkeyEq at h
  simp only [Bind.bind, SolanaM.bind, rawLoadU64, Pure.pure] at h
  split at h
  · simp only [SolanaM.pure] at h; cases h; exact ⟨rfl, fun hb => absurd hb (by decide)⟩
  rename_i h0
  simp only [SolanaM.bind, rawLoadU64] at h
  split at h
  · simp only [SolanaM.pure] at h; cases h; exact ⟨rfl, fun hb => absurd hb (by decide)⟩
  rename_i h1
  simp only [SolanaM.bind, rawLoadU64] at h
  split at h
  · simp only [SolanaM.pure] at h; cases h; exact ⟨rfl, fun hb => absurd hb (by decide)⟩
  rename_i h2
  simp only [SolanaM.bind, rawLoadU64, SolanaM.pure] at h
  cases h
  refine ⟨rfl, fun h3 => ?_⟩
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h0 h1 h2
  simp only [beq_iff_eq] at h3
  exact Gen.rd64x4_eq_bytes s.mem p q h0 h1 h2 h3

theorem checkVault_ok {v progId : Ptr} {u : Unit} {s s' : SvmState}
    (h : myCheckVault v progId s = .ok u s') : s' = s := by
  unfold myCheckVault at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  obtain rfl := requireNonDup_ok h1
  obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
  obtain rfl := isWritable_ok h3
  obtain ⟨_, s3, h5, h6⟩ := bind_ok h4
  obtain ⟨-, rfl⟩ := require_ok h5
  obtain ⟨_, s4, h7, h8⟩ := bind_ok h6
  obtain ⟨rfl, -⟩ := pubkeyEq_ok h7
  obtain ⟨_, s5, h9, h10⟩ := bind_ok h8
  obtain ⟨-, rfl⟩ := require_ok h9
  obtain ⟨_, s6, h11, h12⟩ := bind_ok h10
  obtain ⟨-, rfl⟩ := rawLoadU64_ok h11
  obtain ⟨_, s7, h13, h14⟩ := bind_ok h12
  obtain ⟨-, rfl⟩ := require_ok h13
  obtain ⟨_, s8, h15, h16⟩ := bind_ok h14
  obtain ⟨-, rfl⟩ := rawLoadU64_ok h15
  exact (require_ok h16).2

end ProtectedTransfer.B006

namespace ProtectedTransfer.B006

def myReadUnixTime : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← getClock buf
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  loadU64 buf 32

def myCredit (acc : AccountView) (amt : UInt64) : SolanaM Unit := do
  let bal ← AccountView.lamports acc
  let nb ← checkedAdd64 bal amt
  AccountView.setLamports acc nb

def mySettle (vault toRecip toSender : AccountView) (op : UInt8) (senderOk : Bool) :
    SolanaM Unit := do
  let now ← myReadUnixTime
  let releaseAt ← AccountView.readDataU64 vault offRelAt
  let amount ← AccountView.readDataU64 vault offAmount
  let lam ← AccountView.lamports vault
  let (r, s) ← payoutStep op senderOk now releaseAt amount lam
  AccountView.writeDataU64 vault offMagic 0
  AccountView.setLamports vault 0
  myCredit toRecip r
  myCredit toSender s

/-- A successful settle of a Cancel or Reclaim had `senderOk = true`. -/
theorem settle_ok_senderOk {v r t : AccountView} {op : UInt8} {ok : Bool} {s s' : SvmState}
    (hop : op = opCancel ∨ op = opReclaim) (h : mySettle v r t op ok s = .ok () s') : ok = true := by
  unfold mySettle at h
  obtain ⟨_, s1, -, h2⟩ := bind_ok h
  obtain ⟨_, s2, -, h4⟩ := bind_ok h2
  obtain ⟨_, s3, -, h6⟩ := bind_ok h4
  obtain ⟨_, s4, -, h8⟩ := bind_ok h6
  obtain ⟨⟨r', sd⟩, s5, h9, -⟩ := bind_ok h8
  obtain ⟨-, -, hc⟩ := ProtectedTransfer.Verify.payoutStep_ok h9
  rcases hc with ⟨-, hok, -⟩ | ⟨hne, hrel, -⟩ | ⟨-, -, -, hok, -⟩
  · exact hok
  · rcases hop with rfl | rfl
    · exact absurd rfl hne
    · exact absurd hrel (by decide)
  · exact hok

end ProtectedTransfer.B006

open LeanSVM in
theorem ProtectedTransfer.cancel_ok_only_if_stored_sender_signed (sender progId : Ptr)
    (op : UInt8) (s s' : SvmState) (hop : op = opCancel ∨ op = opReclaim)
    (h : cancel sender progId op s = .ok () s') :
    s.readU8 (sender + ABI.accIsSignerOffset) ≠ 0 ∧
    ∃ vault : Ptr, AccountView.nextCursor sender s = .ok vault s ∧
      ∀ k : UInt64, k < 32 →
        s.readU8 (AccountView.dataPtr vault + offSender + k) =
          s.readU8 (AccountView.keyPtr sender + k) := by
  open ProtectedTransfer.B006 in
  unfold cancel at h
  obtain ⟨vault, s1, h1, h2⟩ := bind_ok h
  obtain rfl := nextCursor_ok h1
  obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
  obtain rfl := requireNonDup_ok h3
  obtain ⟨_, s3, h5, h6⟩ := bind_ok h4
  obtain rfl := checkVault_ok (h5 : myCheckVault _ _ _ = _)
  obtain ⟨_, s4, h7, h8⟩ := bind_ok h6
  obtain rfl := isWritable_ok h7
  obtain ⟨_, s5, h9, h10⟩ := bind_ok h8
  obtain ⟨-, rfl⟩ := require_ok h9
  obtain ⟨isS, s6, h11, h12⟩ := bind_ok h10
  obtain ⟨rfl, kS⟩ := pubkeyEq_ok h11
  obtain ⟨sg, s7, h13, h14⟩ := bind_ok h12
  obtain ⟨rfl, hsg⟩ := isSigner_ok h13
  have hok := settle_ok_senderOk hop (h14 : mySettle _ _ _ _ _ _ = _)
  simp only [Bool.and_eq_true] at hok
  refine ⟨?_, vault, h1, kS hok.1⟩
  have := hok.2
  rw [hsg] at this
  simpa using this
