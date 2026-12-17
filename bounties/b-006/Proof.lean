import ProtectedTransfer

open LeanSVM ProtectedTransfer ProtectedTransfer.Verify

namespace SenderEvidence
theorem bytes {s : SvmState} {p q : Ptr} (h : s.readU32 p = s.readU32 q) :
    s.mem p = s.mem q ∧ s.mem (p+1) = s.mem (q+1) ∧
    s.mem (p+2) = s.mem (q+2) ∧ s.mem (p+3) = s.mem (q+3) := by
  unfold SvmState.readU32 at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toBitVec_inj.mp <;>
    apply BitVec.eq_of_getElem_eq <;> intro i hi
  · have e := congrArg (fun w : UInt32 => w.toBitVec.getLsbD i) h
    simp +arith [hi, show i ≤ 31 by omega, show i ≤ 15 by omega, show i ≤ 23 by omega] at e
    exact e
  · have e := congrArg (fun w : UInt32 => w.toBitVec.getLsbD (i+8)) h
    simp +arith [hi, show i ≤ 23 by omega, show i ≤ 7 by omega, show i ≤ 15 by omega] at e
    exact e
  · have e := congrArg (fun w : UInt32 => w.toBitVec.getLsbD (i+16)) h
    simp +arith [hi, show i ≤ 15 by omega, show i ≤ 7 by omega] at e
    exact e
  · have e := congrArg (fun w : UInt32 => w.toBitVec.getLsbD (i+24)) h
    simp +arith [hi, show i ≤ 7 by omega] at e
    exact e

theorem halves {s : SvmState} {p q : Ptr} (h : s.readU64 p = s.readU64 q) :
    s.readU32 p = s.readU32 q ∧ s.readU32 (p + 4) = s.readU32 (q + 4) := by
  unfold SvmState.readU64 at h
  constructor <;> apply UInt32.toBitVec_inj.mp <;> apply BitVec.eq_of_getElem_eq <;> intro i hi
  · have e := congrArg (fun w : UInt64 => w.toBitVec.getLsbD i) h
    simp +arith [hi, show i < 64 by omega] at e
    exact e
  · have e := congrArg (fun w : UInt64 => w.toBitVec.getLsbD (i+32)) h
    simp +arith [hi, show i + 32 < 64 by omega] at e
    exact e

theorem loadSame {p : Ptr} {s t : SvmState} {x : UInt64}
    (h : rawLoadU64 p s = .ok x t) : t = s := by cases h; rfl


theorem keyReads {p q : Ptr} {s t : SvmState} {b : Bool}
    (h : pubkeyEq p q s = .ok b t) :
    t = s ∧ (b = true →
      s.readU64 p = s.readU64 q ∧
      s.readU64 (p + 8) = s.readU64 (q + 8) ∧
      s.readU64 (p + 16) = s.readU64 (q + 16) ∧
      s.readU64 (p + 24) = s.readU64 (q + 24)) := by
  simp only [pubkeyEq, Bind.bind, SolanaM.bind, rawLoadU64, Pure.pure] at h
  split at h
  · cases h; simp
  simp only [SolanaM.bind, rawLoadU64] at h
  split at h
  · cases h; simp
  simp only [SolanaM.bind, rawLoadU64] at h
  split at h
  · cases h; simp
  simp only [SolanaM.bind, rawLoadU64, SolanaM.pure] at h
  cases h
  simp_all

theorem cursor {p v : Ptr} {s t : SvmState} (h : AccountView.nextCursor p s = .ok v t) :
    t = s := by
  simp only [AccountView.nextCursor, Bind.bind, SolanaM.bind, rawLoadU8,
    Pure.pure] at h
  split at h <;> cases h <;> rfl

theorem nondup {p : Ptr} {s t : SvmState} {u : Unit}
    (h : AccountView.requireNonDup p Err.invalidAccountData s = .ok u t) : t = s := by
  unfold AccountView.requireNonDup at h
  obtain ⟨_, _, hx, hh⟩ := bind_ok h
  cases hx
  exact (require_ok hh).2

def sameBytes (s : SvmState) (p q : Ptr) (n : UInt64) : Prop :=
  ∀ k : UInt64, k < n → s.readU8 (p+k) = s.readU8 (q+k)

theorem four {s : SvmState} {p q : Ptr} (h : s.readU32 p = s.readU32 q) :
    sameBytes s p q 4 := by
  obtain ⟨a,b,c,d⟩ := bytes h
  intro k hk
  have e : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    rw [UInt64.lt_iff_toNat_lt] at hk
    simp only [← UInt64.toNat_inj]
    change k.toNat < 4 at hk
    change k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3
    omega
  rcases e with rfl | rfl | rfl | rfl
  · simpa only [UInt64.add_zero, SvmState.readU8] using a
  · exact b
  · exact c
  · exact d

theorem combine {s : SvmState} {p q : Ptr} {n : UInt64}
    (a : sameBytes s p q n) (b : sameBytes s (p+n) (q+n) n) :
    sameBytes s p q (n+n) := by
  intro k hk
  by_cases lt : k < n
  · exact a k lt
  have bound : k-n < n := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at hk
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.lt_iff_toNat_lt] at lt; exact Nat.le_of_not_gt lt)]
    have upper := Nat.lt_of_lt_of_le hk (Nat.mod_le _ _)
    omega
  have eq : n+(k-n) = k := by rw [UInt64.add_comm, UInt64.sub_add_cancel]
  simpa only [UInt64.add_assoc, eq] using b (k-n) bound

theorem eight {s : SvmState} {p q : Ptr} (h : s.readU64 p = s.readU64 q) :
    sameBytes s p q 8 :=
  combine (four (halves h).1) (four (halves h).2)

theorem keyBytes {s : SvmState} {p q : Ptr}
    (h : s.readU64 p = s.readU64 q ∧
      s.readU64 (p + 8) = s.readU64 (q + 8) ∧
      s.readU64 (p + 16) = s.readU64 (q + 16) ∧
      s.readU64 (p + 24) = s.readU64 (q + 24)) :
    sameBytes s p q 32 := by
  obtain ⟨a,b,c,d⟩ := h
  have last : sameBytes s (p+16+8) (q+16+8) 8 := by
    rw [UInt64.add_assoc, UInt64.add_assoc]
    exact eight d
  exact combine (combine (eight a) (eight b)) (combine (eight c) last)

end SenderEvidence

open SenderEvidence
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
  obtain ⟨v, s1, hcur, h1⟩ := bind_ok h
  obtain ⟨_, s2, hn, h2⟩ := bind_ok h1
  obtain ⟨_, s3, hv, h3⟩ := bind_ok h2
  obtain ⟨_, _, hn2, hv1⟩ := bind_ok hv
  obtain ⟨_, s4, hw, h4⟩ := bind_ok h3
  obtain ⟨_, s5, hr, h5⟩ := bind_ok h4
  obtain ⟨ok, s6, heq, h6⟩ := bind_ok h5
  obtain ⟨signed, s7, hsign, h7⟩ := bind_ok h6
  obtain ⟨_, _, _, h8⟩ := bind_ok h7
  -- The payout guard is required on both paths, independently of later writes.
  obtain ⟨_, _, _, h9⟩ := bind_ok h8
  obtain ⟨_, _, _, h10⟩ := bind_ok h9
  obtain ⟨_, _, _, h11⟩ := bind_ok h10
  obtain ⟨_, _, hp, _⟩ := bind_ok h11
  have flag : (ok && signed) = true := by
    rcases hop with rfl | rfl
    · exact (cancel_requires_sender hp).1
    · exact (reclaim_requires_sender_and_delay hp).1
  obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.mp flag
  -- The cursor and every guard up to the signature check are read-only.
  obtain ⟨_, _, hwv, hv2⟩ := bind_ok hv1
  obtain ⟨_, _, hr1, hv3⟩ := bind_ok hv2
  obtain ⟨_, _, howner, hv4⟩ := bind_ok hv3
  obtain ⟨_, _, hr2, hv5⟩ := bind_ok hv4
  obtain ⟨_, _, hlen, hv6⟩ := bind_ok hv5
  obtain ⟨_, _, hr3, hv7⟩ := bind_ok hv6
  obtain ⟨_, _, hmagic, hr4⟩ := bind_ok hv7
  have writable : ∀ {p : Ptr} {b : Bool} {x y : SvmState},
      AccountView.isWritable p x = .ok b y → y = x := by
    intro p b x y hb
    cases hb
    rfl
  have same : s6 = s := by
    have lenEq := loadSame hlen
    have magicEq := loadSame hmagic
    rw [(keyReads heq).1, (require_ok hr).2, writable hw, (require_ok hr4).2, magicEq,
        (require_ok hr3).2, lenEq, (require_ok hr2).2, (keyReads howner).1,
        (require_ok hr1).2, writable hwv, nondup hn2, nondup hn, cursor hcur]
  rw [same] at hsign
  refine ⟨?_, v, ?_, ?_⟩
  · simp [AccountView.isSigner, Bind.bind, SolanaM.bind, rawLoadU8, Pure.pure,
      SolanaM.pure] at hsign
    exact hsign.1
  · rw [cursor hcur] at hcur
    exact hcur
  · rw [← same, (keyReads heq).1]
    exact keyBytes (keyReads heq |>.2 rfl)
