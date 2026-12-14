import ProtectedTransfer

open LeanSVM

namespace ProtectedTransfer

private theorem rawLoadU8_ok {p : Ptr} {s s' : SvmState} {v : UInt8}
    (h : rawLoadU8 p s = .ok v s') : v = s.readU8 p ∧ s' = s := by
  unfold rawLoadU8 at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem rawLoadU64_ok {p : Ptr} {s s' : SvmState} {v : UInt64}
    (h : rawLoadU64 p s = .ok v s') : v = s.readU64 p ∧ s' = s := by
  unfold rawLoadU64 at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem nextCursor_state {acc vault : Ptr} {s s' : SvmState}
    (h : AccountView.nextCursor acc s = .ok vault s') : s' = s := by
  unfold AccountView.nextCursor at h
  obtain ⟨dup, s1, h1, h2⟩ := Verify.bind_ok h
  obtain ⟨_, rfl⟩ := rawLoadU8_ok h1
  split at h2
  · obtain ⟨dlen, s2, h3, h4⟩ := Verify.bind_ok h2
    obtain ⟨_, rfl⟩ := rawLoadU64_ok h3
    obtain ⟨_, rfl⟩ := Verify.pure_ok h4
    rfl
  · obtain ⟨_, rfl⟩ := Verify.pure_ok h2
    rfl

private theorem requireNonDup_state {acc : Ptr} {s s' : SvmState}
    (h : (AccountView.requireNonDup acc) s = .ok () s') : s' = s := by
  unfold AccountView.requireNonDup at h
  obtain ⟨dup, s1, h1, h2⟩ := Verify.bind_ok h
  obtain ⟨_, rfl⟩ := rawLoadU8_ok h1
  obtain ⟨_, rfl⟩ := Verify.require_ok h2
  rfl

private theorem isWritable_ok {acc : Ptr} {s s' : SvmState} {b : Bool}
    (h : AccountView.isWritable acc s = .ok b s') :
    b = (s.readU8 (acc + ABI.accIsWritableOffset) != 0) ∧ s' = s := by
  unfold AccountView.isWritable at h
  obtain ⟨v, s1, h1, h2⟩ := Verify.bind_ok h
  obtain ⟨rfl, rfl⟩ := rawLoadU8_ok h1
  obtain ⟨he, rfl⟩ := Verify.pure_ok h2
  exact ⟨he.symm, rfl⟩

private theorem isSigner_ok {acc : Ptr} {s s' : SvmState} {b : Bool}
    (h : AccountView.isSigner acc s = .ok b s') :
    b = (s.readU8 (acc + ABI.accIsSignerOffset) != 0) ∧ s' = s := by
  unfold AccountView.isSigner at h
  obtain ⟨v, s1, h1, h2⟩ := Verify.bind_ok h
  obtain ⟨rfl, rfl⟩ := rawLoadU8_ok h1
  obtain ⟨he, rfl⟩ := Verify.pure_ok h2
  exact ⟨he.symm, rfl⟩

private theorem dataLen_state {acc : Ptr} {s s' : SvmState} {v : UInt64}
    (h : AccountView.dataLen acc s = .ok v s') : s' = s := by
  unfold AccountView.dataLen at h
  obtain ⟨_, rfl⟩ := rawLoadU64_ok h
  rfl

private theorem readDataU64_state {acc : Ptr} {off : UInt64} {s s' : SvmState} {v : UInt64}
    (h : AccountView.readDataU64 acc off s = .ok v s') : s' = s := by
  unfold AccountView.readDataU64 at h
  obtain ⟨_, rfl⟩ := rawLoadU64_ok h
  rfl

private theorem readU64_bytes (s : SvmState) (a : UInt64) :
    s.readU64 a = (s.mem a).toUInt64 ||| (s.mem (a+1)).toUInt64 <<< 8 |||
      (s.mem (a+2)).toUInt64 <<< 16 ||| (s.mem (a+3)).toUInt64 <<< 24 |||
      (s.mem (a+4)).toUInt64 <<< 32 ||| (s.mem (a+5)).toUInt64 <<< 40 |||
      (s.mem (a+6)).toUInt64 <<< 48 ||| (s.mem (a+7)).toUInt64 <<< 56 := by
  have e1 : (4:UInt64) + 1 = 5 := by decide
  have e2 : (4:UInt64) + 2 = 6 := by decide
  have e3 : (4:UInt64) + 3 = 7 := by decide
  have norm : ∀ x : UInt64, x + 4 + 1 = x + 5 ∧ x + 4 + 2 = x + 6 ∧ x + 4 + 3 = x + 7 :=
    fun x => ⟨by rw [UInt64.add_assoc, e1], by rw [UInt64.add_assoc, e2],
              by rw [UInt64.add_assoc, e3]⟩
  unfold SvmState.readU64 SvmState.readU32
  simp only [(norm a).1, (norm a).2.1, (norm a).2.2]
  have a8 : ((8 % 32 : UInt32).toUInt64) = 8 := by decide
  have a16 : ((16 % 32 : UInt32).toUInt64) = 16 := by decide
  have a24 : ((24 % 32 : UInt32).toUInt64) = 24 := by decide
  have hm8 : ∀ x : UInt8, (x.toUInt64 <<< 8) % (4294967296 : UInt64) = x.toUInt64 <<< 8 := by
    intro x; revert x; decide
  have hm16 : ∀ x : UInt8, (x.toUInt64 <<< 16) % (4294967296 : UInt64) = x.toUInt64 <<< 16 := by
    intro x; revert x; decide
  have hm24 : ∀ x : UInt8, (x.toUInt64 <<< 24) % (4294967296 : UInt64) = x.toUInt64 <<< 24 := by
    intro x; revert x; decide
  have hs40 : ∀ x : UInt8, ((x.toUInt64 <<< 8) % 4294967296) <<< 32 = x.toUInt64 <<< 40 := by
    intro x; revert x; decide
  have hs48 : ∀ x : UInt8, ((x.toUInt64 <<< 16) % 4294967296) <<< 32 = x.toUInt64 <<< 48 := by
    intro x; revert x; decide
  have hs56 : ∀ x : UInt8, ((x.toUInt64 <<< 24) % 4294967296) <<< 32 = x.toUInt64 <<< 56 := by
    intro x; revert x; decide
  simp only [UInt32.toUInt64_or, UInt32.toUInt64_shiftLeft, UInt8.toUInt64_toUInt32,
    UInt64.shiftLeft_or, UInt64.or_assoc, a8, a16, a24]
  simp only [hs40, hs48, hs56]
  rw [hm8 (s.mem (a + 1)), hm16 (s.mem (a + 2)), hm24 (s.mem (a + 3))]

private theorem term_0_0 (x : UInt8) : (x.toUInt64 >>> 0).toUInt8 = x := by
  revert x; decide

private theorem term_0_8 (x : UInt8) : (x.toUInt64 >>> 8).toUInt8 = 0 := by
  revert x; decide

private theorem term_0_16 (x : UInt8) : (x.toUInt64 >>> 16).toUInt8 = 0 := by
  revert x; decide

private theorem term_0_24 (x : UInt8) : (x.toUInt64 >>> 24).toUInt8 = 0 := by
  revert x; decide

private theorem term_0_32 (x : UInt8) : (x.toUInt64 >>> 32).toUInt8 = 0 := by
  revert x; decide

private theorem term_0_40 (x : UInt8) : (x.toUInt64 >>> 40).toUInt8 = 0 := by
  revert x; decide

private theorem term_0_48 (x : UInt8) : (x.toUInt64 >>> 48).toUInt8 = 0 := by
  revert x; decide

private theorem term_0_56 (x : UInt8) : (x.toUInt64 >>> 56).toUInt8 = 0 := by
  revert x; decide

private theorem term_8_0 (x : UInt8) : ((x.toUInt64 <<< 8) >>> 0).toUInt8 = 0 := by
  revert x; decide

private theorem term_8_8 (x : UInt8) : ((x.toUInt64 <<< 8) >>> 8).toUInt8 = x := by
  revert x; decide

private theorem term_8_16 (x : UInt8) : ((x.toUInt64 <<< 8) >>> 16).toUInt8 = 0 := by
  revert x; decide

private theorem term_8_24 (x : UInt8) : ((x.toUInt64 <<< 8) >>> 24).toUInt8 = 0 := by
  revert x; decide

private theorem term_8_32 (x : UInt8) : ((x.toUInt64 <<< 8) >>> 32).toUInt8 = 0 := by
  revert x; decide

private theorem term_8_40 (x : UInt8) : ((x.toUInt64 <<< 8) >>> 40).toUInt8 = 0 := by
  revert x; decide

private theorem term_8_48 (x : UInt8) : ((x.toUInt64 <<< 8) >>> 48).toUInt8 = 0 := by
  revert x; decide

private theorem term_8_56 (x : UInt8) : ((x.toUInt64 <<< 8) >>> 56).toUInt8 = 0 := by
  revert x; decide

private theorem term_16_0 (x : UInt8) : ((x.toUInt64 <<< 16) >>> 0).toUInt8 = 0 := by
  revert x; decide

private theorem term_16_8 (x : UInt8) : ((x.toUInt64 <<< 16) >>> 8).toUInt8 = 0 := by
  revert x; decide

private theorem term_16_16 (x : UInt8) : ((x.toUInt64 <<< 16) >>> 16).toUInt8 = x := by
  revert x; decide

private theorem term_16_24 (x : UInt8) : ((x.toUInt64 <<< 16) >>> 24).toUInt8 = 0 := by
  revert x; decide

private theorem term_16_32 (x : UInt8) : ((x.toUInt64 <<< 16) >>> 32).toUInt8 = 0 := by
  revert x; decide

private theorem term_16_40 (x : UInt8) : ((x.toUInt64 <<< 16) >>> 40).toUInt8 = 0 := by
  revert x; decide

private theorem term_16_48 (x : UInt8) : ((x.toUInt64 <<< 16) >>> 48).toUInt8 = 0 := by
  revert x; decide

private theorem term_16_56 (x : UInt8) : ((x.toUInt64 <<< 16) >>> 56).toUInt8 = 0 := by
  revert x; decide

private theorem term_24_0 (x : UInt8) : ((x.toUInt64 <<< 24) >>> 0).toUInt8 = 0 := by
  revert x; decide

private theorem term_24_8 (x : UInt8) : ((x.toUInt64 <<< 24) >>> 8).toUInt8 = 0 := by
  revert x; decide

private theorem term_24_16 (x : UInt8) : ((x.toUInt64 <<< 24) >>> 16).toUInt8 = 0 := by
  revert x; decide

private theorem term_24_24 (x : UInt8) : ((x.toUInt64 <<< 24) >>> 24).toUInt8 = x := by
  revert x; decide

private theorem term_24_32 (x : UInt8) : ((x.toUInt64 <<< 24) >>> 32).toUInt8 = 0 := by
  revert x; decide

private theorem term_24_40 (x : UInt8) : ((x.toUInt64 <<< 24) >>> 40).toUInt8 = 0 := by
  revert x; decide

private theorem term_24_48 (x : UInt8) : ((x.toUInt64 <<< 24) >>> 48).toUInt8 = 0 := by
  revert x; decide

private theorem term_24_56 (x : UInt8) : ((x.toUInt64 <<< 24) >>> 56).toUInt8 = 0 := by
  revert x; decide

private theorem term_32_0 (x : UInt8) : ((x.toUInt64 <<< 32) >>> 0).toUInt8 = 0 := by
  revert x; decide

private theorem term_32_8 (x : UInt8) : ((x.toUInt64 <<< 32) >>> 8).toUInt8 = 0 := by
  revert x; decide

private theorem term_32_16 (x : UInt8) : ((x.toUInt64 <<< 32) >>> 16).toUInt8 = 0 := by
  revert x; decide

private theorem term_32_24 (x : UInt8) : ((x.toUInt64 <<< 32) >>> 24).toUInt8 = 0 := by
  revert x; decide

private theorem term_32_32 (x : UInt8) : ((x.toUInt64 <<< 32) >>> 32).toUInt8 = x := by
  revert x; decide

private theorem term_32_40 (x : UInt8) : ((x.toUInt64 <<< 32) >>> 40).toUInt8 = 0 := by
  revert x; decide

private theorem term_32_48 (x : UInt8) : ((x.toUInt64 <<< 32) >>> 48).toUInt8 = 0 := by
  revert x; decide

private theorem term_32_56 (x : UInt8) : ((x.toUInt64 <<< 32) >>> 56).toUInt8 = 0 := by
  revert x; decide

private theorem term_40_0 (x : UInt8) : ((x.toUInt64 <<< 40) >>> 0).toUInt8 = 0 := by
  revert x; decide

private theorem term_40_8 (x : UInt8) : ((x.toUInt64 <<< 40) >>> 8).toUInt8 = 0 := by
  revert x; decide

private theorem term_40_16 (x : UInt8) : ((x.toUInt64 <<< 40) >>> 16).toUInt8 = 0 := by
  revert x; decide

private theorem term_40_24 (x : UInt8) : ((x.toUInt64 <<< 40) >>> 24).toUInt8 = 0 := by
  revert x; decide

private theorem term_40_32 (x : UInt8) : ((x.toUInt64 <<< 40) >>> 32).toUInt8 = 0 := by
  revert x; decide

private theorem term_40_40 (x : UInt8) : ((x.toUInt64 <<< 40) >>> 40).toUInt8 = x := by
  revert x; decide

private theorem term_40_48 (x : UInt8) : ((x.toUInt64 <<< 40) >>> 48).toUInt8 = 0 := by
  revert x; decide

private theorem term_40_56 (x : UInt8) : ((x.toUInt64 <<< 40) >>> 56).toUInt8 = 0 := by
  revert x; decide

private theorem term_48_0 (x : UInt8) : ((x.toUInt64 <<< 48) >>> 0).toUInt8 = 0 := by
  revert x; decide

private theorem term_48_8 (x : UInt8) : ((x.toUInt64 <<< 48) >>> 8).toUInt8 = 0 := by
  revert x; decide

private theorem term_48_16 (x : UInt8) : ((x.toUInt64 <<< 48) >>> 16).toUInt8 = 0 := by
  revert x; decide

private theorem term_48_24 (x : UInt8) : ((x.toUInt64 <<< 48) >>> 24).toUInt8 = 0 := by
  revert x; decide

private theorem term_48_32 (x : UInt8) : ((x.toUInt64 <<< 48) >>> 32).toUInt8 = 0 := by
  revert x; decide

private theorem term_48_40 (x : UInt8) : ((x.toUInt64 <<< 48) >>> 40).toUInt8 = 0 := by
  revert x; decide

private theorem term_48_48 (x : UInt8) : ((x.toUInt64 <<< 48) >>> 48).toUInt8 = x := by
  revert x; decide

private theorem term_48_56 (x : UInt8) : ((x.toUInt64 <<< 48) >>> 56).toUInt8 = 0 := by
  revert x; decide

private theorem term_56_0 (x : UInt8) : ((x.toUInt64 <<< 56) >>> 0).toUInt8 = 0 := by
  revert x; decide

private theorem term_56_8 (x : UInt8) : ((x.toUInt64 <<< 56) >>> 8).toUInt8 = 0 := by
  revert x; decide

private theorem term_56_16 (x : UInt8) : ((x.toUInt64 <<< 56) >>> 16).toUInt8 = 0 := by
  revert x; decide

private theorem term_56_24 (x : UInt8) : ((x.toUInt64 <<< 56) >>> 24).toUInt8 = 0 := by
  revert x; decide

private theorem term_56_32 (x : UInt8) : ((x.toUInt64 <<< 56) >>> 32).toUInt8 = 0 := by
  revert x; decide

private theorem term_56_40 (x : UInt8) : ((x.toUInt64 <<< 56) >>> 40).toUInt8 = 0 := by
  revert x; decide

private theorem term_56_48 (x : UInt8) : ((x.toUInt64 <<< 56) >>> 48).toUInt8 = 0 := by
  revert x; decide

private theorem term_56_56 (x : UInt8) : ((x.toUInt64 <<< 56) >>> 56).toUInt8 = x := by
  revert x; decide

/-- Equal little-endian words have equal bytes. -/
private theorem readU8_eq_of_readU64_eq {s : SvmState} {a b j : UInt64} (hj : j < 8)
    (h : s.readU64 a = s.readU64 b) : s.readU8 (a + j) = s.readU8 (b + j) := by
  have h8 : j.toNat < 8 := by simpa using UInt64.lt_iff_toNat_lt.mp hj
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
    have hjj : j = j.toNat.toUInt64 := by simp
    have hn : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨
        j.toNat = 4 ∨ j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7 := by omega
    rcases hn with hn|hn|hn|hn|hn|hn|hn|hn <;> rw [hjj, hn] <;> decide
  rw [readU64_bytes, readU64_bytes] at h
  have norm0 : ∀ x : UInt64, x + 0 = x := fun x => by simp
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h' := congrArg (fun w : UInt64 => (w >>> 0).toUInt8) h
    simp only [UInt64.shiftRight_or, UInt64.toUInt8_or, term_0_0, term_8_0, term_16_0, term_24_0, term_32_0, term_40_0, term_48_0, term_56_0] at h'
    simpa [SvmState.readU8, norm0] using h'
  · have h' := congrArg (fun w : UInt64 => (w >>> 8).toUInt8) h
    simp only [UInt64.shiftRight_or, UInt64.toUInt8_or, term_0_8, term_8_8, term_16_8, term_24_8, term_32_8, term_40_8, term_48_8, term_56_8] at h'
    simpa [SvmState.readU8] using h'
  · have h' := congrArg (fun w : UInt64 => (w >>> 16).toUInt8) h
    simp only [UInt64.shiftRight_or, UInt64.toUInt8_or, term_0_16, term_8_16, term_16_16, term_24_16, term_32_16, term_40_16, term_48_16, term_56_16] at h'
    simpa [SvmState.readU8] using h'
  · have h' := congrArg (fun w : UInt64 => (w >>> 24).toUInt8) h
    simp only [UInt64.shiftRight_or, UInt64.toUInt8_or, term_0_24, term_8_24, term_16_24, term_24_24, term_32_24, term_40_24, term_48_24, term_56_24] at h'
    simpa [SvmState.readU8] using h'
  · have h' := congrArg (fun w : UInt64 => (w >>> 32).toUInt8) h
    simp only [UInt64.shiftRight_or, UInt64.toUInt8_or, term_0_32, term_8_32, term_16_32, term_24_32, term_32_32, term_40_32, term_48_32, term_56_32] at h'
    simpa [SvmState.readU8] using h'
  · have h' := congrArg (fun w : UInt64 => (w >>> 40).toUInt8) h
    simp only [UInt64.shiftRight_or, UInt64.toUInt8_or, term_0_40, term_8_40, term_16_40, term_24_40, term_32_40, term_40_40, term_48_40, term_56_40] at h'
    simpa [SvmState.readU8] using h'
  · have h' := congrArg (fun w : UInt64 => (w >>> 48).toUInt8) h
    simp only [UInt64.shiftRight_or, UInt64.toUInt8_or, term_0_48, term_8_48, term_16_48, term_24_48, term_32_48, term_40_48, term_48_48, term_56_48] at h'
    simpa [SvmState.readU8] using h'
  · have h' := congrArg (fun w : UInt64 => (w >>> 56).toUInt8) h
    simp only [UInt64.shiftRight_or, UInt64.toUInt8_or, term_0_56, term_8_56, term_16_56, term_24_56, term_32_56, term_40_56, term_48_56, term_56_56] at h'
    simpa [SvmState.readU8] using h'

private theorem pubkeyEq_ok {p1 p2 : Ptr} {s s' : SvmState} {b : Bool}
    (h : pubkeyEq p1 p2 s = .ok b s') :
    s' = s ∧ (b = true → ∀ k : UInt64, k < 32 → s.readU8 (p1 + k) = s.readU8 (p2 + k)) := by
  unfold pubkeyEq at h
  obtain ⟨a0, s1, h1, h⟩ := Verify.bind_ok h
  obtain ⟨rfl, hs1⟩ := rawLoadU64_ok h1
  rw [hs1] at h
  obtain ⟨b0, s2, h2, h⟩ := Verify.bind_ok h
  obtain ⟨rfl, hs2⟩ := rawLoadU64_ok h2
  rw [hs2] at h
  by_cases hne0 : (s.readU64 p1 != s.readU64 p2) = true
  · simp only [hne0, ite_true] at h
    obtain ⟨he, rfl⟩ := Verify.pure_ok h
    refine ⟨rfl, fun hb => by cases hb.symm.trans he.symm⟩
  · have hab0 : s.readU64 p1 = s.readU64 p2 := by
      have : (s.readU64 p1 != s.readU64 p2) = false := Bool.not_eq_true _ ▸ hne0
      simpa using this
    simp only [hne0] at h
    obtain ⟨a1, s3, h3, h⟩ := Verify.bind_ok h
    obtain ⟨rfl, hs3⟩ := rawLoadU64_ok h3
    rw [hs3] at h
    obtain ⟨b1, s4, h4, h⟩ := Verify.bind_ok h
    obtain ⟨rfl, hs4⟩ := rawLoadU64_ok h4
    rw [hs4] at h
    by_cases hne1 : (s.readU64 (p1 + 8) != s.readU64 (p2 + 8)) = true
    · simp only [hne1, ite_true] at h
      obtain ⟨he, hs'⟩ := Verify.pure_ok h
      refine ⟨hs', fun hb => by cases hb.symm.trans he.symm⟩
    · have hab1 : s.readU64 (p1 + 8) = s.readU64 (p2 + 8) := by
        have : (s.readU64 (p1 + 8) != s.readU64 (p2 + 8)) = false :=
          Bool.not_eq_true _ ▸ hne1
        simpa using this
      simp only [hne1] at h
      obtain ⟨a2, s5, h5, h⟩ := Verify.bind_ok h
      obtain ⟨rfl, hs5⟩ := rawLoadU64_ok h5
      rw [hs5] at h
      obtain ⟨b2, s6, h6, h⟩ := Verify.bind_ok h
      obtain ⟨rfl, hs6⟩ := rawLoadU64_ok h6
      rw [hs6] at h
      by_cases hne2 : (s.readU64 (p1 + 16) != s.readU64 (p2 + 16)) = true
      · simp only [hne2, ite_true] at h
        obtain ⟨he, rfl⟩ := Verify.pure_ok h
        refine ⟨rfl, fun hb => by cases hb.symm.trans he.symm⟩
      · have hab2 : s.readU64 (p1 + 16) = s.readU64 (p2 + 16) := by
          have : (s.readU64 (p1 + 16) != s.readU64 (p2 + 16)) = false :=
            Bool.not_eq_true _ ▸ hne2
          simpa using this
        simp only [hne2] at h
        obtain ⟨a3, s7, h7, h⟩ := Verify.bind_ok h
        obtain ⟨rfl, hs7⟩ := rawLoadU64_ok h7
        rw [hs7] at h
        obtain ⟨b3, s8, h8, h⟩ := Verify.bind_ok h
        obtain ⟨rfl, hs8⟩ := rawLoadU64_ok h8
        rw [hs8] at h
        obtain ⟨he, hs'⟩ := Verify.pure_ok h
        refine ⟨hs', fun hb k hk => ?_⟩
        have hab3 : s.readU64 (p1 + 24) = s.readU64 (p2 + 24) := by
          have hbeq : (s.readU64 (p1 + 24) == s.readU64 (p2 + 24)) = true := by
            exact he.trans hb
          simpa using hbeq
        have hk32 : k.toNat < 32 := by simpa using UInt64.lt_iff_toNat_lt.mp hk
        have hshift : ∀ (p d : UInt64), (p + d) + (k - d) = p + k := by
          intro p d; rw [UInt64.add_assoc, UInt64.add_comm d (k - d), UInt64.sub_add_cancel]
        by_cases hk8 : k.toNat < 8
        · have hj : k < 8 := by
            rw [UInt64.lt_iff_toNat_lt]; simpa using hk8
          exact readU8_eq_of_readU64_eq hj hab0
        · by_cases hk16 : k.toNat < 16
          · have hj : k - 8 < 8 := by
              rw [UInt64.lt_iff_toNat_lt]
              have hle : (8 : UInt64) ≤ k := by
                rw [UInt64.le_iff_toNat_le]; simpa using Nat.le_of_not_lt hk8
              rw [UInt64.toNat_sub_of_le _ _ hle]
              simp; omega
            rw [← hshift p1 8, ← hshift p2 8]
            exact readU8_eq_of_readU64_eq hj hab1
          · by_cases hk24 : k.toNat < 24
            · have hj : k - 16 < 8 := by
                rw [UInt64.lt_iff_toNat_lt]
                have hle : (16 : UInt64) ≤ k := by
                  rw [UInt64.le_iff_toNat_le]; simpa using Nat.le_of_not_lt hk16
                rw [UInt64.toNat_sub_of_le _ _ hle]
                simp; omega
              rw [← hshift p1 16, ← hshift p2 16]
              exact readU8_eq_of_readU64_eq hj hab2
            · have hj : k - 24 < 8 := by
                rw [UInt64.lt_iff_toNat_lt]
                have hle : (24 : UInt64) ≤ k := by
                  rw [UInt64.le_iff_toNat_le]; simpa using Nat.le_of_not_lt hk24
                rw [UInt64.toNat_sub_of_le _ _ hle]
                simp; omega
              rw [← hshift p1 24, ← hshift p2 24]
              exact readU8_eq_of_readU64_eq hj hab3

private theorem cancel_ok_only_if_stored_sender_signed_aux (sender progId : Ptr)
    (op : UInt8) (s s' : SvmState) (hop : op = opCancel ∨ op = opReclaim)
    (h : cancel sender progId op s = .ok () s') :
    s.readU8 (sender + ABI.accIsSignerOffset) ≠ 0 ∧
    ∃ vault : Ptr, AccountView.nextCursor sender s = .ok vault s ∧
      ∀ k : UInt64, k < 32 →
        s.readU8 (AccountView.dataPtr vault + offSender + k) =
          s.readU8 (AccountView.keyPtr sender + k) := by
  -- `checkVault`, `settle`, `readUnixTime` and `credit` are private; the
  -- expanded form below is definitionally the body of `cancel`.
  change (do
    let vault ← AccountView.nextCursor sender
    AccountView.requireNonDup sender
    (do
      AccountView.requireNonDup vault
      SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
      SolanaM.require ((← AccountView.dataLen vault) == vSize) Err.invalidAccountData
      SolanaM.require ((← AccountView.readDataU64 vault offMagic) == magic)
        Err.uninitializedAccount)
    SolanaM.require (← AccountView.isWritable sender) Err.invalidAccountData
    let isSender ← pubkeyEq (AccountView.dataPtr vault + offSender) (AccountView.keyPtr sender)
    let signed ← AccountView.isSigner sender
    (do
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
      (do
        let bal ← AccountView.lamports sender
        let nb ← checkedAdd64 bal r
        AccountView.setLamports sender nb)
      (do
        let bal ← AccountView.lamports sender
        let nb ← checkedAdd64 bal sd
        AccountView.setLamports sender nb))) s = .ok () s' at h
  obtain ⟨vault, s1, hnext, h⟩ := Verify.bind_ok h
  have hs1 : s1 = s := nextCursor_state hnext
  rw [hs1] at h hnext
  obtain ⟨_, s2, hnd, h⟩ := Verify.bind_ok h
  have hs2 : s2 = s := requireNonDup_state hnd
  rw [hs2] at h
  obtain ⟨_, s3, hcv, h⟩ := Verify.bind_ok h
  have hs3 : s3 = s := by
    obtain ⟨_, t1, ht1, hcv⟩ := Verify.bind_ok hcv
    have ht1' : t1 = s := requireNonDup_state ht1
    rw [ht1'] at hcv
    obtain ⟨w, t2, ht2, hcv⟩ := Verify.bind_ok hcv
    obtain ⟨_, ht2'⟩ := isWritable_ok ht2
    rw [ht2'] at hcv
    obtain ⟨_, t3, ht3, hcv⟩ := Verify.bind_ok hcv
    obtain ⟨_, ht3'⟩ := Verify.require_ok ht3
    rw [ht3'] at hcv
    obtain ⟨own, t4, ht4, hcv⟩ := Verify.bind_ok hcv
    obtain ⟨ht4', _⟩ := pubkeyEq_ok ht4
    rw [ht4'] at hcv
    obtain ⟨_, t5, ht5, hcv⟩ := Verify.bind_ok hcv
    obtain ⟨_, ht5'⟩ := Verify.require_ok ht5
    rw [ht5'] at hcv
    obtain ⟨dl, t6, ht6, hcv⟩ := Verify.bind_ok hcv
    have ht6' : t6 = s := dataLen_state ht6
    rw [ht6'] at hcv
    obtain ⟨_, t7, ht7, hcv⟩ := Verify.bind_ok hcv
    obtain ⟨_, ht7'⟩ := Verify.require_ok ht7
    rw [ht7'] at hcv
    obtain ⟨mg, t8, ht8, hcv⟩ := Verify.bind_ok hcv
    have ht8' : t8 = s := readDataU64_state ht8
    rw [ht8'] at hcv
    obtain ⟨_, ht9'⟩ := Verify.require_ok hcv
    exact ht9'
  rw [hs3] at h
  obtain ⟨w, s4, hw, h⟩ := Verify.bind_ok h
  obtain ⟨_, hs4⟩ := isWritable_ok hw
  rw [hs4] at h
  obtain ⟨_, s5, hreq, h⟩ := Verify.bind_ok h
  obtain ⟨_, hs5⟩ := Verify.require_ok hreq
  rw [hs5] at h
  obtain ⟨isSender, s6, his, h⟩ := Verify.bind_ok h
  obtain ⟨hs6, his_bytes⟩ := pubkeyEq_ok his
  rw [hs6] at h
  obtain ⟨signed, s7, hsigned, h⟩ := Verify.bind_ok h
  obtain ⟨hsigned_eq, hs7⟩ := isSigner_ok hsigned
  rw [hs7] at h
  obtain ⟨now, s8, _hnw, h⟩ := Verify.bind_ok h
  obtain ⟨releaseAt, s9, _hrel, h⟩ := Verify.bind_ok h
  obtain ⟨amount, s10, _hamt, h⟩ := Verify.bind_ok h
  obtain ⟨lam, s11, _hlam, h⟩ := Verify.bind_ok h
  obtain ⟨⟨r, sd⟩, s12, hpay, _h⟩ := Verify.bind_ok h
  obtain ⟨_, _, hcase⟩ := Verify.payoutStep_ok hpay
  have hok : (isSender && signed) = true := by
    rcases hcase with hc | hc | hc
    · exact hc.2.1
    · rcases hop with rfl | rfl
      · exact absurd hc.2.1 (by decide)
      · exact absurd hc.2.1 (by decide)
    · exact hc.2.2.2.1
  have his_true : isSender = true := (Bool.and_eq_true _ _).mp hok |>.1
  have hsigned_true : signed = true := (Bool.and_eq_true _ _).mp hok |>.2
  constructor
  · rw [hsigned_eq] at hsigned_true
    simpa using hsigned_true
  · exact ⟨vault, hnext, his_bytes his_true⟩

end ProtectedTransfer

open LeanSVM in
theorem ProtectedTransfer.cancel_ok_only_if_stored_sender_signed (sender progId : Ptr)
    (op : UInt8) (s s' : SvmState) (hop : op = opCancel ∨ op = opReclaim)
    (h : cancel sender progId op s = .ok () s') :
    s.readU8 (sender + ABI.accIsSignerOffset) ≠ 0 ∧
    ∃ vault : Ptr, AccountView.nextCursor sender s = .ok vault s ∧
      ∀ k : UInt64, k < 32 →
        s.readU8 (AccountView.dataPtr vault + offSender + k) =
          s.readU8 (AccountView.keyPtr sender + k) :=
  ProtectedTransfer.cancel_ok_only_if_stored_sender_signed_aux sender progId op s s' hop h
