import ProtectedTransfer

open LeanSVM
open ProtectedTransfer

private theorem loadU8_ok {p : Ptr} {s s' : SvmState} {b : UInt8}
    (h : rawLoadU8 p s = .ok b s') : b = s.readU8 p ∧ s' = s := by
  simp only [rawLoadU8, SvmStep.ok.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

private theorem loadU64_ok {p : Ptr} {s s' : SvmState} {b : UInt64}
    (h : rawLoadU64 p s = .ok b s') : b = s.readU64 p ∧ s' = s := by
  simp only [rawLoadU64, SvmStep.ok.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

private theorem isSigner_ok {acc : Ptr} {s s' : SvmState} {b : Bool}
    (h : AccountView.isSigner acc s = .ok b s') :
    s' = s ∧ b = (s.readU8 (acc + ABI.accIsSignerOffset) != 0) := by
  unfold AccountView.isSigner at h
  obtain ⟨x, s1, h1, h2⟩ := Verify.bind_ok h
  obtain ⟨hx, rfl⟩ := loadU8_ok h1
  obtain ⟨hb, rfl⟩ := Verify.pure_ok h2
  exact ⟨rfl, by rw [← hb, hx]⟩

private theorem isWritable_ok {acc : Ptr} {s s' : SvmState} {b : Bool}
    (h : AccountView.isWritable acc s = .ok b s') : s' = s := by
  unfold AccountView.isWritable at h
  obtain ⟨x, s1, h1, h2⟩ := Verify.bind_ok h
  obtain ⟨-, rfl⟩ := loadU8_ok h1
  obtain ⟨-, rfl⟩ := Verify.pure_ok h2
  rfl

private theorem dataLen_ok {acc : Ptr} {s s' : SvmState} {b : UInt64}
    (h : AccountView.dataLen acc s = .ok b s') : s' = s := by
  unfold AccountView.dataLen at h
  exact (loadU64_ok h).2

private theorem readDataU64_ok {acc : Ptr} {off : UInt64} {s s' : SvmState} {b : UInt64}
    (h : AccountView.readDataU64 acc off s = .ok b s') : s' = s := by
  unfold AccountView.readDataU64 at h
  exact (loadU64_ok h).2

private theorem lamports_ok {acc : Ptr} {s s' : SvmState} {b : UInt64}
    (h : AccountView.lamports acc s = .ok b s') : s' = s := by
  unfold AccountView.lamports at h
  exact (loadU64_ok h).2

private theorem require_state {c : Bool} {e : UInt64} {s s' : SvmState}
    (h : SolanaM.require c e s = .ok () s') : s' = s := (Verify.require_ok h).2

private theorem hor (x y n : Nat) (hx : x < 2^n) : (x ||| y * 2^n) = x + y * 2^n := by
  have h := Nat.shiftLeft_add_eq_or_of_lt hx y
  rw [Nat.shiftLeft_eq] at h
  rw [Nat.or_comm, ← h]
  omega
private theorem readU64_toNat (s : SvmState) (p : Ptr) :
    (s.readU64 p).toNat = (s.mem p).toNat + (s.mem (p+1)).toNat * 256 +
      (s.mem (p+2)).toNat * 65536 + (s.mem (p+3)).toNat * 16777216 +
      (s.mem (p+4)).toNat * 4294967296 + (s.mem (p+5)).toNat * 1099511627776 +
      (s.mem (p+6)).toNat * 281474976710656 + (s.mem (p+7)).toNat * 72057594037927936 := by
  have e1 : ∀ a : UInt64, a + 4 + 1 = a + 5 := fun a => by simp [UInt64.add_assoc]
  have e2 : ∀ a : UInt64, a + 4 + 2 = a + 6 := fun a => by simp [UInt64.add_assoc]
  have e3 : ∀ a : UInt64, a + 4 + 3 = a + 7 := fun a => by simp [UInt64.add_assoc]
  simp only [SvmState.readU64, SvmState.readU32, e1, e2, e3,
    UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64,
    UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.shiftLeft_eq]
  show ((s.mem p).toNat ||| (s.mem (p+1)).toNat * 256 % 4294967296 |||
        (s.mem (p+2)).toNat * 65536 % 4294967296 |||
        (s.mem (p+3)).toNat * 16777216 % 4294967296) |||
      (((s.mem (p+4)).toNat ||| (s.mem (p+5)).toNat * 256 % 4294967296 |||
        (s.mem (p+6)).toNat * 65536 % 4294967296 |||
        (s.mem (p+7)).toNat * 16777216 % 4294967296) * 4294967296 % 18446744073709551616) = _
  have b0 := (s.mem p).toNat_lt
  have b1 := (s.mem (p+1)).toNat_lt
  have b2 := (s.mem (p+2)).toNat_lt
  have b3 := (s.mem (p+3)).toNat_lt
  have b4 := (s.mem (p+4)).toNat_lt
  have b5 := (s.mem (p+5)).toNat_lt
  have b6 := (s.mem (p+6)).toNat_lt
  have b7 := (s.mem (p+7)).toNat_lt
  rw [Nat.mod_eq_of_lt (by omega : (s.mem (p+1)).toNat * 256 < 4294967296),
    Nat.mod_eq_of_lt (by omega : (s.mem (p+2)).toNat * 65536 < 4294967296),
    Nat.mod_eq_of_lt (by omega : (s.mem (p+3)).toNat * 16777216 < 4294967296),
    Nat.mod_eq_of_lt (by omega : (s.mem (p+5)).toNat * 256 < 4294967296),
    Nat.mod_eq_of_lt (by omega : (s.mem (p+6)).toNat * 65536 < 4294967296),
    Nat.mod_eq_of_lt (by omega : (s.mem (p+7)).toNat * 16777216 < 4294967296)]
  rw [hor _ _ 8 (by omega), hor _ _ 16 (by omega), hor _ _ 24 (by omega),
    hor _ _ 8 (by omega), hor _ _ 16 (by omega), hor _ _ 24 (by omega)]
  rw [Nat.mod_eq_of_lt (by omega :
    ((s.mem (p+4)).toNat + (s.mem (p+5)).toNat * 256 + (s.mem (p+6)).toNat * 65536 +
      (s.mem (p+7)).toNat * 16777216) * 4294967296 < 18446744073709551616)]
  rw [hor _ _ 32 (by omega)]
  omega


private theorem word_bytes {s : SvmState} {p q : Ptr}
    (w : s.readU64 p = s.readU64 q) (k : UInt64) (hk : k < 8) :
    s.readU8 (p + k) = s.readU8 (q + k) := by
  have hw := congrArg UInt64.toNat w
  rw [readU64_toNat, readU64_toNat] at hw
  have bp0 := (s.mem (p)).toNat_lt
  have bp1 := (s.mem (p+1)).toNat_lt
  have bp2 := (s.mem (p+2)).toNat_lt
  have bp3 := (s.mem (p+3)).toNat_lt
  have bp4 := (s.mem (p+4)).toNat_lt
  have bp5 := (s.mem (p+5)).toNat_lt
  have bp6 := (s.mem (p+6)).toNat_lt
  have bp7 := (s.mem (p+7)).toNat_lt
  have bq0 := (s.mem (q)).toNat_lt
  have bq1 := (s.mem (q+1)).toNat_lt
  have bq2 := (s.mem (q+2)).toNat_lt
  have bq3 := (s.mem (q+3)).toNat_lt
  have bq4 := (s.mem (q+4)).toNat_lt
  have bq5 := (s.mem (q+5)).toNat_lt
  have bq6 := (s.mem (q+6)).toNat_lt
  have bq7 := (s.mem (q+7)).toNat_lt
  have hkn : k.toNat < 8 := by exact_mod_cast hk
  have hcases : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨
      k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 := by omega
  rcases hcases with h|h|h|h|h|h|h|h <;>
    · have hk' : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
      rw [h] at hk'
      rw [hk']
      simp at ⊢
      apply UInt8.toNat_inj.mp
      simp only [SvmState.readU8]
      omega

private theorem pubkeyEq_ok {p1 p2 : Ptr} {s s' : SvmState} {b : Bool}
    (h : pubkeyEq p1 p2 s = .ok b s') :
    s' = s ∧ (b = true → ∀ k : UInt64, k < 32 →
      s.readU8 (p1 + k) = s.readU8 (p2 + k)) := by
  unfold pubkeyEq at h
  obtain ⟨a0, s1, h1, q1⟩ := Verify.bind_ok h
  obtain ⟨ha0, hsx⟩ := loadU64_ok h1
  have : s = _ := hsx.symm; subst this
  obtain ⟨b0, s2, h2, q2⟩ := Verify.bind_ok q1
  obtain ⟨hb0, hsx⟩ := loadU64_ok h2
  have : s = _ := hsx.symm; subst this
  by_cases h0 : a0 = b0
  · have hne : (a0 != b0) = false := by cases h' : (a0 != b0) with | false => rfl | true => exact absurd (bne_iff_ne.mp h') (fun he => he h0)
    rw [ite_eq_right (by rw [hne]; exact Bool.false_ne_true)] at q2
    obtain ⟨a1, s3, h3, q3⟩ := Verify.bind_ok q2
    obtain ⟨ha1, hsx⟩ := loadU64_ok h3
    have : s = _ := hsx.symm; subst this
    obtain ⟨b1, s4, h4, q4⟩ := Verify.bind_ok q3
    obtain ⟨hb1, hsx⟩ := loadU64_ok h4
    have : s = _ := hsx.symm; subst this
    by_cases h1' : a1 = b1
    · have hne1 : (a1 != b1) = false := by cases h' : (a1 != b1) with | false => rfl | true => exact absurd (bne_iff_ne.mp h') (fun he => he h1')
      rw [ite_eq_right (by rw [hne1]; exact Bool.false_ne_true)] at q4
      obtain ⟨a2, s5, h5, q5⟩ := Verify.bind_ok q4
      obtain ⟨ha2, hsx⟩ := loadU64_ok h5
      have : s = _ := hsx.symm; subst this
      obtain ⟨b2, s6, h6, q6⟩ := Verify.bind_ok q5
      obtain ⟨hb2, hsx⟩ := loadU64_ok h6
      have : s = _ := hsx.symm; subst this
      by_cases h2' : a2 = b2
      · have hne2 : (a2 != b2) = false := by cases h' : (a2 != b2) with | false => rfl | true => exact absurd (bne_iff_ne.mp h') (fun he => he h2')
        rw [ite_eq_right (by rw [hne2]; exact Bool.false_ne_true)] at q6
        obtain ⟨a3, s7, h7, q7⟩ := Verify.bind_ok q6
        obtain ⟨ha3, hsx⟩ := loadU64_ok h7
        have : s = _ := hsx.symm; subst this
        obtain ⟨b3, s8, h8, q8⟩ := Verify.bind_ok q7
        obtain ⟨hb3, hsx⟩ := loadU64_ok h8
        have : s = _ := hsx.symm; subst this
        obtain ⟨hb, hs'⟩ := Verify.pure_ok q8
        refine ⟨hs', fun hbtrue k hk => ?_⟩
        have w0 : s.readU64 p1 = s.readU64 p2 := by rw [← ha0, ← hb0, h0]
        have w1 : s.readU64 (p1 + 8) = s.readU64 (p2 + 8) := by rw [← ha1, ← hb1, h1']
        have w2 : s.readU64 (p1 + 16) = s.readU64 (p2 + 16) := by rw [← ha2, ← hb2, h2']
        have h3' : a3 = b3 := by
          have : (a3 == b3) = true := hb.trans hbtrue
          exact beq_iff_eq.mp this
        have w3 : s.readU64 (p1 + 24) = s.readU64 (p2 + 24) := by rw [← ha3, ← hb3, h3']
        have hkn : k.toNat < 32 := by exact_mod_cast hk
        have hcases : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 ∨ k.toNat = 8 ∨ k.toNat = 9 ∨ k.toNat = 10 ∨ k.toNat = 11 ∨ k.toNat = 12 ∨ k.toNat = 13 ∨ k.toNat = 14 ∨ k.toNat = 15 ∨ k.toNat = 16 ∨ k.toNat = 17 ∨ k.toNat = 18 ∨ k.toNat = 19 ∨ k.toNat = 20 ∨ k.toNat = 21 ∨ k.toNat = 22 ∨ k.toNat = 23 ∨ k.toNat = 24 ∨ k.toNat = 25 ∨ k.toNat = 26 ∨ k.toNat = 27 ∨ k.toNat = 28 ∨ k.toNat = 29 ∨ k.toNat = 30 ∨ k.toNat = 31 := by omega
        rcases hcases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
        · have hk' : k = 0 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w0 0 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 1 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w0 1 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 2 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w0 2 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 3 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w0 3 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 4 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w0 4 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 5 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w0 5 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 6 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w0 6 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 7 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w0 7 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 8 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w1 0 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 9 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w1 1 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 10 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w1 2 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 11 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w1 3 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 12 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w1 4 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 13 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w1 5 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 14 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w1 6 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 15 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w1 7 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 16 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w2 0 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 17 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w2 1 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 18 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w2 2 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 19 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w2 3 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 20 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w2 4 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 21 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w2 5 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 22 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w2 6 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 23 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w2 7 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 24 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w3 0 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 25 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w3 1 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 26 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w3 2 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 27 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w3 3 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 28 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w3 4 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 29 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w3 5 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 30 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w3 6 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
        · have hk' : k = 31 := by
            have h1 : k = UInt64.ofNat k.toNat := UInt64.ofNat_toNat.symm
            rw [h] at h1
            rw [h1]
            rfl
          rw [hk']
          have hb := word_bytes w3 7 (by decide)
          try simp only [UInt64.add_assoc] at hb
          exact hb
      · have hne2 : (a2 != b2) = true := by rw [bne_iff_ne]; exact h2'
        rw [ite_eq_left hne2] at q6
        obtain ⟨hbf, hs'⟩ := Verify.pure_ok q6
        exact ⟨hs', fun hbtrue => by rw [hbtrue] at hbf; cases hbf⟩
    · have hne1 : (a1 != b1) = true := by rw [bne_iff_ne]; exact h1'
      rw [ite_eq_left hne1] at q4
      obtain ⟨hbf, hs'⟩ := Verify.pure_ok q4
      exact ⟨hs', fun hbtrue => by rw [hbtrue] at hbf; cases hbf⟩
  · have hne : (a0 != b0) = true := by rw [bne_iff_ne]; exact h0
    rw [ite_eq_left hne] at q2
    obtain ⟨hbf, hs'⟩ := Verify.pure_ok q2
    exact ⟨hs', fun hbtrue => by rw [hbtrue] at hbf; cases hbf⟩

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
  obtain ⟨vault, s1, hv, m1⟩ := Verify.bind_ok h
  have hv' : AccountView.nextCursor sender s = .ok vault s := by
    rw [AccountView.nextCursor_exact] at hv
    cases hv
    rw [AccountView.nextCursor_exact]
  have hs1 : s = s1 := by
    rw [AccountView.nextCursor_exact] at hv
    cases hv
    rfl
  subst hs1
  obtain ⟨_, s2, hnd, m2⟩ := Verify.bind_ok m1
  have hs2 : s = s2 := by
    obtain ⟨-, hs⟩ := (AccountView.requireNonDup_ok_iff sender _ s s2).mp hnd
    exact hs.symm
  subst hs2
  obtain ⟨_, s3, hcv, m3⟩ := Verify.bind_ok m2
  have hcv' : (do
      AccountView.requireNonDup vault
      SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
      SolanaM.require ((← AccountView.dataLen vault) == vSize) Err.invalidAccountData
      SolanaM.require ((← AccountView.readDataU64 vault offMagic) == magic)
        Err.uninitializedAccount
      : SolanaM Unit) s = .ok () s3 := hcv
  have hs3 : s = s3 := by
    obtain ⟨_, t1, g1, hcv1⟩ := Verify.bind_ok hcv'
    obtain ⟨-, ht1⟩ := (AccountView.requireNonDup_ok_iff vault _ s t1).mp g1
    subst ht1
    obtain ⟨_, t2, g2, hcv2⟩ := Verify.bind_ok hcv1
    have : _ = _ := isWritable_ok g2; subst this
    obtain ⟨_, t3, g3, hcv3⟩ := Verify.bind_ok hcv2
    have : _ = _ := require_state g3; subst this
    obtain ⟨_, t4, g4, hcv4⟩ := Verify.bind_ok hcv3
    have : _ = _ := (pubkeyEq_ok g4).1; subst this
    obtain ⟨_, t5, g5, hcv5⟩ := Verify.bind_ok hcv4
    have : _ = _ := require_state g5; subst this
    obtain ⟨_, t6, g6, hcv6⟩ := Verify.bind_ok hcv5
    have : _ = _ := dataLen_ok g6; subst this
    obtain ⟨_, t7, g7, hcv7⟩ := Verify.bind_ok hcv6
    have : _ = _ := require_state g7; subst this
    obtain ⟨_, t8, g8, hcv8⟩ := Verify.bind_ok hcv7
    have : _ = _ := readDataU64_ok g8; subst this
    exact (require_state hcv8).symm
  subst hs3
  obtain ⟨w, s4, hw, m4⟩ := Verify.bind_ok m3
  have : s = s4 := (isWritable_ok hw).symm; subst this
  obtain ⟨_, s5, hreq, m5⟩ := Verify.bind_ok m4
  have : s = s5 := (require_state hreq).symm; subst this
  obtain ⟨isSender, s6, his, m6⟩ := Verify.bind_ok m5
  obtain ⟨hs6, hbytes⟩ := pubkeyEq_ok his
  have : s = s6 := hs6.symm; subst this
  obtain ⟨signed, s7, hsg, m7⟩ := Verify.bind_ok m6
  obtain ⟨hs7, hsign⟩ := isSigner_ok hsg
  have : s = s7 := hs7.symm; subst this
  have hst : (do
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
          AccountView.setLamports sender nb)
        : SolanaM Unit) s = .ok () s' := m7
  obtain ⟨now, t1, g1, st1⟩ := Verify.bind_ok hst
  obtain ⟨releaseAt, t2, g2, st2⟩ := Verify.bind_ok st1
  have : _ = _ := readDataU64_ok g2; subst this
  obtain ⟨amount, t3, g3, st3⟩ := Verify.bind_ok st2
  have : _ = _ := readDataU64_ok g3; subst this
  obtain ⟨lam, t4, g4, st4⟩ := Verify.bind_ok st3
  have : _ = _ := lamports_ok g4; subst this
  obtain ⟨⟨r, sd⟩, t5, g5, st5⟩ := Verify.bind_ok st4
  obtain ⟨-, -, hcase⟩ := Verify.payoutStep_ok g5
  have hok : (isSender && signed) = true := by
    rcases hop with rfl | rfl
    · rcases hcase with hc | hc | hc
      · exact hc.2.1
      · exact absurd rfl hc.1
      · exact absurd rfl hc.1
    · rcases hcase with hc | hc | hc
      · exact absurd hc.1 (by decide)
      · exact absurd hc.2.1 (by decide)
      · exact hc.2.2.2.1
  have hisT : isSender = true := by
    cases isSender <;> simp_all
  have hsgT : signed = true := by
    cases signed <;> simp_all
  constructor
  · rw [hsign] at hsgT
    simp only [bne_iff_ne, ne_eq] at hsgT
    exact hsgT
  · exact ⟨vault, hv', hbytes hisT⟩
