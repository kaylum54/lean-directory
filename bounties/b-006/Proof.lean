import ProtectedTransfer

open LeanSVM ProtectedTransfer

private theorem rawLoadU8_ok {p : Ptr} {s s' : SvmState} {b : UInt8}
    (h : rawLoadU8 p s = .ok b s') : b = s.readU8 p ∧ s' = s := by
  unfold rawLoadU8 at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem rawLoadU64_ok {p : Ptr} {s s' : SvmState} {b : UInt64}
    (h : rawLoadU64 p s = .ok b s') : b = s.readU64 p ∧ s' = s := by
  unfold rawLoadU64 at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem require_bind_ok {α : Type} {m : SolanaM α} {c : α → Bool}
    {e : UInt64} {s s' : SvmState} {u : Unit}
    (h : (m >>= fun x => SolanaM.require (c x) e) s = .ok u s') :
    ∃ a s1, m s = .ok a s1 ∧ c a = true ∧ s' = s1 := by
  obtain ⟨x, s1, hm, hr⟩ := Verify.bind_ok h
  obtain ⟨hc, hseq⟩ := Verify.require_ok hr
  exact ⟨x, s1, hm, hc, hseq⟩

private theorem nextCursor_preserves {acc v : Ptr} {s s' : SvmState}
    (h : AccountView.nextCursor acc s = .ok v s') : s' = s := by
  unfold AccountView.nextCursor at h
  obtain ⟨dup, t1, h1, h2⟩ := Verify.bind_ok h
  obtain ⟨-, ht⟩ := rawLoadU8_ok h1
  rw [ht] at h2
  split at h2
  · obtain ⟨dlen, t1, h1, h3⟩ := Verify.bind_ok h2
    obtain ⟨-, ht⟩ := rawLoadU64_ok h1
    rw [ht] at h3
    exact (Verify.pure_ok h3).2
  · exact (Verify.pure_ok h2).2

private theorem requireNonDup_preserves {acc : AccountView} {s s' : SvmState}
    {u : Unit} (h : (AccountView.requireNonDup acc) s = .ok u s') : s' = s := by
  unfold AccountView.requireNonDup at h
  obtain ⟨x, t1, hm, -, hseq⟩ := require_bind_ok h
  exact hseq.trans (rawLoadU8_ok hm).2

private theorem isWritable_preserves {acc : AccountView} {s s' : SvmState}
    {b : Bool} (h : AccountView.isWritable acc s = .ok b s') : s' = s := by
  unfold AccountView.isWritable at h
  obtain ⟨x, t1, h1, h2⟩ := Verify.bind_ok h
  obtain ⟨-, ht⟩ := rawLoadU8_ok h1
  rw [ht] at h2
  exact (Verify.pure_ok h2).2

private theorem isSigner_ok {acc : AccountView} {s s' : SvmState} {b : Bool}
    (h : AccountView.isSigner acc s = .ok b s') :
    b = (s.readU8 (acc + ABI.accIsSignerOffset) != 0) ∧ s' = s := by
  unfold AccountView.isSigner at h
  obtain ⟨x, t1, h1, h2⟩ := Verify.bind_ok h
  obtain ⟨rfl, ht⟩ := rawLoadU8_ok h1
  rw [ht] at h2
  obtain ⟨he, ht⟩ := Verify.pure_ok h2
  exact ⟨he.symm, ht⟩

private theorem dataLen_preserves {acc : AccountView} {s s' : SvmState}
    {b : UInt64} (h : AccountView.dataLen acc s = .ok b s') : s' = s := by
  unfold AccountView.dataLen at h
  exact (rawLoadU64_ok h).2

private theorem readDataU64_preserves {acc : AccountView} {off : UInt64}
    {s s' : SvmState} {b : UInt64}
    (h : AccountView.readDataU64 acc off s = .ok b s') : s' = s := by
  unfold AccountView.readDataU64 at h
  exact (rawLoadU64_ok h).2

private theorem pubkeyEq_ok {p1 p2 : Ptr} {s s' : SvmState} {b : Bool}
    (h : pubkeyEq p1 p2 s = .ok b s') :
    s' = s ∧ (b = true →
      s.readU64 p1 = s.readU64 p2 ∧
      s.readU64 (p1 + 8) = s.readU64 (p2 + 8) ∧
      s.readU64 (p1 + 16) = s.readU64 (p2 + 16) ∧
      s.readU64 (p1 + 24) = s.readU64 (p2 + 24)) := by
  unfold pubkeyEq at h
  obtain ⟨a0, t1, h1, h2⟩ := Verify.bind_ok h
  obtain ⟨rfl, ht⟩ := rawLoadU64_ok h1
  rw [ht] at h2
  obtain ⟨b0, t1, h1, h3⟩ := Verify.bind_ok h2
  obtain ⟨rfl, ht⟩ := rawLoadU64_ok h1
  rw [ht] at h3
  split at h3
  · obtain ⟨rfl, ht⟩ := Verify.pure_ok h3
    exact ⟨ht, fun hb => by cases hb⟩
  · rename_i hne
    have e0 : s.readU64 p1 = s.readU64 p2 := by
      exact Classical.byContradiction (fun hc => hne (bne_iff_ne.mpr hc))
    obtain ⟨a1, t1, h1, h4⟩ := Verify.bind_ok h3
    obtain ⟨rfl, ht⟩ := rawLoadU64_ok h1
    rw [ht] at h4
    obtain ⟨b1, t1, h1, h5⟩ := Verify.bind_ok h4
    obtain ⟨rfl, ht⟩ := rawLoadU64_ok h1
    rw [ht] at h5
    split at h5
    · obtain ⟨rfl, ht⟩ := Verify.pure_ok h5
      exact ⟨ht, fun hb => by cases hb⟩
    · rename_i hne
      have e1 : s.readU64 (p1 + 8) = s.readU64 (p2 + 8) := by
        exact Classical.byContradiction (fun hc => hne (bne_iff_ne.mpr hc))
      obtain ⟨a2, t1, h1, h6⟩ := Verify.bind_ok h5
      obtain ⟨rfl, ht⟩ := rawLoadU64_ok h1
      rw [ht] at h6
      obtain ⟨b2, t1, h1, h7⟩ := Verify.bind_ok h6
      obtain ⟨rfl, ht⟩ := rawLoadU64_ok h1
      rw [ht] at h7
      split at h7
      · obtain ⟨rfl, ht⟩ := Verify.pure_ok h7
        exact ⟨ht, fun hb => by cases hb⟩
      · rename_i hne
        have e2 : s.readU64 (p1 + 16) = s.readU64 (p2 + 16) := by
          exact Classical.byContradiction (fun hc => hne (bne_iff_ne.mpr hc))
        obtain ⟨a3, t1, h1, h8⟩ := Verify.bind_ok h7
        obtain ⟨rfl, ht⟩ := rawLoadU64_ok h1
        rw [ht] at h8
        obtain ⟨b3, t1, h1, h9⟩ := Verify.bind_ok h8
        obtain ⟨rfl, ht⟩ := rawLoadU64_ok h1
        rw [ht] at h9
        obtain ⟨rfl, ht⟩ := Verify.pure_ok h9
        exact ⟨ht, fun hb => ⟨e0, e1, e2, beq_iff_eq.mp hb⟩⟩

private theorem uint64_add_assoc' (p a b : UInt64) : p + (a + b) = p + a + b := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add]
  have hp := p.toNat_lt
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  omega

private theorem uint64_add_zero' (p : UInt64) : p + 0 = p := by
  apply UInt64.toNat_inj.mp
  have h0 : (0 : UInt64).toNat = 0 := rfl
  simp only [UInt64.toNat_add, h0]
  have hp := p.toNat_lt
  omega

private theorem testBit_byte (x : UInt8) (i : Nat) (hi : 8 ≤ i) :
    Nat.testBit x.toNat i = false := by
  have hlt : x.toNat < 2 ^ i := by
    have h1 : 256 ≤ 2 ^ i := by
      calc 256 = 2 ^ 8 := rfl
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
    have := x.toNat_lt
    omega
  exact Nat.testBit_lt_two_pow hlt

private theorem uint64_cases_lt8 {k : UInt64} (hk : k < 8) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
  have hkn : k.toNat < 8 := by
    have h := UInt64.lt_iff_toNat_lt.mp hk
    rwa [show (8 : UInt64).toNat = 8 from rfl] at h
  have hcases : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  · exact Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl))
  · exact Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl)))
  · exact Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((UInt64.toNat_inj.mp (by rw [h]; rfl)))))))))

private theorem uint64_cases_lt32 {k : UInt64} (hk : k < 32) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by
  have hkn : k.toNat < 32 := by
    have h := UInt64.lt_iff_toNat_lt.mp hk
    rwa [show (32 : UInt64).toNat = 32 from rfl] at h
  have hcases : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 ∨ k.toNat = 8 ∨ k.toNat = 9 ∨ k.toNat = 10 ∨ k.toNat = 11 ∨ k.toNat = 12 ∨ k.toNat = 13 ∨ k.toNat = 14 ∨ k.toNat = 15 ∨ k.toNat = 16 ∨ k.toNat = 17 ∨ k.toNat = 18 ∨ k.toNat = 19 ∨ k.toNat = 20 ∨ k.toNat = 21 ∨ k.toNat = 22 ∨ k.toNat = 23 ∨ k.toNat = 24 ∨ k.toNat = 25 ∨ k.toNat = 26 ∨ k.toNat = 27 ∨ k.toNat = 28 ∨ k.toNat = 29 ∨ k.toNat = 30 ∨ k.toNat = 31 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl))
  · exact Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl)))
  · exact Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl)))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl)))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl)))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl)))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl)))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl)))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl)))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl)))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [h]; rfl))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((UInt64.toNat_inj.mp (by rw [h]; rfl)))))))))))))))))))))))))))))))))

private theorem byte_eq_of_readU64_eq {s : SvmState} {a b : Ptr}
    (h : s.readU64 a = s.readU64 b) (j : UInt64) (hj : j < 8) :
    s.readU8 (a + j) = s.readU8 (b + j) := by
  have hjj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 :=
    uint64_cases_lt8 hj
  have a41 : a + 4 + 1 = a + 5 := by
    rw [← uint64_add_assoc', show (4 : UInt64) + 1 = 5 from rfl]
  have a42 : a + 4 + 2 = a + 6 := by
    rw [← uint64_add_assoc', show (4 : UInt64) + 2 = 6 from rfl]
  have a43 : a + 4 + 3 = a + 7 := by
    rw [← uint64_add_assoc', show (4 : UInt64) + 3 = 7 from rfl]
  have b41 : b + 4 + 1 = b + 5 := by
    rw [← uint64_add_assoc', show (4 : UInt64) + 1 = 5 from rfl]
  have b42 : b + 4 + 2 = b + 6 := by
    rw [← uint64_add_assoc', show (4 : UInt64) + 2 = 6 from rfl]
  have b43 : b + 4 + 3 = b + 7 := by
    rw [← uint64_add_assoc', show (4 : UInt64) + 3 = 7 from rfl]
  have hnat := congrArg UInt64.toNat h
  unfold SvmState.readU64 SvmState.readU32 at hnat
  dsimp only at hnat
  rw [a41, a42, a43, b41, b42, b43] at hnat
  have h8 : (8 : UInt32).toNat = 8 := rfl
  have h16 : (16 : UInt32).toNat = 16 := rfl
  have h24 : (24 : UInt32).toNat = 24 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_or,
    UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, h8, h16, h24, h32] at hnat
  show s.mem (a + j) = s.mem (b + j)
  rcases hjj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- j = 0
    rw [uint64_add_zero', uint64_add_zero']
    apply UInt8.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 8
    · have hbit := congrArg (fun n => Nat.testBit n (0 + i)) hnat
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow] at hbit
      simp only [show ¬ (0 + i ≥ 8) from by omega,
        show ¬ (0 + i ≥ 16) from by omega,
        show ¬ (0 + i ≥ 24) from by omega,
        show ¬ (0 + i ≥ 32) from by omega,
        show (0 + i < 32) from by omega,
        show (0 + i < 64) from by omega,
        show ¬ (0 + i - 32 ≥ 8) from by omega,
        show ¬ (0 + i - 32 ≥ 16) from by omega,
        show ¬ (0 + i - 32 ≥ 24) from by omega,
        show (0 + i - 32 < 32) from by omega,
        decide_true,
        decide_false,
        Bool.false_and,
        Bool.and_false,
        Bool.or_false] at hbit
      have e1 : 0 + i = i := by omega
      rw [e1] at hbit
      exact hbit
    · rw [testBit_byte _ i (by omega), testBit_byte _ i (by omega)]
  · -- j = 1
    apply UInt8.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 8
    · have hbit := congrArg (fun n => Nat.testBit n (8 + i)) hnat
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow] at hbit
      simp only [show (8 + i ≥ 8) from by omega,
        show ¬ (8 + i ≥ 16) from by omega,
        show ¬ (8 + i ≥ 24) from by omega,
        show ¬ (8 + i ≥ 32) from by omega,
        show (8 + i < 32) from by omega,
        show (8 + i < 64) from by omega,
        show ¬ (8 + i - 32 ≥ 8) from by omega,
        show ¬ (8 + i - 32 ≥ 16) from by omega,
        show ¬ (8 + i - 32 ≥ 24) from by omega,
        show (8 + i - 32 < 32) from by omega,
        decide_true,
        decide_false,
        Bool.true_and,
        Bool.false_and,
        Bool.and_false,
        Bool.or_false,
        Bool.false_or,
        testBit_byte (s.mem a) (8 + i) (by omega),
        testBit_byte (s.mem b) (8 + i) (by omega)] at hbit
      have e1 : 8 + i - 8 = i := by omega
      rw [e1] at hbit
      exact hbit
    · rw [testBit_byte _ i (by omega), testBit_byte _ i (by omega)]
  · -- j = 2
    apply UInt8.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 8
    · have hbit := congrArg (fun n => Nat.testBit n (16 + i)) hnat
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow] at hbit
      simp only [show (16 + i ≥ 8) from by omega,
        show (16 + i ≥ 16) from by omega,
        show ¬ (16 + i ≥ 24) from by omega,
        show ¬ (16 + i ≥ 32) from by omega,
        show (16 + i < 32) from by omega,
        show (16 + i < 64) from by omega,
        show ¬ (16 + i - 32 ≥ 8) from by omega,
        show ¬ (16 + i - 32 ≥ 16) from by omega,
        show ¬ (16 + i - 32 ≥ 24) from by omega,
        show (16 + i - 32 < 32) from by omega,
        decide_true,
        decide_false,
        Bool.true_and,
        Bool.false_and,
        Bool.and_false,
        Bool.or_false,
        Bool.false_or,
        testBit_byte (s.mem a) (16 + i) (by omega),
        testBit_byte (s.mem b) (16 + i) (by omega),
        testBit_byte (s.mem (a + 1)) (16 + i - 8) (by omega),
        testBit_byte (s.mem (b + 1)) (16 + i - 8) (by omega)] at hbit
      have e1 : 16 + i - 16 = i := by omega
      rw [e1] at hbit
      exact hbit
    · rw [testBit_byte _ i (by omega), testBit_byte _ i (by omega)]
  · -- j = 3
    apply UInt8.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 8
    · have hbit := congrArg (fun n => Nat.testBit n (24 + i)) hnat
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow] at hbit
      simp only [show (24 + i ≥ 8) from by omega,
        show (24 + i ≥ 16) from by omega,
        show (24 + i ≥ 24) from by omega,
        show ¬ (24 + i ≥ 32) from by omega,
        show (24 + i < 32) from by omega,
        show (24 + i < 64) from by omega,
        show ¬ (24 + i - 32 ≥ 8) from by omega,
        show ¬ (24 + i - 32 ≥ 16) from by omega,
        show ¬ (24 + i - 32 ≥ 24) from by omega,
        show (24 + i - 32 < 32) from by omega,
        decide_true,
        decide_false,
        Bool.true_and,
        Bool.false_and,
        Bool.and_false,
        Bool.or_false,
        Bool.false_or,
        testBit_byte (s.mem a) (24 + i) (by omega),
        testBit_byte (s.mem b) (24 + i) (by omega),
        testBit_byte (s.mem (a + 1)) (24 + i - 8) (by omega),
        testBit_byte (s.mem (b + 1)) (24 + i - 8) (by omega),
        testBit_byte (s.mem (a + 2)) (24 + i - 16) (by omega),
        testBit_byte (s.mem (b + 2)) (24 + i - 16) (by omega)] at hbit
      have e1 : 24 + i - 24 = i := by omega
      rw [e1] at hbit
      exact hbit
    · rw [testBit_byte _ i (by omega), testBit_byte _ i (by omega)]
  · -- j = 4
    apply UInt8.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 8
    · have hbit := congrArg (fun n => Nat.testBit n (32 + i)) hnat
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow] at hbit
      simp only [show (32 + i ≥ 8) from by omega,
        show (32 + i ≥ 16) from by omega,
        show (32 + i ≥ 24) from by omega,
        show (32 + i ≥ 32) from by omega,
        show ¬ (32 + i < 32) from by omega,
        show (32 + i < 64) from by omega,
        show ¬ (32 + i - 32 ≥ 8) from by omega,
        show ¬ (32 + i - 32 ≥ 16) from by omega,
        show ¬ (32 + i - 32 ≥ 24) from by omega,
        show (32 + i - 32 < 32) from by omega,
        decide_true,
        decide_false,
        Bool.true_and,
        Bool.false_and,
        Bool.and_false,
        Bool.or_false,
        Bool.false_or,
        testBit_byte (s.mem a) (32 + i) (by omega),
        testBit_byte (s.mem b) (32 + i) (by omega),
        testBit_byte (s.mem (a + 1)) (32 + i - 8) (by omega),
        testBit_byte (s.mem (b + 1)) (32 + i - 8) (by omega),
        testBit_byte (s.mem (a + 2)) (32 + i - 16) (by omega),
        testBit_byte (s.mem (b + 2)) (32 + i - 16) (by omega),
        testBit_byte (s.mem (a + 3)) (32 + i - 24) (by omega),
        testBit_byte (s.mem (b + 3)) (32 + i - 24) (by omega)] at hbit
      have e1 : 32 + i - 32 = i := by omega
      rw [e1] at hbit
      exact hbit
    · rw [testBit_byte _ i (by omega), testBit_byte _ i (by omega)]
  · -- j = 5
    apply UInt8.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 8
    · have hbit := congrArg (fun n => Nat.testBit n (40 + i)) hnat
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow] at hbit
      simp only [show (40 + i ≥ 8) from by omega,
        show (40 + i ≥ 16) from by omega,
        show (40 + i ≥ 24) from by omega,
        show (40 + i ≥ 32) from by omega,
        show ¬ (40 + i < 32) from by omega,
        show (40 + i < 64) from by omega,
        show (40 + i - 32 ≥ 8) from by omega,
        show ¬ (40 + i - 32 ≥ 16) from by omega,
        show ¬ (40 + i - 32 ≥ 24) from by omega,
        show (40 + i - 32 < 32) from by omega,
        decide_true,
        decide_false,
        Bool.true_and,
        Bool.false_and,
        Bool.and_false,
        Bool.or_false,
        Bool.false_or,
        testBit_byte (s.mem a) (40 + i) (by omega),
        testBit_byte (s.mem b) (40 + i) (by omega),
        testBit_byte (s.mem (a + 1)) (40 + i - 8) (by omega),
        testBit_byte (s.mem (b + 1)) (40 + i - 8) (by omega),
        testBit_byte (s.mem (a + 2)) (40 + i - 16) (by omega),
        testBit_byte (s.mem (b + 2)) (40 + i - 16) (by omega),
        testBit_byte (s.mem (a + 3)) (40 + i - 24) (by omega),
        testBit_byte (s.mem (b + 3)) (40 + i - 24) (by omega),
        testBit_byte (s.mem (a + 4)) (40 + i - 32) (by omega),
        testBit_byte (s.mem (b + 4)) (40 + i - 32) (by omega)] at hbit
      have e1 : 40 + i - 32 - 8 = i := by omega
      rw [e1] at hbit
      exact hbit
    · rw [testBit_byte _ i (by omega), testBit_byte _ i (by omega)]
  · -- j = 6
    apply UInt8.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 8
    · have hbit := congrArg (fun n => Nat.testBit n (48 + i)) hnat
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow] at hbit
      simp only [show (48 + i ≥ 8) from by omega,
        show (48 + i ≥ 16) from by omega,
        show (48 + i ≥ 24) from by omega,
        show (48 + i ≥ 32) from by omega,
        show ¬ (48 + i < 32) from by omega,
        show (48 + i < 64) from by omega,
        show (48 + i - 32 ≥ 8) from by omega,
        show (48 + i - 32 ≥ 16) from by omega,
        show ¬ (48 + i - 32 ≥ 24) from by omega,
        show (48 + i - 32 < 32) from by omega,
        decide_true,
        decide_false,
        Bool.true_and,
        Bool.false_and,
        Bool.and_false,
        Bool.or_false,
        Bool.false_or,
        testBit_byte (s.mem a) (48 + i) (by omega),
        testBit_byte (s.mem b) (48 + i) (by omega),
        testBit_byte (s.mem (a + 1)) (48 + i - 8) (by omega),
        testBit_byte (s.mem (b + 1)) (48 + i - 8) (by omega),
        testBit_byte (s.mem (a + 2)) (48 + i - 16) (by omega),
        testBit_byte (s.mem (b + 2)) (48 + i - 16) (by omega),
        testBit_byte (s.mem (a + 3)) (48 + i - 24) (by omega),
        testBit_byte (s.mem (b + 3)) (48 + i - 24) (by omega),
        testBit_byte (s.mem (a + 4)) (48 + i - 32) (by omega),
        testBit_byte (s.mem (b + 4)) (48 + i - 32) (by omega),
        testBit_byte (s.mem (a + 5)) (48 + i - 32 - 8) (by omega),
        testBit_byte (s.mem (b + 5)) (48 + i - 32 - 8) (by omega)] at hbit
      have e1 : 48 + i - 32 - 16 = i := by omega
      rw [e1] at hbit
      exact hbit
    · rw [testBit_byte _ i (by omega), testBit_byte _ i (by omega)]
  · -- j = 7
    apply UInt8.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 8
    · have hbit := congrArg (fun n => Nat.testBit n (56 + i)) hnat
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow] at hbit
      simp only [show (56 + i ≥ 8) from by omega,
        show (56 + i ≥ 16) from by omega,
        show (56 + i ≥ 24) from by omega,
        show (56 + i ≥ 32) from by omega,
        show ¬ (56 + i < 32) from by omega,
        show (56 + i < 64) from by omega,
        show (56 + i - 32 ≥ 8) from by omega,
        show (56 + i - 32 ≥ 16) from by omega,
        show (56 + i - 32 ≥ 24) from by omega,
        show (56 + i - 32 < 32) from by omega,
        decide_true,
        decide_false,
        Bool.true_and,
        Bool.and_false,
        Bool.or_false,
        Bool.false_or,
        testBit_byte (s.mem a) (56 + i) (by omega),
        testBit_byte (s.mem b) (56 + i) (by omega),
        testBit_byte (s.mem (a + 1)) (56 + i - 8) (by omega),
        testBit_byte (s.mem (b + 1)) (56 + i - 8) (by omega),
        testBit_byte (s.mem (a + 2)) (56 + i - 16) (by omega),
        testBit_byte (s.mem (b + 2)) (56 + i - 16) (by omega),
        testBit_byte (s.mem (a + 3)) (56 + i - 24) (by omega),
        testBit_byte (s.mem (b + 3)) (56 + i - 24) (by omega),
        testBit_byte (s.mem (a + 4)) (56 + i - 32) (by omega),
        testBit_byte (s.mem (b + 4)) (56 + i - 32) (by omega),
        testBit_byte (s.mem (a + 5)) (56 + i - 32 - 8) (by omega),
        testBit_byte (s.mem (b + 5)) (56 + i - 32 - 8) (by omega),
        testBit_byte (s.mem (a + 6)) (56 + i - 32 - 16) (by omega),
        testBit_byte (s.mem (b + 6)) (56 + i - 32 - 16) (by omega)] at hbit
      have e1 : 56 + i - 32 - 24 = i := by omega
      rw [e1] at hbit
      exact hbit
    · rw [testBit_byte _ i (by omega), testBit_byte _ i (by omega)]

private theorem byte_eq_of_blocks {s : SvmState} {p1 p2 : Ptr}
    (e0 : s.readU64 p1 = s.readU64 p2)
    (e1 : s.readU64 (p1 + 8) = s.readU64 (p2 + 8))
    (e2 : s.readU64 (p1 + 16) = s.readU64 (p2 + 16))
    (e3 : s.readU64 (p1 + 24) = s.readU64 (p2 + 24))
    {k : UInt64} (hk : k < 32) :
    s.readU8 (p1 + k) = s.readU8 (p2 + k) := by
  have addr9 : ∀ p : UInt64, p + 9 = p + 8 + 1 :=
    fun p => by rw [show (9 : UInt64) = 8 + 1 from rfl, uint64_add_assoc']
  have addr10 : ∀ p : UInt64, p + 10 = p + 8 + 2 :=
    fun p => by rw [show (10 : UInt64) = 8 + 2 from rfl, uint64_add_assoc']
  have addr11 : ∀ p : UInt64, p + 11 = p + 8 + 3 :=
    fun p => by rw [show (11 : UInt64) = 8 + 3 from rfl, uint64_add_assoc']
  have addr12 : ∀ p : UInt64, p + 12 = p + 8 + 4 :=
    fun p => by rw [show (12 : UInt64) = 8 + 4 from rfl, uint64_add_assoc']
  have addr13 : ∀ p : UInt64, p + 13 = p + 8 + 5 :=
    fun p => by rw [show (13 : UInt64) = 8 + 5 from rfl, uint64_add_assoc']
  have addr14 : ∀ p : UInt64, p + 14 = p + 8 + 6 :=
    fun p => by rw [show (14 : UInt64) = 8 + 6 from rfl, uint64_add_assoc']
  have addr15 : ∀ p : UInt64, p + 15 = p + 8 + 7 :=
    fun p => by rw [show (15 : UInt64) = 8 + 7 from rfl, uint64_add_assoc']
  have addr17 : ∀ p : UInt64, p + 17 = p + 16 + 1 :=
    fun p => by rw [show (17 : UInt64) = 16 + 1 from rfl, uint64_add_assoc']
  have addr18 : ∀ p : UInt64, p + 18 = p + 16 + 2 :=
    fun p => by rw [show (18 : UInt64) = 16 + 2 from rfl, uint64_add_assoc']
  have addr19 : ∀ p : UInt64, p + 19 = p + 16 + 3 :=
    fun p => by rw [show (19 : UInt64) = 16 + 3 from rfl, uint64_add_assoc']
  have addr20 : ∀ p : UInt64, p + 20 = p + 16 + 4 :=
    fun p => by rw [show (20 : UInt64) = 16 + 4 from rfl, uint64_add_assoc']
  have addr21 : ∀ p : UInt64, p + 21 = p + 16 + 5 :=
    fun p => by rw [show (21 : UInt64) = 16 + 5 from rfl, uint64_add_assoc']
  have addr22 : ∀ p : UInt64, p + 22 = p + 16 + 6 :=
    fun p => by rw [show (22 : UInt64) = 16 + 6 from rfl, uint64_add_assoc']
  have addr23 : ∀ p : UInt64, p + 23 = p + 16 + 7 :=
    fun p => by rw [show (23 : UInt64) = 16 + 7 from rfl, uint64_add_assoc']
  have addr25 : ∀ p : UInt64, p + 25 = p + 24 + 1 :=
    fun p => by rw [show (25 : UInt64) = 24 + 1 from rfl, uint64_add_assoc']
  have addr26 : ∀ p : UInt64, p + 26 = p + 24 + 2 :=
    fun p => by rw [show (26 : UInt64) = 24 + 2 from rfl, uint64_add_assoc']
  have addr27 : ∀ p : UInt64, p + 27 = p + 24 + 3 :=
    fun p => by rw [show (27 : UInt64) = 24 + 3 from rfl, uint64_add_assoc']
  have addr28 : ∀ p : UInt64, p + 28 = p + 24 + 4 :=
    fun p => by rw [show (28 : UInt64) = 24 + 4 from rfl, uint64_add_assoc']
  have addr29 : ∀ p : UInt64, p + 29 = p + 24 + 5 :=
    fun p => by rw [show (29 : UInt64) = 24 + 5 from rfl, uint64_add_assoc']
  have addr30 : ∀ p : UInt64, p + 30 = p + 24 + 6 :=
    fun p => by rw [show (30 : UInt64) = 24 + 6 from rfl, uint64_add_assoc']
  have addr31 : ∀ p : UInt64, p + 31 = p + 24 + 7 :=
    fun p => by rw [show (31 : UInt64) = 24 + 7 from rfl, uint64_add_assoc']
  have hkk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := uint64_cases_lt32 hk
  rcases hkk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact byte_eq_of_readU64_eq e0 0 (by decide)
      | exact byte_eq_of_readU64_eq e0 1 (by decide)
      | exact byte_eq_of_readU64_eq e0 2 (by decide)
      | exact byte_eq_of_readU64_eq e0 3 (by decide)
      | exact byte_eq_of_readU64_eq e0 4 (by decide)
      | exact byte_eq_of_readU64_eq e0 5 (by decide)
      | exact byte_eq_of_readU64_eq e0 6 (by decide)
      | exact byte_eq_of_readU64_eq e0 7 (by decide)
      | (rw [show p1 + 8 = p1 + 8 + 0 by rw [uint64_add_zero'], show p2 + 8 = p2 + 8 + 0 by rw [uint64_add_zero']]; exact byte_eq_of_readU64_eq e1 0 (by decide))
      | (rw [addr9, addr9]; exact byte_eq_of_readU64_eq e1 1 (by decide))
      | (rw [addr10, addr10]; exact byte_eq_of_readU64_eq e1 2 (by decide))
      | (rw [addr11, addr11]; exact byte_eq_of_readU64_eq e1 3 (by decide))
      | (rw [addr12, addr12]; exact byte_eq_of_readU64_eq e1 4 (by decide))
      | (rw [addr13, addr13]; exact byte_eq_of_readU64_eq e1 5 (by decide))
      | (rw [addr14, addr14]; exact byte_eq_of_readU64_eq e1 6 (by decide))
      | (rw [addr15, addr15]; exact byte_eq_of_readU64_eq e1 7 (by decide))
      | (rw [show p1 + 16 = p1 + 16 + 0 by rw [uint64_add_zero'], show p2 + 16 = p2 + 16 + 0 by rw [uint64_add_zero']]; exact byte_eq_of_readU64_eq e2 0 (by decide))
      | (rw [addr17, addr17]; exact byte_eq_of_readU64_eq e2 1 (by decide))
      | (rw [addr18, addr18]; exact byte_eq_of_readU64_eq e2 2 (by decide))
      | (rw [addr19, addr19]; exact byte_eq_of_readU64_eq e2 3 (by decide))
      | (rw [addr20, addr20]; exact byte_eq_of_readU64_eq e2 4 (by decide))
      | (rw [addr21, addr21]; exact byte_eq_of_readU64_eq e2 5 (by decide))
      | (rw [addr22, addr22]; exact byte_eq_of_readU64_eq e2 6 (by decide))
      | (rw [addr23, addr23]; exact byte_eq_of_readU64_eq e2 7 (by decide))
      | (rw [show p1 + 24 = p1 + 24 + 0 by rw [uint64_add_zero'], show p2 + 24 = p2 + 24 + 0 by rw [uint64_add_zero']]; exact byte_eq_of_readU64_eq e3 0 (by decide))
      | (rw [addr25, addr25]; exact byte_eq_of_readU64_eq e3 1 (by decide))
      | (rw [addr26, addr26]; exact byte_eq_of_readU64_eq e3 2 (by decide))
      | (rw [addr27, addr27]; exact byte_eq_of_readU64_eq e3 3 (by decide))
      | (rw [addr28, addr28]; exact byte_eq_of_readU64_eq e3 4 (by decide))
      | (rw [addr29, addr29]; exact byte_eq_of_readU64_eq e3 5 (by decide))
      | (rw [addr30, addr30]; exact byte_eq_of_readU64_eq e3 6 (by decide))
      | (rw [addr31, addr31]; exact byte_eq_of_readU64_eq e3 7 (by decide))

open LeanSVM in
theorem ProtectedTransfer.cancel_ok_only_if_stored_sender_signed (sender progId : Ptr)
    (op : UInt8) (s s' : SvmState) (hop : op = opCancel ∨ op = opReclaim)
    (h : cancel sender progId op s = .ok () s') :
    s.readU8 (sender + ABI.accIsSignerOffset) ≠ 0 ∧
    ∃ vault : Ptr, AccountView.nextCursor sender s = .ok vault s ∧
      ∀ k : UInt64, k < 32 →
        s.readU8 (AccountView.dataPtr vault + offSender + k) =
          s.readU8 (AccountView.keyPtr sender + k) := by
  have hcancel : cancel sender progId op s = (do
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
      let isSender ← pubkeyEq (AccountView.dataPtr vault + offSender)
        (AccountView.keyPtr sender)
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
          AccountView.setLamports sender nb))) s := rfl
  rw [hcancel] at h
  obtain ⟨vault, t1, hvault, h2⟩ := Verify.bind_ok h
  have ht : t1 = s := nextCursor_preserves hvault
  rw [ht] at hvault h2
  obtain ⟨_, t1, hstep, h3⟩ := Verify.bind_ok h2
  have ht : t1 = s := requireNonDup_preserves hstep
  rw [ht] at h3
  obtain ⟨_, t1, hstep, h4⟩ := Verify.bind_ok h3
  have hcv : t1 = s := by
    obtain ⟨_, u1, h1, hstep2⟩ := Verify.bind_ok hstep
    have hu : u1 = s := requireNonDup_preserves h1
    rw [hu] at hstep2
    obtain ⟨w, u1, h1, hstep3⟩ := Verify.bind_ok hstep2
    have hu : u1 = s := isWritable_preserves h1
    rw [hu] at hstep3
    obtain ⟨_, u1, hreq, hstep4⟩ := Verify.bind_ok hstep3
    obtain ⟨-, hu⟩ := Verify.require_ok hreq
    rw [hu] at hstep4
    obtain ⟨w, u1, h1, hstep5⟩ := Verify.bind_ok hstep4
    have hu : u1 = s := (pubkeyEq_ok h1).1
    rw [hu] at hstep5
    obtain ⟨_, u1, hreq, hstep6⟩ := Verify.bind_ok hstep5
    obtain ⟨-, hu⟩ := Verify.require_ok hreq
    rw [hu] at hstep6
    obtain ⟨w, u1, h1, hstep7⟩ := Verify.bind_ok hstep6
    have hu : u1 = s := dataLen_preserves h1
    rw [hu] at hstep7
    obtain ⟨_, u1, hreq, hstep8⟩ := Verify.bind_ok hstep7
    obtain ⟨-, hu⟩ := Verify.require_ok hreq
    rw [hu] at hstep8
    obtain ⟨w, u1, h1, hstep9⟩ := Verify.bind_ok hstep8
    have hu : u1 = s := readDataU64_preserves h1
    rw [hu] at hstep9
    exact (Verify.require_ok hstep9).2
  rw [hcv] at h4
  obtain ⟨w, t1, hstep, h5⟩ := Verify.bind_ok h4
  have ht : t1 = s := isWritable_preserves hstep
  rw [ht] at h5
  obtain ⟨_, t1, hreq, h6⟩ := Verify.bind_ok h5
  obtain ⟨-, ht⟩ := Verify.require_ok hreq
  rw [ht] at h6
  obtain ⟨isSender, t1, his, h7⟩ := Verify.bind_ok h6
  have ht : t1 = s := (pubkeyEq_ok his).1
  rw [ht] at his h7
  obtain ⟨signed, t1, hsign, h8⟩ := Verify.bind_ok h7
  obtain ⟨hsignval, ht⟩ := isSigner_ok hsign
  rw [ht] at h8
  obtain ⟨now, t1, -, h9⟩ := Verify.bind_ok h8
  obtain ⟨releaseAt, t1, -, h10⟩ := Verify.bind_ok h9
  obtain ⟨amount, t1, -, h11⟩ := Verify.bind_ok h10
  obtain ⟨lam, t1, -, h12⟩ := Verify.bind_ok h11
  obtain ⟨⟨r, sd⟩, t1, hpayout, -⟩ := Verify.bind_ok h12
  obtain ⟨-, -, hcase⟩ := Verify.payoutStep_ok hpayout
  have hok : (isSender && signed) = true := by
    rcases hcase with hc | hc | hc
    · exact hc.2.1
    · rcases hop with rfl | rfl
      · exact absurd rfl hc.1
      · exact absurd hc.2.1 (by decide)
    · exact hc.2.2.2.1
  rw [Bool.and_eq_true] at hok
  obtain ⟨hisT, hsignT⟩ := hok
  refine ⟨?_, vault, hvault, ?_⟩
  · rw [hsignval] at hsignT
    exact bne_iff_ne.mp hsignT
  · intro k hk
    obtain ⟨e0, e1, e2, e3⟩ := (pubkeyEq_ok his).2 hisT
    exact byte_eq_of_blocks e0 e1 e2 e3 hk
