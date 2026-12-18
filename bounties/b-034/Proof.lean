import LeanGuard

namespace LeanGuard

theorem UInt8.ofNat_toNat (b : UInt8) : UInt8.ofNat b.toNat = b := by
  cases b
  simp [UInt8.ofNat]

theorem UInt8.toNat_ofNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  show (BitVec.ofNat 8 n).toNat = n % 256
  rw [BitVec.toNat_ofNat, show (2 : Nat) ^ 8 = 256 from rfl]

theorem UInt8.lt_iff {a b : UInt8} : (a < b) ↔ a.toNat < b.toNat := by
  simp [UInt8.lt_iff_toNat_lt]

theorem UInt8.gt_iff {a b : UInt8} : (a > b) ↔ a.toNat > b.toNat := by
  rw [gt_iff_lt, UInt8.lt_iff]

theorem UInt8.eq_zero_of_toNat {b : UInt8} (h : b.toNat = 0) : b = 0 := by
  rw [← UInt8.ofNat_toNat b, h]
  rfl

theorem decLE_lt (k : Bytes) : decLE k < 256 ^ k.length := by
  induction k with
  | nil => simp [decLE]
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    show b.toNat + 256 * decLE bs < 256 ^ (bs.length + 1)
    rw [Nat.pow_succ]
    omega

theorem encLE_decLE (k : Bytes) : encLE k.length (decLE k) = k := by
  induction k with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    have hmod : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    have hdiv : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by
      rw [Nat.add_mul_div_left, Nat.div_eq_of_lt hb, Nat.zero_add]
      decide
    show UInt8.ofNat ((b.toNat + 256 * decLE bs) % 256) ::
         encLE bs.length ((b.toNat + 256 * decLE bs) / 256) = b :: bs
    rw [hmod, hdiv, ih, UInt8.ofNat_toNat]

@[simp] theorem takeN_some_iff {w : Nat} {bs : Bytes} {k r : Bytes} :
    takeN w bs = some (k, r) ↔ k.length = w ∧ bs = k ++ r := by
  constructor
  · intro h
    unfold takeN at h
    split at h
    · rename_i hle
      cases h
      exact ⟨by simp [List.length_take]; omega, (List.take_append_drop w bs).symm⟩
    · simp at h
  · rintro ⟨h, rfl⟩
    subst h
    exact takeN_append k r

@[simp] theorem readLE_some_iff {w : Nat} {bs : Bytes} {n : Nat} {r : Bytes} :
    readLE w bs = some (n, r) ↔ bs = encLE w n ++ r ∧ n < 256 ^ w := by
  constructor
  · intro h
    unfold readLE at h
    obtain ⟨⟨k, r'⟩, hk, hp⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at hp
    obtain ⟨hn, hr⟩ := hp
    subst hn
    subst hr
    obtain ⟨hlen, hbs⟩ := takeN_some_iff.1 hk
    rw [hbs, ← hlen, encLE_decLE]
    exact ⟨rfl, decLE_lt _⟩
  · rintro ⟨rfl, h⟩
    exact readLE_encLE w n r h

theorem decCompact_inv {bs : Bytes} {n : Nat} {r : Bytes} (h : decCompact bs = some (n, r)) :
    bs = encCompact n ++ r := by
  cases bs with
  | nil => simp [decCompact] at h
  | cons b0 r0 =>
    cases r0 with
    | nil =>
      unfold decCompact at h
      dsimp at h
      by_cases h0 : b0 < 0x80
      · rw [if_pos h0] at h
        cases h
        have e0 : b0.toNat < 128 := by rw [UInt8.lt_iff] at h0; simpa using h0
        rw [encCompact, if_pos e0]
        simp [UInt8.ofNat_toNat]
      · rw [if_neg h0] at h
        simp at h
    | cons b1 r1 =>
      cases r1 with
      | nil =>
        unfold decCompact at h
        dsimp at h
        by_cases h0 : b0 < 0x80
        · rw [if_pos h0] at h
          cases h
          have e0 : b0.toNat < 128 := by rw [UInt8.lt_iff] at h0; simpa using h0
          rw [encCompact, if_pos e0]
          simp [UInt8.ofNat_toNat]
        · rw [if_neg h0] at h
          have e0 : ¬ b0.toNat < 128 := by rw [UInt8.lt_iff] at h0; simpa using h0
          by_cases h1 : b1 < 0x80
          · rw [if_pos h1] at h
            have e1 : b1.toNat < 128 := by rw [UInt8.lt_iff] at h1; simpa using h1
            by_cases h1z : b1 = 0
            · rw [if_pos h1z] at h
              simp at h
            · rw [if_neg h1z] at h
              cases h
              have e10 : b1.toNat ≠ 0 := by
                intro hz
                exact h1z (UInt8.eq_zero_of_toNat hz)
              rw [encCompact, if_neg e0, if_pos (by omega :
                b0.toNat - 128 + 128 * b1.toNat < 0x4000)]
              simp only [List.append_nil, List.cons.injEq]
              constructor
              · rw [UInt8.toNat_ofNat]; omega
              · constructor
                · rw [UInt8.toNat_ofNat]; omega
                · rfl
          · rw [if_neg h1] at h
            simp at h
      | cons b2 r2 =>
        unfold decCompact at h
        dsimp at h
        have hb0 : b0.toNat < 256 := b0.toNat_lt
        have hb1 : b1.toNat < 256 := b1.toNat_lt
        have hb2 : b2.toNat < 256 := b2.toNat_lt
        by_cases h0 : b0 < 0x80
        · rw [if_pos h0] at h
          cases h
          have e0 : b0.toNat < 128 := by rw [UInt8.lt_iff] at h0; simpa using h0
          rw [encCompact, if_pos e0]
          simp [UInt8.ofNat_toNat]
        · rw [if_neg h0] at h
          have e0 : ¬ b0.toNat < 128 := by rw [UInt8.lt_iff] at h0; simpa using h0
          by_cases h1 : b1 < 0x80
          · rw [if_pos h1] at h
            have e1 : b1.toNat < 128 := by rw [UInt8.lt_iff] at h1; simpa using h1
            by_cases h1z : b1 = 0
            · rw [if_pos h1z] at h
              simp at h
            · rw [if_neg h1z] at h
              cases h
              have e10 : b1.toNat ≠ 0 := by
                intro hz
                exact h1z (UInt8.eq_zero_of_toNat hz)
              rw [encCompact, if_neg e0, if_pos (by omega :
                b0.toNat - 128 + 128 * b1.toNat < 0x4000)]
              simp only [List.append_cons, List.append_nil, List.cons.injEq]
              constructor
              · rw [UInt8.toNat_ofNat]; omega
              · constructor
                · rw [UInt8.toNat_ofNat]; omega
                · rfl
          · rw [if_neg h1] at h
            have e1 : ¬ b1.toNat < 128 := by rw [UInt8.lt_iff] at h1; simpa using h1
            by_cases h2z : b2 = 0 ∨ b2 > 3
            · rw [if_pos h2z] at h
              simp at h
            · rw [if_neg h2z] at h
              cases h
              have e20 : b2.toNat ≠ 0 := by
                intro hz
                exact h2z (Or.inl (UInt8.eq_zero_of_toNat hz))
              have e23 : b2.toNat ≤ 3 := by
                have h3 : ¬ b2.toNat > 3 := by
                  intro hgt
                  exact h2z (Or.inr (by rw [UInt8.gt_iff]; exact hgt))
                omega
              rw [encCompact, if_neg e0, if_neg (by omega)]
              simp only [List.append_cons, List.append_nil, List.cons.injEq]
              refine ⟨?_, ?_, ?_, rfl⟩
              · rw [UInt8.toNat_ofNat]; omega
              · rw [UInt8.toNat_ofNat]; omega
              · rw [UInt8.toNat_ofNat]; omega

end LeanGuard
