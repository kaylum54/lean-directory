import LeanGuard

namespace LeanGuard

/-! Byte-level inverses: the encoder is a section of the decoder. -/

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
    rw [hmod, hdiv, ih]
    cases b
    simp [UInt8.ofNat]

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
    exact takeN_len h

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

theorem decodeOptKey_some_iff {bs : Bytes} {k : Option Pubkey} {r : Bytes} :
    decodeOptKey bs = some (k, r) ↔
      (k = none ∧ bs = 0 :: r) ∨ (∃ key, k = some key ∧ bs = 1 :: key ++ r ∧ key.length = 32) := by
  constructor
  · intro h
    unfold decodeOptKey at h
    split at h
    · rename_i r' hbs
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hk, hr⟩ := h
      exact Or.inl ⟨hk.symm, by rw [hr]⟩
    · rename_i r' hbs
      obtain ⟨⟨key, r''⟩, htake, hp⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at hp
      obtain ⟨hk, hr⟩ := hp
      obtain ⟨hlen, hbs2⟩ := takeN_some_iff.1 htake
      exact Or.inr ⟨key, hk.symm, by rw [hbs2, hr]; simp, hlen⟩
    · rename_i hne
      simp at h
  · rintro (⟨rfl, rfl⟩ | ⟨key, rfl, rfl, hlen⟩)
    · rfl
    · show (takeN 32 (key ++ r)).map (fun (k, r) => (some k, r)) = some (some key, r)
      rw [takeN_len hlen]
      rfl

end LeanGuard

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
(h : decodeOp k d = some op) :
op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | system =>
    simp only [decodeOp] at h
    unfold decodeSystem at h
    repeat' split at h
    all_goals
      repeat'
        first
        | rw [Option.bind_eq_some_iff] at h
        | obtain ⟨⟨_, _⟩, hdec, h⟩ := h
        | split at h
        | unfold done at h
        | simp at h
    all_goals
      simp_all [Op.kind, Op.WellFormed, encodeOp] <;> try omega
  | token =>
    simp only [decodeOp] at h
    unfold decodeToken at h
    repeat' split at h
    all_goals
      repeat'
        first
        | rw [Option.bind_eq_some_iff] at h
        | obtain ⟨⟨_, _⟩, hdec, h⟩ := h
        | split at h
        | unfold done at h
        | simp at h
    all_goals
      try
        (rw [decodeOptKey_some_iff] at hdec
         rcases hdec with ⟨rfl, hbs⟩ | ⟨key, rfl, hbs, hlen⟩)
    all_goals
      simp_all [Op.kind, Op.WellFormed, encodeOp] <;> try omega
  | computeBudget =>
    simp only [decodeOp] at h
    unfold decodeComputeBudget at h
    repeat' split at h
    all_goals
      repeat'
        first
        | rw [Option.bind_eq_some_iff] at h
        | obtain ⟨⟨_, _⟩, hdec, h⟩ := h
        | split at h
        | unfold done at h
        | simp at h
    all_goals
      simp_all [Op.kind, Op.WellFormed, encodeOp] <;> try omega
  | escrow =>
    simp only [decodeOp] at h
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
    unfold decodeEsc at he
    repeat' split at he
    all_goals
      repeat'
        first
        | rw [Option.bind_eq_some_iff] at he
        | obtain ⟨⟨_, _⟩, hdec, he⟩ := he
        | split at he
        | unfold done at he
        | simp at he
    all_goals
      simp_all [Op.kind, Op.WellFormed, encodeOp] <;> try omega
  | ata =>
    simp only [decodeOp] at h
    unfold decodeAta at h
    repeat' split at h
    all_goals
      repeat'
        first
        | rw [Option.bind_eq_some_iff] at h
        | obtain ⟨⟨_, _⟩, hdec, h⟩ := h
        | split at h
        | unfold done at h
        | simp at h
    all_goals
      simp_all [Op.kind, Op.WellFormed, encodeOp] <;> try omega
  | memo =>
    simp only [decodeOp] at h
    cases h
    refine ⟨rfl, trivial, rfl⟩
