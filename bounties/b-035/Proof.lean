import LeanGuard

open LeanGuard

private theorem encLE_decLE : ∀ (w : Nat) (k : Bytes), k.length = w → encLE w (decLE k) = k
  | 0, [], _ => rfl
  | w + 1, b :: bs, h => by
    have hb : b.toNat < 256 := b.toNat_lt
    have hlen : bs.length = w := by simpa using h
    have ih := encLE_decLE w bs hlen
    simp only [encLE, decLE]
    have hmod : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
    have hdiv : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
    rw [hmod, hdiv, ih]
    simp
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], h => by simp at h

private theorem decLE_lt : ∀ (k : Bytes), decLE k < 256 ^ k.length
  | [] => by simp [decLE]
  | b :: bs => by
    have hb : b.toNat < 256 := b.toNat_lt
    have ih := decLE_lt bs
    simp only [decLE, List.length_cons, Nat.pow_succ]
    omega

private theorem takeN_inv {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    bs = k ++ r ∧ k.length = w := by
  unfold takeN at h
  split at h
  · rename_i hle
    injection h with h1
    injection h1 with h2 h3
    subst h2; subst h3
    exact ⟨(List.take_append_drop w bs).symm, List.length_take_of_le hle⟩
  · simp at h

private theorem readLE_inv {w : Nat} {bs r : Bytes} {n : Nat}
    (h : readLE w bs = some (n, r)) : bs = encLE w n ++ r ∧ n < 256 ^ w := by
  unfold readLE at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨k, r'⟩, hk, h2⟩ := h
  injection h2 with h3 h4
  subst h3; subst h4
  obtain ⟨hbs, hklen⟩ := takeN_inv hk
  constructor
  · rw [hbs, encLE_decLE w k hklen]
  · have := decLE_lt k
    rw [hklen] at this
    exact this

private theorem done_inv {α : Type} {a b : α} {r : Bytes} (h : done a r = some b) :
    r = [] ∧ a = b := by
  unfold done at h
  split at h
  · rename_i hr
    injection h with h1
    exact ⟨hr, h1⟩
  · simp at h

private theorem bind_some {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : x.bind f = some y) : ∃ a, x = some a ∧ f a = some y :=
  Option.bind_eq_some_iff.mp h

private theorem optKey_inv {d : Bytes} {k : Option Pubkey} {r : Bytes}
    (h : decodeOptKey d = some (k, r)) :
    (k = none ∧ d = 0 :: r) ∨ (∃ key, k = some key ∧ key.length = 32 ∧ d = 1 :: (key ++ r)) := by
  simp only [decodeOptKey] at h
  split at h
  · injection h with h1
    injection h1 with h2 h3
    exact Or.inl ⟨h2.symm, by rw [h3]⟩
  · rw [Option.map_eq_some_iff] at h
    obtain ⟨⟨key, r''⟩, hk, h2⟩ := h
    dsimp only at h2
    injection h2 with h3 h4
    obtain ⟨hr, hklen⟩ := takeN_inv hk
    exact Or.inr ⟨key, h3.symm, hklen, by rw [hr, h4]⟩
  · simp at h

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | system =>
    simp only [decodeOp, decodeSystem] at h
    split at h
    · obtain ⟨⟨n, r'⟩, hr, hdone⟩ := bind_some h
      obtain ⟨hr', hop⟩ := done_inv hdone
      obtain ⟨hd, hn⟩ := readLE_inv hr
      subst hr'; subst hop
      refine ⟨rfl, ?_, ?_⟩
      · show n < 2 ^ 64
        have : (256 : Nat) ^ 8 = 2 ^ 64 := rfl
        omega
      · simp [encodeOp, hd]
    · simp at h
  | token =>
    simp only [decodeOp, decodeToken] at h
    split at h
    · obtain ⟨⟨a, r'⟩, hr, hdone⟩ := bind_some h
      obtain ⟨hr', hop⟩ := done_inv hdone
      obtain ⟨hd, ha⟩ := readLE_inv hr
      subst hr'; subst hop
      refine ⟨rfl, ?_, ?_⟩
      · show a < 2 ^ 64
        have : (256 : Nat) ^ 8 = 2 ^ 64 := rfl
        omega
      · simp [encodeOp, hd]
    · obtain ⟨⟨a, r1⟩, hr, h⟩ := bind_some h
      obtain ⟨⟨dec, r'⟩, hr2, hdone⟩ := bind_some h
      obtain ⟨hr', hop⟩ := done_inv hdone
      obtain ⟨hd, ha⟩ := readLE_inv hr
      obtain ⟨hd2, hdec⟩ := readLE_inv hr2
      dsimp only at hd2
      subst hr'; subst hop
      refine ⟨rfl, ?_, ?_⟩
      · show a < 2 ^ 64 ∧ dec < 2 ^ 8
        have e1 : (256 : Nat) ^ 8 = 2 ^ 64 := rfl
        have e2 : (256 : Nat) ^ 1 = 2 ^ 8 := rfl
        omega
      · simp [encodeOp, hd, hd2]
    · obtain ⟨⟨a, r'⟩, hr, hdone⟩ := bind_some h
      obtain ⟨hr', hop⟩ := done_inv hdone
      obtain ⟨hd, ha⟩ := readLE_inv hr
      subst hr'; subst hop
      refine ⟨rfl, ?_, ?_⟩
      · show a < 2 ^ 64
        have : (256 : Nat) ^ 8 = 2 ^ 64 := rfl
        omega
      · simp [encodeOp, hd]
    · obtain ⟨⟨a, r1⟩, hr, h⟩ := bind_some h
      obtain ⟨⟨dec, r'⟩, hr2, hdone⟩ := bind_some h
      obtain ⟨hr', hop⟩ := done_inv hdone
      obtain ⟨hd, ha⟩ := readLE_inv hr
      obtain ⟨hd2, hdec⟩ := readLE_inv hr2
      dsimp only at hd2
      subst hr'; subst hop
      refine ⟨rfl, ?_, ?_⟩
      · show a < 2 ^ 64 ∧ dec < 2 ^ 8
        have e1 : (256 : Nat) ^ 8 = 2 ^ 64 := rfl
        have e2 : (256 : Nat) ^ 1 = 2 ^ 8 := rfl
        omega
      · simp [encodeOp, hd, hd2]
    · obtain ⟨⟨t, r1⟩, hr, h⟩ := bind_some h
      obtain ⟨⟨kk, r'⟩, hk, hdone⟩ := bind_some h
      obtain ⟨hr', hop⟩ := done_inv hdone
      obtain ⟨hd, ht⟩ := readLE_inv hr
      subst hr'; subst hop
      have ht' : t < 2 ^ 8 := by
        have e : (256 : Nat) ^ 1 = 2 ^ 8 := rfl
        omega
      cases optKey_inv hk with
      | inl hnone =>
        obtain ⟨hk0, hd2⟩ := hnone
        dsimp only at hd2
        subst hk0
        refine ⟨rfl, ⟨ht', by simp⟩, ?_⟩
        simp [encodeOp, hd, hd2]
      | inr hsome =>
        obtain ⟨key, hk0, hklen, hd2⟩ := hsome
        dsimp only at hd2
        subst hk0
        refine ⟨rfl, ⟨ht', fun key' hk' => by injection hk' with e; subst e; exact hklen⟩, ?_⟩
        simp [encodeOp, hd, hd2]
    · obtain ⟨hr, hop⟩ := done_inv h
      subst hr; subst hop
      exact ⟨rfl, trivial, rfl⟩
    · obtain ⟨⟨a, r'⟩, hr, hdone⟩ := bind_some h
      obtain ⟨hr', hop⟩ := done_inv hdone
      obtain ⟨hd, ha⟩ := readLE_inv hr
      subst hr'; subst hop
      refine ⟨rfl, ?_, ?_⟩
      · show a < 2 ^ 64
        have : (256 : Nat) ^ 8 = 2 ^ 64 := rfl
        omega
      · simp [encodeOp, hd]
    · obtain ⟨⟨a, r1⟩, hr, h⟩ := bind_some h
      obtain ⟨⟨dec, r'⟩, hr2, hdone⟩ := bind_some h
      obtain ⟨hr', hop⟩ := done_inv hdone
      obtain ⟨hd, ha⟩ := readLE_inv hr
      obtain ⟨hd2, hdec⟩ := readLE_inv hr2
      dsimp only at hd2
      subst hr'; subst hop
      refine ⟨rfl, ?_, ?_⟩
      · show a < 2 ^ 64 ∧ dec < 2 ^ 8
        have e1 : (256 : Nat) ^ 8 = 2 ^ 64 := rfl
        have e2 : (256 : Nat) ^ 1 = 2 ^ 8 := rfl
        omega
      · simp [encodeOp, hd, hd2]
    · simp at h
  | computeBudget =>
    simp only [decodeOp, decodeComputeBudget] at h
    split at h
    · obtain ⟨⟨u, r'⟩, hr, hdone⟩ := bind_some h
      obtain ⟨hr', hop⟩ := done_inv hdone
      obtain ⟨hd, hu⟩ := readLE_inv hr
      subst hr'; subst hop
      refine ⟨rfl, ?_, ?_⟩
      · show u < 2 ^ 32
        have : (256 : Nat) ^ 4 = 2 ^ 32 := rfl
        omega
      · simp [encodeOp, hd]
    · obtain ⟨⟨n, r'⟩, hr, hdone⟩ := bind_some h
      obtain ⟨hr', hop⟩ := done_inv hdone
      obtain ⟨hd, hn⟩ := readLE_inv hr
      subst hr'; subst hop
      refine ⟨rfl, ?_, ?_⟩
      · show n < 2 ^ 64
        have : (256 : Nat) ^ 8 = 2 ^ 64 := rfl
        omega
      · simp [encodeOp, hd]
    · simp at h
  | escrow =>
    simp only [decodeOp, Option.map_eq_some_iff] at h
    obtain ⟨e, he, hop⟩ := h
    subst hop
    simp only [decodeEsc] at he
    split at he
    · obtain ⟨⟨a, r'⟩, hr, hdone⟩ := bind_some he
      obtain ⟨hr', hop⟩ := done_inv hdone
      obtain ⟨hd, hlen⟩ := takeN_inv hr
      subst hr'; subst hop
      exact ⟨rfl, hlen, by simp [encodeOp, hd]⟩
    · obtain ⟨⟨a, r'⟩, hr, hdone⟩ := bind_some he
      obtain ⟨hr', hop⟩ := done_inv hdone
      obtain ⟨hd, hlen⟩ := takeN_inv hr
      subst hr'; subst hop
      exact ⟨rfl, hlen, by simp [encodeOp, hd]⟩
    · obtain ⟨⟨ph, r1⟩, h1, he⟩ := bind_some he
      obtain ⟨⟨pay, r2⟩, h2, he⟩ := bind_some he
      obtain ⟨⟨salt, r3⟩, h3, he⟩ := bind_some he
      obtain ⟨⟨n, r4⟩, h4, he⟩ := bind_some he
      obtain ⟨⟨proof, r5⟩, h5, he⟩ := bind_some he
      obtain ⟨⟨pv, r'⟩, h6, hdone⟩ := bind_some he
      obtain ⟨hr', hop⟩ := done_inv hdone
      obtain ⟨hd1, hl1⟩ := takeN_inv h1
      obtain ⟨hd2, hl2⟩ := takeN_inv h2
      obtain ⟨hd3, hl3⟩ := takeN_inv h3
      obtain ⟨hd4, hn⟩ := readLE_inv h4
      obtain ⟨hd5, hl5⟩ := takeN_inv h5
      obtain ⟨hd6, hl6⟩ := takeN_inv h6
      dsimp only at hd2 hd3 hd4 hd5 hd6 hl5
      subst hr'; subst hop
      have hn' : proof.length < 2 ^ 32 := by
        have e : (256 : Nat) ^ 4 = 2 ^ 32 := rfl
        omega
      refine ⟨rfl, ⟨hl1, hl2, hl3, hn', hl6⟩, ?_⟩
      simp [encodeOp, hd1, hd2, hd3, hd4, hd5, hd6, hl5]
    · injection he with hop
      subst hop
      exact ⟨rfl, trivial, rfl⟩
    · injection he with hop
      subst hop
      exact ⟨rfl, trivial, rfl⟩
    · obtain ⟨⟨a, r'⟩, hr, hdone⟩ := bind_some he
      obtain ⟨hr', hop⟩ := done_inv hdone
      obtain ⟨hd, hlen⟩ := takeN_inv hr
      subst hr'; subst hop
      exact ⟨rfl, hlen, by simp [encodeOp, hd]⟩
    · simp at he
  | ata =>
    simp only [decodeOp, decodeAta] at h
    split at h
    · injection h with hop
      subst hop
      exact ⟨rfl, trivial, rfl⟩
    · simp at h
  | memo =>
    simp only [decodeOp] at h
    injection h with hop
    subst hop
    exact ⟨rfl, trivial, rfl⟩
