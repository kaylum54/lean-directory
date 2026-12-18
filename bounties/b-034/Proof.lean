import LeanGuard

open LeanGuard

private theorem takeN_inv {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    bs = k ++ r ∧ k.length = w := by
  unfold takeN at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    constructor
    · rw [List.take_append_drop]
    · exact List.length_take_of_le (by assumption)
  · simp at h

private theorem encLE_decLE : ∀ (k : Bytes), encLE k.length (decLE k) = k
  | [] => rfl
  | b :: bs => by
    have ih := encLE_decLE bs
    simp only [List.length_cons, encLE, decLE]
    have hb : b.toNat < 256 := b.toNat_lt
    have hmod : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
    have hdiv : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
    rw [hmod, hdiv, ih]
    congr 1
    exact UInt8.toNat.inj (by simp)

private theorem decLE_lt : ∀ (k : Bytes), decLE k < 256 ^ k.length
  | [] => by simp [decLE]
  | b :: bs => by
    have ih := decLE_lt bs
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [List.length_cons, decLE, Nat.pow_succ]
    omega

private theorem readLE_inv {w : Nat} {bs r : Bytes} {n : Nat}
    (h : readLE w bs = some (n, r)) : n < 256 ^ w ∧ bs = encLE w n ++ r := by
  unfold readLE at h
  cases ht : takeN w bs with
  | none => simp [ht] at h
  | some p =>
    obtain ⟨k, r'⟩ := p
    simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hbs, hk⟩ := takeN_inv ht
    constructor
    · rw [← hk]; exact decLE_lt k
    · rw [hbs, ← hk, encLE_decLE]

private theorem byte_eq {n : Nat} {b : UInt8} (h : n % 256 = b.toNat) :
    UInt8.ofNat n = b := by
  apply UInt8.toNat.inj
  simp [h]

private theorem decCompact_inv {bs r : Bytes} {n : Nat}
    (h : decCompact bs = some (n, r)) : bs = encCompact n ++ r := by
  cases bs with
  | nil => simp [decCompact] at h
  | cons b0 r0 =>
    have hb0 : b0.toNat < 256 := b0.toNat_lt
    simp only [decCompact] at h
    by_cases h0 : b0 < 0x80
    · rw [ite_eq_left h0] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hlt : b0.toNat < 128 := h0
      simp [encCompact, hlt]
    · rw [ite_eq_right h0] at h
      have h0' : 128 ≤ b0.toNat := by
        have : ¬ b0.toNat < 128 := h0
        omega
      cases r0 with
      | nil => simp at h
      | cons b1 r1 =>
        have hb1 : b1.toNat < 256 := b1.toNat_lt
        dsimp only at h
        by_cases h1 : b1 < 0x80
        · rw [ite_eq_left h1] at h
          have h1' : b1.toNat < 128 := h1
          by_cases hb1z : b1 = 0
          · rw [ite_eq_left hb1z] at h; simp at h
          · rw [ite_eq_right hb1z] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb1pos : 0 < b1.toNat := by
              rcases Nat.eq_zero_or_pos b1.toNat with hz | hz
              · exfalso; apply hb1z; exact UInt8.toNat.inj (by simp [hz])
              · exact hz
            have hge : 128 ≤ b0.toNat - 0x80 + 128 * b1.toNat := by omega
            have hlt : b0.toNat - 0x80 + 128 * b1.toNat < 16384 := by omega
            simp only [encCompact, ite_eq_right (by omega : ¬ b0.toNat - 0x80 + 128 * b1.toNat < 0x80),
              ite_eq_left hlt, List.cons_append, List.nil_append]
            congr 1
            · exact (byte_eq (by omega)).symm
            · congr 1
              exact (byte_eq (by omega)).symm
        · rw [ite_eq_right h1] at h
          have h1' : 128 ≤ b1.toNat := by
            have : ¬ b1.toNat < 128 := h1
            omega
          cases r1 with
          | nil => simp at h
          | cons b2 r2 =>
            have hb2 : b2.toNat < 256 := b2.toNat_lt
            dsimp only at h
            by_cases h2 : b2 = 0 ∨ b2 > 3
            · rw [ite_eq_left h2] at h; simp at h
            · rw [ite_eq_right h2] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hb2pos : 0 < b2.toNat := by
                rcases Nat.eq_zero_or_pos b2.toNat with hz | hz
                · exfalso; apply h2; left; exact UInt8.toNat.inj (by simp [hz])
                · exact hz
              have hb2le : b2.toNat ≤ 3 := by
                rcases Nat.lt_or_ge b2.toNat 4 with hc | hc
                · omega
                · exfalso; apply h2; right
                  show (3 : UInt8) < b2
                  simp only [UInt8.lt_iff_toNat_lt]
                  simp; omega
              have hge : ¬ b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat < 16384 := by omega
              simp only [encCompact,
                ite_eq_right (by omega : ¬ b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat < 0x80),
                ite_eq_right hge, List.cons_append, List.nil_append]
              congr 1
              · exact (byte_eq (by omega)).symm
              · congr 1
                · exact (byte_eq (by omega)).symm
                · congr 1
                  exact (byte_eq (by omega)).symm

private theorem bind_some_iff {α β : Type} {o : Option α} {f : α → Option β} {b : β} :
    (o >>= f) = some b ↔ ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none => simp
  | some a => simp

private theorem readKeys_inv : ∀ (n : Nat) {bs r : Bytes} {ks : List Pubkey},
    readKeys n bs = some (ks, r) → ks.length = n ∧ bs = ks.flatten ++ r
  | 0, bs, r, ks, h => by
    simp only [readKeys, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | n + 1, bs, r, ks, h => by
    simp only [readKeys, bind_some_iff] at h
    obtain ⟨⟨k, r1⟩, ht, ⟨⟨ks', r2⟩, hk, h⟩⟩ := h
    dsimp only at ht hk
    dsimp only at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hbs, -⟩ := takeN_inv ht
    obtain ⟨hlen, hr1⟩ := readKeys_inv n hk
    constructor
    · simp [hlen]
    · rw [hbs, hr1]; simp [List.flatten_cons, List.append_assoc]

private def encIx (ix : CIx) : Bytes :=
  [UInt8.ofNat ix.progIdx] ++ encCompact ix.accts.length ++
    ix.accts.map UInt8.ofNat ++ encCompact ix.data.length ++ ix.data

private theorem readLE1_inv {bs r : Bytes} {n : Nat} (h : readLE 1 bs = some (n, r)) :
    bs = [UInt8.ofNat n] ++ r := by
  obtain ⟨hlt, hbs⟩ := readLE_inv h
  rw [hbs]
  congr 1
  show encLE 1 n = [UInt8.ofNat n]
  simp [encLE, Nat.mod_eq_of_lt (by omega : n < 256)]

private theorem map_ofNat_toNat (as : Bytes) : (as.map UInt8.toNat).map UInt8.ofNat = as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [ih]

private theorem readIx_inv {bs r : Bytes} {ix : CIx} (h : readIx bs = some (ix, r)) :
    bs = encIx ix ++ r := by
  simp only [readIx, bind_some_iff] at h
  obtain ⟨⟨p, r1⟩, h1, ⟨⟨na, r2⟩, h2, ⟨⟨as, r3⟩, h3, ⟨⟨nd, r4⟩, h4,
    ⟨⟨d, r5⟩, h5, h⟩⟩⟩⟩⟩ := h
  dsimp only at h1 h2 h3 h4 h5
  dsimp only at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨has, haslen⟩ := takeN_inv h3
  obtain ⟨hd, hdlen⟩ := takeN_inv h5
  have e1 := readLE1_inv h1
  have e2 := decCompact_inv h2
  have e4 := decCompact_inv h4
  simp only [encIx, List.length_map, haslen, hdlen, map_ofNat_toNat]
  rw [e1, e2, has, e4, hd]
  simp [List.append_assoc]

private theorem readIxs_inv : ∀ (n : Nat) {bs r : Bytes} {ixs : List CIx},
    readIxs n bs = some (ixs, r) → ixs.length = n ∧ bs = (ixs.map encIx).flatten ++ r
  | 0, bs, r, ixs, h => by
    simp only [readIxs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | n + 1, bs, r, ixs, h => by
    simp only [readIxs, bind_some_iff] at h
    obtain ⟨⟨ix, r1⟩, h1, ⟨⟨ixs', r2⟩, h2, h⟩⟩ := h
    dsimp only at h1 h2
    dsimp only at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hlen, hr1⟩ := readIxs_inv n h2
    constructor
    · simp [hlen]
    · rw [readIx_inv h1, hr1]; simp [List.flatten_cons, List.append_assoc]

private def encBody (hdr : Header) (keys : List Pubkey) (bh : Bytes) (ixs : List CIx) : Bytes :=
  [UInt8.ofNat hdr.numSig, UInt8.ofNat hdr.numROSigned, UInt8.ofNat hdr.numROUnsigned] ++
    encCompact keys.length ++ keys.flatten ++ bh ++
    encCompact ixs.length ++ (ixs.map encIx).flatten

private theorem decodeBody_inv {bs r : Bytes} {hdr : Header} {keys : List Pubkey}
    {bh : Bytes} {ixs : List CIx}
    (h : decodeBody bs = some (hdr, keys, bh, ixs, r)) :
    bs = encBody hdr keys bh ixs ++ r := by
  simp only [decodeBody, bind_some_iff] at h
  obtain ⟨⟨s, r1⟩, h1, ⟨⟨ros, r2⟩, h2, ⟨⟨rou, r3⟩, h3, ⟨⟨nk, r4⟩, h4,
    ⟨⟨ks, r5⟩, h5, ⟨⟨bh', r6⟩, h6, ⟨⟨ni, r7⟩, h7, ⟨⟨ixs', r8⟩, h8, h⟩⟩⟩⟩⟩⟩⟩⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨hklen, hkbs⟩ := readKeys_inv nk h5
  obtain ⟨hilen, hibs⟩ := readIxs_inv ni h8
  obtain ⟨hbhs, -⟩ := takeN_inv h6
  have e1 := readLE1_inv h1
  have e2 := readLE1_inv h2
  have e3 := readLE1_inv h3
  have e4 := decCompact_inv h4
  have e7 := decCompact_inv h7
  simp only [encBody]
  rw [e1, e2, e3, e4, hkbs, hbhs, e7, hibs, ← hklen, ← hilen]
  simp [List.append_assoc]

private def encMsg (m : Msg) : Bytes :=
  (if m.versioned then [0x80] else []) ++
    encBody m.header m.keys m.blockhash m.ixs ++
    (if m.versioned then [0] else [])

private theorem lookupsTail_inv {r : Bytes} (h : lookupsTail r = .ok ()) : r = [0] := by
  unfold lookupsTail at h
  cases hc : decCompact r with
  | none => simp [hc] at h
  | some p =>
    obtain ⟨k, rest⟩ := p
    cases k with
    | zero =>
      cases rest with
      | nil =>
        have := decCompact_inv hc
        simpa [encCompact] using this
      | cons x xs => simp [hc] at h
    | succ k => simp [hc] at h

private theorem except_ok_iff {ε α β : Type} {o : Except ε α} {f : α → Except ε β} {b : β} :
    (o >>= f) = .ok b ↔ ∃ a, o = .ok a ∧ f a = .ok b := by
  cases o with
  | error e => simp [bind, Except.bind]
  | ok a => simp [bind, Except.bind]

private theorem need_inv {α : Type} {o : Option α} {a : α} {r : Reason}
    (h : need o r = .ok a) : o = some a := by
  unfold need at h
  cases o with
  | none => simp at h
  | some x => simp at h; rw [h]

private theorem decodeMessage_inv {bs : Bytes} {m : Msg}
    (h : decodeMessage bs = .ok m) : bs = encMsg m := by
  cases bs with
  | nil =>
    unfold decodeMessage at h
    simp only [except_ok_iff] at h
    obtain ⟨x, hx, -⟩ := h
    simp at hx
  | cons b0 r0 =>
    by_cases h0 : b0 < 0x80
    · unfold decodeMessage at h
      simp only [h0, ite_eq_left, except_ok_iff] at h
      obtain ⟨⟨versioned, r⟩, hv, ⟨⟨hdr, keys, bh, ixs, tail⟩, hneed, h⟩⟩ := h
      dsimp only at hv hneed h
      have hv' : Except.ok (false, b0 :: r0) = Except.ok (versioned, r) := hv
      simp only [Except.ok.injEq, Prod.mk.injEq] at hv'
      obtain ⟨rfl, rfl⟩ := hv'
      have hb : decodeBody (b0 :: r0) = some (hdr, keys, bh, ixs, tail) := need_inv hneed
      by_cases ht : tail ≠ []
      · simp [ht, bind, Except.bind] at h
      · have htail : tail = [] := by
          cases tail with
          | nil => rfl
          | cons x xs => exact absurd (by simp) ht
        subst htail
        simp at h
        have h' : Except.ok (⟨false, hdr, keys, bh, ixs⟩ : Msg) = Except.ok m := h
        simp only [Except.ok.injEq] at h'
        subst h'
        simp [encMsg, decodeBody_inv hb]
    · by_cases h80 : b0 = 0x80
      · subst h80
        unfold decodeMessage at h
        change (need (decodeBody r0) >>= _) = .ok m at h
        simp only [except_ok_iff] at h
        obtain ⟨⟨hdr, keys, bh, ixs, tail⟩, hneed, h⟩ := h
        dsimp only at hneed h
        have hb : decodeBody r0 = some (hdr, keys, bh, ixs, tail) := need_inv hneed
        simp only [ite_eq_left] at h
        change (lookupsTail tail >>= _) = .ok m at h
        simp only [except_ok_iff] at h
        obtain ⟨u, hl, h⟩ := h
        have htail : tail = [0] := lookupsTail_inv hl
        subst htail
        try dsimp only at h
        have h' : Except.ok (⟨true, hdr, keys, bh, ixs⟩ : Msg) = Except.ok m := h
        simp only [Except.ok.injEq] at h'
        subst h'
        simp [encMsg, decodeBody_inv hb]
      · unfold decodeMessage at h
        simp [h0, h80, bind, Except.bind] at h

private theorem decodeTx_inv {b : Bytes} {m : Msg} (h : decodeTx b = .ok m) :
    ∃ sigs : Bytes, sigs.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ encMsg m := by
  unfold decodeTx at h
  change (need (decCompact b) >>= _) = .ok m at h
  simp only [except_ok_iff] at h
  obtain ⟨⟨ns, r1⟩, h1, ⟨⟨sigs, r2⟩, h2, ⟨m', h3, h⟩⟩⟩ := h
  dsimp only at h1 h2 h3 h
  by_cases hns : ns ≠ m'.header.numSig
  · simp [hns, bind, Except.bind] at h
  · have hns' : ns = m'.header.numSig := by omega
    simp [hns] at h
    have h' : Except.ok m' = Except.ok m := h
    simp only [Except.ok.injEq] at h'
    obtain rfl : m' = m := h'
    subst hns'
    have hc : decCompact b = some (m'.header.numSig, r1) := need_inv h1
    obtain ⟨ht, htlen⟩ := takeN_inv (need_inv h2)
    refine ⟨sigs, htlen, ?_⟩
    rw [decCompact_inv hc, ht, decodeMessage_inv h3]
    simp [List.append_assoc]

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  obtain ⟨sigs, hlen, hb⟩ := decodeTx_inv h
  obtain ⟨sigs', hlen', hb'⟩ := decodeTx_inv h'
  exact ⟨sigs, sigs', encMsg m, hlen, hlen', hb, hb'⟩
