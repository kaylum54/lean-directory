import LeanGuard
open LeanGuard

private theorem u8_pos {b : UInt8} (h : b ≠ 0) : 1 ≤ b.toNat := by
  rcases Nat.eq_zero_or_pos b.toNat with hz | hp
  · exfalso; apply h
    have : b = UInt8.ofNat b.toNat := by simp
    rw [this, hz]; rfl
  · exact hp

private theorem decCompact_inv {bs r : Bytes} {n : Nat}
    (h : decCompact bs = some (n, r)) : bs = encCompact n ++ r := by
  unfold decCompact at h
  split at h
  · simp at h
  · rename_i b0 t
    split at h
    · rename_i hb0
      injection h with h
      injection h with h1 h2
      subst h1; subst h2
      have hlt : b0.toNat < 128 := hb0
      simp [encCompact, hlt]
    · rename_i hb0
      have hb0' : 128 ≤ b0.toNat := Nat.le_of_not_lt hb0
      have hb0'' : b0.toNat < 256 := b0.toNat_lt
      split at h
      · simp at h
      · rename_i b1 t
        split at h
        · rename_i hb1
          have hb1' : b1.toNat < 128 := hb1
          split at h
          · simp at h
          · rename_i hb1ne
            injection h with h
            injection h with h1 h2
            subst h1; subst h2
            have hb1pos : 1 ≤ b1.toNat := u8_pos hb1ne
            have hn1 : ¬ (b0.toNat - 0x80 + 128 * b1.toNat < 0x80) := by omega
            have hn2 : b0.toNat - 0x80 + 128 * b1.toNat < 0x4000 := by omega
            have e1 : (b0.toNat - 0x80 + 128 * b1.toNat) % 128 + 128 = b0.toNat := by omega
            have e2 : (b0.toNat - 0x80 + 128 * b1.toNat) / 128 = b1.toNat := by omega
            unfold encCompact
            rw [ite_eq_right hn1, ite_eq_left hn2, e1, e2]
            simp
        · rename_i hb1
          have hb1' : 128 ≤ b1.toNat := Nat.le_of_not_lt hb1
          have hb1'' : b1.toNat < 256 := b1.toNat_lt
          split at h
          · simp at h
          · rename_i b2 t
            split at h
            · simp at h
            · rename_i hb2
              injection h with h
              injection h with h1 h2
              subst h1; subst h2
              have hb2ne : b2 ≠ 0 := fun hc => hb2 (Or.inl hc)
              have hb2le : b2.toNat ≤ 3 := by
                have hnot : ¬ 3 < b2.toNat := fun hc => hb2 (Or.inr hc)
                omega
              have hb2pos : 1 ≤ b2.toNat := u8_pos hb2ne
              have hn1 : ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat < 0x80) := by omega
              have hn2 : ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat < 0x4000) := by omega
              have e1 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) % 128 + 128 = b0.toNat := by omega
              have e2 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 128 % 128 + 128 = b1.toNat := by omega
              have e3 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 16384 = b2.toNat := by omega
              unfold encCompact
              rw [ite_eq_right hn1, ite_eq_right hn2, e1, e2, e3]
              simp



private theorem takeN_inv {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    k.length = w ∧ bs = k ++ r := by
  unfold takeN at h
  split at h
  · rename_i hw
    injection h with h
    injection h with h1 h2
    subst h1; subst h2
    exact ⟨by simp [List.length_take, hw], by simp⟩
  · simp at h

private theorem readLE1_inv {bs r : Bytes} {n : Nat}
    (h : readLE 1 bs = some (n, r)) : bs = UInt8.ofNat n :: r := by
  unfold readLE at h
  cases ht : takeN 1 bs with
  | none => simp [ht] at h
  | some p =>
    obtain ⟨k, r'⟩ := p
    simp [ht] at h
    obtain ⟨hn, hr⟩ := h
    subst hn; subst hr
    obtain ⟨hklen, hbs⟩ := takeN_inv ht
    cases k with
    | nil => simp at hklen
    | cons b t =>
      cases t with
      | nil => rw [hbs]; simp [decLE]
      | cons b2 t2 => simp at hklen

private theorem readKeys_inv : ∀ (n : Nat) (bs : Bytes) (keys : List Pubkey) (r : Bytes),
    readKeys n bs = some (keys, r) → keys.length = n ∧ bs = keys.flatten ++ r
  | 0, bs, keys, r, h => by
    unfold readKeys at h
    injection h with h
    injection h with h1 h2
    subst h1; subst h2
    simp
  | n + 1, bs, keys, r, h => by
    unfold readKeys at h
    cases h1 : takeN 32 bs with
    | none => simp [h1] at h
    | some p =>
      obtain ⟨k, r1⟩ := p
      simp [h1] at h
      cases h2 : readKeys n r1 with
      | none => simp [h2] at h
      | some p =>
        obtain ⟨ks, r'⟩ := p
        simp [h2] at h
        obtain ⟨hkeys, hr⟩ := h
        subst hkeys; subst hr
        obtain ⟨hklen, hbs⟩ := takeN_inv h1
        obtain ⟨hkslen, hr1⟩ := readKeys_inv n r1 ks r' h2
        constructor
        · simp [hkslen]
        · rw [hbs, hr1]; simp [List.append_assoc]

private theorem map_ofNat_toNat : ∀ as : Bytes, as.map (UInt8.ofNat ∘ UInt8.toNat) = as
  | [] => rfl
  | b :: bs => by simp [map_ofNat_toNat bs]

private def encIx (ix : CIx) : Bytes :=
  UInt8.ofNat ix.progIdx ::
    (encCompact ix.accts.length ++ ix.accts.map UInt8.ofNat ++
     encCompact ix.data.length ++ ix.data)

private theorem readIx_inv {bs r : Bytes} {ix : CIx}
    (h : readIx bs = some (ix, r)) : bs = encIx ix ++ r := by
  unfold readIx at h
  cases h1 : readLE 1 bs with
  | none => simp [h1] at h
  | some p =>
    obtain ⟨pIdx, r1⟩ := p
    simp [h1] at h
    cases h2 : decCompact r1 with
    | none => simp [h2] at h
    | some p =>
      obtain ⟨na, r2⟩ := p
      simp [h2] at h
      cases h3 : takeN na r2 with
      | none => simp [h3] at h
      | some p =>
        obtain ⟨as, r3⟩ := p
        simp [h3] at h
        cases h4 : decCompact r3 with
        | none => simp [h4] at h
        | some p =>
          obtain ⟨nd, r4⟩ := p
          simp [h4] at h
          cases h5 : takeN nd r4 with
          | none => simp [h5] at h
          | some p =>
            obtain ⟨d, r'⟩ := p
            simp [h5] at h
            obtain ⟨hix, hr⟩ := h
            subst hix; subst hr
            obtain ⟨halen, hr2⟩ := takeN_inv h3
            obtain ⟨hdlen, hr4⟩ := takeN_inv h5
            have e1 := readLE1_inv h1
            have e2 := decCompact_inv h2
            have e4 := decCompact_inv h4
            rw [e1, e2, hr2, e4, hr4]
            simp [encIx, halen, hdlen, List.append_assoc, List.map_map, map_ofNat_toNat]

private theorem readIxs_inv : ∀ (n : Nat) (bs : Bytes) (ixs : List CIx) (r : Bytes),
    readIxs n bs = some (ixs, r) → ixs.length = n ∧ bs = (ixs.map encIx).flatten ++ r
  | 0, bs, ixs, r, h => by
    unfold readIxs at h
    injection h with h
    injection h with h1 h2
    subst h1; subst h2
    simp
  | n + 1, bs, ixs, r, h => by
    unfold readIxs at h
    cases h1 : readIx bs with
    | none => simp [h1] at h
    | some p =>
      obtain ⟨ix, r1⟩ := p
      simp [h1] at h
      cases h2 : readIxs n r1 with
      | none => simp [h2] at h
      | some p =>
        obtain ⟨ixs', r'⟩ := p
        simp [h2] at h
        obtain ⟨hixs, hr⟩ := h
        subst hixs; subst hr
        have e1 := readIx_inv h1
        obtain ⟨hlen, hr1⟩ := readIxs_inv n r1 ixs' r' h2
        constructor
        · simp [hlen]
        · rw [e1, hr1]; simp [List.append_assoc]

private def encBody (header : Header) (keys : List Pubkey) (bh : Bytes) (ixs : List CIx) : Bytes :=
  [UInt8.ofNat header.numSig, UInt8.ofNat header.numROSigned, UInt8.ofNat header.numROUnsigned] ++
  encCompact keys.length ++ keys.flatten ++ bh ++
  encCompact ixs.length ++ (ixs.map encIx).flatten

private def encMsg (m : Msg) : Bytes :=
  (if m.versioned then [0x80] else []) ++
  encBody m.header m.keys m.blockhash m.ixs ++
  (if m.versioned then [0] else [])

private theorem decodeBody_inv {bs r : Bytes} {header : Header} {keys : List Pubkey}
    {bh : Bytes} {ixs : List CIx}
    (h : decodeBody bs = some (header, keys, bh, ixs, r)) :
    bs = encBody header keys bh ixs ++ r := by
  unfold decodeBody at h
  cases h1 : readLE 1 bs with
  | none => simp [h1] at h
  | some p =>
    obtain ⟨s, r1⟩ := p
    simp [h1] at h
    cases h2 : readLE 1 r1 with
    | none => simp [h2] at h
    | some p =>
      obtain ⟨ros, r2⟩ := p
      simp [h2] at h
      cases h3 : readLE 1 r2 with
      | none => simp [h3] at h
      | some p =>
        obtain ⟨rou, r3⟩ := p
        simp [h3] at h
        cases h4 : decCompact r3 with
        | none => simp [h4] at h
        | some p =>
          obtain ⟨nk, r4⟩ := p
          simp [h4] at h
          cases h5 : readKeys nk r4 with
          | none => simp [h5] at h
          | some p =>
            obtain ⟨ks, r5⟩ := p
            simp [h5] at h
            cases h6 : takeN 32 r5 with
            | none => simp [h6] at h
            | some p =>
              obtain ⟨bh', r6⟩ := p
              simp [h6] at h
              cases h7 : decCompact r6 with
              | none => simp [h7] at h
              | some p =>
                obtain ⟨ni, r7⟩ := p
                simp [h7] at h
                cases h8 : readIxs ni r7 with
                | none => simp [h8] at h
                | some p =>
                  obtain ⟨ixs', r'⟩ := p
                  simp [h8] at h
                  obtain ⟨hheader, hkeys, hbh, hixs, hr⟩ := h
                  subst hheader; subst hkeys; subst hbh; subst hixs; subst hr
                  obtain ⟨hkslen, hr4⟩ := readKeys_inv nk r4 ks r5 h5
                  obtain ⟨hbhlen, hr5⟩ := takeN_inv h6
                  obtain ⟨hixslen, hr7⟩ := readIxs_inv ni r7 ixs' r' h8
                  rw [readLE1_inv h1, readLE1_inv h2, readLE1_inv h3,
                    decCompact_inv h4, hr4, hr5, decCompact_inv h7, hr7]
                  simp [encBody, hkslen, hixslen, List.append_assoc]

private theorem lookupsTail_inv {r : Bytes} (h : lookupsTail r = .ok ()) : r = [0] := by
  unfold lookupsTail at h
  cases hd : decCompact r with
  | none => simp [hd] at h
  | some p =>
    obtain ⟨n, r'⟩ := p
    rw [hd] at h
    cases n with
    | zero =>
      cases r' with
      | nil =>
        have e := decCompact_inv hd
        rw [e]; rfl
      | cons x xs => simp at h
    | succ n => simp at h


private theorem decodeMessage_inv {bs : Bytes} {m : Msg}
    (h : decodeMessage bs = .ok m) : bs = encMsg m := by
  cases bs with
  | nil =>
    simp only [decodeMessage] at h
    change Except.error Reason.malformed = Except.ok m at h
    simp at h
  | cons b0 t =>
    simp only [decodeMessage] at h
    split at h
    · change (need (decodeBody (b0 :: t)) >>= fun p =>
        if p.2.2.2.2 ≠ [] then Except.error Reason.malformed
        else Except.ok ({ versioned := false, header := p.1, keys := p.2.1,
                          blockhash := p.2.2.1, ixs := p.2.2.2.1 } : Msg)) = Except.ok m at h
      cases hd : decodeBody (b0 :: t) with
      | none =>
        rw [hd] at h
        change Except.error Reason.malformed = Except.ok m at h
        simp at h
      | some p =>
        obtain ⟨header, keys, bh, ixs, r⟩ := p
        rw [hd] at h
        change (if r ≠ [] then Except.error Reason.malformed
                else Except.ok ({ versioned := false, header := header, keys := keys,
                                  blockhash := bh, ixs := ixs } : Msg)) = Except.ok m at h
        split at h
        · simp at h
        · rename_i hr
          have hr0 : r = [] := by
            cases r with
            | nil => rfl
            | cons x xs => simp at hr
          injection h with h
          subst h; subst hr0
          have e := decodeBody_inv hd
          rw [e]
          simp [encMsg]
    · split at h
      · rename_i _ hb0
        change (need (decodeBody t) >>= fun p =>
          lookupsTail p.2.2.2.2 >>= fun _ =>
          Except.ok ({ versioned := true, header := p.1, keys := p.2.1,
                        blockhash := p.2.2.1, ixs := p.2.2.2.1 } : Msg)) = Except.ok m at h
        cases hd : decodeBody t with
        | none =>
          rw [hd] at h
          change Except.error Reason.malformed = Except.ok m at h
          simp at h
        | some p =>
          obtain ⟨header, keys, bh, ixs, r⟩ := p
          rw [hd] at h
          change (lookupsTail r >>= fun _ =>
            Except.ok ({ versioned := true, header := header, keys := keys,
                         blockhash := bh, ixs := ixs } : Msg)) = Except.ok m at h
          cases hl : lookupsTail r with
          | error e =>
            rw [hl] at h
            change Except.error e = Except.ok m at h
            simp at h
          | ok u =>
            rw [hl] at h
            change Except.ok ({ versioned := true, header := header, keys := keys,
                                blockhash := bh, ixs := ixs } : Msg) = Except.ok m at h
            injection h with h
            subst h
            have hr0 : r = [0] := lookupsTail_inv hl
            subst hr0
            have e := decodeBody_inv hd
            subst hb0
            rw [e]
            simp [encMsg]
      · change Except.error Reason.unsupportedVersion = Except.ok m at h
        simp at h

private theorem decodeTx_inv {b : Bytes} {m : Msg} (h : decodeTx b = .ok m) :
    ∃ sigs : Bytes, sigs.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ encMsg m := by
  unfold decodeTx at h
  cases h1 : decCompact b with
  | none =>
    rw [h1] at h
    change Except.error Reason.malformed = Except.ok m at h
    simp at h
  | some p =>
    obtain ⟨ns, r1⟩ := p
    rw [h1] at h
    change (need (takeN (64 * ns) r1) >>= fun q =>
      decodeMessage q.2 >>= fun m' =>
      if ns ≠ m'.header.numSig then Except.error Reason.signatureCount
      else Except.ok m') = Except.ok m at h
    cases h2 : takeN (64 * ns) r1 with
    | none =>
      rw [h2] at h
      change Except.error Reason.malformed = Except.ok m at h
      simp at h
    | some q =>
      obtain ⟨sigs, body⟩ := q
      rw [h2] at h
      change (decodeMessage body >>= fun m' =>
        if ns ≠ m'.header.numSig then Except.error Reason.signatureCount
        else Except.ok m') = Except.ok m at h
      cases h3 : decodeMessage body with
      | error e =>
        rw [h3] at h
        change Except.error e = Except.ok m at h
        simp at h
      | ok m' =>
        rw [h3] at h
        change (if ns ≠ m'.header.numSig then Except.error Reason.signatureCount
                else Except.ok m') = Except.ok m at h
        split at h
        · simp at h
        · rename_i hns
          injection h with h
          subst h
          have hns' : ns = m'.header.numSig := by omega
          obtain ⟨hsiglen, hr1⟩ := takeN_inv h2
          refine ⟨sigs, by rw [hsiglen, hns'], ?_⟩
          rw [decCompact_inv h1, hr1, decodeMessage_inv h3, hns']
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
