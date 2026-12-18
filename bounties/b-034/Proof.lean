import LeanGuard
open LeanGuard

private theorem lt128 {b : UInt8} (h : b < 0x80) : b.toNat < 128 := by
  rw [UInt8.lt_iff_toNat_lt] at h; exact h
private theorem le128 {b : UInt8} (h : ¬ b < 0x80) : 128 ≤ b.toNat := by
  have h' : ¬ b.toNat < 128 := by
    intro hc; apply h; rw [UInt8.lt_iff_toNat_lt]; exact hc
  omega

private theorem decCompact_eq {b : Bytes} {n : Nat} {r : Bytes}
    (h : decCompact b = some (n, r)) : b = encCompact n ++ r := by
  cases b with
  | nil => simp [decCompact] at h
  | cons b0 r0 =>
    by_cases h0 : b0 < 0x80
    · simp [decCompact, h0] at h
      obtain ⟨rfl, rfl⟩ := h
      have hb := lt128 h0
      simp [encCompact, hb]
    · cases r0 with
      | nil => simp [decCompact, h0] at h
      | cons b1 r1 =>
        by_cases h1 : b1 < 0x80
        · by_cases hb1 : b1 = 0
          · simp [decCompact, h0, h1, hb1] at h
          · simp [decCompact, h0, h1, hb1] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb0 := le128 h0
            have hb0' := b0.toNat_lt
            have hb1' := lt128 h1
            have hb1'' : 1 ≤ b1.toNat := by
              rcases Nat.eq_zero_or_pos b1.toNat with hz | hp
              · exfalso; apply hb1
                have : UInt8.ofNat b1.toNat = b1 := UInt8.ofNat_toNat
                rw [hz] at this; exact this.symm
              · omega
            have hn1 : ¬ (b0.toNat - 0x80 + 128 * b1.toNat < 0x80) := by omega
            have hn2 : b0.toNat - 0x80 + 128 * b1.toNat < 0x4000 := by omega
            have e1 : (b0.toNat - 0x80 + 128 * b1.toNat) % 128 + 128 = b0.toNat := by omega
            have e2 : (b0.toNat - 0x80 + 128 * b1.toNat) / 128 = b1.toNat := by omega
            unfold encCompact
            rw [ite_eq_right hn1, ite_eq_left hn2, e1, e2, UInt8.ofNat_toNat, UInt8.ofNat_toNat]
            rfl
        · cases r1 with
          | nil => simp [decCompact, h0, h1] at h
          | cons b2 r2 =>
            by_cases hb2 : b2 = 0 ∨ b2 > 3
            · simp [decCompact, h0, h1, hb2] at h
            · simp [decCompact, h0, h1, hb2] at h
              obtain ⟨rfl, rfl⟩ := h
              have hb20 : ¬ b2 = 0 := fun hh => hb2 (Or.inl hh)
              have hb23 : ¬ b2 > 3 := fun hh => hb2 (Or.inr hh)
              have hb0 := le128 h0
              have hb0' := b0.toNat_lt
              have hb1 := le128 h1
              have hb1' := b1.toNat_lt
              have hb2' : b2.toNat ≤ 3 := by
                have : ¬ (3 : UInt8) < b2 := hb23
                have h' : ¬ 3 < b2.toNat := by
                  intro hc; apply this; rw [UInt8.lt_iff_toNat_lt]; exact hc
                omega
              have hb2'' : 1 ≤ b2.toNat := by
                rcases Nat.eq_zero_or_pos b2.toNat with hz | hp
                · exfalso; apply hb20
                  have : UInt8.ofNat b2.toNat = b2 := UInt8.ofNat_toNat
                  rw [hz] at this; exact this.symm
                · omega
              have hn1 : ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) < 0x80 := by omega
              have hn2 : ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) < 0x4000 := by omega
              have e1 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) % 128 + 128 = b0.toNat := by omega
              have e2 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 128 % 128 + 128 = b1.toNat := by omega
              have e3 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 16384 = b2.toNat := by omega
              unfold encCompact
              rw [ite_eq_right hn1, ite_eq_right hn2, e1, e2, e3, UInt8.ofNat_toNat, UInt8.ofNat_toNat, UInt8.ofNat_toNat]
              rfl

private theorem takeN_eq {w : Nat} {bs k r : Bytes}
    (h : takeN w bs = some (k, r)) : bs = k ++ r ∧ k.length = w := by
  unfold takeN at h
  by_cases hw : w ≤ bs.length
  · simp [hw] at h
    obtain ⟨rfl, rfl⟩ := h
    constructor
    · exact (List.take_append_drop w bs).symm
    · simp [List.length_take, hw]
  · simp [hw] at h

private theorem readLE1_eq {bs r : Bytes} {n : Nat}
    (h : readLE 1 bs = some (n, r)) : bs = [UInt8.ofNat n] ++ r := by
  unfold readLE at h
  cases ht : takeN 1 bs with
  | none => simp [ht] at h
  | some p =>
    obtain ⟨k, r'⟩ := p
    simp [ht] at h
    obtain ⟨hn, rfl⟩ := h
    obtain ⟨hbs, hklen⟩ := takeN_eq ht
    cases k with
    | nil => simp at hklen
    | cons x xs =>
      cases xs with
      | nil =>
        simp [decLE] at hn
        rw [hbs, ← hn]
        simp
      | cons y ys => simp at hklen

private theorem readKeys_eq : ∀ {n : Nat} {bs r : Bytes} {ks : List Pubkey},
    readKeys n bs = some (ks, r) → bs = ks.flatten ++ r ∧ ks.length = n := by
  intro n
  induction n with
  | zero =>
    intro bs r ks h
    simp [readKeys] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ n ih =>
    intro bs r ks h
    unfold readKeys at h
    cases ht : takeN 32 bs with
    | none => simp [ht] at h
    | some p =>
      obtain ⟨k, r1⟩ := p
      cases hk : readKeys n r1 with
      | none => simp [ht, hk] at h
      | some q =>
        obtain ⟨ks', r2⟩ := q
        simp [ht, hk] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hbs, -⟩ := takeN_eq ht
        obtain ⟨hr1, hlen⟩ := ih hk
        constructor
        · rw [hbs, hr1]
          simp [List.append_assoc]
        · simp [hlen]

private def encIx (ix : CIx) : Bytes :=
  [UInt8.ofNat ix.progIdx] ++ encCompact ix.accts.length ++
    ix.accts.map UInt8.ofNat ++ encCompact ix.data.length ++ ix.data

private theorem readIx_eq {bs r : Bytes} {ix : CIx}
    (h : readIx bs = some (ix, r)) : bs = encIx ix ++ r := by
  unfold readIx at h
  cases h1 : readLE 1 bs with
  | none => simp [h1] at h
  | some p1 =>
    obtain ⟨p, r1⟩ := p1
    cases h2 : decCompact r1 with
    | none => simp [h1, h2] at h
    | some p2 =>
      obtain ⟨na, r2⟩ := p2
      cases h3 : takeN na r2 with
      | none => simp [h1, h2, h3] at h
      | some p3 =>
        obtain ⟨as, r3⟩ := p3
        cases h4 : decCompact r3 with
        | none => simp [h1, h2, h3, h4] at h
        | some p4 =>
          obtain ⟨nd, r4⟩ := p4
          cases h5 : takeN nd r4 with
          | none => simp [h1, h2, h3, h4, h5] at h
          | some p5 =>
            obtain ⟨d, r5⟩ := p5
            simp [h1, h2, h3, h4, h5] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hr4, hdlen⟩ := takeN_eq h5
            obtain ⟨hr2, halen⟩ := takeN_eq h3
            have ebs := readLE1_eq h1
            have er1 := decCompact_eq h2
            have er3 := decCompact_eq h4
            have hmap : (as.map UInt8.toNat).map UInt8.ofNat = as := by
              rw [List.map_map]
              simp [Function.comp_def]
            rw [ebs, er1, hr2, er3, hr4]
            simp only [encIx, List.length_map, halen, hdlen, hmap, List.append_assoc]

private theorem readIxs_eq : ∀ {n : Nat} {bs r : Bytes} {ixs : List CIx},
    readIxs n bs = some (ixs, r) →
    bs = (ixs.map encIx).flatten ++ r ∧ ixs.length = n := by
  intro n
  induction n with
  | zero =>
    intro bs r ixs h
    simp [readIxs] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ n ih =>
    intro bs r ixs h
    unfold readIxs at h
    cases h1 : readIx bs with
    | none => simp [h1] at h
    | some p =>
      obtain ⟨ix, r1⟩ := p
      cases h2 : readIxs n r1 with
      | none => simp [h1, h2] at h
      | some q =>
        obtain ⟨ixs', r2⟩ := q
        simp [h1, h2] at h
        obtain ⟨rfl, rfl⟩ := h
        have hbs := readIx_eq h1
        obtain ⟨hr1, hlen⟩ := ih h2
        constructor
        · rw [hbs, hr1]
          simp [List.append_assoc]
        · simp [hlen]

private def encBody (m : Msg) : Bytes :=
  [UInt8.ofNat m.header.numSig, UInt8.ofNat m.header.numROSigned,
    UInt8.ofNat m.header.numROUnsigned] ++
  encCompact m.keys.length ++ m.keys.flatten ++ m.blockhash ++
  encCompact m.ixs.length ++ (m.ixs.map encIx).flatten

private theorem decodeBody_eq {bs r : Bytes} {header : Header}
    {keys : List Pubkey} {bh : Bytes} {ixs : List CIx}
    (h : decodeBody bs = some (header, keys, bh, ixs, r)) :
    bs = [UInt8.ofNat header.numSig, UInt8.ofNat header.numROSigned,
      UInt8.ofNat header.numROUnsigned] ++
      encCompact keys.length ++ keys.flatten ++ bh ++
      encCompact ixs.length ++ (ixs.map encIx).flatten ++ r := by
  unfold decodeBody at h
  cases h1 : readLE 1 bs with
  | none => simp [h1] at h
  | some p1 =>
    obtain ⟨s, r1⟩ := p1
    cases h2 : readLE 1 r1 with
    | none => simp [h1, h2] at h
    | some p2 =>
      obtain ⟨ros, r2⟩ := p2
      cases h3 : readLE 1 r2 with
      | none => simp [h1, h2, h3] at h
      | some p3 =>
        obtain ⟨rou, r3⟩ := p3
        cases h4 : decCompact r3 with
        | none => simp [h1, h2, h3, h4] at h
        | some p4 =>
          obtain ⟨nk, r4⟩ := p4
          cases h5 : readKeys nk r4 with
          | none => simp [h1, h2, h3, h4, h5] at h
          | some p5 =>
            obtain ⟨keys', r5⟩ := p5
            cases h6 : takeN 32 r5 with
            | none => simp [h1, h2, h3, h4, h5, h6] at h
            | some p6 =>
              obtain ⟨bh', r6⟩ := p6
              cases h7 : decCompact r6 with
              | none => simp [h1, h2, h3, h4, h5, h6, h7] at h
              | some p7 =>
                obtain ⟨ni, r7⟩ := p7
                cases h8 : readIxs ni r7 with
                | none => simp [h1, h2, h3, h4, h5, h6, h7, h8] at h
                | some p8 =>
                  obtain ⟨ixs', r8⟩ := p8
                  simp [h1, h2, h3, h4, h5, h6, h7, h8] at h
                  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
                  have ebs := readLE1_eq h1
                  have er1 := readLE1_eq h2
                  have er2 := readLE1_eq h3
                  have er3 := decCompact_eq h4
                  obtain ⟨er4, hklen⟩ := readKeys_eq h5
                  obtain ⟨er5, -⟩ := takeN_eq h6
                  have er6 := decCompact_eq h7
                  obtain ⟨er7, hilen⟩ := readIxs_eq h8
                  rw [ebs, er1, er2, er3, er4, er5, er6, er7, ← hklen, ← hilen]
                  simp [List.append_assoc]

private theorem lookupsTail_eq {r : Bytes} (h : lookupsTail r = .ok ()) :
    r = [0] := by
  unfold lookupsTail at h
  cases hd : decCompact r with
  | none => simp [hd] at h
  | some p =>
    obtain ⟨n, r'⟩ := p
    cases n with
    | zero =>
      cases r' with
      | nil =>
        have := decCompact_eq hd
        rw [this]
        rfl
      | cons x xs => simp [hd] at h
    | succ n => simp [hd] at h

private def encMsg (m : Msg) : Bytes :=
  (if m.versioned then [0x80] else []) ++ encBody m ++
    (if m.versioned then [0] else [])

private theorem decodeMessage_eq {b : Bytes} {m : Msg}
    (h : decodeMessage b = .ok m) : b = encMsg m := by
  cases b with
  | nil =>
    unfold decodeMessage at h
    dsimp only [Except.bind, Except.pure, pure, bind] at h
    cases h
  | cons b0 r0 =>
    by_cases h0 : b0 < 0x80
    · cases hd : decodeBody (b0 :: r0) with
      | none =>
        unfold decodeMessage at h
        dsimp only [Except.bind, Except.pure, pure, bind] at h
        simp [h0, need, hd] at h
      | some p =>
        obtain ⟨header, keys, bh, ixs, r⟩ := p
        by_cases hr : r = []
        · subst hr
          unfold decodeMessage at h
          dsimp only [Except.bind, Except.pure, pure, bind] at h
          simp [h0, need, hd] at h
          obtain rfl := h.symm
          have e := decodeBody_eq hd
          rw [e]
          simp [encMsg, encBody, List.append_assoc]
        · unfold decodeMessage at h
          dsimp only [Except.bind, Except.pure, pure, bind] at h
          simp [h0, need, hd, hr] at h
    · by_cases h80 : b0 = 0x80
      · subst h80
        cases hd : decodeBody r0 with
        | none =>
          unfold decodeMessage at h
          dsimp only [Except.bind, Except.pure, pure, bind] at h
          simp [h0, need, hd] at h
        | some p =>
          obtain ⟨header, keys, bh, ixs, r⟩ := p
          cases ht : lookupsTail r with
          | error e =>
            unfold decodeMessage at h
            dsimp only [Except.bind, Except.pure, pure, bind] at h
            simp [h0, need, hd, ht] at h
          | ok u =>
            cases u
            unfold decodeMessage at h
            dsimp only [Except.bind, Except.pure, pure, bind] at h
            simp [h0, need, hd, ht] at h
            obtain rfl := h.symm
            have e := decodeBody_eq hd
            have er := lookupsTail_eq ht
            show (0x80 : UInt8) :: r0 = encMsg _
            rw [e, er]
            simp [encMsg, encBody, List.append_assoc]
      · unfold decodeMessage at h
        dsimp only [Except.bind, Except.pure, pure, bind] at h
        simp [h0, h80] at h

private theorem decodeTx_eq {b : Bytes} {m : Msg}
    (h : decodeTx b = .ok m) :
    ∃ sigs : Bytes, sigs.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ encMsg m := by
  cases h1 : decCompact b with
  | none =>
    unfold decodeTx at h
    dsimp only [Except.bind, Except.pure, pure, bind] at h
    simp [need, h1] at h
  | some p1 =>
    obtain ⟨ns, r1⟩ := p1
    cases h2 : takeN (64 * ns) r1 with
    | none =>
      unfold decodeTx at h
      dsimp only [Except.bind, Except.pure, pure, bind] at h
      simp [need, h1, h2] at h
    | some p2 =>
      obtain ⟨sigs, r2⟩ := p2
      cases h3 : decodeMessage r2 with
      | error e =>
        unfold decodeTx at h
        dsimp only [Except.bind, Except.pure, pure, bind] at h
        simp [need, h1, h2, h3] at h
      | ok m' =>
        by_cases hns : ns = m'.header.numSig
        · subst hns
          unfold decodeTx at h
          dsimp only [Except.bind, Except.pure, pure, bind] at h
          simp [need, h1, h2, h3] at h
          obtain rfl := h.symm
          refine ⟨sigs, ?_, ?_⟩
          · obtain ⟨-, hlen⟩ := takeN_eq h2
            exact hlen
          · have eb := decCompact_eq h1
            obtain ⟨er1, -⟩ := takeN_eq h2
            have er2 := decodeMessage_eq h3
            rw [eb, er1, er2]
            simp [List.append_assoc]
        · unfold decodeTx at h
          dsimp only [Except.bind, Except.pure, pure, bind] at h
          simp [need, h1, h2, h3, hns] at h

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  obtain ⟨sigs, hlen, hb⟩ := decodeTx_eq h
  obtain ⟨sigs', hlen', hb'⟩ := decodeTx_eq h'
  exact ⟨sigs, sigs', encMsg m, hlen, hlen', hb, hb'⟩
