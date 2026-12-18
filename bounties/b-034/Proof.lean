import LeanGuard

open LeanGuard

private def encIx (ix : CIx) : Bytes :=
  [UInt8.ofNat ix.progIdx] ++ encCompact ix.accts.length ++ ix.accts.map UInt8.ofNat ++
    encCompact ix.data.length ++ ix.data

private def encBody (header : Header) (keys : List Pubkey) (bh : Bytes) (ixs : List CIx) :
    Bytes :=
  [UInt8.ofNat header.numSig, UInt8.ofNat header.numROSigned,
    UInt8.ofNat header.numROUnsigned] ++
    encCompact keys.length ++ keys.flatten ++ bh ++
    encCompact ixs.length ++ (ixs.map encIx).flatten

private def encMsg (m : Msg) : Bytes :=
  if m.versioned then 0x80 :: (encBody m.header m.keys m.blockhash m.ixs ++ [0])
  else encBody m.header m.keys m.blockhash m.ixs

private theorem takeN_spec {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    bs = k ++ r ∧ k.length = w := by
  unfold takeN at h
  by_cases hw : w ≤ bs.length
  · simp [hw] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨(List.take_append_drop w bs).symm, ?_⟩
    simp [List.length_take, hw]
  · simp [hw] at h

private theorem decCompact_spec {b : Bytes} {n : Nat} {r : Bytes}
    (h : decCompact b = some (n, r)) : b = encCompact n ++ r := by
  cases b with
  | nil => simp [decCompact] at h
  | cons b0 r0 =>
    by_cases hb0 : b0 < 0x80
    · simp [decCompact, hb0] at h
      obtain ⟨rfl, rfl⟩ := h
      have hb : b0.toNat < 128 := UInt8.lt_iff_toNat_lt.mp hb0
      simp [encCompact, hb]
    · have hb0' : 128 ≤ b0.toNat := by
        have hc : ¬ b0.toNat < 128 := fun hc => hb0 (UInt8.lt_iff_toNat_lt.mpr hc)
        omega
      have hb0lt : b0.toNat < 256 := by have := b0.toNat_lt; omega
      cases r0 with
      | nil => simp [decCompact, hb0] at h
      | cons b1 r1 =>
        by_cases hb1 : b1 < 0x80
        · by_cases hb1z : b1 = 0
          · simp [decCompact, hb0, hb1, hb1z] at h
          · simp [decCompact, hb0, hb1, hb1z] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb1' : b1.toNat < 128 := UInt8.lt_iff_toNat_lt.mp hb1
            have hb1pos : 1 ≤ b1.toNat := by
              cases hbt : b1.toNat with
              | zero =>
                exfalso
                apply hb1z
                have : UInt8.ofNat b1.toNat = b1 := UInt8.ofNat_toNat
                rw [hbt] at this
                exact this.symm
              | succ _ => omega
            have hn1 : ¬ (b0.toNat - 0x80 + 128 * b1.toNat < 0x80) := by omega
            have hn2 : b0.toNat - 0x80 + 128 * b1.toNat < 0x4000 := by omega
            unfold encCompact
            rw [ite_eq_right hn1, ite_eq_left hn2]
            have e0 : UInt8.ofNat ((b0.toNat - 0x80 + 128 * b1.toNat) % 128 + 128) = b0 := by
              have he : (b0.toNat - 0x80 + 128 * b1.toNat) % 128 + 128 = b0.toNat := by omega
              rw [he]; exact UInt8.ofNat_toNat
            have e1 : UInt8.ofNat ((b0.toNat - 0x80 + 128 * b1.toNat) / 128) = b1 := by
              have he : (b0.toNat - 0x80 + 128 * b1.toNat) / 128 = b1.toNat := by omega
              rw [he]; exact UInt8.ofNat_toNat
            rw [e0, e1]
            simp only [List.cons_append, List.nil_append]
        · have hb1' : 128 ≤ b1.toNat := by
            have hc : ¬ b1.toNat < 128 := fun hc => hb1 (UInt8.lt_iff_toNat_lt.mpr hc)
            omega
          have hb1lt : b1.toNat < 256 := by have := b1.toNat_lt; omega
          cases r1 with
          | nil => simp [decCompact, hb0, hb1] at h
          | cons b2 r2 =>
            by_cases hb2 : b2 = 0 ∨ b2 > 3
            · simp [decCompact, hb0, hb1, hb2] at h
            · simp [decCompact, hb0, hb1, hb2] at h
              obtain ⟨rfl, rfl⟩ := h
              have hb2pos : 1 ≤ b2.toNat := by
                cases hbt : b2.toNat with
                | zero =>
                  exfalso
                  apply hb2
                  left
                  have : UInt8.ofNat b2.toNat = b2 := UInt8.ofNat_toNat
                  rw [hbt] at this
                  exact this.symm
                | succ _ => omega
              have hb2le : b2.toNat ≤ 3 := by
                have hc : ¬ 3 < b2.toNat :=
                  fun hc => hb2 (Or.inr (UInt8.lt_iff_toNat_lt.mpr hc))
                omega
              have hn1 :
                  ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat < 0x80) := by
                omega
              have hn2 :
                  ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat < 0x4000) := by
                omega
              unfold encCompact
              rw [ite_eq_right hn1, ite_eq_right hn2]
              have e0 : UInt8.ofNat
                  ((b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) % 128 + 128)
                  = b0 := by
                have he : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) % 128
                    + 128 = b0.toNat := by omega
                rw [he]; exact UInt8.ofNat_toNat
              have e1 : UInt8.ofNat
                  ((b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 128 % 128
                    + 128) = b1 := by
                have he : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 128
                    % 128 + 128 = b1.toNat := by omega
                rw [he]; exact UInt8.ofNat_toNat
              have e2 : UInt8.ofNat
                  ((b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 16384)
                  = b2 := by
                have he : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 16384
                    = b2.toNat := by omega
                rw [he]; exact UInt8.ofNat_toNat
              rw [e0, e1, e2]
              simp only [List.cons_append, List.nil_append]

private theorem readLE1_spec {bs r : Bytes} {n : Nat} (h : readLE 1 bs = some (n, r)) :
    bs = [UInt8.ofNat n] ++ r := by
  cases h1 : takeN 1 bs with
  | none => simp [readLE, h1] at h
  | some p =>
    obtain ⟨k, r'⟩ := p
    simp [readLE, h1] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hbs, hklen⟩ := takeN_spec h1
    cases k with
    | nil => simp at hklen
    | cons x k' =>
      cases k' with
      | nil => rw [hbs]; simp [decLE]
      | cons y k'' => simp at hklen

private theorem readKeys_spec : ∀ (n : Nat) (bs : Bytes) (ks : List Pubkey) (r : Bytes),
    readKeys n bs = some (ks, r) → bs = ks.flatten ++ r ∧ ks.length = n := by
  intro n
  induction n with
  | zero =>
    intro bs ks r h
    simp [readKeys] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ n ih =>
    intro bs ks r h
    cases h1 : takeN 32 bs with
    | none => simp [readKeys, h1] at h
    | some p =>
      obtain ⟨k, r1⟩ := p
      cases h2 : readKeys n r1 with
      | none => simp [readKeys, h1, h2] at h
      | some p2 =>
        obtain ⟨ks', r2⟩ := p2
        simp [readKeys, h1, h2] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hbs, -⟩ := takeN_spec h1
        obtain ⟨hr1, hlen⟩ := ih r1 ks' r2 h2
        constructor
        · rw [hbs, hr1]; simp [List.append_assoc]
        · simp [hlen]

private theorem readIx_spec {r rest : Bytes} {ix : CIx} (h : readIx r = some (ix, rest)) :
    r = encIx ix ++ rest := by
  cases h1 : readLE 1 r with
  | none => simp [readIx, h1] at h
  | some p =>
    obtain ⟨prog, r1⟩ := p
    cases h2 : decCompact r1 with
    | none => simp [readIx, h1, h2] at h
    | some p2 =>
      obtain ⟨na, r2⟩ := p2
      cases h3 : takeN na r2 with
      | none => simp [readIx, h1, h2, h3] at h
      | some p3 =>
        obtain ⟨as, r3⟩ := p3
        cases h4 : decCompact r3 with
        | none => simp [readIx, h1, h2, h3, h4] at h
        | some p4 =>
          obtain ⟨nd, r4⟩ := p4
          cases h5 : takeN nd r4 with
          | none => simp [readIx, h1, h2, h3, h4, h5] at h
          | some p5 =>
            obtain ⟨d, r5⟩ := p5
            simp [readIx, h1, h2, h3, h4, h5] at h
            obtain ⟨rfl, rfl⟩ := h
            have e1 := readLE1_spec h1
            have e2 := decCompact_spec h2
            obtain ⟨e3, haslen⟩ := takeN_spec h3
            have e4 := decCompact_spec h4
            obtain ⟨e5, hdlen⟩ := takeN_spec h5
            rw [e1, e2, e3, e4, e5]
            unfold encIx
            simp [haslen, hdlen, List.map_map, Function.comp_def, List.append_assoc]

private theorem readIxs_spec : ∀ (n : Nat) (r : Bytes) (ixs : List CIx) (rest : Bytes),
    readIxs n r = some (ixs, rest) → r = (ixs.map encIx).flatten ++ rest ∧ ixs.length = n := by
  intro n
  induction n with
  | zero =>
    intro r ixs rest h
    simp [readIxs] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ n ih =>
    intro r ixs rest h
    cases h1 : readIx r with
    | none => simp [readIxs, h1] at h
    | some p =>
      obtain ⟨ix, r1⟩ := p
      cases h2 : readIxs n r1 with
      | none => simp [readIxs, h1, h2] at h
      | some p2 =>
        obtain ⟨ixs', r2⟩ := p2
        simp [readIxs, h1, h2] at h
        obtain ⟨rfl, rfl⟩ := h
        have e1 := readIx_spec h1
        obtain ⟨hr1, hlen⟩ := ih r1 ixs' r2 h2
        constructor
        · rw [e1, hr1]; simp [List.append_assoc]
        · simp [hlen]

private theorem decodeBody_spec {r rest : Bytes} {header : Header} {keys : List Pubkey}
    {bh : Bytes} {ixs : List CIx}
    (h : decodeBody r = some (header, keys, bh, ixs, rest)) :
    r = encBody header keys bh ixs ++ rest := by
  cases h1 : readLE 1 r with
  | none => simp [decodeBody, h1] at h
  | some p =>
    obtain ⟨s, r1⟩ := p
    cases h2 : readLE 1 r1 with
    | none => simp [decodeBody, h1, h2] at h
    | some p2 =>
      obtain ⟨ros, r2⟩ := p2
      cases h3 : readLE 1 r2 with
      | none => simp [decodeBody, h1, h2, h3] at h
      | some p3 =>
        obtain ⟨rou, r3⟩ := p3
        cases h4 : decCompact r3 with
        | none => simp [decodeBody, h1, h2, h3, h4] at h
        | some p4 =>
          obtain ⟨nk, r4⟩ := p4
          cases h5 : readKeys nk r4 with
          | none => simp [decodeBody, h1, h2, h3, h4, h5] at h
          | some p5 =>
            obtain ⟨keys', r5⟩ := p5
            cases h6 : takeN 32 r5 with
            | none => simp [decodeBody, h1, h2, h3, h4, h5, h6] at h
            | some p6 =>
              obtain ⟨bh', r6⟩ := p6
              cases h7 : decCompact r6 with
              | none => simp [decodeBody, h1, h2, h3, h4, h5, h6, h7] at h
              | some p7 =>
                obtain ⟨ni, r7⟩ := p7
                cases h8 : readIxs ni r7 with
                | none => simp [decodeBody, h1, h2, h3, h4, h5, h6, h7, h8] at h
                | some p8 =>
                  obtain ⟨ixs', r8⟩ := p8
                  simp [decodeBody, h1, h2, h3, h4, h5, h6, h7, h8] at h
                  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
                  have e1 := readLE1_spec h1
                  have e2 := readLE1_spec h2
                  have e3 := readLE1_spec h3
                  have e4 := decCompact_spec h4
                  obtain ⟨e5, hklen⟩ := readKeys_spec nk r4 keys' r5 h5
                  obtain ⟨e6, -⟩ := takeN_spec h6
                  have e7 := decCompact_spec h7
                  obtain ⟨e8, hilen⟩ := readIxs_spec ni r7 ixs' r8 h8
                  rw [e1, e2, e3, e4, e5, e6, e7, e8]
                  unfold encBody
                  simp [hklen, hilen, List.append_assoc]

private theorem lookupsTail_spec {r : Bytes} {u : Unit} (h : lookupsTail r = .ok u) :
    r = [0] := by
  cases h1 : decCompact r with
  | none => simp [lookupsTail, h1] at h
  | some p =>
    obtain ⟨k, r'⟩ := p
    cases k with
    | zero =>
      cases r' with
      | nil =>
        have e := decCompact_spec h1
        rw [e]
        simp [encCompact]
      | cons x xs => simp [lookupsTail, h1] at h
    | succ k => simp [lookupsTail, h1] at h

private theorem decodeMessage_spec {b : Bytes} {m : Msg} (h : decodeMessage b = .ok m) :
    b = encMsg m := by
  cases b with
  | nil => simp [decodeMessage, bind, Except.bind] at h
  | cons b0 r0 =>
    by_cases hb : b0 < 0x80
    · cases h1 : decodeBody (b0 :: r0) with
      | none => simp [decodeMessage, need, hb, h1, bind, Except.bind, pure, Except.pure] at h
      | some p =>
        obtain ⟨header, keys, bh, ixs, r⟩ := p
        by_cases hr : r = []
        · simp [decodeMessage, need, hb, h1, hr, bind, Except.bind, pure, Except.pure] at h
          obtain rfl := h
          have e := decodeBody_spec h1
          rw [hr] at e
          rw [e]
          simp [encMsg]
        · simp [decodeMessage, need, hb, h1, hr, bind, Except.bind, pure, Except.pure] at h
    · by_cases hb2 : b0 = 0x80
      · cases h1 : decodeBody r0 with
        | none => simp [decodeMessage, need, hb2, h1, bind, Except.bind, pure, Except.pure] at h
        | some p =>
          obtain ⟨header, keys, bh, ixs, r⟩ := p
          cases h2 : lookupsTail r with
          | error e => simp [decodeMessage, need, hb2, h1, h2, bind, Except.bind, pure, Except.pure] at h
          | ok u =>
            simp [decodeMessage, need, hb2, h1, h2, bind, Except.bind, pure, Except.pure] at h
            obtain rfl := h
            have e := decodeBody_spec h1
            have et := lookupsTail_spec h2
            rw [et] at e
            subst hb2
            rw [e]
            simp [encMsg]
      · simp [decodeMessage, hb, hb2, bind, Except.bind] at h

private theorem decodeTx_spec {b : Bytes} {m : Msg} (h : decodeTx b = .ok m) :
    ∃ sigs : Bytes, sigs.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ encMsg m := by
  cases h1 : decCompact b with
  | none => simp [decodeTx, need, h1, bind, Except.bind] at h
  | some p =>
    obtain ⟨ns, r1⟩ := p
    cases h2 : takeN (64 * ns) r1 with
    | none => simp [decodeTx, need, h1, h2, bind, Except.bind] at h
    | some p2 =>
      obtain ⟨sigs, r2⟩ := p2
      cases h3 : decodeMessage r2 with
      | error e => simp [decodeTx, need, h1, h2, h3, bind, Except.bind] at h
      | ok m' =>
        by_cases hns : ns ≠ m'.header.numSig
        · simp [decodeTx, need, h1, h2, h3, hns, bind, Except.bind] at h
        · simp [decodeTx, need, h1, h2, h3, hns, bind, Except.bind, pure, Except.pure] at h
          obtain rfl := h
          have hns' : ns = m'.header.numSig := by omega
          subst hns'
          have e1 := decCompact_spec h1
          obtain ⟨e2, hslen⟩ := takeN_spec h2
          have e3 := decodeMessage_spec h3
          refine ⟨sigs, hslen, ?_⟩
          rw [e1, e2, e3, List.append_assoc]

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  obtain ⟨sigs, hs, hb⟩ := decodeTx_spec h
  obtain ⟨sigs', hs', hb'⟩ := decodeTx_spec h'
  exact ⟨sigs, sigs', encMsg m, hs, hs', hb, hb'⟩
