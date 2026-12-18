import LeanGuard

private theorem b034_takeN_eq_some {w : Nat} {bs k r : LeanGuard.Bytes}
    (h : LeanGuard.takeN w bs = some (k, r)) :
    k.length = w ∧ bs = k ++ r := by
  unfold LeanGuard.takeN at h
  split at h
  · cases h
    refine ⟨?_, (List.take_append_drop w bs).symm⟩
    simp [List.length_take]
    omega
  · cases h

private theorem b034_readLE1_eq_some {bs r : LeanGuard.Bytes} {n : Nat}
    (h : LeanGuard.readLE 1 bs = some (n, r)) :
    bs = UInt8.ofNat n :: r := by
  unfold LeanGuard.readLE at h
  cases ht : LeanGuard.takeN 1 bs with
  | none => simp [ht] at h
  | some p =>
    rcases p with ⟨k, r'⟩
    simp [ht] at h
    rcases h with ⟨hn, rfl⟩
    rcases b034_takeN_eq_some ht with ⟨hklen, hbs⟩
    cases k with
    | nil => simp at hklen
    | cons b ks =>
      cases ks with
      | nil =>
        have hdec : LeanGuard.decLE [b] = b.toNat := by simp [LeanGuard.decLE]
        rw [hdec] at hn
        subst hn
        simpa [UInt8.ofNat_toNat] using hbs
      | cons _ _ => simp at hklen

private theorem b034_decCompact_eq_some {bs r : LeanGuard.Bytes} {n : Nat}
    (h : LeanGuard.decCompact bs = some (n, r)) :
    bs = LeanGuard.encCompact n ++ r := by
  unfold LeanGuard.decCompact at h
  cases bs with
  | nil => cases h
  | cons b0 r0 =>
    dsimp only at h
    by_cases h0 : b0 < 0x80
    · simp [h0] at h
      rcases h with ⟨rfl, rfl⟩
      have hb0 : b0.toNat < 0x80 := h0
      simp [LeanGuard.encCompact, hb0, UInt8.ofNat_toNat]
    · simp [h0] at h
      cases r0 with
      | nil => cases h
      | cons b1 r1 =>
        dsimp only at h
        by_cases h1 : b1 < 0x80
        · simp [h1] at h
          rcases h with ⟨hb1ne, rfl, rfl⟩
          have hb0lo : 0x80 ≤ b0.toNat := by
            have : ¬ (b0.toNat < 0x80) := h0
            omega
          have hb0hi : b0.toNat < 256 := b0.toNat_lt
          have hb1lo : 1 ≤ b1.toNat := by
            have : b1.toNat ≠ 0 := fun hz => hb1ne (by rw [← UInt8.ofNat_toNat (x := b1), hz]; rfl)
            omega
          have hb1hi : b1.toNat < 0x80 := h1
          have hn1 : ¬ (b0.toNat - 0x80 + 128 * b1.toNat < 0x80) := by omega
          have hn2 : b0.toNat - 0x80 + 128 * b1.toNat < 0x4000 := by omega
          have hm0 : (b0.toNat - 0x80 + 128 * b1.toNat) % 128 + 128 = b0.toNat := by omega
          have hd1 : (b0.toNat - 0x80 + 128 * b1.toNat) / 128 = b1.toNat := by omega
          rw [LeanGuard.encCompact, ite_eq_right hn1, ite_eq_left hn2, hm0, hd1, UInt8.ofNat_toNat, UInt8.ofNat_toNat]
          rfl
        · simp [h1] at h
          cases r1 with
          | nil => cases h
          | cons b2 r2 =>
            dsimp only at h
            split at h
            · cases h
            · rename_i hb2ok
              cases h
              have hb0lo : 0x80 ≤ b0.toNat := by
                have : ¬ (b0.toNat < 0x80) := h0
                omega
              have hb0hi : b0.toNat < 256 := b0.toNat_lt
              have hb1lo : 0x80 ≤ b1.toNat := by
                have : ¬ (b1.toNat < 0x80) := h1
                omega
              have hb1hi : b1.toNat < 256 := b1.toNat_lt
              have hb2ne : b2 ≠ 0 := fun hz => hb2ok (Or.inl hz)
              have hb2le : ¬ (b2 > 3) := fun hgt => hb2ok (Or.inr hgt)
              have hb2lo : 1 ≤ b2.toNat := by
                have : b2.toNat ≠ 0 := fun hz => hb2ne (by rw [← UInt8.ofNat_toNat (x := b2), hz]; rfl)
                omega
              have hb2hi : b2.toNat ≤ 3 := by
                have : ¬ (b2.toNat > 3) := hb2le
                omega
              have hn1 : ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat < 0x80) := by omega
              have hn2 : ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat < 0x4000) := by omega
              have hm0 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) % 128 + 128 = b0.toNat := by omega
              have hm1 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 128 % 128 + 128 = b1.toNat := by omega
              have hd2 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 16384 = b2.toNat := by omega
              rw [LeanGuard.encCompact, ite_eq_right hn1, ite_eq_right hn2, hm0, hm1, hd2,
                UInt8.ofNat_toNat, UInt8.ofNat_toNat, UInt8.ofNat_toNat]
              rfl

private theorem b034_readKeys_eq_some :
    ∀ (n : Nat) (bs r : LeanGuard.Bytes) (ks : List LeanGuard.Pubkey),
      LeanGuard.readKeys n bs = some (ks, r) →
      ks.length = n ∧ bs = ks.flatten ++ r
  | 0, bs, r, ks, h => by
    simp [LeanGuard.readKeys] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | n + 1, bs, r, ks, h => by
    unfold LeanGuard.readKeys at h
    cases ht : LeanGuard.takeN 32 bs with
    | none => simp [ht] at h
    | some p =>
      rcases p with ⟨k, r1⟩
      simp [ht] at h
      cases hk : LeanGuard.readKeys n r1 with
      | none => simp [hk] at h
      | some q =>
        rcases q with ⟨ks', r2⟩
        simp [hk] at h
        rcases h with ⟨rfl, rfl⟩
        rcases b034_takeN_eq_some ht with ⟨_, hbs⟩
        rcases b034_readKeys_eq_some n r1 r2 ks' hk with ⟨hlen, hr1⟩
        refine ⟨by simp [hlen], ?_⟩
        rw [hbs, hr1]
        simp [List.append_assoc]

private def b034_encIx (ix : LeanGuard.CIx) : LeanGuard.Bytes :=
  UInt8.ofNat ix.progIdx ::
    (LeanGuard.encCompact ix.accts.length ++
      ix.accts.map UInt8.ofNat ++
      LeanGuard.encCompact ix.data.length ++
      ix.data)

private theorem b034_map_ofNat_toNat (as : LeanGuard.Bytes) :
    as.map (UInt8.ofNat ∘ UInt8.toNat) = as := by
  induction as with
  | nil => rfl
  | cons a t ih => simp [Function.comp, UInt8.ofNat_toNat, ih]

private theorem b034_readIx_eq_some {bs r : LeanGuard.Bytes} {ix : LeanGuard.CIx}
    (h : LeanGuard.readIx bs = some (ix, r)) :
    bs = b034_encIx ix ++ r := by
  unfold LeanGuard.readIx at h
  cases h1 : LeanGuard.readLE 1 bs with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨p, r1⟩
    simp [h1] at h
    cases h2 : LeanGuard.decCompact r1 with
    | none => simp [h2] at h
    | some p2 =>
      rcases p2 with ⟨na, r2⟩
      simp [h2] at h
      cases h3 : LeanGuard.takeN na r2 with
      | none => simp [h3] at h
      | some p3 =>
        rcases p3 with ⟨as, r3⟩
        simp [h3] at h
        cases h4 : LeanGuard.decCompact r3 with
        | none => simp [h4] at h
        | some p4 =>
          rcases p4 with ⟨nd, r4⟩
          simp [h4] at h
          cases h5 : LeanGuard.takeN nd r4 with
          | none => simp [h5] at h
          | some p5 =>
            rcases p5 with ⟨d, r5⟩
            simp [h5] at h
            rcases h with ⟨rfl, rfl⟩
            have e1 := b034_readLE1_eq_some h1
            have e2 := b034_decCompact_eq_some h2
            rcases b034_takeN_eq_some h3 with ⟨hna, e3⟩
            have e4 := b034_decCompact_eq_some h4
            rcases b034_takeN_eq_some h5 with ⟨hnd, e5⟩
            rw [e1, e2, e3, e4, e5]
            simp [b034_encIx, hna, hnd, b034_map_ofNat_toNat, List.append_assoc]

private theorem b034_readIxs_eq_some :
    ∀ (n : Nat) (bs r : LeanGuard.Bytes) (ixs : List LeanGuard.CIx),
      LeanGuard.readIxs n bs = some (ixs, r) →
      ixs.length = n ∧ bs = (ixs.map b034_encIx).flatten ++ r
  | 0, bs, r, ixs, h => by
    simp [LeanGuard.readIxs] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | n + 1, bs, r, ixs, h => by
    unfold LeanGuard.readIxs at h
    cases h1 : LeanGuard.readIx bs with
    | none => simp [h1] at h
    | some p =>
      rcases p with ⟨ix, r1⟩
      simp [h1] at h
      cases h2 : LeanGuard.readIxs n r1 with
      | none => simp [h2] at h
      | some q =>
        rcases q with ⟨ixs', r2⟩
        simp [h2] at h
        rcases h with ⟨rfl, rfl⟩
        have e1 := b034_readIx_eq_some h1
        rcases b034_readIxs_eq_some n r1 r2 ixs' h2 with ⟨hlen, e2⟩
        refine ⟨by simp [hlen], ?_⟩
        rw [e1, e2]
        simp [List.append_assoc]

private def b034_encBody (hdr : LeanGuard.Header) (keys : List LeanGuard.Pubkey)
    (bh : LeanGuard.Bytes) (ixs : List LeanGuard.CIx) : LeanGuard.Bytes :=
  UInt8.ofNat hdr.numSig ::
    UInt8.ofNat hdr.numROSigned ::
    UInt8.ofNat hdr.numROUnsigned ::
    (LeanGuard.encCompact keys.length ++
      keys.flatten ++
      bh ++
      LeanGuard.encCompact ixs.length ++
      (ixs.map b034_encIx).flatten)

private theorem b034_decodeBody_eq_some {bs r : LeanGuard.Bytes}
    {hdr : LeanGuard.Header} {keys : List LeanGuard.Pubkey}
    {bh : LeanGuard.Bytes} {ixs : List LeanGuard.CIx}
    (h : LeanGuard.decodeBody bs = some (hdr, keys, bh, ixs, r)) :
    bs = b034_encBody hdr keys bh ixs ++ r := by
  unfold LeanGuard.decodeBody at h
  cases h1 : LeanGuard.readLE 1 bs with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨s, r1⟩
    simp [h1] at h
    cases h2 : LeanGuard.readLE 1 r1 with
    | none => simp [h2] at h
    | some p2 =>
      rcases p2 with ⟨ros, r2⟩
      simp [h2] at h
      cases h3 : LeanGuard.readLE 1 r2 with
      | none => simp [h3] at h
      | some p3 =>
        rcases p3 with ⟨rou, r3⟩
        simp [h3] at h
        cases h4 : LeanGuard.decCompact r3 with
        | none => simp [h4] at h
        | some p4 =>
          rcases p4 with ⟨nk, r4⟩
          simp [h4] at h
          cases h5 : LeanGuard.readKeys nk r4 with
          | none => simp [h5] at h
          | some p5 =>
            rcases p5 with ⟨ks, r5⟩
            simp [h5] at h
            cases h6 : LeanGuard.takeN 32 r5 with
            | none => simp [h6] at h
            | some p6 =>
              rcases p6 with ⟨bh', r6⟩
              simp [h6] at h
              cases h7 : LeanGuard.decCompact r6 with
              | none => simp [h7] at h
              | some p7 =>
                rcases p7 with ⟨ni, r7⟩
                simp [h7] at h
                cases h8 : LeanGuard.readIxs ni r7 with
                | none => simp [h8] at h
                | some p8 =>
                  rcases p8 with ⟨ixs', r8⟩
                  simp [h8] at h
                  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
                  have e1 := b034_readLE1_eq_some h1
                  have e2 := b034_readLE1_eq_some h2
                  have e3 := b034_readLE1_eq_some h3
                  have e4 := b034_decCompact_eq_some h4
                  rcases b034_readKeys_eq_some nk r4 r5 ks h5 with ⟨hnk, e5⟩
                  rcases b034_takeN_eq_some h6 with ⟨_, e6⟩
                  have e7 := b034_decCompact_eq_some h7
                  rcases b034_readIxs_eq_some ni r7 r8 ixs' h8 with ⟨hni, e8⟩
                  rw [e1, e2, e3, e4, e5, e6, e7, e8]
                  simp [b034_encBody, hnk, hni, List.append_assoc]

private theorem b034_lookupsTail_eq_ok {r : LeanGuard.Bytes}
    (h : LeanGuard.lookupsTail r = .ok ()) :
    r = LeanGuard.encCompact 0 := by
  unfold LeanGuard.lookupsTail at h
  cases hc : LeanGuard.decCompact r with
  | none => simp [hc] at h
  | some p =>
    rcases p with ⟨n, rest⟩
    cases n with
    | zero =>
      cases rest with
      | nil =>
        have e := b034_decCompact_eq_some hc
        simpa using e
      | cons _ _ => simp [hc] at h
    | succ _ => simp [hc] at h

private def b034_encMsg (m : LeanGuard.Msg) : LeanGuard.Bytes :=
  if m.versioned then
    0x80 :: (b034_encBody m.header m.keys m.blockhash m.ixs ++ LeanGuard.encCompact 0)
  else
    b034_encBody m.header m.keys m.blockhash m.ixs

private theorem b034_decodeMessage_eq_ok {b : LeanGuard.Bytes} {m : LeanGuard.Msg}
    (h : LeanGuard.decodeMessage b = .ok m) :
    b = b034_encMsg m := by
  unfold LeanGuard.decodeMessage at h
  cases b with
  | nil => simp [bind, Except.bind] at h
  | cons b0 r0 =>
    dsimp only at h
    by_cases h0 : b0 < 0x80
    · simp [h0, LeanGuard.need, bind, pure, Except.bind, Except.pure] at h
      cases hb : LeanGuard.decodeBody (b0 :: r0) with
      | none => simp [hb] at h
      | some p =>
        rcases p with ⟨hdr, keys, bh, ixs, rest⟩
        simp [hb] at h
        by_cases hr : rest = []
        · subst hr
          simp at h
          subst h
          have e := b034_decodeBody_eq_some hb
          simpa [b034_encMsg] using e
        · simp [hr] at h
    · by_cases h1 : b0 = 0x80
      · subst h1
        simp [h0, LeanGuard.need, bind, pure, Except.bind, Except.pure] at h
        cases hb : LeanGuard.decodeBody r0 with
        | none => simp [hb] at h
        | some p =>
          rcases p with ⟨hdr, keys, bh, ixs, rest⟩
          simp [hb] at h
          cases ht : LeanGuard.lookupsTail rest with
          | error _ => simp [ht] at h
          | ok u =>
            cases u
            simp [ht] at h
            subst h
            have e := b034_decodeBody_eq_some hb
            have et := b034_lookupsTail_eq_ok ht
            rw [e, et]
            simp [b034_encMsg]
      · simp [h0, h1, bind, Except.bind] at h

private theorem b034_decodeTx_eq_ok {b : LeanGuard.Bytes} {m : LeanGuard.Msg}
    (h : LeanGuard.decodeTx b = .ok m) :
    ∃ sigs : LeanGuard.Bytes,
      sigs.length = 64 * m.header.numSig ∧
      b = LeanGuard.encCompact m.header.numSig ++ sigs ++ b034_encMsg m := by
  unfold LeanGuard.decodeTx at h
  cases h1 : LeanGuard.decCompact b with
  | none => simp [h1, LeanGuard.need, bind, Except.bind] at h
  | some p1 =>
    rcases p1 with ⟨ns, r1⟩
    simp [h1, LeanGuard.need, bind, pure, Except.bind, Except.pure] at h
    cases h2 : LeanGuard.takeN (64 * ns) r1 with
    | none => simp [h2] at h
    | some p2 =>
      rcases p2 with ⟨sigs, r2⟩
      simp [h2] at h
      cases h3 : LeanGuard.decodeMessage r2 with
      | error _ => simp [h3] at h
      | ok m' =>
        simp [h3] at h
        by_cases hns : ns = m'.header.numSig
        · simp [hns] at h
          subst h
          subst hns
          have e1 := b034_decCompact_eq_some h1
          rcases b034_takeN_eq_some h2 with ⟨hsigs, e2⟩
          have e3 := b034_decodeMessage_eq_ok h3
          refine ⟨sigs, hsigs, ?_⟩
          rw [e1, e2, e3, List.append_assoc]
        · simp [hns] at h

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  rcases b034_decodeTx_eq_ok h with ⟨sigs, hsigs, hb⟩
  rcases b034_decodeTx_eq_ok h' with ⟨sigs', hsigs', hb'⟩
  exact ⟨sigs, sigs', b034_encMsg m, hsigs, hsigs', hb, hb'⟩
