import LeanGuard

namespace B034
open LeanGuard

theorem decCompact_canonical {b : Bytes} {n : Nat} {r : Bytes}
    (h : decCompact b = some (n, r)) : b = encCompact n ++ r := by
  cases b with
  | nil => simp [decCompact] at h
  | cons b0 r0 =>
    have hb0lt : b0.toNat < 256 := by have := UInt8.toNat_lt b0; simpa using this
    by_cases hb0 : b0 < 0x80
    · simp [decCompact, hb0] at h
      obtain ⟨rfl, rfl⟩ := h
      have hlt : b0.toNat < 0x80 := by
        have := UInt8.lt_iff_toNat_lt.mp hb0; simpa using this
      have henc : encCompact b0.toNat = [b0] := by
        unfold encCompact; rw [ite_eq_left hlt]; simp
      rw [henc]; rfl
    · have e0 : 128 ≤ b0.toNat := by
        by_cases hc : 128 ≤ b0.toNat
        · exact hc
        · exfalso; apply hb0
          apply UInt8.lt_iff_toNat_lt.mpr
          show b0.toNat < (0x80 : UInt8).toNat
          simp; omega
      cases r0 with
      | nil => simp [decCompact, hb0] at h
      | cons b1 r1 =>
        have hb1lt : b1.toNat < 256 := by have := UInt8.toNat_lt b1; simpa using this
        by_cases hb1 : b1 < 0x80
        · have e1lt : b1.toNat < 128 := by
            have := UInt8.lt_iff_toNat_lt.mp hb1; simpa using this
          by_cases hb1z : b1 = 0
          · simp [decCompact, hb0, hb1, hb1z] at h
          · simp [decCompact, hb0, hb1, hb1z] at h
            obtain ⟨rfl, rfl⟩ := h
            have e1 : 1 ≤ b1.toNat := by
              cases h' : b1.toNat with
              | zero =>
                exfalso; apply hb1z
                have hh : b1.toNat = (0 : UInt8).toNat := by simp [h']
                exact UInt8.toNat_inj.mp hh
              | succ k => omega
            have hn1 : ¬ (b0.toNat - 0x80 + 128 * b1.toNat < 0x80) := by omega
            have hn2 : b0.toNat - 0x80 + 128 * b1.toNat < 0x4000 := by omega
            have hmod : (b0.toNat - 0x80 + 128 * b1.toNat) % 128 + 128 = b0.toNat := by omega
            have hdiv : (b0.toNat - 0x80 + 128 * b1.toNat) / 128 = b1.toNat := by omega
            have henc : encCompact (b0.toNat - 0x80 + 128 * b1.toNat) = [b0, b1] := by
              unfold encCompact; rw [ite_eq_right hn1, ite_eq_left hn2, hmod, hdiv]; simp
            rw [henc]; rfl
        · have e1 : 128 ≤ b1.toNat := by
            by_cases hc : 128 ≤ b1.toNat
            · exact hc
            · exfalso; apply hb1
              apply UInt8.lt_iff_toNat_lt.mpr
              show b1.toNat < (0x80 : UInt8).toNat
              simp; omega
          cases r1 with
          | nil => simp [decCompact, hb0, hb1] at h
          | cons b2 r2 =>
            have hb2lt : b2.toNat < 256 := by have := UInt8.toNat_lt b2; simpa using this
            by_cases hb2 : b2 = 0 ∨ b2 > 3
            · simp [decCompact, hb0, hb1, hb2] at h
            · simp [decCompact, hb0, hb1, hb2] at h
              obtain ⟨rfl, rfl⟩ := h
              have hb2ne : b2 ≠ 0 := fun hh => hb2 (Or.inl hh)
              have hb2le : b2 ≤ 3 := by
                by_cases hle : b2 ≤ 3
                · exact hle
                · exfalso; apply hb2; right
                  have hgt : 3 < b2.toNat := by
                    by_cases hg : 3 < b2.toNat
                    · exact hg
                    · exfalso; apply hle
                      apply UInt8.le_iff_toNat_le.mpr
                      show b2.toNat ≤ (3 : UInt8).toNat; simp; omega
                  apply UInt8.lt_iff_toNat_lt.mpr
                  show (3 : UInt8).toNat < b2.toNat; simpa using hgt
              have e2 : 1 ≤ b2.toNat ∧ b2.toNat ≤ 3 := by
                constructor
                · cases h' : b2.toNat with
                  | zero =>
                    exfalso; apply hb2ne
                    have hh : b2.toNat = (0 : UInt8).toNat := by simp [h']
                    exact UInt8.toNat_inj.mp hh
                  | succ k => omega
                · have := UInt8.le_iff_toNat_le.mp hb2le; simpa using this
              have hn1 : ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat < 0x80) := by omega
              have hn2 : ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat < 0x4000) := by omega
              have hmod : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) % 128 + 128 = b0.toNat := by omega
              have hdiv : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 128 % 128 + 128 = b1.toNat := by omega
              have hdiv2 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 16384 = b2.toNat := by omega
              have henc : encCompact (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) = [b0, b1, b2] := by
                unfold encCompact; rw [ite_eq_right hn1, ite_eq_right hn2, hmod, hdiv, hdiv2]; simp
              rw [henc]; rfl

theorem takeN_spec {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    bs = k ++ r ∧ k.length = w := by
  simp only [takeN] at h
  split at h
  · rename_i hw
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    constructor
    · exact (List.take_append_drop w bs).symm
    · simp [List.length_take, hw]
  · simp at h

theorem readLE1_spec {bs r : Bytes} {n : Nat} (h : readLE 1 bs = some (n, r)) :
    bs = [UInt8.ofNat n] ++ r := by
  unfold readLE at h
  cases ht : takeN 1 bs with
  | none => simp [ht] at h
  | some kr =>
    obtain ⟨k, r'⟩ := kr
    simp [ht] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hbs, hklen⟩ := takeN_spec ht
    cases k with
    | nil => simp at hklen
    | cons x xs =>
      simp at hklen
      subst hklen
      simp [decLE] at hbs ⊢
      exact hbs


def encIx (ix : CIx) : Bytes :=
  [UInt8.ofNat ix.progIdx] ++ encCompact ix.accts.length ++
    ix.accts.map UInt8.ofNat ++ encCompact ix.data.length ++ ix.data

def encBody (m : Msg) : Bytes :=
  [UInt8.ofNat m.header.numSig, UInt8.ofNat m.header.numROSigned,
    UInt8.ofNat m.header.numROUnsigned] ++
  encCompact m.keys.length ++ m.keys.flatten ++ m.blockhash ++
  encCompact m.ixs.length ++ (m.ixs.map encIx).flatten

def encMsg (m : Msg) : Bytes :=
  (if m.versioned then [0x80] else []) ++ encBody m ++
    (if m.versioned then [0] else [])

theorem readKeys_spec : ∀ (n : Nat) {r rest : Bytes} {ks : List Pubkey},
    readKeys n r = some (ks, rest) → r = ks.flatten ++ rest ∧ ks.length = n
  | 0, r, rest, ks, h => by
      simp [readKeys] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
  | n + 1, r, rest, ks, h => by
      cases ht : takeN 32 r with
      | none => simp [readKeys, ht] at h
      | some kr =>
        obtain ⟨k, r'⟩ := kr
        cases hr : readKeys n r' with
        | none => simp [readKeys, ht, hr] at h
        | some ksr =>
          obtain ⟨ks', rest'⟩ := ksr
          simp [readKeys, ht, hr] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hr', hlen⟩ := readKeys_spec n hr
          obtain ⟨hr'', -⟩ := takeN_spec ht
          constructor
          · rw [hr'', hr']; simp [List.append_assoc]
          · simp [hlen]

theorem readIx_spec {r rest : Bytes} {ix : CIx} (h : readIx r = some (ix, rest)) :
    r = encIx ix ++ rest := by
  cases h1 : readLE 1 r with
  | none => simp [readIx, h1] at h
  | some pr =>
    obtain ⟨p, r1⟩ := pr
    cases h2 : decCompact r1 with
    | none => simp [readIx, h1, h2] at h
    | some nar =>
      obtain ⟨na, r2⟩ := nar
      cases h3 : takeN na r2 with
      | none => simp [readIx, h1, h2, h3] at h
      | some asr =>
        obtain ⟨as, r3⟩ := asr
        cases h4 : decCompact r3 with
        | none => simp [readIx, h1, h2, h3, h4] at h
        | some ndr =>
          obtain ⟨nd, r4⟩ := ndr
          cases h5 : takeN nd r4 with
          | none => simp [readIx, h1, h2, h3, h4, h5] at h
          | some dr =>
            obtain ⟨d, r5⟩ := dr
            simp [readIx, h1, h2, h3, h4, h5] at h
            obtain ⟨rfl, rfl⟩ := h
            have e1 := readLE1_spec h1
            have e2 := decCompact_canonical h2
            obtain ⟨e3, h3len⟩ := takeN_spec h3
            have e4 := decCompact_canonical h4
            obtain ⟨e5, h5len⟩ := takeN_spec h5
            have haccts : (as.map UInt8.toNat).map UInt8.ofNat = as := by
              rw [List.map_map]
              simp [Function.comp_def]
            have hlen1 : (as.map UInt8.toNat).length = na := by simp [h3len]
            simp only [encIx]
            rw [hlen1, h5len, haccts]
            rw [e1, e2, e3, e4, e5]
            simp [List.append_assoc]

theorem readIxs_spec : ∀ (n : Nat) {r rest : Bytes} {ixs : List CIx},
    readIxs n r = some (ixs, rest) →
      r = (ixs.map encIx).flatten ++ rest ∧ ixs.length = n
  | 0, r, rest, ixs, h => by
      simp [readIxs] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
  | n + 1, r, rest, ixs, h => by
      cases ht : readIx r with
      | none => simp [readIxs, ht] at h
      | some ixr =>
        obtain ⟨ix, r'⟩ := ixr
        cases hr : readIxs n r' with
        | none => simp [readIxs, ht, hr] at h
        | some ixsr =>
          obtain ⟨ixs', rest'⟩ := ixsr
          simp [readIxs, ht, hr] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hr', hlen⟩ := readIxs_spec n hr
          have hr'' := readIx_spec ht
          constructor
          · rw [hr'', hr']; simp [List.append_assoc]
          · simp [hlen]

theorem decodeBody_spec {r rest : Bytes} {hdr : Header} {keys : List Pubkey}
    {bh : Bytes} {ixs : List CIx}
    (h : decodeBody r = some (hdr, keys, bh, ixs, rest)) :
    r = [UInt8.ofNat hdr.numSig, UInt8.ofNat hdr.numROSigned,
          UInt8.ofNat hdr.numROUnsigned] ++
        encCompact keys.length ++ keys.flatten ++ bh ++
        encCompact ixs.length ++ (ixs.map encIx).flatten ++ rest := by
  cases h1 : readLE 1 r with
  | none => simp [decodeBody, h1] at h
  | some sr =>
    obtain ⟨s, r1⟩ := sr
    cases h2 : readLE 1 r1 with
    | none => simp [decodeBody, h1, h2] at h
    | some rosr =>
      obtain ⟨ros, r2⟩ := rosr
      cases h3 : readLE 1 r2 with
      | none => simp [decodeBody, h1, h2, h3] at h
      | some rour =>
        obtain ⟨rou, r3⟩ := rour
        cases h4 : decCompact r3 with
        | none => simp [decodeBody, h1, h2, h3, h4] at h
        | some nkr =>
          obtain ⟨nk, r4⟩ := nkr
          cases h5 : readKeys nk r4 with
          | none => simp [decodeBody, h1, h2, h3, h4, h5] at h
          | some ksr =>
            obtain ⟨ks, r5⟩ := ksr
            cases h6 : takeN 32 r5 with
            | none => simp [decodeBody, h1, h2, h3, h4, h5, h6] at h
            | some bhr =>
              obtain ⟨bh', r6⟩ := bhr
              cases h7 : decCompact r6 with
              | none => simp [decodeBody, h1, h2, h3, h4, h5, h6, h7] at h
              | some nir =>
                obtain ⟨ni, r7⟩ := nir
                cases h8 : readIxs ni r7 with
                | none => simp [decodeBody, h1, h2, h3, h4, h5, h6, h7, h8] at h
                | some ixsr =>
                  obtain ⟨ixs', r8⟩ := ixsr
                  simp [decodeBody, h1, h2, h3, h4, h5, h6, h7, h8] at h
                  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
                  have e1 := readLE1_spec h1
                  have e2 := readLE1_spec h2
                  have e3 := readLE1_spec h3
                  have e4 := decCompact_canonical h4
                  obtain ⟨e5, h5len⟩ := readKeys_spec nk h5
                  obtain ⟨e6, -⟩ := takeN_spec h6
                  have e7 := decCompact_canonical h7
                  obtain ⟨e8, h8len⟩ := readIxs_spec ni h8
                  rw [e1, e2, e3, e4, e5, e6, e7, e8, ← h5len, ← h8len]
                  simp [List.append_assoc]

theorem lookupsTail_spec {r : Bytes} (h : lookupsTail r = .ok ()) : r = [0] := by
  cases hdec : decCompact r with
  | none => simp [lookupsTail, hdec] at h
  | some kr =>
    obtain ⟨k, rest⟩ := kr
    cases k with
    | zero =>
      cases rest with
      | nil =>
        have := decCompact_canonical hdec
        simpa [encCompact] using this
      | cons x xs => simp [lookupsTail, hdec] at h
    | succ k => simp [lookupsTail, hdec] at h

theorem decodeMessage_spec {b : Bytes} {m : Msg} (h : decodeMessage b = .ok m) :
    b = encMsg m := by
  cases b with
  | nil => simp [decodeMessage, bind, Except.bind, pure, Except.pure] at h
  | cons b0 r0 =>
    by_cases hb0 : b0 < 0x80
    · cases hbody : decodeBody (b0 :: r0) with
      | none => simp [decodeMessage, bind, Except.bind, pure, Except.pure, hb0, need, hbody] at h
      | some t =>
        obtain ⟨hdr, keys, bh, ixs, rest⟩ := t
        by_cases hr : rest = []
        · simp [decodeMessage, bind, Except.bind, pure, Except.pure, hb0, need, hbody, hr] at h
          subst h
          have e := decodeBody_spec hbody
          rw [hr] at e
          simp only [encMsg, encBody]
          rw [e]
          simp [List.append_assoc]
        · simp [decodeMessage, bind, Except.bind, pure, Except.pure, hb0, need, hbody, hr] at h
    · by_cases hb0eq : b0 = 0x80
      · subst hb0eq
        cases hbody : decodeBody r0 with
        | none => simp [decodeMessage, bind, Except.bind, pure, Except.pure, hb0, need, hbody] at h
        | some t =>
          obtain ⟨hdr, keys, bh, ixs, rest⟩ := t
          cases htail : lookupsTail rest with
          | error e => simp [decodeMessage, bind, Except.bind, pure, Except.pure, hb0, need, hbody, htail] at h
          | ok u =>
            simp [decodeMessage, bind, Except.bind, pure, Except.pure, hb0, need, hbody, htail] at h
            subst h
            have e := decodeBody_spec hbody
            have er := lookupsTail_spec htail
            rw [er] at e
            simp only [encMsg, encBody]
            rw [e]
            simp [List.append_assoc]
      · simp [decodeMessage, bind, Except.bind, pure, Except.pure, hb0, hb0eq] at h

theorem decodeTx_spec {b : Bytes} {m : Msg} (h : decodeTx b = .ok m) :
    ∃ sigs : Bytes, sigs.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ encMsg m := by
  cases h1 : decCompact b with
  | none => simp [decodeTx, bind, Except.bind, pure, Except.pure, need, h1] at h
  | some nsr =>
    obtain ⟨ns, r1⟩ := nsr
    cases h2 : takeN (64 * ns) r1 with
    | none => simp [decodeTx, bind, Except.bind, pure, Except.pure, need, h1, h2] at h
    | some sr =>
      obtain ⟨sigs, r2⟩ := sr
      cases h3 : decodeMessage r2 with
      | error e => simp [decodeTx, bind, Except.bind, pure, Except.pure, need, h1, h2, h3] at h
      | ok m' =>
        by_cases hns : ns = m'.header.numSig
        · subst hns
          simp [decodeTx, bind, Except.bind, pure, Except.pure, need, h1, h2, h3] at h
          subst h
          refine ⟨sigs, ?_, ?_⟩
          · obtain ⟨-, hlen⟩ := takeN_spec h2
            exact hlen
          · have e1 := decCompact_canonical h1
            obtain ⟨e2, -⟩ := takeN_spec h2
            have e3 := decodeMessage_spec h3
            rw [e1, e2, e3]
            simp [List.append_assoc]
        · simp [decodeTx, bind, Except.bind, pure, Except.pure, need, h1, h2, h3, hns] at h

end B034

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  obtain ⟨sigs, hlen, hb⟩ := B034.decodeTx_spec h
  obtain ⟨sigs', hlen', hb'⟩ := B034.decodeTx_spec h'
  exact ⟨sigs, sigs', B034.encMsg m, hlen, hlen', hb, hb'⟩
