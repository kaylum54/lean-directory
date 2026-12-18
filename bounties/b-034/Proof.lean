
import LeanGuard

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  have takeN_spec : ∀ {w : Nat} {bs k r : Bytes}, takeN w bs = some (k, r) →
      k.length = w ∧ bs = k ++ r := by
    intro w bs k r hk
    by_cases hw : w ≤ bs.length
    · simp [takeN, hw] at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact ⟨by simp [Nat.min_eq_left hw], (List.take_append_drop w bs).symm⟩
    · simp [takeN, hw] at hk
  have decCompact_spec : ∀ {bs : Bytes} {n : Nat} {r : Bytes},
      decCompact bs = some (n, r) → bs = encCompact n ++ r := by
    intro bs n r hk
    cases bs with
    | nil => simp [decCompact] at hk
    | cons b0 r0 =>
      by_cases h0 : b0 < 0x80
      · simp [decCompact, h0] at hk
        obtain ⟨rfl, rfl⟩ := hk
        have hb : b0.toNat < 128 := h0
        simp [encCompact, hb]
      · cases r0 with
        | nil => simp [decCompact, h0] at hk
        | cons b1 r1 =>
          by_cases h1 : b1 < 0x80
          · by_cases hb1 : b1 = 0
            · simp [decCompact, h0, hb1] at hk
            · simp [decCompact, h0, h1, hb1] at hk
              obtain ⟨rfl, rfl⟩ := hk
              have hb0 : 128 ≤ b0.toNat := by
                have h2 : ¬ b0.toNat < 128 := h0; omega
              have hb0lt : b0.toNat < 256 := b0.toNat_lt
              have hb1lt : b1.toNat < 128 := h1
              have hb1pos : 0 < b1.toNat := by
                rcases Nat.eq_zero_or_pos b1.toNat with hc | hc
                · exfalso; apply hb1; apply UInt8.toNat_inj.mp; simp [hc]
                · exact hc
              have hn1 : ¬ (b0.toNat - 0x80 + 128 * b1.toNat < 0x80) := by omega
              have hn2 : b0.toNat - 0x80 + 128 * b1.toNat < 0x4000 := by omega
              simp only [encCompact, ite_eq_right hn1, ite_eq_left hn2,
                List.cons_append, List.nil_append]
              congr 1
              · apply UInt8.toNat_inj.mp; simp; omega
              congr 1
              · apply UInt8.toNat_inj.mp; simp; omega
          · cases r1 with
            | nil => simp [decCompact, h0, h1] at hk
            | cons b2 r2 =>
              by_cases hb2 : b2 = 0 ∨ b2 > 3
              · simp [decCompact, h0, h1, hb2] at hk
              · simp [decCompact, h0, h1, hb2] at hk
                obtain ⟨rfl, rfl⟩ := hk
                have hb2ne : b2 ≠ 0 := fun hc => hb2 (Or.inl hc)
                have hb2le : ¬ b2 > 3 := fun hc => hb2 (Or.inr hc)
                have hb0 : 128 ≤ b0.toNat := by
                  have h2 : ¬ b0.toNat < 128 := h0; omega
                have hb0lt : b0.toNat < 256 := b0.toNat_lt
                have hb1 : 128 ≤ b1.toNat := by
                  have h2 : ¬ b1.toNat < 128 := h1; omega
                have hb1lt : b1.toNat < 256 := b1.toNat_lt
                have hb2pos : 0 < b2.toNat := by
                  rcases Nat.eq_zero_or_pos b2.toNat with hc | hc
                  · exfalso; apply hb2ne; apply UInt8.toNat_inj.mp; simp [hc]
                  · exact hc
                have hb2lt : b2.toNat ≤ 3 := by
                  have h2 : ¬ 3 < b2.toNat := hb2le; omega
                have hn1 : ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80)
                    + 16384 * b2.toNat < 0x80) := by omega
                have hn2 : ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80)
                    + 16384 * b2.toNat < 0x4000) := by omega
                simp only [encCompact, ite_eq_right hn1, ite_eq_right hn2,
                  List.cons_append, List.nil_append]
                congr 1
                · apply UInt8.toNat_inj.mp; simp; omega
                congr 1
                · apply UInt8.toNat_inj.mp; simp; omega
                congr 1
                · apply UInt8.toNat_inj.mp; simp; omega
  have readLE1_spec : ∀ {bs : Bytes} {n : Nat} {r : Bytes},
      readLE 1 bs = some (n, r) → bs = [UInt8.ofNat n] ++ r := by
    intro bs n r hk
    unfold readLE at hk
    cases ht : takeN 1 bs with
    | none => simp [ht] at hk
    | some p =>
      obtain ⟨k, r'⟩ := p
      simp [ht] at hk
      obtain ⟨rfl, rfl⟩ := hk
      have hkk := takeN_spec ht
      cases k with
      | nil => simp at hkk
      | cons byte k' =>
        cases k' with
        | nil => rw [hkk.2]; simp [decLE]
        | cons _ _ => simp at hkk
  have readKeys_spec : ∀ {nk : Nat} {bs : Bytes} {keys : List Pubkey} {r : Bytes},
      readKeys nk bs = some (keys, r) →
      keys.length = nk ∧ bs = keys.flatMap id ++ r := by
    intro nk
    induction nk with
    | zero =>
      intro bs keys r hk
      simp [readKeys] at hk
      obtain ⟨rfl, rfl⟩ := hk
      simp
    | succ nk ih =>
      intro bs keys r hk
      cases ht : takeN 32 bs with
      | none => simp [readKeys, ht] at hk
      | some p =>
        obtain ⟨k, r1⟩ := p
        cases hkk : readKeys nk r1 with
        | none => simp [readKeys, ht, hkk] at hk
        | some p2 =>
          obtain ⟨ks, r2⟩ := p2
          simp [readKeys, ht, hkk] at hk
          obtain ⟨rfl, rfl⟩ := hk
          obtain ⟨hlen, hr1⟩ := ih hkk
          obtain ⟨-, hbs⟩ := takeN_spec ht
          refine ⟨by simp [hlen], ?_⟩
          rw [hbs, hr1]
          simp [List.append_assoc]
  have readIx_spec : ∀ {bs : Bytes} {ix : CIx} {r : Bytes},
      readIx bs = some (ix, r) →
      bs = [UInt8.ofNat ix.progIdx] ++ encCompact ix.accts.length ++
        ix.accts.map UInt8.ofNat ++ encCompact ix.data.length ++ ix.data ++ r := by
    intro bs ix r hk
    cases h1 : readLE 1 bs with
    | none => simp [readIx, h1] at hk
    | some p1 =>
      obtain ⟨p, r1⟩ := p1
      cases h2 : decCompact r1 with
      | none => simp [readIx, h1, h2] at hk
      | some p2 =>
        obtain ⟨na, r2⟩ := p2
        cases h3 : takeN na r2 with
        | none => simp [readIx, h1, h2, h3] at hk
        | some p3 =>
          obtain ⟨as, r3⟩ := p3
          cases h4 : decCompact r3 with
          | none => simp [readIx, h1, h2, h3, h4] at hk
          | some p4 =>
            obtain ⟨nd, r4⟩ := p4
            cases h5 : takeN nd r4 with
            | none => simp [readIx, h1, h2, h3, h4, h5] at hk
            | some p5 =>
              obtain ⟨d, r5⟩ := p5
              simp [readIx, h1, h2, h3, h4, h5] at hk
              obtain ⟨rfl, rfl⟩ := hk
              have e1 := readLE1_spec h1
              have e2 := decCompact_spec h2
              obtain ⟨haslen, e3⟩ := takeN_spec h3
              have e4 := decCompact_spec h4
              obtain ⟨hdlen, e5⟩ := takeN_spec h5
              have hmap : (as.map UInt8.toNat).map UInt8.ofNat = as := by
                simp [List.map_map, Function.comp_def]
              rw [e1, e2, e3, e4, e5]
              simp [← haslen, ← hdlen, hmap, List.append_assoc]
  have readIxs_spec : ∀ {ni : Nat} {bs : Bytes} {ixs : List CIx} {r : Bytes},
      readIxs ni bs = some (ixs, r) →
      ixs.length = ni ∧ bs = ixs.flatMap (fun ix => [UInt8.ofNat ix.progIdx] ++ encCompact ix.accts.length ++ ix.accts.map UInt8.ofNat ++ encCompact ix.data.length ++ ix.data) ++ r := by
    intro ni
    induction ni with
    | zero =>
      intro bs ixs r hk
      simp [readIxs] at hk
      obtain ⟨rfl, rfl⟩ := hk
      simp
    | succ ni ih =>
      intro bs ixs r hk
      cases h1 : readIx bs with
      | none => simp [readIxs, h1] at hk
      | some p1 =>
        obtain ⟨ix, r1⟩ := p1
        cases h2 : readIxs ni r1 with
        | none => simp [readIxs, h1, h2] at hk
        | some p2 =>
          obtain ⟨ixs', r2⟩ := p2
          simp [readIxs, h1, h2] at hk
          obtain ⟨rfl, rfl⟩ := hk
          obtain ⟨hlen, hr1⟩ := ih h2
          have hbs := readIx_spec h1
          refine ⟨by simp [hlen], ?_⟩
          rw [hbs, hr1]
          simp [List.append_assoc]
  have decodeBody_spec : ∀ {bs : Bytes} {header : Header} {keys : List Pubkey}
        {bh : Bytes} {ixs : List CIx} {r : Bytes},
      decodeBody bs = some (header, keys, bh, ixs, r) →
      bs = [UInt8.ofNat header.numSig, UInt8.ofNat header.numROSigned,
          UInt8.ofNat header.numROUnsigned] ++ encCompact keys.length ++
        keys.flatMap id ++ bh ++ encCompact ixs.length ++
        ixs.flatMap (fun ix => [UInt8.ofNat ix.progIdx] ++ encCompact ix.accts.length ++ ix.accts.map UInt8.ofNat ++ encCompact ix.data.length ++ ix.data) ++ r := by
    intro bs header keys bh ixs r hk
    cases h1 : readLE 1 bs with
    | none => simp [decodeBody, h1] at hk
    | some p1 =>
      obtain ⟨s, r1⟩ := p1
      cases h2 : readLE 1 r1 with
      | none => simp [decodeBody, h1, h2] at hk
      | some p2 =>
        obtain ⟨ros, r2⟩ := p2
        cases h3 : readLE 1 r2 with
        | none => simp [decodeBody, h1, h2, h3] at hk
        | some p3 =>
          obtain ⟨rou, r3⟩ := p3
          cases h4 : decCompact r3 with
          | none => simp [decodeBody, h1, h2, h3, h4] at hk
          | some p4 =>
            obtain ⟨nk, r4⟩ := p4
            cases h5 : readKeys nk r4 with
            | none => simp [decodeBody, h1, h2, h3, h4, h5] at hk
            | some p5 =>
              obtain ⟨keys', r5⟩ := p5
              cases h6 : takeN 32 r5 with
              | none => simp [decodeBody, h1, h2, h3, h4, h5, h6] at hk
              | some p6 =>
                obtain ⟨bh', r6⟩ := p6
                cases h7 : decCompact r6 with
                | none => simp [decodeBody, h1, h2, h3, h4, h5, h6, h7] at hk
                | some p7 =>
                  obtain ⟨ni, r7⟩ := p7
                  cases h8 : readIxs ni r7 with
                  | none =>
                    simp [decodeBody, h1, h2, h3, h4, h5, h6, h7, h8] at hk
                  | some p8 =>
                    obtain ⟨ixs', r8⟩ := p8
                    simp [decodeBody, h1, h2, h3, h4, h5, h6, h7, h8] at hk
                    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hk
                    have e1 := readLE1_spec h1
                    have e2 := readLE1_spec h2
                    have e3 := readLE1_spec h3
                    have e4 := decCompact_spec h4
                    obtain ⟨hklen, e5⟩ := readKeys_spec h5
                    obtain ⟨-, e6⟩ := takeN_spec h6
                    have e7 := decCompact_spec h7
                    obtain ⟨hilen, e8⟩ := readIxs_spec h8
                    rw [e1, e2, e3, e4, e5, e6, e7, e8]
                    simp [← hklen, ← hilen, List.append_assoc]
  have decodeMessage_spec : ∀ {bs : Bytes} {mm : Msg},
      decodeMessage bs = .ok mm → bs = (if mm.versioned then 0x80 :: ([UInt8.ofNat mm.header.numSig, UInt8.ofNat mm.header.numROSigned, UInt8.ofNat mm.header.numROUnsigned] ++ encCompact mm.keys.length ++ mm.keys.flatMap id ++ mm.blockhash ++ encCompact mm.ixs.length ++ mm.ixs.flatMap (fun ix => [UInt8.ofNat ix.progIdx] ++ encCompact ix.accts.length ++ ix.accts.map UInt8.ofNat ++ encCompact ix.data.length ++ ix.data)) ++ [0] else ([UInt8.ofNat mm.header.numSig, UInt8.ofNat mm.header.numROSigned, UInt8.ofNat mm.header.numROUnsigned] ++ encCompact mm.keys.length ++ mm.keys.flatMap id ++ mm.blockhash ++ encCompact mm.ixs.length ++ mm.ixs.flatMap (fun ix => [UInt8.ofNat ix.progIdx] ++ encCompact ix.accts.length ++ ix.accts.map UInt8.ofNat ++ encCompact ix.data.length ++ ix.data))) := by
    intro bs mm hk
    cases bs with
    | nil => simp [decodeMessage, bind, Except.bind] at hk
    | cons b0 r0 =>
      by_cases h0 : b0 < 0x80
      · cases hd : decodeBody (b0 :: r0) with
        | none =>
          simp [decodeMessage, h0, hd, need, bind, Except.bind, pure, Except.pure] at hk
        | some p =>
          obtain ⟨header, keys, bh, ixs, rest⟩ := p
          simp [decodeMessage, h0, hd, need, bind, Except.bind, pure, Except.pure] at hk
          by_cases hr : rest = []
          · simp [hr] at hk
            obtain ⟨rfl⟩ := hk
            have e := decodeBody_spec hd
            rw [hr] at e
            simp [e]
          · simp [hr] at hk
      · by_cases hb0 : b0 = 0x80
        · subst hb0
          cases hd : decodeBody r0 with
          | none =>
            simp [decodeMessage, hd, need, bind, Except.bind, pure, Except.pure] at hk
          | some p =>
            obtain ⟨header, keys, bh, ixs, rest⟩ := p
            cases hl : decCompact rest with
            | none =>
              simp [decodeMessage, hd, need, lookupsTail, hl, bind,
                Except.bind, pure, Except.pure] at hk
            | some q =>
              obtain ⟨k, rest2⟩ := q
              cases k with
              | zero =>
                cases rest2 with
                | nil =>
                  simp [decodeMessage, hd, need, lookupsTail, hl, bind,
                    Except.bind, pure, Except.pure] at hk
                  obtain ⟨rfl⟩ := hk
                  have e := decodeBody_spec hd
                  have hrest : rest = [0] := by
                    have := decCompact_spec hl
                    simpa [encCompact] using this
                  rw [hrest] at e
                  simp [e, List.append_assoc]
                | cons x xs =>
                  simp [decodeMessage, hd, need, lookupsTail, hl, bind,
                    Except.bind, pure, Except.pure] at hk
              | succ k =>
                simp [decodeMessage, hd, need, lookupsTail, hl, bind,
                  Except.bind, pure, Except.pure] at hk
        · simp [decodeMessage, h0, hb0, bind, Except.bind] at hk
  have decodeTx_spec : ∀ {bs : Bytes} {mm : Msg},
      decodeTx bs = .ok mm →
      ∃ sigs, sigs.length = 64 * mm.header.numSig ∧
        bs = encCompact mm.header.numSig ++ sigs ++ (if mm.versioned then 0x80 :: ([UInt8.ofNat mm.header.numSig, UInt8.ofNat mm.header.numROSigned, UInt8.ofNat mm.header.numROUnsigned] ++ encCompact mm.keys.length ++ mm.keys.flatMap id ++ mm.blockhash ++ encCompact mm.ixs.length ++ mm.ixs.flatMap (fun ix => [UInt8.ofNat ix.progIdx] ++ encCompact ix.accts.length ++ ix.accts.map UInt8.ofNat ++ encCompact ix.data.length ++ ix.data)) ++ [0] else ([UInt8.ofNat mm.header.numSig, UInt8.ofNat mm.header.numROSigned, UInt8.ofNat mm.header.numROUnsigned] ++ encCompact mm.keys.length ++ mm.keys.flatMap id ++ mm.blockhash ++ encCompact mm.ixs.length ++ mm.ixs.flatMap (fun ix => [UInt8.ofNat ix.progIdx] ++ encCompact ix.accts.length ++ ix.accts.map UInt8.ofNat ++ encCompact ix.data.length ++ ix.data))) := by
    intro bs mm hk
    cases hd : decCompact bs with
    | none => simp [decodeTx, hd, need, bind, Except.bind] at hk
    | some p1 =>
      obtain ⟨ns, r1⟩ := p1
      cases ht : takeN (64 * ns) r1 with
      | none => simp [decodeTx, hd, ht, need, bind, Except.bind] at hk
      | some p2 =>
        obtain ⟨sigs, r2⟩ := p2
        cases hm : decodeMessage r2 with
        | error e =>
          simp [decodeTx, hd, ht, hm, need, bind, Except.bind] at hk
        | ok mm' =>
          simp [decodeTx, hd, ht, hm, need, bind, Except.bind, pure, Except.pure] at hk
          by_cases hns : ns = mm'.header.numSig
          · simp [hns] at hk
            obtain ⟨rfl⟩ := hk
            obtain ⟨hlen, e2⟩ := takeN_spec ht
            have e1 := decCompact_spec hd
            have e3 := decodeMessage_spec hm
            refine ⟨sigs, by rw [hlen, hns], ?_⟩
            rw [e1, e2, e3, hns]
            simp [List.append_assoc]
          · simp [hns] at hk
  obtain ⟨sigs, hlen, hb⟩ := decodeTx_spec h
  obtain ⟨sigs', hlen', hb'⟩ := decodeTx_spec h'
  exact ⟨sigs, sigs', (if m.versioned then 0x80 :: ([UInt8.ofNat m.header.numSig, UInt8.ofNat m.header.numROSigned, UInt8.ofNat m.header.numROUnsigned] ++ encCompact m.keys.length ++ m.keys.flatMap id ++ m.blockhash ++ encCompact m.ixs.length ++ m.ixs.flatMap (fun ix => [UInt8.ofNat ix.progIdx] ++ encCompact ix.accts.length ++ ix.accts.map UInt8.ofNat ++ encCompact ix.data.length ++ ix.data)) ++ [0] else ([UInt8.ofNat m.header.numSig, UInt8.ofNat m.header.numROSigned, UInt8.ofNat m.header.numROUnsigned] ++ encCompact m.keys.length ++ m.keys.flatMap id ++ m.blockhash ++ encCompact m.ixs.length ++ m.ixs.flatMap (fun ix => [UInt8.ofNat ix.progIdx] ++ encCompact ix.accts.length ++ ix.accts.map UInt8.ofNat ++ encCompact ix.data.length ++ ix.data))), hlen, hlen', hb, hb'⟩
