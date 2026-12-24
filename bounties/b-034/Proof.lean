import LeanGuard

open LeanGuard in
private theorem decCompact_unique {bs : Bytes} {n : Nat} {r : Bytes}
    (h : decCompact bs = some (n, r)) : bs = encCompact n ++ r := by
  cases bs with
  | nil => simp [decCompact] at h
  | cons b0 r0 =>
    unfold decCompact at h
    by_cases h0 : b0 < 0x80
    · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hn, hr⟩ := h
      subst hr
      have hlt : n < 0x80 := by
        rw [← hn]
        exact UInt8.lt_iff_toNat_lt.mp h0
      simp only [encCompact, hlt, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq,
        and_true]
      rw [← hn, UInt8.ofNat_toNat]
    · simp only [h0, ↓reduceIte] at h
      cases r0 with
      | nil => simp at h
      | cons b1 r1 =>
        by_cases h1 : b1 < 0x80
        · simp only [h1, ↓reduceIte] at h
          by_cases hz1 : b1 = 0
          · simp [hz1] at h
          · simp only [hz1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨hn, hr⟩ := h
            subst hr
            have hb0ge : 128 ≤ b0.toNat := by
              have : ¬ b0.toNat < 128 := fun hc => h0 (UInt8.lt_iff_toNat_lt.mpr hc)
              omega
            have hb0lt : b0.toNat < 256 := b0.toNat_lt
            have hb1ge : 1 ≤ b1.toNat := by
              have : b1.toNat ≠ 0 := fun hc => hz1 (UInt8.toNat_inj.mp hc)
              omega
            have hb1lt : b1.toNat < 128 := UInt8.lt_iff_toNat_lt.mp h1
            have hn1 : ¬ n < 0x80 := by omega
            have hn2 : n < 0x4000 := by omega
            simp only [encCompact, hn1, ↓reduceIte, hn2, List.cons_append, List.nil_append,
              List.cons.injEq, and_true]
            have hmod : n % 128 + 128 = b0.toNat := by omega
            have hdiv : n / 128 = b1.toNat := by omega
            constructor
            · rw [hmod, UInt8.ofNat_toNat]
            · rw [hdiv, UInt8.ofNat_toNat]
        · simp only [h1, ↓reduceIte] at h
          cases r1 with
          | nil => simp at h
          | cons b2 r2 =>
            by_cases hz2 : b2 = 0 ∨ b2 > 3
            · simp [hz2] at h
            · simp only [hz2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨hn, hr⟩ := h
              subst hr
              have hb0ge : 128 ≤ b0.toNat := by
                have : ¬ b0.toNat < 128 := fun hc => h0 (UInt8.lt_iff_toNat_lt.mpr hc)
                omega
              have hb0lt : b0.toNat < 256 := b0.toNat_lt
              have hb1ge : 128 ≤ b1.toNat := by
                have : ¬ b1.toNat < 128 := fun hc => h1 (UInt8.lt_iff_toNat_lt.mpr hc)
                omega
              have hb1lt : b1.toNat < 256 := b1.toNat_lt
              have hb2ge : 1 ≤ b2.toNat := by
                have : b2 ≠ 0 := fun hc => hz2 (Or.inl hc)
                have : b2.toNat ≠ 0 := fun hc => this (UInt8.toNat_inj.mp hc)
                omega
              have hb2le : b2.toNat ≤ 3 := by
                have : ¬ b2 > 3 := fun hc => hz2 (Or.inr hc)
                exact Nat.not_lt.mp (fun hc => this (UInt8.lt_iff_toNat_lt.mpr hc))
              have hn1 : ¬ n < 0x80 := by omega
              have hn2 : ¬ n < 0x4000 := by omega
              simp only [encCompact, hn1, ↓reduceIte, hn2, List.cons_append, List.nil_append,
                List.cons.injEq, and_true]
              have hm0 : n % 128 + 128 = b0.toNat := by omega
              have hm1 : n / 128 % 128 + 128 = b1.toNat := by omega
              have hm2 : n / 16384 = b2.toNat := by omega
              refine ⟨?_, ?_, ?_⟩
              · rw [hm0, UInt8.ofNat_toNat]
              · rw [hm1, UInt8.ofNat_toNat]
              · rw [hm2, UInt8.ofNat_toNat]

open LeanGuard in
private theorem takeN_unique {w : Nat} {bs k r : Bytes}
    (h : takeN w bs = some (k, r)) : k.length = w ∧ bs = k ++ r := by
  unfold takeN at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.length_take_of_le ‹_›, (List.take_append_drop w bs).symm⟩
  · contradiction

open LeanGuard in
private theorem readLE_1_unique {bs : Bytes} {n : Nat} {r : Bytes}
    (h : readLE 1 bs = some (n, r)) : bs = [UInt8.ofNat n] ++ r := by
  unfold readLE at h
  cases ht : takeN 1 bs with
  | none => simp [ht] at h
  | some kr =>
    simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨k, rest⟩ := kr
    obtain ⟨hn, rfl⟩ := h
    have ⟨hlen, hbs⟩ := takeN_unique ht
    cases k with
    | nil => simp at hlen
    | cons b t =>
      cases t with
      | nil =>
        simp only [decLE, Nat.mul_zero, Nat.add_zero] at hn
        rw [hbs, ← hn, UInt8.ofNat_toNat]
      | cons _ _ => simp at hlen

open LeanGuard in
private theorem readKeys_prefix : ∀ {nk : Nat} {bs : Bytes} {ks : List Pubkey} {r : Bytes},
    readKeys nk bs = some (ks, r) → bs = ks.flatten ++ r
  | 0, bs, ks, r, h => by
    simp only [readKeys, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | nk + 1, bs, ks, r, h => by
    unfold readKeys at h
    cases ht : takeN 32 bs with
    | none => simp [ht, Bind.bind, Option.bind] at h
    | some kr =>
      simp only [ht, Bind.bind, Option.bind] at h
      cases hrk : readKeys nk kr.2 with
      | none => simp [hrk] at h
      | some ksr =>
        simp only [hrk, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ⟨_, hbs⟩ := takeN_unique ht
        have hrest := readKeys_prefix hrk
        rw [hbs, hrest, List.flatten_cons, List.append_assoc]

open LeanGuard in
private def encIx (ix : CIx) : Bytes :=
  [UInt8.ofNat ix.progIdx] ++ encCompact ix.accts.length ++
    ix.accts.map UInt8.ofNat ++ encCompact ix.data.length ++ ix.data

open LeanGuard in
private theorem readIx_prefix {bs : Bytes} {ix : CIx} {r : Bytes}
    (h : readIx bs = some (ix, r)) : bs = encIx ix ++ r := by
  unfold readIx at h
  cases hp : readLE 1 bs with
  | none => simp [hp, Bind.bind, Option.bind] at h
  | some p1 =>
    simp only [hp, Bind.bind, Option.bind] at h
    cases hna : decCompact p1.2 with
    | none => simp [hna] at h
    | some p2 =>
      simp only [hna] at h
      cases has : takeN p2.1 p2.2 with
      | none => simp [has] at h
      | some p3 =>
        simp only [has] at h
        cases hnd : decCompact p3.2 with
        | none => simp [hnd] at h
        | some p4 =>
          simp only [hnd] at h
          cases hd : takeN p4.1 p4.2 with
          | none => simp [hd] at h
          | some p5 =>
            simp only [hd, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hbs := readLE_1_unique hp
            have hp1 := decCompact_unique hna
            have ⟨hlenA, hp2⟩ := takeN_unique has
            have hp3 := decCompact_unique hnd
            have ⟨hlenD, hp4⟩ := takeN_unique hd
            have hmap : p3.1.map (fun b => UInt8.ofNat b.toNat) = p3.1 := by
              induction p3.1 with
              | nil => rfl
              | cons b t ih => simp [UInt8.ofNat_toNat]
            simp only [encIx, List.length_map, hlenA, hlenD, List.map_map, Function.comp_def, hmap,
              List.append_assoc]
            rw [hbs, hp1, hp2, hp3, hp4]

open LeanGuard in
private def encIxs : List CIx → Bytes
  | [] => []
  | ix :: ixs => encIx ix ++ encIxs ixs

open LeanGuard in
private theorem readIxs_prefix : ∀ {ni : Nat} {bs : Bytes} {ixs : List CIx} {r : Bytes},
    readIxs ni bs = some (ixs, r) → bs = encIxs ixs ++ r
  | 0, bs, ixs, r, h => by
    simp only [readIxs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | ni + 1, bs, ixs, r, h => by
    unfold readIxs at h
    cases hix : readIx bs with
    | none => simp [hix, Bind.bind, Option.bind] at h
    | some p1 =>
      simp only [hix, Bind.bind, Option.bind] at h
      cases hixs : readIxs ni p1.2 with
      | none => simp [hixs] at h
      | some p2 =>
        simp only [hixs, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hbs := readIx_prefix hix
        have hrest := readIxs_prefix hixs
        rw [hbs, hrest, encIxs, List.append_assoc]

open LeanGuard in
private def encBody (hdr : Header) (keys : List Pubkey) (bh : Bytes) (ixs : List CIx) : Bytes :=
  [UInt8.ofNat hdr.numSig, UInt8.ofNat hdr.numROSigned, UInt8.ofNat hdr.numROUnsigned] ++
    encCompact keys.length ++ keys.flatten ++ bh ++ encCompact ixs.length ++ encIxs ixs

open LeanGuard in
private theorem decodeBody_prefix {bs : Bytes} {hdr : Header} {keys : List Pubkey}
    {bh : Bytes} {ixs : List CIx} {r : Bytes}
    (h : decodeBody bs = some (hdr, keys, bh, ixs, r)) :
    bs = encBody hdr keys bh ixs ++ r := by
  unfold decodeBody at h
  cases hs : readLE 1 bs with
  | none => simp [hs, Bind.bind, Option.bind] at h
  | some p1 =>
    simp only [hs, Bind.bind, Option.bind] at h
    cases hros : readLE 1 p1.2 with
    | none => simp [hros] at h
    | some p2 =>
      simp only [hros] at h
      cases hrou : readLE 1 p2.2 with
      | none => simp [hrou] at h
      | some p3 =>
        simp only [hrou] at h
        cases hnk : decCompact p3.2 with
        | none => simp [hnk] at h
        | some p4 =>
          simp only [hnk] at h
          cases hk : readKeys p4.1 p4.2 with
          | none => simp [hk] at h
          | some p5 =>
            simp only [hk] at h
            cases hbh : takeN 32 p5.2 with
            | none => simp [hbh] at h
            | some p6 =>
              simp only [hbh] at h
              cases hni : decCompact p6.2 with
              | none => simp [hni] at h
              | some p7 =>
                simp only [hni] at h
                cases hixs : readIxs p7.1 p7.2 with
                | none => simp [hixs] at h
                | some p8 =>
                  simp only [hixs, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
                  have hbs := readLE_1_unique hs
                  have hp1 := readLE_1_unique hros
                  have hp2 := readLE_1_unique hrou
                  have hp3 := decCompact_unique hnk
                  have hp4 := readKeys_prefix hk
                  have ⟨_, hp5⟩ := takeN_unique hbh
                  have hp6 := decCompact_unique hni
                  have hp7 := readIxs_prefix hixs
                  have hlenK : p5.1.length = p4.1 := by
                    clear hbh hni hixs
                    have go : ∀ (n : Nat) (bs : Bytes) (ks : List Pubkey) (r : Bytes),
                        readKeys n bs = some (ks, r) → ks.length = n := by
                      intro n
                      induction n with
                      | zero =>
                        intro bs ks r hk0
                        simp only [readKeys, Option.some.injEq, Prod.mk.injEq] at hk0
                        rw [← hk0.1]; rfl
                      | succ n ih =>
                        intro bs ks r hk0
                        unfold readKeys at hk0
                        cases ht : takeN 32 bs with
                        | none => simp [ht, Bind.bind, Option.bind] at hk0
                        | some q =>
                          simp only [ht, Bind.bind, Option.bind] at hk0
                          cases hq : readKeys n q.2 with
                          | none => simp [hq] at hk0
                          | some q2 =>
                            simp only [hq, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hk0
                            rw [← hk0.1, List.length_cons, ih q.2 q2.1 q2.2 hq]
                    exact go p4.1 p4.2 p5.1 p5.2 hk
                  have hlenI : p8.1.length = p7.1 := by
                    clear hbh
                    have go : ∀ (n : Nat) (bs : Bytes) (is : List CIx) (r : Bytes),
                        readIxs n bs = some (is, r) → is.length = n := by
                      intro n
                      induction n with
                      | zero =>
                        intro bs is r hi0
                        simp only [readIxs, Option.some.injEq, Prod.mk.injEq] at hi0
                        rw [← hi0.1]; rfl
                      | succ n ih =>
                        intro bs is r hi0
                        unfold readIxs at hi0
                        cases ht : readIx bs with
                        | none => simp [ht, Bind.bind, Option.bind] at hi0
                        | some q =>
                          simp only [ht, Bind.bind, Option.bind] at hi0
                          cases hq : readIxs n q.2 with
                          | none => simp [hq] at hi0
                          | some q2 =>
                            simp only [hq, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hi0
                            rw [← hi0.1, List.length_cons, ih q.2 q2.1 q2.2 hq]
                    exact go p7.1 p7.2 p8.1 p8.2 hixs
                  rw [hbs, hp1, hp2, hp3, hp4, hp5, hp6, hp7, encBody, hlenK, hlenI]
                  simp only [List.cons_append, List.nil_append, List.append_assoc]

open LeanGuard in
private theorem decodeMessage_unique {b : Bytes} {m : Msg}
    (h : decodeMessage b = .ok m) :
    b = if m.versioned then 0x80 :: encBody m.header m.keys m.blockhash m.ixs ++ [0]
        else encBody m.header m.keys m.blockhash m.ixs := by
  unfold decodeMessage at h
  cases b with
  | nil => simp [Bind.bind, Except.bind] at h
  | cons b0 r0 =>
    dsimp only [Bind.bind, Except.bind] at h
    by_cases hlt : b0 < 0x80
    · simp only [hlt, ↓reduceIte, Pure.pure, Except.pure] at h
      cases hdb : decodeBody (b0 :: r0) with
      | none => simp [hdb, need] at h
      | some res =>
        simp only [hdb, need] at h
        obtain ⟨hdr, keys, bh, ixs, rest⟩ := res
        by_cases hr : rest = []
        · subst hr
          simp at h
          rw [← h]
          exact (decodeBody_prefix hdb).trans (List.append_nil _)
        · simp [hr] at h
    · by_cases heq : b0 = 0x80
      · simp only [↓reduceIte, heq, Pure.pure, Except.pure] at h
        cases hdb : decodeBody r0 with
        | none => simp [hdb, need] at h
        | some res =>
          simp only [hdb, need] at h
          obtain ⟨hdr, keys, bh, ixs, rest⟩ := res
          cases hltail : lookupsTail rest with
          | error e => simp [hltail] at h
          | ok u =>
            have h128 : ¬ ((128 : UInt8) < 128) := by decide
            simp only [h128, ↓reduceIte, hltail, Except.ok.injEq] at h
            rw [← h]
            have hrest : rest = [0] := by
              unfold lookupsTail at hltail
              cases hdc : decCompact rest with
              | none => simp [hdc] at hltail
              | some nr =>
                rcases nr with ⟨n, r2⟩
                cases n with
                | zero =>
                  cases r2 with
                  | nil =>
                    have := decCompact_unique hdc
                    simpa [encCompact] using this
                  | cons _ _ => simp [hdc] at hltail
                | succ _ => simp [hdc] at hltail
            simp only [↓reduceIte]
            rw [heq, decodeBody_prefix hdb, hrest]
            rfl
      · simp [hlt, heq] at h

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  have extract : ∀ {x : Bytes}, decodeTx x = .ok m →
      ∃ sigs body : Bytes,
        sigs.length = 64 * m.header.numSig ∧
        x = encCompact m.header.numSig ++ sigs ++ body ∧
        decodeMessage body = .ok m := by
    intro x hx
    unfold decodeTx at hx
    cases hdc : decCompact x with
    | none => simp [hdc, need, Bind.bind, Except.bind] at hx
    | some p1 =>
      simp only [hdc, need, Bind.bind, Except.bind] at hx
      cases htk : takeN (64 * p1.1) p1.2 with
      | none => simp [htk] at hx
      | some p2 =>
        simp only [htk] at hx
        cases hdm : decodeMessage p2.2 with
        | error e => simp [hdm] at hx
        | ok m0 =>
          simp only [hdm] at hx
          by_cases hne : p1.1 = m0.header.numSig
          · simp only [hne, ne_eq, not_true_eq_false, ↓reduceIte, Pure.pure, Except.pure,
              Except.ok.injEq] at hx
            subst hx
            have hx1 := decCompact_unique hdc
            have ⟨hlen, hx2⟩ := takeN_unique htk
            refine ⟨p2.1, p2.2, ?_, ?_, hdm⟩
            · rw [hlen, hne]
            · rw [hx1, hx2, hne, List.append_assoc]
          · simp [hne] at hx
  obtain ⟨sigs, body, hlen, hb, hdm⟩ := extract h
  obtain ⟨sigs', body', hlen', hb', hdm'⟩ := extract h'
  have hbody : body = body' := (decodeMessage_unique hdm).trans (decodeMessage_unique hdm').symm
  subst hbody
  exact ⟨sigs, sigs', body, hlen, hlen', hb, hb'⟩
