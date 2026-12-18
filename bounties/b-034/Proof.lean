import LeanGuard

namespace LeanGuardProof

open LeanGuard

private theorem uint8_eq_of_toNat {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  have hbv : a.toBitVec = b.toBitVec := BitVec.eq_of_toNat_eq h
  cases a; cases b; cases hbv; rfl

private theorem decCompact_eq (b : Bytes) (n : Nat) (r : Bytes)
    (h : decCompact b = some (n, r)) : b = encCompact n ++ r := by
  cases b with
  | nil => simp [decCompact] at h
  | cons b0 r0 =>
    simp only [decCompact] at h
    split at h
    · rename_i hb0
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨hn, hr⟩
      subst hn hr
      have hlt : b0.toNat < 0x80 := hb0
      have hb0' : UInt8.ofNat b0.toNat = b0 := uint8_eq_of_toNat (by simp)
      simp only [encCompact, hlt, ↓reduceIte, List.cons_append, List.nil_append, hb0']
    · rename_i hb0
      cases r0 with
      | nil => simp at h
      | cons b1 r1 =>
        simp only at h
        split at h
        · rename_i hb1
          split at h
          · simp at h
          · rename_i hb1nz
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨hn, hr⟩
            subst hn hr
            have h0ge : 0x80 ≤ b0.toNat := Nat.le_of_not_lt hb0
            have h0lt : b0.toNat < 256 := b0.toNat_lt
            have h1pos : 1 ≤ b1.toNat :=
              Nat.pos_of_ne_zero (fun hz => hb1nz (uint8_eq_of_toNat (by simp [hz])))
            have h1lt : b1.toNat < 0x80 := hb1
            have hn1 : ¬ (b0.toNat - 0x80 + 128 * b1.toNat < 0x80) := by omega
            have hn2 : b0.toNat - 0x80 + 128 * b1.toNat < 0x4000 := by omega
            have hb0' : UInt8.ofNat ((b0.toNat - 0x80 + 128 * b1.toNat) % 128 + 128) = b0 :=
              uint8_eq_of_toNat (by simp; omega)
            have hb1' : UInt8.ofNat ((b0.toNat - 0x80 + 128 * b1.toNat) / 128) = b1 :=
              uint8_eq_of_toNat (by simp; omega)
            simp only [encCompact, hn1, ↓reduceIte, hn2, List.cons_append, List.nil_append,
              hb0', hb1']
        · rename_i hb1
          cases r1 with
          | nil => simp at h
          | cons b2 r2 =>
            simp only at h
            split at h
            · simp at h
            · rename_i hb2
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨hn, hr⟩
              subst hn hr
              have h0ge : 0x80 ≤ b0.toNat := Nat.le_of_not_lt hb0
              have h0lt : b0.toNat < 256 := b0.toNat_lt
              have h1ge : 0x80 ≤ b1.toNat := Nat.le_of_not_lt hb1
              have h1lt : b1.toNat < 256 := b1.toNat_lt
              have hb2ne : b2 ≠ 0 := fun hz => hb2 (Or.inl hz)
              have hb2le : ¬ (b2 > 3) := fun hgt => hb2 (Or.inr hgt)
              have h2pos : 1 ≤ b2.toNat :=
                Nat.pos_of_ne_zero (fun hz => hb2ne (uint8_eq_of_toNat (by simp [hz])))
              have h2le : b2.toNat ≤ 3 := Nat.le_of_not_lt hb2le
              have hn1 : ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat < 0x80) := by omega
              have hn2 : ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat < 0x4000) := by omega
              have hb0' : UInt8.ofNat ((b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) % 128 + 128) = b0 :=
                uint8_eq_of_toNat (by simp; omega)
              have hb1' : UInt8.ofNat ((b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 128 % 128 + 128) = b1 :=
                uint8_eq_of_toNat (by simp; omega)
              have hb2' : UInt8.ofNat ((b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 16384) = b2 :=
                uint8_eq_of_toNat (by simp; omega)
              simp only [encCompact, hn1, ↓reduceIte, hn2, List.cons_append, List.nil_append,
                hb0', hb1', hb2']

private theorem takeN_eq (w : Nat) (bs k r : Bytes)
    (h : takeN w bs = some (k, r)) : k.length = w ∧ bs = k ++ r := by
  unfold takeN at h
  split at h
  · rename_i hle
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hk, hr⟩
    subst hk hr
    exact ⟨List.length_take_of_le hle, (List.take_append_drop w bs).symm⟩
  · simp at h

private theorem readLE1_inj (bs1 bs2 : Bytes) (n : Nat) (r : Bytes)
    (h1 : readLE 1 bs1 = some (n, r)) (h2 : readLE 1 bs2 = some (n, r)) : bs1 = bs2 := by
  unfold readLE Option.map at h1 h2
  cases hk1 : takeN 1 bs1 with
  | none => simp [hk1] at h1
  | some p1 =>
    cases hk2 : takeN 1 bs2 with
    | none => simp [hk2] at h2
    | some p2 =>
      rcases p1 with ⟨k1, r1⟩
      rcases p2 with ⟨k2, r2⟩
      simp only [hk1, hk2, Option.some.injEq, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨hd1, hr1⟩
      rcases h2 with ⟨hd2, hr2⟩
      subst hr1 hr2
      obtain ⟨hl1, hb1⟩ := takeN_eq 1 bs1 k1 r2 hk1
      obtain ⟨hl2, hb2⟩ := takeN_eq 1 bs2 k2 r2 hk2
      cases k1 with
      | nil => simp at hl1
      | cons a1 t1 =>
        cases t1 with
        | cons _ _ => simp at hl1
        | nil =>
          cases k2 with
          | nil => simp at hl2
          | cons a2 t2 =>
            cases t2 with
            | cons _ _ => simp at hl2
            | nil =>
              simp only [decLE, Nat.mul_zero, Nat.add_zero] at hd1 hd2
              have ha : a1 = a2 := uint8_eq_of_toNat (hd1.trans hd2.symm)
              rw [hb1, hb2, ha]

private theorem readKeys_inj : ∀ (n : Nat) (r1 r2 : Bytes) (ks : List Pubkey) (t : Bytes),
    readKeys n r1 = some (ks, t) → readKeys n r2 = some (ks, t) → r1 = r2
  | 0, r1, r2, ks, t, h1, h2 => by
    simp only [readKeys, Option.some.injEq, Prod.mk.injEq] at h1 h2
    rw [h1.2, h2.2]
  | n + 1, r1, r2, ks, t, h1, h2 => by
    unfold readKeys at h1 h2
    simp only [bind, Option.bind, pure] at h1 h2
    cases hk1 : takeN 32 r1 with
    | none => simp [hk1] at h1
    | some p1 =>
      cases hk2 : takeN 32 r2 with
      | none => simp [hk2] at h2
      | some p2 =>
        rcases p1 with ⟨k1, r1a⟩
        rcases p2 with ⟨k2, r2a⟩
        simp only [hk1, hk2] at h1 h2
        cases hks1 : readKeys n r1a with
        | none => simp [hks1] at h1
        | some q1 =>
          cases hks2 : readKeys n r2a with
          | none => simp [hks2] at h2
          | some q2 =>
            rcases q1 with ⟨ks1, t1⟩
            rcases q2 with ⟨ks2, t2⟩
            simp only [hks1, hks2, Option.some.injEq, Prod.mk.injEq] at h1 h2
            rcases h1 with ⟨hks_eq1, ht1⟩
            rcases h2 with ⟨hks_eq2, ht2⟩
            subst ht1 ht2
            rw [← hks_eq1] at hks_eq2
            simp only [List.cons.injEq] at hks_eq2
            rcases hks_eq2 with ⟨hk_eq, hks_tail⟩
            have hr_mid : r1a = r2a := readKeys_inj n r1a r2a ks1 t2 hks1 (hks_tail ▸ hks2)
            obtain ⟨_, hb1⟩ := takeN_eq 32 r1 k1 r1a hk1
            obtain ⟨_, hb2⟩ := takeN_eq 32 r2 k2 r2a hk2
            rw [hb1, hb2, hk_eq, hr_mid]

private theorem map_toNat_inj {l1 l2 : Bytes} (h : l1.map UInt8.toNat = l2.map UInt8.toNat) :
    l1 = l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp at h ⊢
  | cons a t1 ih =>
    cases l2 with
    | nil => simp at h
    | cons b t2 =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [uint8_eq_of_toNat h.1, ih h.2]

private theorem readIx_inj (r1 r2 : Bytes) (ix : CIx) (t : Bytes)
    (h1 : readIx r1 = some (ix, t)) (h2 : readIx r2 = some (ix, t)) : r1 = r2 := by
  unfold readIx at h1 h2
  simp only [bind, Option.bind, pure] at h1 h2
  cases hp1 : readLE 1 r1 with
  | none => simp [hp1] at h1
  | some p1 =>
    cases hp2 : readLE 1 r2 with
    | none => simp [hp2] at h2
    | some p2 =>
      rcases p1 with ⟨prog1, r1a⟩
      rcases p2 with ⟨prog2, r2a⟩
      simp only [hp1, hp2] at h1 h2
      cases hna1 : decCompact r1a with
      | none => simp [hna1] at h1
      | some q1 =>
        cases hna2 : decCompact r2a with
        | none => simp [hna2] at h2
        | some q2 =>
          rcases q1 with ⟨na1, r1b⟩
          rcases q2 with ⟨na2, r2b⟩
          simp only [hna1, hna2] at h1 h2
          cases has1 : takeN na1 r1b with
          | none => simp [has1] at h1
          | some s1 =>
            cases has2 : takeN na2 r2b with
            | none => simp [has2] at h2
            | some s2 =>
              rcases s1 with ⟨as1, r1c⟩
              rcases s2 with ⟨as2, r2c⟩
              simp only [has1, has2] at h1 h2
              cases hnd1 : decCompact r1c with
              | none => simp [hnd1] at h1
              | some u1 =>
                cases hnd2 : decCompact r2c with
                | none => simp [hnd2] at h2
                | some u2 =>
                  rcases u1 with ⟨nd1, r1d⟩
                  rcases u2 with ⟨nd2, r2d⟩
                  simp only [hnd1, hnd2] at h1 h2
                  cases hd1 : takeN nd1 r1d with
                  | none => simp [hd1] at h1
                  | some v1 =>
                    cases hd2 : takeN nd2 r2d with
                    | none => simp [hd2] at h2
                    | some v2 =>
                      rcases v1 with ⟨d1, t1⟩
                      rcases v2 with ⟨d2, t2⟩
                      simp only [hd1, hd2, Option.some.injEq, Prod.mk.injEq] at h1 h2
                      rcases h1 with ⟨hix1, ht1⟩
                      rcases h2 with ⟨hix2, ht2⟩
                      subst ht1 ht2
                      rw [← hix1] at hix2
                      injection hix2 with hp_eq has_eq hd_eq
                      have hd_eq' : d1 = d2 := hd_eq.symm
                      obtain ⟨hl_d1, hb_d1⟩ := takeN_eq nd1 r1d d1 t2 hd1
                      obtain ⟨hl_d2, hb_d2⟩ := takeN_eq nd2 r2d d2 t2 hd2
                      have hnd_eq : nd1 = nd2 := by rw [← hl_d1, ← hl_d2, hd_eq']
                      have hrd_eq : r1d = r2d := by rw [hb_d1, hb_d2, hd_eq']
                      have hrc_eq : r1c = r2c := by
                        rw [decCompact_eq r1c nd1 r1d hnd1, decCompact_eq r2c nd2 r2d hnd2, hnd_eq, hrd_eq]
                      have has_eq' : as1 = as2 := map_toNat_inj has_eq.symm
                      obtain ⟨hl_a1, hb_a1⟩ := takeN_eq na1 r1b as1 r1c has1
                      obtain ⟨hl_a2, hb_a2⟩ := takeN_eq na2 r2b as2 r2c has2
                      have hna_eq : na1 = na2 := by rw [← hl_a1, ← hl_a2, has_eq']
                      have hrb_eq : r1b = r2b := by rw [hb_a1, hb_a2, has_eq', hrc_eq]
                      have hra_eq : r1a = r2a := by
                        rw [decCompact_eq r1a na1 r1b hna1, decCompact_eq r2a na2 r2b hna2, hna_eq, hrb_eq]
                      exact readLE1_inj r1 r2 prog1 r1a hp1 (by rw [← hp_eq, hra_eq]; exact hp2)

private theorem readIxs_inj : ∀ (n : Nat) (r1 r2 : Bytes) (ixs : List CIx) (t : Bytes),
    readIxs n r1 = some (ixs, t) → readIxs n r2 = some (ixs, t) → r1 = r2
  | 0, r1, r2, ixs, t, h1, h2 => by
    simp only [readIxs, Option.some.injEq, Prod.mk.injEq] at h1 h2
    rw [h1.2, h2.2]
  | n + 1, r1, r2, ixs, t, h1, h2 => by
    unfold readIxs at h1 h2
    simp only [bind, Option.bind, pure] at h1 h2
    cases hix1 : readIx r1 with
    | none => simp [hix1] at h1
    | some p1 =>
      cases hix2 : readIx r2 with
      | none => simp [hix2] at h2
      | some p2 =>
        rcases p1 with ⟨ix1, r1a⟩
        rcases p2 with ⟨ix2, r2a⟩
        simp only [hix1, hix2] at h1 h2
        cases hixs1 : readIxs n r1a with
        | none => simp [hixs1] at h1
        | some q1 =>
          cases hixs2 : readIxs n r2a with
          | none => simp [hixs2] at h2
          | some q2 =>
            rcases q1 with ⟨ixs1, t1⟩
            rcases q2 with ⟨ixs2, t2⟩
            simp only [hixs1, hixs2, Option.some.injEq, Prod.mk.injEq] at h1 h2
            rcases h1 with ⟨h_eq1, ht1⟩
            rcases h2 with ⟨h_eq2, ht2⟩
            subst ht1 ht2
            rw [← h_eq1] at h_eq2
            simp only [List.cons.injEq] at h_eq2
            rcases h_eq2 with ⟨hix_eq, hixs_tail⟩
            have hr_mid : r1a = r2a := readIxs_inj n r1a r2a ixs1 t2 hixs1 (hixs_tail ▸ hixs2)
            exact readIx_inj r1 r2 ix1 r1a hix1 (by rw [← hix_eq, hr_mid]; exact hix2)

private theorem readIxs_length : ∀ (n : Nat) (r : Bytes) (ixs : List CIx) (t : Bytes),
    readIxs n r = some (ixs, t) → ixs.length = n
  | 0, _, ixs, _, h => by
    simp only [readIxs, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.1]
  | n + 1, r, ixs, t, h => by
    unfold readIxs at h
    simp only [bind, Option.bind, pure] at h
    cases hx : readIx r with
    | none => simp [hx] at h
    | some p =>
      rcases p with ⟨ix, ra⟩
      simp only [hx] at h
      cases hxs : readIxs n ra with
      | none => simp [hxs] at h
      | some q =>
        rcases q with ⟨ixs', t'⟩
        simp only [hxs, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.length_cons, readIxs_length n ra ixs' t' hxs]

private theorem readKeys_length : ∀ (n : Nat) (r : Bytes) (ks : List Pubkey) (t : Bytes),
    readKeys n r = some (ks, t) → ks.length = n
  | 0, _, ks, _, h => by
    simp only [readKeys, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.1]
  | n + 1, r, ks, t, h => by
    unfold readKeys at h
    simp only [bind, Option.bind, pure] at h
    cases hk : takeN 32 r with
    | none => simp [hk] at h
    | some p =>
      rcases p with ⟨k, ra⟩
      simp only [hk] at h
      cases hks : readKeys n ra with
      | none => simp [hks] at h
      | some q =>
        rcases q with ⟨ks', t'⟩
        simp only [hks, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.length_cons, readKeys_length n ra ks' t' hks]

private theorem decodeBody_inj (r1 r2 : Bytes) (hdr : Header) (ks : List Pubkey) (bh : Bytes)
    (ixs : List CIx) (t : Bytes)
    (h1 : decodeBody r1 = some (hdr, ks, bh, ixs, t))
    (h2 : decodeBody r2 = some (hdr, ks, bh, ixs, t)) : r1 = r2 := by
  unfold decodeBody at h1 h2
  simp only [bind, Option.bind, pure] at h1 h2
  cases hs1 : readLE 1 r1 with
  | none => simp [hs1] at h1
  | some p1 =>
    cases hs2 : readLE 1 r2 with
    | none => simp [hs2] at h2
    | some p2 =>
      rcases p1 with ⟨s1, r1a⟩; rcases p2 with ⟨s2, r2a⟩
      simp only [hs1, hs2] at h1 h2
      cases hros1 : readLE 1 r1a with
      | none => simp [hros1] at h1
      | some q1 =>
        cases hros2 : readLE 1 r2a with
        | none => simp [hros2] at h2
        | some q2 =>
          rcases q1 with ⟨ros1, r1b⟩; rcases q2 with ⟨ros2, r2b⟩
          simp only [hros1, hros2] at h1 h2
          cases hrou1 : readLE 1 r1b with
          | none => simp [hrou1] at h1
          | some u1 =>
            cases hrou2 : readLE 1 r2b with
            | none => simp [hrou2] at h2
            | some u2 =>
              rcases u1 with ⟨rou1, r1c⟩; rcases u2 with ⟨rou2, r2c⟩
              simp only [hrou1, hrou2] at h1 h2
              cases hnk1 : decCompact r1c with
              | none => simp [hnk1] at h1
              | some v1 =>
                cases hnk2 : decCompact r2c with
                | none => simp [hnk2] at h2
                | some v2 =>
                  rcases v1 with ⟨nk1, r1d⟩; rcases v2 with ⟨nk2, r2d⟩
                  simp only [hnk1, hnk2] at h1 h2
                  cases hks1 : readKeys nk1 r1d with
                  | none => simp [hks1] at h1
                  | some w1 =>
                    cases hks2 : readKeys nk2 r2d with
                    | none => simp [hks2] at h2
                    | some w2 =>
                      rcases w1 with ⟨ks1, r1e⟩; rcases w2 with ⟨ks2, r2e⟩
                      simp only [hks1, hks2] at h1 h2
                      cases hbh1 : takeN 32 r1e with
                      | none => simp [hbh1] at h1
                      | some x1 =>
                        cases hbh2 : takeN 32 r2e with
                        | none => simp [hbh2] at h2
                        | some x2 =>
                          rcases x1 with ⟨bh1, r1f⟩; rcases x2 with ⟨bh2, r2f⟩
                          simp only [hbh1, hbh2] at h1 h2
                          cases hni1 : decCompact r1f with
                          | none => simp [hni1] at h1
                          | some y1 =>
                            cases hni2 : decCompact r2f with
                            | none => simp [hni2] at h2
                            | some y2 =>
                              rcases y1 with ⟨ni1, r1g⟩; rcases y2 with ⟨ni2, r2g⟩
                              simp only [hni1, hni2] at h1 h2
                              cases hixs1 : readIxs ni1 r1g with
                              | none => simp [hixs1] at h1
                              | some z1 =>
                                cases hixs2 : readIxs ni2 r2g with
                                | none => simp [hixs2] at h2
                                | some z2 =>
                                  rcases z1 with ⟨ixs1, t1⟩; rcases z2 with ⟨ixs2, t2⟩
                                  simp only [hixs1, hixs2, Option.some.injEq, Prod.mk.injEq] at h1 h2
                                  rcases h1 with ⟨hhdr1, hks_eq1, hbh_eq1, hixs_eq1, ht1⟩
                                  rcases h2 with ⟨hhdr2, hks_eq2, hbh_eq2, hixs_eq2, ht2⟩
                                  subst ht1 ht2 hhdr1 hks_eq1 hbh_eq1 hixs_eq1
                                  injection hhdr2 with hs_eq hros_eq hrou_eq
                                  have hni_eq : ni1 = ni2 :=
                                    (readIxs_length ni1 r1g ixs1 t2 hixs1).symm.trans
                                      (hixs_eq2 ▸ readIxs_length ni2 r2g ixs2 t2 hixs2)
                                  have hrg_eq : r1g = r2g :=
                                    readIxs_inj ni1 r1g r2g ixs1 t2 hixs1
                                      (by rw [hni_eq, ← hixs_eq2]; exact hixs2)
                                  have hrf_eq : r1f = r2f := by
                                    rw [decCompact_eq r1f ni1 r1g hni1, decCompact_eq r2f ni2 r2g hni2, hni_eq, hrg_eq]
                                  obtain ⟨_, hbbh1⟩ := takeN_eq 32 r1e bh1 r1f hbh1
                                  obtain ⟨_, hbbh2⟩ := takeN_eq 32 r2e bh2 r2f hbh2
                                  have hre_eq : r1e = r2e := by rw [hbbh1, hbbh2, hbh_eq2, hrf_eq]
                                  have hnk_eq : nk1 = nk2 :=
                                    (readKeys_length nk1 r1d ks1 r1e hks1).symm.trans
                                      (hks_eq2 ▸ readKeys_length nk2 r2d ks2 r2e hks2)
                                  have hrd_eq : r1d = r2d :=
                                    readKeys_inj nk1 r1d r2d ks1 r1e hks1
                                      (by rw [hnk_eq, ← hks_eq2, hre_eq]; exact hks2)
                                  have hrc_eq : r1c = r2c := by
                                    rw [decCompact_eq r1c nk1 r1d hnk1, decCompact_eq r2c nk2 r2d hnk2, hnk_eq, hrd_eq]
                                  have hrb_eq : r1b = r2b :=
                                    readLE1_inj r1b r2b rou1 r1c hrou1 (by rw [← hrou_eq, hrc_eq]; exact hrou2)
                                  have hra_eq : r1a = r2a :=
                                    readLE1_inj r1a r2a ros1 r1b hros1 (by rw [← hros_eq, hrb_eq]; exact hros2)
                                  exact readLE1_inj r1 r2 s1 r1a hs1 (by rw [← hs_eq, hra_eq]; exact hs2)

private theorem lookupsTail_eq (r : Bytes) (h : lookupsTail r = .ok ()) : r = encCompact 0 ++ [] := by
  unfold lookupsTail at h
  cases hd : decCompact r with
  | none => simp [hd] at h
  | some p =>
    rcases p with ⟨n, rest⟩
    cases n with
    | succ _ => simp [hd] at h
    | zero =>
      cases rest with
      | cons _ _ => simp [hd] at h
      | nil => exact decCompact_eq r 0 [] hd

private theorem decodeMessage_inj (b1 b2 : Bytes) (m : Msg)
    (h1 : decodeMessage b1 = .ok m) (h2 : decodeMessage b2 = .ok m) : b1 = b2 := by
  simp only [decodeMessage, bind, Except.bind, pure, Except.pure] at h1 h2
  cases b1 with
  | nil => simp at h1
  | cons a1 rest1 =>
    cases b2 with
    | nil => simp at h2
    | cons a2 rest2 =>
      simp only at h1 h2
      split at h1 <;> split at h2
      · -- both < 0x80
        simp only [need] at h1 h2
        cases hdb1 : decodeBody (a1 :: rest1) with
        | none => simp [hdb1] at h1
        | some v1 =>
          cases hdb2 : decodeBody (a2 :: rest2) with
          | none => simp [hdb2] at h2
          | some v2 =>
            rcases v1 with ⟨hdr1, ks1, bh1, ixs1, t1⟩
            rcases v2 with ⟨hdr2, ks2, bh2, ixs2, t2⟩
            simp only [hdb1, hdb2, Bool.false_eq_true, ↓reduceIte] at h1 h2
            split at h1
            · simp at h1
            · split at h2
              · simp at h2
              · rename_i ht1 ht2
                have ht1' : t1 = [] := Classical.not_not.mp ht1
                have ht2' : t2 = [] := Classical.not_not.mp ht2
                simp only [Except.ok.injEq] at h1 h2
                rw [← h1] at h2
                injection h2 with _ hhdr hks hbh hixs
                subst ht1' ht2'
                exact decodeBody_inj (a1 :: rest1) (a2 :: rest2) hdr1 ks1 bh1 ixs1 [] hdb1
                  (by rw [← hhdr, ← hks, ← hbh, ← hixs]; exact hdb2)
      · -- a1 < 0x80, a2 >= 0x80
        split at h2
        · simp only [need] at h1 h2
          cases hdb1 : decodeBody (a1 :: rest1) with
          | none => simp [hdb1] at h1
          | some v1 =>
            cases hdb2 : decodeBody rest2 with
            | none => simp [hdb2] at h2
            | some v2 =>
              simp only [hdb1, hdb2, Bool.false_eq_true, ↓reduceIte] at h1 h2
              split at h1
              · simp at h1
              · cases hlt : lookupsTail v2.2.2.2.2 with
                | error => simp [hlt] at h2
                | ok =>
                  simp only [hlt, Except.ok.injEq] at h1 h2
                  rw [← h1] at h2
                  injection h2 with hv
                  simp at hv
        · simp at h2
      · -- a1 >= 0x80, a2 < 0x80
        split at h1
        · simp only [need] at h1 h2
          cases hdb1 : decodeBody rest1 with
          | none => simp [hdb1] at h1
          | some v1 =>
            cases hdb2 : decodeBody (a2 :: rest2) with
            | none => simp [hdb2] at h2
            | some v2 =>
              simp only [hdb1, hdb2, Bool.false_eq_true, ↓reduceIte] at h1 h2
              cases hlt : lookupsTail v1.2.2.2.2 with
              | error => simp [hlt] at h1
              | ok =>
                split at h2
                · simp at h2
                · simp only [hlt, Except.ok.injEq] at h1 h2
                  rw [← h1] at h2
                  injection h2 with hv
                  simp at hv
        · simp at h1
      · -- both >= 0x80
        split at h1 <;> split at h2
        · rename_i ha1 ha2
          simp only [need] at h1 h2
          cases hdb1 : decodeBody rest1 with
          | none => simp [hdb1] at h1
          | some v1 =>
            cases hdb2 : decodeBody rest2 with
            | none => simp [hdb2] at h2
            | some v2 =>
              rcases v1 with ⟨hdr1, ks1, bh1, ixs1, t1⟩
              rcases v2 with ⟨hdr2, ks2, bh2, ixs2, t2⟩
              simp only [hdb1, hdb2, ↓reduceIte] at h1 h2
              cases hlt1 : lookupsTail t1 with
              | error => simp [hlt1] at h1
              | ok =>
                cases hlt2 : lookupsTail t2 with
                | error => simp [hlt2] at h2
                | ok =>
                  simp only [hlt1, hlt2, Except.ok.injEq] at h1 h2
                  rw [← h1] at h2
                  injection h2 with _ hhdr hks hbh hixs
                  have ht1_eq := lookupsTail_eq t1 hlt1
                  have ht2_eq := lookupsTail_eq t2 hlt2
                  have hr_eq : rest1 = rest2 :=
                    decodeBody_inj rest1 rest2 hdr1 ks1 bh1 ixs1 (encCompact 0 ++ [])
                      (ht1_eq ▸ hdb1) (by rw [← hhdr, ← hks, ← hbh, ← hixs, ← ht2_eq]; exact hdb2)
                  rw [ha1, ha2, hr_eq]
        · simp at h2
        · simp at h1
        · simp at h1

end LeanGuardProof

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  simp only [decodeTx, bind, Except.bind, pure, Except.pure, need] at h h'
  cases hdc1 : decCompact b with
  | none => simp [hdc1] at h
  | some p1 =>
    rcases p1 with ⟨ns1, r1⟩
    cases hdc2 : decCompact b' with
    | none => simp [hdc2] at h'
    | some p2 =>
      rcases p2 with ⟨ns2, r2⟩
      simp only [hdc1, hdc2] at h h'
      cases htk1 : takeN (64 * ns1) r1 with
      | none => simp [htk1] at h
      | some q1 =>
        rcases q1 with ⟨sigs1, body1⟩
        cases htk2 : takeN (64 * ns2) r2 with
        | none => simp [htk2] at h'
        | some q2 =>
          rcases q2 with ⟨sigs2, body2⟩
          simp only [htk1, htk2] at h h'
          cases hdm1 : decodeMessage body1 with
          | error => simp [hdm1] at h
          | ok m1 =>
            cases hdm2 : decodeMessage body2 with
            | error => simp [hdm2] at h'
            | ok m2 =>
              simp only [hdm1, hdm2] at h h'
              split at h
              · simp at h
              · split at h'
                · simp at h'
                · rename_i hns1 hns2
                  simp only [Except.ok.injEq] at h h'
                  have hns1' : ns1 = m.header.numSig := by rw [← h]; exact Classical.not_not.mp hns1
                  have hns2' : ns2 = m.header.numSig := by rw [← h']; exact Classical.not_not.mp hns2
                  have hbody : body1 = body2 :=
                    LeanGuardProof.decodeMessage_inj body1 body2 m (h ▸ hdm1) (h' ▸ hdm2)
                  obtain ⟨hlen1, hr1⟩ := LeanGuardProof.takeN_eq (64 * ns1) r1 sigs1 body1 htk1
                  obtain ⟨hlen2, hr2⟩ := LeanGuardProof.takeN_eq (64 * ns2) r2 sigs2 body2 htk2
                  have hb1 : b = encCompact m.header.numSig ++ sigs1 ++ body1 := by
                    rw [LeanGuardProof.decCompact_eq b ns1 r1 hdc1, hr1, hns1', List.append_assoc]
                  have hb2 : b' = encCompact m.header.numSig ++ sigs2 ++ body1 := by
                    rw [LeanGuardProof.decCompact_eq b' ns2 r2 hdc2, hr2, hns2', hbody, List.append_assoc]
                  exact ⟨sigs1, sigs2, body1, hns1' ▸ hlen1, hns2' ▸ hlen2, hb1, hb2⟩
