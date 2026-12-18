import LeanGuard

open LeanGuard

private theorem encLE_decLE : ∀ k : Bytes, encLE k.length (decLE k) = k
  | [] => rfl
  | b :: bs => by
    have ih := encLE_decLE bs
    have hb : b.toNat < 256 := b.toNat_lt
    have h1 : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
    have h2 : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
    simp only [List.length_cons, decLE, encLE, h1, h2, ih]
    simp

private theorem decLE_lt : ∀ k : Bytes, decLE k < 256 ^ k.length
  | [] => by simp [decLE]
  | b :: bs => by
    have ih := decLE_lt bs
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [List.length_cons, decLE, Nat.pow_succ']
    omega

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

private theorem readLE_inv {w : Nat} {bs r : Bytes} {n : Nat}
    (h : readLE w bs = some (n, r)) : n < 256 ^ w ∧ bs = encLE w n ++ r := by
  unfold readLE at h
  cases ht : takeN w bs with
  | none => simp [ht] at h
  | some p =>
    obtain ⟨k, r'⟩ := p
    simp [ht] at h
    obtain ⟨hn, hr⟩ := h
    subst hn; subst hr
    obtain ⟨hklen, hbs⟩ := takeN_inv ht
    constructor
    · have := decLE_lt k; rwa [hklen] at this
    · rw [hbs, ← hklen, encLE_decLE]

private theorem done_inv {α : Type} {a op : α} {r : Bytes} (h : done a r = some op) :
    r = [] ∧ a = op := by
  unfold done at h
  split at h
  · rename_i hr; injection h with h; exact ⟨hr, h⟩
  · simp at h

private theorem decodeOptKey_inv {bs r : Bytes} {k : Option Pubkey}
    (h : decodeOptKey bs = some (k, r)) :
    (k = none ∧ bs = 0 :: r) ∨ ∃ key, k = some key ∧ key.length = 32 ∧ bs = 1 :: (key ++ r) := by
  unfold decodeOptKey at h
  split at h
  · rename_i r₀
    injection h with h
    injection h with h1 h2
    exact Or.inl ⟨h1.symm, by rw [← h2]⟩
  · rename_i r₀
    cases ht : takeN 32 r₀ with
    | none => simp [ht] at h
    | some p =>
      obtain ⟨key, r'⟩ := p
      simp [ht] at h
      obtain ⟨hk, hr⟩ := h
      obtain ⟨hklen, hr₀⟩ := takeN_inv ht
      exact Or.inr ⟨key, hk.symm, hklen, by rw [← hr, hr₀]⟩
  · simp at h

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | memo =>
    change some (Op.memo d) = some op at h
    injection h with h
    subst h
    exact ⟨rfl, trivial, rfl⟩
  | ata =>
    change decodeAta d = some op at h
    unfold decodeAta at h
    split at h
    · injection h with h; subst h; exact ⟨rfl, trivial, rfl⟩
    · simp at h
  | system =>
    change decodeSystem d = some op at h
    unfold decodeSystem at h
    split at h
    · rename_i _ r
      cases h1 : readLE 8 r with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨n, r'⟩ := p
        simp [h1] at h
        obtain ⟨hr', hop⟩ := done_inv h
        subst hr'; subst hop
        obtain ⟨hlt, hr⟩ := readLE_inv h1
        subst hr
        exact ⟨rfl, by show n < 2 ^ 64; omega, by simp [encodeOp]⟩
    · simp at h
  | computeBudget =>
    change decodeComputeBudget d = some op at h
    unfold decodeComputeBudget at h
    split at h
    · rename_i _ r
      cases h1 : readLE 4 r with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨u, r'⟩ := p
        simp [h1] at h
        obtain ⟨hr', hop⟩ := done_inv h
        subst hr'; subst hop
        obtain ⟨hlt, hr⟩ := readLE_inv h1
        subst hr
        exact ⟨rfl, by show u < 2 ^ 32; omega, by simp [encodeOp]⟩
    · rename_i _ r
      cases h1 : readLE 8 r with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨u, r'⟩ := p
        simp [h1] at h
        obtain ⟨hr', hop⟩ := done_inv h
        subst hr'; subst hop
        obtain ⟨hlt, hr⟩ := readLE_inv h1
        subst hr
        exact ⟨rfl, by show u < 2 ^ 64; omega, by simp [encodeOp]⟩
    · simp at h
  | token =>
    change decodeToken d = some op at h
    unfold decodeToken at h
    split at h
    · -- tokTransfer
      rename_i _ r
      cases h1 : readLE 8 r with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨a, r'⟩ := p
        simp [h1] at h
        obtain ⟨hr', hop⟩ := done_inv h
        subst hr'; subst hop
        obtain ⟨hlt, hr⟩ := readLE_inv h1
        subst hr
        exact ⟨rfl, by show a < 2 ^ 64; omega, by simp [encodeOp]⟩
    · -- tokTransferChecked
      rename_i _ r
      cases h1 : readLE 8 r with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨a, r1⟩ := p
        simp [h1] at h
        cases h2 : readLE 1 r1 with
        | none => simp [h2] at h
        | some p =>
          obtain ⟨dc, r'⟩ := p
          simp [h2] at h
          obtain ⟨hr', hop⟩ := done_inv h
          subst hr'; subst hop
          obtain ⟨hlt1, hr1⟩ := readLE_inv h1
          obtain ⟨hlt2, hr2⟩ := readLE_inv h2
          subst hr2; subst hr1
          exact ⟨rfl, ⟨by omega, by omega⟩, by simp [encodeOp]⟩
    · -- tokApprove
      rename_i _ r
      cases h1 : readLE 8 r with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨a, r'⟩ := p
        simp [h1] at h
        obtain ⟨hr', hop⟩ := done_inv h
        subst hr'; subst hop
        obtain ⟨hlt, hr⟩ := readLE_inv h1
        subst hr
        exact ⟨rfl, by show a < 2 ^ 64; omega, by simp [encodeOp]⟩
    · -- tokApproveChecked
      rename_i _ r
      cases h1 : readLE 8 r with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨a, r1⟩ := p
        simp [h1] at h
        cases h2 : readLE 1 r1 with
        | none => simp [h2] at h
        | some p =>
          obtain ⟨dc, r'⟩ := p
          simp [h2] at h
          obtain ⟨hr', hop⟩ := done_inv h
          subst hr'; subst hop
          obtain ⟨hlt1, hr1⟩ := readLE_inv h1
          obtain ⟨hlt2, hr2⟩ := readLE_inv h2
          subst hr2; subst hr1
          exact ⟨rfl, ⟨by omega, by omega⟩, by simp [encodeOp]⟩
    · -- tokSetAuthority
      rename_i _ r
      cases h1 : readLE 1 r with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨t, r1⟩ := p
        simp [h1] at h
        cases h2 : decodeOptKey r1 with
        | none => simp [h2] at h
        | some p =>
          obtain ⟨key, r'⟩ := p
          simp [h2] at h
          obtain ⟨hr', hop⟩ := done_inv h
          subst hr'; subst hop
          obtain ⟨hlt1, hr1⟩ := readLE_inv h1
          rcases decodeOptKey_inv h2 with ⟨hkn, hbs⟩ | ⟨kkey, hks, hklen, hbs⟩
          · subst hkn; subst hbs; subst hr1
            exact ⟨rfl, ⟨by omega, by simp⟩, by simp [encodeOp]⟩
          · subst hks; subst hbs; subst hr1
            exact ⟨rfl, ⟨by omega, by intro key' hk'; injection hk' with hk'; subst hk'; exact hklen⟩,
              by simp [encodeOp]⟩
    · -- tokClose
      rename_i _ r
      obtain ⟨hr, hop⟩ := done_inv h
      subst hr; subst hop
      exact ⟨rfl, trivial, rfl⟩
    · -- tokBurn
      rename_i _ r
      cases h1 : readLE 8 r with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨a, r'⟩ := p
        simp [h1] at h
        obtain ⟨hr', hop⟩ := done_inv h
        subst hr'; subst hop
        obtain ⟨hlt, hr⟩ := readLE_inv h1
        subst hr
        exact ⟨rfl, by show a < 2 ^ 64; omega, by simp [encodeOp]⟩
    · -- tokBurnChecked
      rename_i _ r
      cases h1 : readLE 8 r with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨a, r1⟩ := p
        simp [h1] at h
        cases h2 : readLE 1 r1 with
        | none => simp [h2] at h
        | some p =>
          obtain ⟨dc, r'⟩ := p
          simp [h2] at h
          obtain ⟨hr', hop⟩ := done_inv h
          subst hr'; subst hop
          obtain ⟨hlt1, hr1⟩ := readLE_inv h1
          obtain ⟨hlt2, hr2⟩ := readLE_inv h2
          subst hr2; subst hr1
          exact ⟨rfl, ⟨by omega, by omega⟩, by simp [encodeOp]⟩
    · simp at h
  | escrow =>
    change (decodeEsc d).map Op.esc = some op at h
    cases hesc : decodeEsc d with
    | none => simp [hesc] at h
    | some e =>
      simp [hesc] at h
      subst h
      unfold decodeEsc at hesc
      split at hesc
      · -- openEscrow
        rename_i _ r
        cases h1 : takeN 284 r with
        | none => simp [h1] at hesc
        | some p =>
          obtain ⟨a, r'⟩ := p
          simp [h1] at hesc
          obtain ⟨hr', hop⟩ := done_inv hesc
          subst hr'; subst hop
          obtain ⟨halen, hr⟩ := takeN_inv h1
          subst hr
          exact ⟨rfl, halen, by simp [encodeOp]⟩
      · -- commit
        rename_i _ r
        cases h1 : takeN 32 r with
        | none => simp [h1] at hesc
        | some p =>
          obtain ⟨a, r'⟩ := p
          simp [h1] at hesc
          obtain ⟨hr', hop⟩ := done_inv hesc
          subst hr'; subst hop
          obtain ⟨halen, hr⟩ := takeN_inv h1
          subst hr
          exact ⟨rfl, halen, by simp [encodeOp]⟩
      · -- release
        rename_i _ r
        cases h1 : takeN 32 r with
        | none => simp [h1] at hesc
        | some p =>
          obtain ⟨ph, r1⟩ := p
          simp [h1] at hesc
          cases h2 : takeN 32 r1 with
          | none => simp [h2] at hesc
          | some p =>
            obtain ⟨pay, r2⟩ := p
            simp [h2] at hesc
            cases h3 : takeN 32 r2 with
            | none => simp [h3] at hesc
            | some p =>
              obtain ⟨salt, r3⟩ := p
              simp [h3] at hesc
              cases h4 : readLE 4 r3 with
              | none => simp [h4] at hesc
              | some p =>
                obtain ⟨n, r4⟩ := p
                simp [h4] at hesc
                cases h5 : takeN n r4 with
                | none => simp [h5] at hesc
                | some p =>
                  obtain ⟨pr, r5⟩ := p
                  simp [h5] at hesc
                  cases h6 : takeN 105 r5 with
                  | none => simp [h6] at hesc
                  | some p =>
                    obtain ⟨pv, r'⟩ := p
                    simp [h6] at hesc
                    obtain ⟨hr', hop⟩ := done_inv hesc
                    subst hr'; subst hop
                    obtain ⟨hph, hr1⟩ := takeN_inv h1
                    obtain ⟨hpay, hr2⟩ := takeN_inv h2
                    obtain ⟨hsalt, hr3⟩ := takeN_inv h3
                    obtain ⟨hnlt, hr4⟩ := readLE_inv h4
                    obtain ⟨hprlen, hr5⟩ := takeN_inv h5
                    obtain ⟨hpv, hr6⟩ := takeN_inv h6
                    subst hr6; subst hr5; subst hr4; subst hr3; subst hr2; subst hr1
                    refine ⟨rfl, ⟨hph, hpay, hsalt, ?_, hpv⟩, ?_⟩
                    · omega
                    · simp [encodeOp, ← hprlen]
      · -- withdraw
        injection hesc with hesc; subst hesc
        exact ⟨rfl, trivial, rfl⟩
      · -- closeCommitment
        injection hesc with hesc; subst hesc
        exact ⟨rfl, trivial, rfl⟩
      · -- rotateAttestor
        rename_i _ r
        cases h1 : takeN 32 r with
        | none => simp [h1] at hesc
        | some p =>
          obtain ⟨a, r'⟩ := p
          simp [h1] at hesc
          obtain ⟨hr', hop⟩ := done_inv hesc
          subst hr'; subst hop
          obtain ⟨halen, hr⟩ := takeN_inv h1
          subst hr
          exact ⟨rfl, halen, by simp [encodeOp]⟩
      · simp at hesc
