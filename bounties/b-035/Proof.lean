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

private theorem done_inv {α : Type} {a b : α} {r : Bytes} (h : done a r = some b) :
    a = b ∧ r = [] := by
  unfold done at h
  split at h
  · simp only [Option.some.injEq] at h
    exact ⟨h, by assumption⟩
  · simp at h

private theorem decodeOptKey_inv {bs r : Bytes} {k : Option Pubkey}
    (h : decodeOptKey bs = some (k, r)) :
    (k = none ∧ bs = 0 :: r) ∨ (∃ key, k = some key ∧ key.length = 32 ∧ bs = 1 :: key ++ r) := by
  unfold decodeOptKey at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨h.1.symm, by rw [h.2]⟩
  · rename_i r0
    cases ht : takeN 32 r0 with
    | none => simp [ht] at h
    | some p =>
      obtain ⟨key, r'⟩ := p
      simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hk, hr⟩ := h
      obtain ⟨hbs, hlen⟩ := takeN_inv ht
      exact Or.inr ⟨key, hk.symm, hlen, by rw [← hr, hbs]; simp⟩
  · simp at h


open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | memo =>
    simp only [decodeOp, Option.some.injEq] at h
    subst h
    exact ⟨rfl, trivial, rfl⟩
  | ata =>
    change decodeAta d = some op at h
    unfold decodeAta at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, trivial, rfl⟩
    · simp at h
  | system =>
    change decodeSystem d = some op at h
    unfold decodeSystem at h
    split at h
    · rename_i r
      cases hr : readLE 8 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨n, r'⟩ := p
        simp only [hr] at h
        obtain ⟨hop, hr'⟩ := done_inv h
        subst hop; subst hr'
        obtain ⟨hn, hr_eq⟩ := readLE_inv hr
        refine ⟨rfl, ?_, ?_⟩
        · show n < 2 ^ 64; omega
        · show encodeOp (Op.sysTransfer n) = 2 :: 0 :: 0 :: 0 :: r
          simp [encodeOp, hr_eq]
    · simp at h
  | token =>
    change decodeToken d = some op at h
    unfold decodeToken at h
    split at h
    · rename_i r
      cases hr : readLE 8 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨n, r'⟩ := p
        simp only [hr] at h
        obtain ⟨hop, hr'⟩ := done_inv h
        subst hop; subst hr'
        obtain ⟨hn, hr_eq⟩ := readLE_inv hr
        refine ⟨rfl, ?_, ?_⟩
        · show n < 2 ^ 64; omega
        · show encodeOp (Op.tokTransfer n) = 3 :: r
          simp [encodeOp, hr_eq]
    · rename_i r
      cases hr : readLE 8 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨a, r'⟩ := p
        cases hr2 : readLE 1 r' with
        | none => simp [hr, hr2] at h
        | some p2 =>
          obtain ⟨dec, r''⟩ := p2
          simp [hr, hr2] at h
          obtain ⟨hop, hr''⟩ := done_inv h
          subst hop; subst hr''
          obtain ⟨ha, hr_eq⟩ := readLE_inv hr
          obtain ⟨hd, hr2_eq⟩ := readLE_inv hr2
          refine ⟨rfl, ?_, ?_⟩
          · show a < 2 ^ 64 ∧ dec < 2 ^ 8; omega
          · show encodeOp (Op.tokTransferChecked a dec) = 12 :: r
            simp [encodeOp, hr_eq, hr2_eq]
    · rename_i r
      cases hr : readLE 8 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨n, r'⟩ := p
        simp only [hr] at h
        obtain ⟨hop, hr'⟩ := done_inv h
        subst hop; subst hr'
        obtain ⟨hn, hr_eq⟩ := readLE_inv hr
        refine ⟨rfl, ?_, ?_⟩
        · show n < 2 ^ 64; omega
        · show encodeOp (Op.tokApprove n) = 4 :: r
          simp [encodeOp, hr_eq]
    · rename_i r
      cases hr : readLE 8 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨a, r'⟩ := p
        cases hr2 : readLE 1 r' with
        | none => simp [hr, hr2] at h
        | some p2 =>
          obtain ⟨dec, r''⟩ := p2
          simp [hr, hr2] at h
          obtain ⟨hop, hr''⟩ := done_inv h
          subst hop; subst hr''
          obtain ⟨ha, hr_eq⟩ := readLE_inv hr
          obtain ⟨hd, hr2_eq⟩ := readLE_inv hr2
          refine ⟨rfl, ?_, ?_⟩
          · show a < 2 ^ 64 ∧ dec < 2 ^ 8; omega
          · show encodeOp (Op.tokApproveChecked a dec) = 13 :: r
            simp [encodeOp, hr_eq, hr2_eq]
    · rename_i r
      cases hr : readLE 1 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨t, r'⟩ := p
        cases hk : decodeOptKey r' with
        | none => simp [hr, hk] at h
        | some p2 =>
          obtain ⟨k, r''⟩ := p2
          simp [hr, hk] at h
          obtain ⟨hop, hr''⟩ := done_inv h
          subst hop; subst hr''
          obtain ⟨ht, hr_eq⟩ := readLE_inv hr
          refine ⟨rfl, ?_, ?_⟩
          · show t < 2 ^ 8 ∧ ∀ key, k = some key → key.length = 32
            refine ⟨by omega, ?_⟩
            intro key hkey
            rcases decodeOptKey_inv hk with ⟨hk0, -⟩ | ⟨key', hk0, hlen, -⟩
            · rw [hk0] at hkey; simp at hkey
            · rw [hk0] at hkey; simp only [Option.some.injEq] at hkey; rw [← hkey]; exact hlen
          · show encodeOp (Op.tokSetAuthority t k) = 6 :: r
            rcases decodeOptKey_inv hk with ⟨hk0, hbs⟩ | ⟨key, hk0, hlen, hbs⟩
            · subst hk0; simp [encodeOp, hr_eq, hbs]
            · subst hk0; simp [encodeOp, hr_eq, hbs]
    · rename_i r
      obtain ⟨hop, hr'⟩ := done_inv h
      subst hop; subst hr'
      exact ⟨rfl, trivial, rfl⟩
    · rename_i r
      cases hr : readLE 8 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨n, r'⟩ := p
        simp only [hr] at h
        obtain ⟨hop, hr'⟩ := done_inv h
        subst hop; subst hr'
        obtain ⟨hn, hr_eq⟩ := readLE_inv hr
        refine ⟨rfl, ?_, ?_⟩
        · show n < 2 ^ 64; omega
        · show encodeOp (Op.tokBurn n) = 8 :: r
          simp [encodeOp, hr_eq]
    · rename_i r
      cases hr : readLE 8 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨a, r'⟩ := p
        cases hr2 : readLE 1 r' with
        | none => simp [hr, hr2] at h
        | some p2 =>
          obtain ⟨dec, r''⟩ := p2
          simp [hr, hr2] at h
          obtain ⟨hop, hr''⟩ := done_inv h
          subst hop; subst hr''
          obtain ⟨ha, hr_eq⟩ := readLE_inv hr
          obtain ⟨hd, hr2_eq⟩ := readLE_inv hr2
          refine ⟨rfl, ?_, ?_⟩
          · show a < 2 ^ 64 ∧ dec < 2 ^ 8; omega
          · show encodeOp (Op.tokBurnChecked a dec) = 15 :: r
            simp [encodeOp, hr_eq, hr2_eq]
    · simp at h
  | computeBudget =>
    change decodeComputeBudget d = some op at h
    unfold decodeComputeBudget at h
    split at h
    · rename_i r
      cases hr : readLE 4 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨n, r'⟩ := p
        simp only [hr] at h
        obtain ⟨hop, hr'⟩ := done_inv h
        subst hop; subst hr'
        obtain ⟨hn, hr_eq⟩ := readLE_inv hr
        refine ⟨rfl, ?_, ?_⟩
        · show n < 2 ^ 32; omega
        · show encodeOp (Op.cuLimit n) = 2 :: r
          simp [encodeOp, hr_eq]
    · rename_i r
      cases hr : readLE 8 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨n, r'⟩ := p
        simp only [hr] at h
        obtain ⟨hop, hr'⟩ := done_inv h
        subst hop; subst hr'
        obtain ⟨hn, hr_eq⟩ := readLE_inv hr
        refine ⟨rfl, ?_, ?_⟩
        · show n < 2 ^ 64; omega
        · show encodeOp (Op.cuPrice n) = 3 :: r
          simp [encodeOp, hr_eq]
    · simp at h
  | escrow =>
    change (decodeEsc d).map Op.esc = some op at h
    cases he : decodeEsc d with
    | none => simp [he] at h
    | some e =>
      simp only [he, Option.map_some, Option.some.injEq] at h
      subst h
      unfold decodeEsc at he
      split at he
      · rename_i r
        cases ht : takeN 284 r with
        | none => simp [ht] at he
        | some p =>
          obtain ⟨a, r'⟩ := p
          simp only [ht] at he
          obtain ⟨hop, hr'⟩ := done_inv he
          subst hop; subst hr'
          obtain ⟨hr_eq, hlen⟩ := takeN_inv ht
          refine ⟨rfl, ?_, ?_⟩
          · show a.length = 284; exact hlen
          · show encodeOp (Op.esc (EscOp.openEscrow a)) = 0 :: r
            simp [encodeOp, hr_eq]
      · rename_i r
        cases ht : takeN 32 r with
        | none => simp [ht] at he
        | some p =>
          obtain ⟨a, r'⟩ := p
          simp only [ht] at he
          obtain ⟨hop, hr'⟩ := done_inv he
          subst hop; subst hr'
          obtain ⟨hr_eq, hlen⟩ := takeN_inv ht
          refine ⟨rfl, ?_, ?_⟩
          · show a.length = 32; exact hlen
          · show encodeOp (Op.esc (EscOp.commit a)) = 1 :: r
            simp [encodeOp, hr_eq]
      · rename_i r
        cases h1 : takeN 32 r with
        | none => simp [h1] at he
        | some p1 =>
          obtain ⟨ph, r1⟩ := p1
          cases h2 : takeN 32 r1 with
          | none => simp [h1, h2] at he
          | some p2 =>
            obtain ⟨pay, r2⟩ := p2
            cases h3 : takeN 32 r2 with
            | none => simp [h1, h2, h3] at he
            | some p3 =>
              obtain ⟨salt, r3⟩ := p3
              cases h4 : readLE 4 r3 with
              | none => simp [h1, h2, h3, h4] at he
              | some p4 =>
                obtain ⟨n, r4⟩ := p4
                cases h5 : takeN n r4 with
                | none => simp [h1, h2, h3, h4, h5] at he
                | some p5 =>
                  obtain ⟨proof, r5⟩ := p5
                  cases h6 : takeN 105 r5 with
                  | none => simp [h1, h2, h3, h4, h5, h6] at he
                  | some p6 =>
                    obtain ⟨pv, r6⟩ := p6
                    simp [h1, h2, h3, h4, h5, h6] at he
                    obtain ⟨hop, hr6⟩ := done_inv he
                    subst hop; subst hr6
                    obtain ⟨e1, l1⟩ := takeN_inv h1
                    obtain ⟨e2, l2⟩ := takeN_inv h2
                    obtain ⟨e3, l3⟩ := takeN_inv h3
                    obtain ⟨hn, e4⟩ := readLE_inv h4
                    obtain ⟨e5, l5⟩ := takeN_inv h5
                    obtain ⟨e6, l6⟩ := takeN_inv h6
                    refine ⟨rfl, ?_, ?_⟩
                    · show ph.length = 32 ∧ pay.length = 32 ∧ salt.length = 32 ∧ proof.length < 2 ^ 32 ∧ pv.length = 105
                      omega
                    · show encodeOp (Op.esc (EscOp.release ph pay salt proof pv)) = 2 :: r
                      simp [encodeOp, e1, e2, e3, e4, e5, e6, l5]
      · simp only [Option.some.injEq] at he; subst he; exact ⟨rfl, trivial, rfl⟩
      · simp only [Option.some.injEq] at he; subst he; exact ⟨rfl, trivial, rfl⟩
      · rename_i r
        cases ht : takeN 32 r with
        | none => simp [ht] at he
        | some p =>
          obtain ⟨a, r'⟩ := p
          simp only [ht] at he
          obtain ⟨hop, hr'⟩ := done_inv he
          subst hop; subst hr'
          obtain ⟨hr_eq, hlen⟩ := takeN_inv ht
          refine ⟨rfl, ?_, ?_⟩
          · show a.length = 32; exact hlen
          · show encodeOp (Op.esc (EscOp.rotateAttestor a)) = 5 :: r
            simp [encodeOp, hr_eq]
      · simp at he
