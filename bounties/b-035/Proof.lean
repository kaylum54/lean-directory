import LeanGuard

open LeanGuard

private theorem decLE_lt (k : Bytes) : decLE k < 256 ^ k.length := by
  induction k with
  | nil => simp [decLE]
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [decLE, List.length_cons, Nat.pow_succ]
    omega

private theorem encLE_decLE (k : Bytes) : encLE k.length (decLE k) = k := by
  induction k with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    have hmod : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
    have hdiv : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
    simp only [List.length_cons, decLE, encLE, hmod, hdiv, ih]
    congr 1
    exact UInt8.ofNat_toNat

private theorem takeN_inv {w : Nat} {bs k r : Bytes}
    (h : takeN w bs = some (k, r)) : k.length = w ∧ k ++ r = bs := by
  unfold takeN at h
  split at h
  · rename_i hw
    injection h with h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp h1
    constructor
    · simp [List.length_take, hw]
    · exact List.take_append_drop w bs
  · simp at h

private theorem readLE_inv {w : Nat} {bs r : Bytes} {n : Nat}
    (h : readLE w bs = some (n, r)) :
    n < 256 ^ w ∧ encLE w n ++ r = bs := by
  unfold readLE at h
  cases ht : takeN w bs with
  | none => simp [ht] at h
  | some p =>
    obtain ⟨k, r'⟩ := p
    simp [ht] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hklen, hkapp⟩ := takeN_inv ht
    constructor
    · have := decLE_lt k
      rwa [hklen] at this
    · have : encLE w (decLE k) = k := by rw [← hklen]; exact encLE_decLE k
      rw [this, hkapp]

private theorem done_inv {α : Type} {a op : α} {r : Bytes}
    (h : done a r = some op) : op = a ∧ r = [] := by
  unfold done at h
  split at h
  · rename_i hr
    injection h with h1
    exact ⟨h1.symm, hr⟩
  · simp at h


private theorem lt64 {n : Nat} (h : n < 256 ^ 8) : n < 2 ^ 64 := by
  have hpow : (256 : Nat) ^ 8 = 2 ^ 64 := rfl
  omega

private theorem lt32 {n : Nat} (h : n < 256 ^ 4) : n < 2 ^ 32 := by
  have hpow : (256 : Nat) ^ 4 = 2 ^ 32 := rfl
  omega

private theorem lt8 {n : Nat} (h : n < 256 ^ 1) : n < 2 ^ 8 := by
  have hpow : (256 : Nat) ^ 1 = 2 ^ 8 := rfl
  omega

private theorem decodeOptKey_inv {bs r : Bytes} {kopt : Option Pubkey}
    (h : decodeOptKey bs = some (kopt, r)) :
    (kopt = none ∧ [0] ++ r = bs) ∨
      ∃ key, kopt = some key ∧ key.length = 32 ∧ (1 :: key) ++ r = bs := by
  unfold decodeOptKey at h
  split at h
  · rename_i _ r'
    injection h with h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp h1
    exact Or.inl ⟨rfl, rfl⟩
  · rename_i _ r'
    cases ht : takeN 32 r' with
    | none => simp [ht] at h
    | some p =>
      obtain ⟨key, r''⟩ := p
      simp only [ht, Option.map_some] at h
      injection h with h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp h1
      obtain ⟨hklen, hkapp⟩ := takeN_inv ht
      exact Or.inr ⟨key, rfl, hklen, by simp [hkapp]⟩
  · simp at h


open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | system =>
    simp only [decodeOp] at h
    unfold decodeSystem at h
    split at h
    · rename_i _ r
      cases hr : readLE 8 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨n, r'⟩ := p
        rw [hr] at h
        change done (Op.sysTransfer n) r' = some op at h
        obtain ⟨rfl, rfl⟩ := done_inv h
        obtain ⟨hn, happ⟩ := readLE_inv hr
        refine ⟨rfl, lt64 hn, ?_⟩
        simp only [encodeOp, List.cons_append, List.nil_append]
        congr 1; congr 1; congr 1; congr 1
    · simp at h
  | token =>
    simp only [decodeOp] at h
    unfold decodeToken at h
    split at h
    · -- tokTransfer
      rename_i _ r
      cases hr : readLE 8 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨a, r'⟩ := p
        rw [hr] at h
        change done (Op.tokTransfer a) r' = some op at h
        obtain ⟨rfl, rfl⟩ := done_inv h
        obtain ⟨ha, happ⟩ := readLE_inv hr
        refine ⟨rfl, lt64 ha, ?_⟩
        simp only [encodeOp]
        congr 1
    · -- tokTransferChecked
      rename_i _ r
      cases hr : readLE 8 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨a, r'⟩ := p
        rw [hr] at h
        change (do let (d, r'') ← readLE 1 r'; done (Op.tokTransferChecked a d) r'') = some op at h
        cases hr2 : readLE 1 r' with
        | none => simp [hr2] at h
        | some p2 =>
          obtain ⟨d, r''⟩ := p2
          rw [hr2] at h
          change done (Op.tokTransferChecked a d) r'' = some op at h
          obtain ⟨rfl, rfl⟩ := done_inv h
          obtain ⟨ha, happ⟩ := readLE_inv hr
          obtain ⟨hd, happ2⟩ := readLE_inv hr2
          refine ⟨rfl, ⟨lt64 ha, lt8 hd⟩, ?_⟩
          simp only [encodeOp]
          congr 1
          rw [← happ]
          congr 1
    · -- tokApprove
      rename_i _ r
      cases hr : readLE 8 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨a, r'⟩ := p
        rw [hr] at h
        change done (Op.tokApprove a) r' = some op at h
        obtain ⟨rfl, rfl⟩ := done_inv h
        obtain ⟨ha, happ⟩ := readLE_inv hr
        refine ⟨rfl, lt64 ha, ?_⟩
        simp only [encodeOp]
        congr 1
    · -- tokApproveChecked
      rename_i _ r
      cases hr : readLE 8 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨a, r'⟩ := p
        rw [hr] at h
        change (do let (d, r'') ← readLE 1 r'; done (Op.tokApproveChecked a d) r'') = some op at h
        cases hr2 : readLE 1 r' with
        | none => simp [hr2] at h
        | some p2 =>
          obtain ⟨d, r''⟩ := p2
          rw [hr2] at h
          change done (Op.tokApproveChecked a d) r'' = some op at h
          obtain ⟨rfl, rfl⟩ := done_inv h
          obtain ⟨ha, happ⟩ := readLE_inv hr
          obtain ⟨hd, happ2⟩ := readLE_inv hr2
          refine ⟨rfl, ⟨lt64 ha, lt8 hd⟩, ?_⟩
          simp only [encodeOp]
          congr 1
          rw [← happ]
          congr 1
    · -- tokSetAuthority
      rename_i _ r
      cases hr : readLE 1 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨t, r'⟩ := p
        rw [hr] at h
        change (do let (kopt, r'') ← decodeOptKey r'; done (Op.tokSetAuthority t kopt) r'') = some op at h
        cases hk : decodeOptKey r' with
        | none => simp [hk] at h
        | some p2 =>
          obtain ⟨kopt, r''⟩ := p2
          rw [hk] at h
          change done (Op.tokSetAuthority t kopt) r'' = some op at h
          obtain ⟨rfl, rfl⟩ := done_inv h
          obtain ⟨ht, happ⟩ := readLE_inv hr
          rcases decodeOptKey_inv hk with ⟨rfl, hkapp⟩ | ⟨key, rfl, hklen, hkapp⟩
          · refine ⟨rfl, ⟨lt8 ht, by intro key hkey; simp at hkey⟩, ?_⟩
            simp only [encodeOp]
            congr 1
            rw [← happ, ← hkapp]
            simp
          · refine ⟨rfl, ⟨lt8 ht, by intro key' hkey; injection hkey with hkey; rw [← hkey]; exact hklen⟩, ?_⟩
            simp only [encodeOp]
            congr 1
            rw [← happ, ← hkapp]
            simp
    · -- tokClose
      rename_i _ r
      obtain ⟨rfl, rfl⟩ := done_inv h
      exact ⟨rfl, trivial, rfl⟩
    · -- tokBurn
      rename_i _ r
      cases hr : readLE 8 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨a, r'⟩ := p
        rw [hr] at h
        change done (Op.tokBurn a) r' = some op at h
        obtain ⟨rfl, rfl⟩ := done_inv h
        obtain ⟨ha, happ⟩ := readLE_inv hr
        refine ⟨rfl, lt64 ha, ?_⟩
        simp only [encodeOp]
        congr 1
    · -- tokBurnChecked
      rename_i _ r
      cases hr : readLE 8 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨a, r'⟩ := p
        rw [hr] at h
        change (do let (d, r'') ← readLE 1 r'; done (Op.tokBurnChecked a d) r'') = some op at h
        cases hr2 : readLE 1 r' with
        | none => simp [hr2] at h
        | some p2 =>
          obtain ⟨d, r''⟩ := p2
          rw [hr2] at h
          change done (Op.tokBurnChecked a d) r'' = some op at h
          obtain ⟨rfl, rfl⟩ := done_inv h
          obtain ⟨ha, happ⟩ := readLE_inv hr
          obtain ⟨hd, happ2⟩ := readLE_inv hr2
          refine ⟨rfl, ⟨lt64 ha, lt8 hd⟩, ?_⟩
          simp only [encodeOp]
          congr 1
          rw [← happ]
          congr 1
    · simp at h
  | computeBudget =>
    simp only [decodeOp] at h
    unfold decodeComputeBudget at h
    split at h
    · rename_i _ r
      cases hr : readLE 4 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨u, r'⟩ := p
        rw [hr] at h
        change done (Op.cuLimit u) r' = some op at h
        obtain ⟨rfl, rfl⟩ := done_inv h
        obtain ⟨hu, happ⟩ := readLE_inv hr
        refine ⟨rfl, lt32 hu, ?_⟩
        simp only [encodeOp]
        congr 1
    · rename_i _ r
      cases hr : readLE 8 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨p', r'⟩ := p
        rw [hr] at h
        change done (Op.cuPrice p') r' = some op at h
        obtain ⟨rfl, rfl⟩ := done_inv h
        obtain ⟨hp, happ⟩ := readLE_inv hr
        refine ⟨rfl, lt64 hp, ?_⟩
        simp only [encodeOp]
        congr 1
    · simp at h
  | escrow =>
    simp only [decodeOp, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    unfold decodeEsc at he
    split at he
    · -- openEscrow
      rename_i _ r
      cases ht : takeN 284 r with
      | none => simp [ht] at he
      | some p =>
        obtain ⟨a, r'⟩ := p
        rw [ht] at he
        change done (EscOp.openEscrow a) r' = some e at he
        obtain ⟨rfl, rfl⟩ := done_inv he
        obtain ⟨halen, happ⟩ := takeN_inv ht
        refine ⟨rfl, halen, ?_⟩
        simp only [encodeOp]
        congr 1
        simpa using happ
    · -- commit
      rename_i _ r
      cases ht : takeN 32 r with
      | none => simp [ht] at he
      | some p =>
        obtain ⟨key, r'⟩ := p
        rw [ht] at he
        change done (EscOp.commit key) r' = some e at he
        obtain ⟨rfl, rfl⟩ := done_inv he
        obtain ⟨hklen, happ⟩ := takeN_inv ht
        refine ⟨rfl, hklen, ?_⟩
        simp only [encodeOp]
        congr 1
        simpa using happ
    · -- release
      rename_i _ r
      cases h1 : takeN 32 r with
      | none => simp [h1] at he
      | some p1 =>
        obtain ⟨ph, r1⟩ := p1
        rw [h1] at he
        change (do
          let (pay, r2) ← takeN 32 r1
          let (salt, r3) ← takeN 32 r2
          let (n, r4) ← readLE 4 r3
          let (proof, r5) ← takeN n r4
          let (pv, r6) ← takeN 105 r5
          done (EscOp.release ph pay salt proof pv) r6) = some e at he
        cases h2 : takeN 32 r1 with
        | none => simp [h2] at he
        | some p2 =>
          obtain ⟨pay, r2⟩ := p2
          rw [h2] at he
          change (do
            let (salt, r3) ← takeN 32 r2
            let (n, r4) ← readLE 4 r3
            let (proof, r5) ← takeN n r4
            let (pv, r6) ← takeN 105 r5
            done (EscOp.release ph pay salt proof pv) r6) = some e at he
          cases h3 : takeN 32 r2 with
          | none => simp [h3] at he
          | some p3 =>
            obtain ⟨salt, r3⟩ := p3
            rw [h3] at he
            change (do
              let (n, r4) ← readLE 4 r3
              let (proof, r5) ← takeN n r4
              let (pv, r6) ← takeN 105 r5
              done (EscOp.release ph pay salt proof pv) r6) = some e at he
            cases h4 : readLE 4 r3 with
            | none => simp [h4] at he
            | some p4 =>
              obtain ⟨n, r4⟩ := p4
              rw [h4] at he
              change (do
                let (proof, r5) ← takeN n r4
                let (pv, r6) ← takeN 105 r5
                done (EscOp.release ph pay salt proof pv) r6) = some e at he
              cases h5 : takeN n r4 with
              | none => simp [h5] at he
              | some p5 =>
                obtain ⟨proof, r5⟩ := p5
                rw [h5] at he
                change (do
                  let (pv, r6) ← takeN 105 r5
                  done (EscOp.release ph pay salt proof pv) r6) = some e at he
                cases h6 : takeN 105 r5 with
                | none => simp [h6] at he
                | some p6 =>
                  obtain ⟨pv, r6⟩ := p6
                  rw [h6] at he
                  change done (EscOp.release ph pay salt proof pv) r6 = some e at he
                  obtain ⟨rfl, rfl⟩ := done_inv he
                  obtain ⟨hphlen, happ1⟩ := takeN_inv h1
                  obtain ⟨hpaylen, happ2⟩ := takeN_inv h2
                  obtain ⟨hsaltlen, happ3⟩ := takeN_inv h3
                  obtain ⟨hn, happ4⟩ := readLE_inv h4
                  obtain ⟨hprooflen, happ5⟩ := takeN_inv h5
                  obtain ⟨hpvlen, happ6⟩ := takeN_inv h6
                  refine ⟨rfl, ⟨hphlen, hpaylen, hsaltlen, ?_, hpvlen⟩, ?_⟩
                  · rw [hprooflen]; exact lt32 hn
                  · simp only [encodeOp]
                    congr 1
                    rw [← happ1]
                    congr 1
                    rw [← happ2]
                    congr 1
                    rw [← happ3]
                    congr 1
                    rw [hprooflen, ← happ4]
                    congr 1
                    rw [← happ5]
                    congr 1
                    simpa using happ6
    · -- withdraw
      injection he with he1
      rw [← he1]
      exact ⟨rfl, trivial, rfl⟩
    · -- closeCommitment
      injection he with he1
      rw [← he1]
      exact ⟨rfl, trivial, rfl⟩
    · -- rotateAttestor
      rename_i _ r
      cases ht : takeN 32 r with
      | none => simp [ht] at he
      | some p =>
        obtain ⟨key, r'⟩ := p
        rw [ht] at he
        change done (EscOp.rotateAttestor key) r' = some e at he
        obtain ⟨rfl, rfl⟩ := done_inv he
        obtain ⟨hklen, happ⟩ := takeN_inv ht
        refine ⟨rfl, hklen, ?_⟩
        simp only [encodeOp]
        congr 1
        simpa using happ
    · simp at he
  | ata =>
    simp only [decodeOp] at h
    unfold decodeAta at h
    split at h
    · injection h with h1
      rw [← h1]
      exact ⟨rfl, trivial, rfl⟩
    · simp at h
  | memo =>
    simp only [decodeOp] at h
    injection h with h1
    rw [← h1]
    exact ⟨rfl, trivial, rfl⟩
