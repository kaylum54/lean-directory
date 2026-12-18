import LeanGuard

private theorem decLE_lt (bs : LeanGuard.Bytes) :
    LeanGuard.decLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [LeanGuard.decLE]
  | cons b bs ih =>
    simp only [LeanGuard.decLE, List.length_cons, Nat.pow_succ']
    have hb : b.toNat < 256 := b.toNat_lt
    omega

private theorem encLE_decLE (bs : LeanGuard.Bytes) :
    LeanGuard.encLE bs.length (LeanGuard.decLE bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, LeanGuard.encLE, LeanGuard.decLE]
    have hb : b.toNat < 256 := b.toNat_lt
    have hmod : (b.toNat + 256 * LeanGuard.decLE bs) % 256 = b.toNat := by omega
    have hdiv : (b.toNat + 256 * LeanGuard.decLE bs) / 256 = LeanGuard.decLE bs := by omega
    rw [hmod, hdiv, UInt8.ofNat_toNat, ih]

private theorem takeN_eq_some {w : Nat} {bs k r : LeanGuard.Bytes}
    (h : LeanGuard.takeN w bs = some (k, r)) :
    k.length = w ∧ bs = k ++ r := by
  unfold LeanGuard.takeN at h
  split at h
  · rename_i hle
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simp [List.length_take, hle], (List.take_append_drop w bs).symm⟩
  · cases h

private theorem readLE_eq_some {w : Nat} {bs : LeanGuard.Bytes} {n : Nat} {r : LeanGuard.Bytes}
    (h : LeanGuard.readLE w bs = some (n, r)) :
    n < 256 ^ w ∧ bs = LeanGuard.encLE w n ++ r := by
  unfold LeanGuard.readLE at h
  simp only [Option.map_eq_some_iff] at h
  rcases h with ⟨⟨k, r'⟩, ht, heq⟩
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl⟩
  obtain ⟨hlen, hbs⟩ := takeN_eq_some ht
  refine ⟨?_, ?_⟩
  · rw [← hlen]; exact decLE_lt k
  · rw [← hlen, encLE_decLE]; exact hbs

private theorem done_eq_some {α : Type} {a b : α} {r : LeanGuard.Bytes}
    (h : LeanGuard.done a r = some b) :
    a = b ∧ r = [] := by
  unfold LeanGuard.done at h
  split at h
  · simp only [Option.some.injEq] at h
    exact ⟨h, ‹r = []›⟩
  · cases h

private theorem decodeOptKey_eq_some {bs : LeanGuard.Bytes} {k : Option LeanGuard.Pubkey}
    {r : LeanGuard.Bytes} (h : LeanGuard.decodeOptKey bs = some (k, r)) :
    (∀ key, k = some key → key.length = 32) ∧
      bs = (match k with | none => [0] | some key => 1 :: key) ++ r := by
  unfold LeanGuard.decodeOptKey at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨(by intro key hk; cases hk), rfl⟩
  · rename_i rest
    simp only [Option.map_eq_some_iff] at h
    rcases h with ⟨⟨key, r'⟩, ht, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    obtain ⟨hlen, hrest⟩ := takeN_eq_some ht
    refine ⟨(by intro k' hk'; cases hk'; exact hlen), ?_⟩
    simp [hrest]
  · cases h

private theorem decodeSystem_canonical {d : LeanGuard.Bytes} {op : LeanGuard.Op}
    (h : LeanGuard.decodeSystem d = some op) :
    op.kind = .system ∧ op.WellFormed ∧ LeanGuard.encodeOp op = d := by
  unfold LeanGuard.decodeSystem at h
  split at h
  · simp only [bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨n, r1⟩, hr, hd⟩
    obtain ⟨rfl, rfl⟩ := done_eq_some hd
    obtain ⟨hn, hr'⟩ := readLE_eq_some hr
    exact ⟨rfl, by simpa [LeanGuard.Op.WellFormed] using hn, by simp [LeanGuard.encodeOp, hr']⟩
  · cases h

private theorem decodeToken_canonical {d : LeanGuard.Bytes} {op : LeanGuard.Op}
    (h : LeanGuard.decodeToken d = some op) :
    op.kind = .token ∧ op.WellFormed ∧ LeanGuard.encodeOp op = d := by
  unfold LeanGuard.decodeToken at h
  split at h
  · simp only [bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨a, r1⟩, hr, hd⟩
    obtain ⟨rfl, rfl⟩ := done_eq_some hd
    obtain ⟨ha, hr'⟩ := readLE_eq_some hr
    exact ⟨rfl, by simpa [LeanGuard.Op.WellFormed] using ha, by simp [LeanGuard.encodeOp, hr']⟩
  · simp only [bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨a, r1⟩, hr1, ⟨dec, r2⟩, hr2, hd⟩
    dsimp only at hr2 hd
    obtain ⟨rfl, rfl⟩ := done_eq_some hd
    obtain ⟨ha, hr1'⟩ := readLE_eq_some hr1
    obtain ⟨hdec, hr2'⟩ := readLE_eq_some hr2
    exact ⟨rfl, ⟨by simpa using ha, by simpa using hdec⟩, by simp [LeanGuard.encodeOp, hr1', hr2']⟩
  · simp only [bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨a, r1⟩, hr, hd⟩
    dsimp only at hd
    obtain ⟨rfl, rfl⟩ := done_eq_some hd
    obtain ⟨ha, hr'⟩ := readLE_eq_some hr
    exact ⟨rfl, by simpa [LeanGuard.Op.WellFormed] using ha, by simp [LeanGuard.encodeOp, hr']⟩
  · simp only [bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨a, r1⟩, hr1, ⟨dec, r2⟩, hr2, hd⟩
    dsimp only at hr2 hd
    obtain ⟨rfl, rfl⟩ := done_eq_some hd
    obtain ⟨ha, hr1'⟩ := readLE_eq_some hr1
    obtain ⟨hdec, hr2'⟩ := readLE_eq_some hr2
    exact ⟨rfl, ⟨by simpa using ha, by simpa using hdec⟩, by simp [LeanGuard.encodeOp, hr1', hr2']⟩
  · simp only [bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨t, r1⟩, hr1, ⟨k, r2⟩, hr2, hd⟩
    dsimp only at hr2 hd
    obtain ⟨rfl, rfl⟩ := done_eq_some hd
    obtain ⟨ht, hr1'⟩ := readLE_eq_some hr1
    obtain ⟨hk, hr2'⟩ := decodeOptKey_eq_some hr2
    refine ⟨rfl, ⟨by simpa using ht, hk⟩, ?_⟩
    cases k with
    | none => simp [LeanGuard.encodeOp, hr1', hr2']
    | some key => simp [LeanGuard.encodeOp, hr1', hr2']
  · obtain ⟨rfl, rfl⟩ := done_eq_some h
    exact ⟨rfl, trivial, rfl⟩
  · simp only [bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨a, r1⟩, hr, hd⟩
    dsimp only at hd
    obtain ⟨rfl, rfl⟩ := done_eq_some hd
    obtain ⟨ha, hr'⟩ := readLE_eq_some hr
    exact ⟨rfl, by simpa [LeanGuard.Op.WellFormed] using ha, by simp [LeanGuard.encodeOp, hr']⟩
  · simp only [bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨a, r1⟩, hr1, ⟨dec, r2⟩, hr2, hd⟩
    dsimp only at hr2 hd
    obtain ⟨rfl, rfl⟩ := done_eq_some hd
    obtain ⟨ha, hr1'⟩ := readLE_eq_some hr1
    obtain ⟨hdec, hr2'⟩ := readLE_eq_some hr2
    exact ⟨rfl, ⟨by simpa using ha, by simpa using hdec⟩, by simp [LeanGuard.encodeOp, hr1', hr2']⟩
  · cases h

private theorem decodeComputeBudget_canonical {d : LeanGuard.Bytes} {op : LeanGuard.Op}
    (h : LeanGuard.decodeComputeBudget d = some op) :
    op.kind = .computeBudget ∧ op.WellFormed ∧ LeanGuard.encodeOp op = d := by
  unfold LeanGuard.decodeComputeBudget at h
  split at h
  · simp only [bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨u, r1⟩, hr, hd⟩
    obtain ⟨rfl, rfl⟩ := done_eq_some hd
    obtain ⟨hu, hr'⟩ := readLE_eq_some hr
    exact ⟨rfl, by simpa [LeanGuard.Op.WellFormed] using hu, by simp [LeanGuard.encodeOp, hr']⟩
  · simp only [bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨pr, r1⟩, hr, hd⟩
    obtain ⟨rfl, rfl⟩ := done_eq_some hd
    obtain ⟨hp, hr'⟩ := readLE_eq_some hr
    exact ⟨rfl, by simpa [LeanGuard.Op.WellFormed] using hp, by simp [LeanGuard.encodeOp, hr']⟩
  · cases h

private theorem decodeEsc_canonical {d : LeanGuard.Bytes} {e : LeanGuard.EscOp}
    (h : LeanGuard.decodeEsc d = some e) :
    (LeanGuard.Op.esc e).WellFormed ∧ LeanGuard.encodeOp (.esc e) = d := by
  unfold LeanGuard.decodeEsc at h
  split at h
  · simp only [bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨a, r1⟩, ht, hd⟩
    obtain ⟨rfl, rfl⟩ := done_eq_some hd
    obtain ⟨ha, hr'⟩ := takeN_eq_some ht
    exact ⟨ha, by simp [LeanGuard.encodeOp, hr']⟩
  · simp only [bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨hash, r1⟩, ht, hd⟩
    obtain ⟨rfl, rfl⟩ := done_eq_some hd
    obtain ⟨hh, hr'⟩ := takeN_eq_some ht
    exact ⟨hh, by simp [LeanGuard.encodeOp, hr']⟩
  · simp only [bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨ph, r1⟩, h1, ⟨pay, r2⟩, h2, ⟨salt, r3⟩, h3, ⟨n, r4⟩, h4, ⟨pr, r5⟩, h5, ⟨pv, r6⟩, h6, hd⟩
    dsimp only at h2 h3 h4 h5 h6 hd
    obtain ⟨rfl, rfl⟩ := done_eq_some hd
    obtain ⟨hph, hr⟩ := takeN_eq_some h1
    obtain ⟨hpay, hr1⟩ := takeN_eq_some h2
    obtain ⟨hsalt, hr2⟩ := takeN_eq_some h3
    obtain ⟨hn, hr3⟩ := readLE_eq_some h4
    obtain ⟨hpr, hr4⟩ := takeN_eq_some h5
    obtain ⟨hpv, hr5⟩ := takeN_eq_some h6
    refine ⟨⟨hph, hpay, hsalt, ?_, hpv⟩, ?_⟩
    · rw [hpr]; simpa using hn
    · simp [LeanGuard.encodeOp, hr, hr1, hr2, hr3, hr4, hr5, hpr]
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨trivial, rfl⟩
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨trivial, rfl⟩
  · simp only [bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨k, r1⟩, ht, hd⟩
    obtain ⟨rfl, rfl⟩ := done_eq_some hd
    obtain ⟨hk, hr'⟩ := takeN_eq_some ht
    exact ⟨hk, by simp [LeanGuard.encodeOp, hr']⟩
  · cases h

private theorem decodeAta_canonical {d : LeanGuard.Bytes} {op : LeanGuard.Op}
    (h : LeanGuard.decodeAta d = some op) :
    op.kind = .ata ∧ op.WellFormed ∧ LeanGuard.encodeOp op = d := by
  unfold LeanGuard.decodeAta at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, trivial, rfl⟩
  · cases h

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | system => exact decodeSystem_canonical h
  | token => exact decodeToken_canonical h
  | computeBudget => exact decodeComputeBudget_canonical h
  | escrow =>
    simp only [decodeOp, Option.map_eq_some_iff] at h
    rcases h with ⟨e, he, rfl⟩
    obtain ⟨hwf, henc⟩ := decodeEsc_canonical he
    exact ⟨rfl, hwf, henc⟩
  | ata => exact decodeAta_canonical h
  | memo =>
    simp only [decodeOp, Option.some.injEq] at h
    subst h
    exact ⟨rfl, trivial, rfl⟩
