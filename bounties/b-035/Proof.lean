import LeanGuard

private theorem decLE_lt (bs : LeanGuard.Bytes) : LeanGuard.decLE bs < 256 ^ bs.length := by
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
    simp only [LeanGuard.decLE, List.length_cons, LeanGuard.encLE]
    have hb : b.toNat < 256 := b.toNat_lt
    have hmod : (b.toNat + 256 * LeanGuard.decLE bs) % 256 = b.toNat := by omega
    have hdiv : (b.toNat + 256 * LeanGuard.decLE bs) / 256 = LeanGuard.decLE bs := by omega
    rw [hmod, hdiv, ih]
    simp

private theorem takeN_eq_some {w : Nat} {bs k r : LeanGuard.Bytes}
    (h : LeanGuard.takeN w bs = some (k, r)) :
    k.length = w ∧ k ++ r = bs := by
  unfold LeanGuard.takeN at h
  split at h
  · cases h
    exact ⟨by simp [*], List.take_append_drop w bs⟩
  · cases h

private theorem readLE_eq_some {w : Nat} {bs r : LeanGuard.Bytes} {n : Nat}
    (h : LeanGuard.readLE w bs = some (n, r)) :
    n < 256 ^ w ∧ LeanGuard.encLE w n ++ r = bs := by
  unfold LeanGuard.readLE at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨k, r'⟩, htake, hEq⟩ := h
  cases hEq
  obtain ⟨hlen, happ⟩ := takeN_eq_some htake
  refine ⟨?_, ?_⟩
  · rw [← hlen]; exact decLE_lt k
  · rw [← hlen, encLE_decLE, happ]

private theorem done_eq_some {α : Type} {a b : α} {r : LeanGuard.Bytes}
    (h : LeanGuard.done a r = some b) :
    a = b ∧ r = [] := by
  unfold LeanGuard.done at h
  split at h
  · cases h; exact ⟨rfl, ‹_›⟩
  · cases h

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | system =>
    simp only [decodeOp, decodeSystem] at h
    split at h
    · simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨n, r1⟩, hr, hd⟩ := h
      obtain ⟨rfl, rfl⟩ := done_eq_some hd
      obtain ⟨hn, henc⟩ := readLE_eq_some hr
      simp only [List.append_nil] at henc
      refine ⟨rfl, ?_, ?_⟩
      · simpa [Op.WellFormed] using hn
      · simp [encodeOp, henc]
    · cases h
  | token =>
    simp only [decodeOp, decodeToken] at h
    split at h
    · simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨a, r1⟩, hr, hd⟩ := h
      obtain ⟨rfl, rfl⟩ := done_eq_some hd
      obtain ⟨ha, henc⟩ := readLE_eq_some hr
      simp only [List.append_nil] at henc
      exact ⟨rfl, by simpa [Op.WellFormed] using ha, by simp [encodeOp, henc]⟩
    · simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨a, r1⟩, hr1, ⟨d', r2⟩, hr2, hd⟩ := h
      obtain ⟨rfl, rfl⟩ := done_eq_some hd
      obtain ⟨ha, henc1⟩ := readLE_eq_some hr1
      obtain ⟨hd', henc2⟩ := readLE_eq_some hr2
      simp only [List.append_nil] at henc2
      exact ⟨rfl, ⟨by simpa using ha, by simpa using hd'⟩, by simp [encodeOp, henc2, henc1]⟩
    · simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨a, r1⟩, hr, hd⟩ := h
      obtain ⟨rfl, rfl⟩ := done_eq_some hd
      obtain ⟨ha, henc⟩ := readLE_eq_some hr
      simp only [List.append_nil] at henc
      exact ⟨rfl, by simpa [Op.WellFormed] using ha, by simp [encodeOp, henc]⟩
    · simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨a, r1⟩, hr1, ⟨d', r2⟩, hr2, hd⟩ := h
      obtain ⟨rfl, rfl⟩ := done_eq_some hd
      obtain ⟨ha, henc1⟩ := readLE_eq_some hr1
      obtain ⟨hd', henc2⟩ := readLE_eq_some hr2
      simp only [List.append_nil] at henc2
      exact ⟨rfl, ⟨by simpa using ha, by simpa using hd'⟩, by simp [encodeOp, henc2, henc1]⟩
    · simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨t, r1⟩, hr1, ⟨ok, r2⟩, hok, hd⟩ := h
      obtain ⟨rfl, rfl⟩ := done_eq_some hd
      obtain ⟨ht, henc1⟩ := readLE_eq_some hr1
      unfold decodeOptKey at hok
      split at hok
      · simp only [Option.some.injEq, Prod.mk.injEq] at hok
        obtain ⟨rfl, rfl⟩ := hok
        exact ⟨rfl, ⟨by simpa using ht, fun _ h' => by cases h'⟩, by simp_all [encodeOp]⟩
      · simp only [Option.map_eq_some_iff] at hok
        obtain ⟨⟨key, r4⟩, htake, hEq⟩ := hok
        cases hEq
        obtain ⟨hlen, happ⟩ := takeN_eq_some htake
        simp only [List.append_nil] at happ
        exact ⟨rfl, ⟨by simpa using ht, fun key' h' => by cases h'; exact hlen⟩,
          by simp_all [encodeOp]⟩
      · cases hok
    · obtain ⟨rfl, rfl⟩ := done_eq_some h
      exact ⟨rfl, trivial, rfl⟩
    · simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨a, r1⟩, hr, hd⟩ := h
      obtain ⟨rfl, rfl⟩ := done_eq_some hd
      obtain ⟨ha, henc⟩ := readLE_eq_some hr
      simp only [List.append_nil] at henc
      exact ⟨rfl, by simpa [Op.WellFormed] using ha, by simp [encodeOp, henc]⟩
    · simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨a, r1⟩, hr1, ⟨d', r2⟩, hr2, hd⟩ := h
      obtain ⟨rfl, rfl⟩ := done_eq_some hd
      obtain ⟨ha, henc1⟩ := readLE_eq_some hr1
      obtain ⟨hd', henc2⟩ := readLE_eq_some hr2
      simp only [List.append_nil] at henc2
      exact ⟨rfl, ⟨by simpa using ha, by simpa using hd'⟩, by simp [encodeOp, henc2, henc1]⟩
    · cases h
  | computeBudget =>
    simp only [decodeOp, decodeComputeBudget] at h
    split at h
    · simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨u, r1⟩, hr, hd⟩ := h
      obtain ⟨rfl, rfl⟩ := done_eq_some hd
      obtain ⟨hu, henc⟩ := readLE_eq_some hr
      simp only [List.append_nil] at henc
      exact ⟨rfl, by simpa [Op.WellFormed] using hu, by simp [encodeOp, henc]⟩
    · simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨p, r1⟩, hr, hd⟩ := h
      obtain ⟨rfl, rfl⟩ := done_eq_some hd
      obtain ⟨hp, henc⟩ := readLE_eq_some hr
      simp only [List.append_nil] at henc
      exact ⟨rfl, by simpa [Op.WellFormed] using hp, by simp [encodeOp, henc]⟩
    · cases h
  | escrow =>
    simp only [decodeOp, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    unfold decodeEsc at he
    split at he
    · simp only [bind, Option.bind_eq_some_iff] at he
      obtain ⟨⟨a, r1⟩, htake, hd⟩ := he
      obtain ⟨rfl, rfl⟩ := done_eq_some hd
      obtain ⟨hlen, happ⟩ := takeN_eq_some htake
      simp only [List.append_nil] at happ
      exact ⟨rfl, hlen, by simp [encodeOp, happ]⟩
    · simp only [bind, Option.bind_eq_some_iff] at he
      obtain ⟨⟨hh, r1⟩, htake, hd⟩ := he
      obtain ⟨rfl, rfl⟩ := done_eq_some hd
      obtain ⟨hlen, happ⟩ := takeN_eq_some htake
      simp only [List.append_nil] at happ
      exact ⟨rfl, hlen, by simp [encodeOp, happ]⟩
    · simp only [bind, Option.bind_eq_some_iff] at he
      obtain ⟨⟨ph, r1⟩, h1, ⟨pay, r2⟩, h2, ⟨salt, r3⟩, h3, ⟨n, r4⟩, h4, ⟨pr, r5⟩, h5, ⟨pv, r6⟩, h6, hd⟩ := he
      obtain ⟨rfl, rfl⟩ := done_eq_some hd
      obtain ⟨l1, a1⟩ := takeN_eq_some h1
      obtain ⟨l2, a2⟩ := takeN_eq_some h2
      obtain ⟨l3, a3⟩ := takeN_eq_some h3
      obtain ⟨hn, a4⟩ := readLE_eq_some h4
      obtain ⟨l5, a5⟩ := takeN_eq_some h5
      obtain ⟨l6, a6⟩ := takeN_eq_some h6
      simp only [List.append_nil] at a6
      refine ⟨rfl, ⟨l1, l2, l3, ?_, l6⟩, ?_⟩
      · rw [l5]; simpa using hn
      · simp only [encodeOp, l5, a6, a5, a4, a3, a2, a1]
    · simp only [Option.some.injEq] at he
      subst he
      exact ⟨rfl, trivial, rfl⟩
    · simp only [Option.some.injEq] at he
      subst he
      exact ⟨rfl, trivial, rfl⟩
    · simp only [bind, Option.bind_eq_some_iff] at he
      obtain ⟨⟨key, r1⟩, htake, hd⟩ := he
      obtain ⟨rfl, rfl⟩ := done_eq_some hd
      obtain ⟨hlen, happ⟩ := takeN_eq_some htake
      simp only [List.append_nil] at happ
      exact ⟨rfl, hlen, by simp [encodeOp, happ]⟩
    · cases he
  | ata =>
    simp only [decodeOp, decodeAta] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨rfl, trivial, rfl⟩
    · cases h
  | memo =>
    simp only [decodeOp, Option.some.injEq] at h
    subst h
    exact ⟨rfl, trivial, rfl⟩
