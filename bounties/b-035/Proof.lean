import LeanGuard

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  have encLE_decLE : ∀ (w : Nat) (k : Bytes), k.length = w → encLE w (decLE k) = k := by
    intro w
    induction w with
    | zero => intro k hk; cases k with
      | nil => rfl
      | cons b bs => simp at hk
    | succ w ih =>
      intro k hk
      cases k with
      | nil => simp at hk
      | cons b bs =>
        have hlen : bs.length = w := by simpa using hk
        have hb : b.toNat < 256 := b.toNat_lt
        have hmod : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
        have hdiv : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
        simp only [decLE, encLE, hmod, hdiv, ih bs hlen]
        congr 1
        exact UInt8.ofNat_toNat

  have decLE_lt : ∀ k : Bytes, decLE k < 256 ^ k.length := by
    intro k
    induction k with
    | nil => simp [decLE]
    | cons b bs ih =>
      have hb : b.toNat < 256 := b.toNat_lt
      simp only [decLE, List.length_cons]
      rw [Nat.pow_succ]
      omega

  have takeN_inv {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
      k.length = w ∧ bs = k ++ r := by
    unfold takeN at h
    split at h
    · rename_i hle
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      constructor
      · simp [List.length_take, Nat.min_eq_left hle]
      · exact (List.take_append_drop w bs).symm
    · simp at h

  have readLE_inv {w : Nat} {bs r : Bytes} {n : Nat} (h : readLE w bs = some (n, r)) :
      n < 256 ^ w ∧ bs = encLE w n ++ r := by
    unfold readLE at h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨⟨k, r'⟩, htake, heq⟩ := h
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨hklen, hbs⟩ := takeN_inv htake
    constructor
    · have := decLE_lt k
      rw [hklen] at this
      exact this
    · rw [hbs, encLE_decLE w k hklen]

  have done_inv {α : Type} {a op : α} {r : Bytes} (h : done a r = some op) : r = [] ∧ a = op := by
    unfold done at h
    split at h
    · rename_i hr
      simp only [Option.some.injEq] at h
      exact ⟨hr, h⟩
    · simp at h
  have read_done_inv : ∀ {w : Nat} {r : Bytes} {op : Op} {mk : Nat → Op},
      (do let (a, r') ← readLE w r; done (mk a) r') = some op →
      ∃ a, op = mk a ∧ a < 256 ^ w ∧ r = encLE w a := by
    intro w r op mk h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, r'⟩, hread, hdone⟩ := h
    obtain ⟨hr', rfl⟩ := done_inv hdone
    obtain ⟨ha, hr⟩ := readLE_inv hread
    subst hr'
    exact ⟨a, rfl, ha, by simpa using hr⟩
  have read_read_done_inv : ∀ {w1 w2 : Nat} {r : Bytes} {op : Op} {mk : Nat → Nat → Op},
      (do let (a, r1) ← readLE w1 r; let (d, r2) ← readLE w2 r1; done (mk a d) r2) = some op →
      ∃ a d, op = mk a d ∧ a < 256 ^ w1 ∧ d < 256 ^ w2 ∧ r = encLE w1 a ++ encLE w2 d := by
    intro w1 w2 r op mk h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, r1⟩, h1, ⟨d, r2⟩, h2, hdone⟩ := h
    dsimp only at h1 h2 hdone
    obtain ⟨hr2, rfl⟩ := done_inv hdone
    obtain ⟨ha, hr⟩ := readLE_inv h1
    obtain ⟨hd, hr1⟩ := readLE_inv h2
    subst hr2
    exact ⟨a, d, rfl, ha, hd, by rw [hr, hr1]; simp⟩
  have take_done_inv : ∀ {w : Nat} {r : Bytes} {e : EscOp} {mk : Bytes → EscOp},
      (do let (a, r') ← takeN w r; done (mk a) r') = some e →
      ∃ a, e = mk a ∧ a.length = w ∧ r = a := by
    intro w r e mk h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, r'⟩, htake, hdone⟩ := h
    obtain ⟨hr', rfl⟩ := done_inv hdone
    obtain ⟨ha, hr⟩ := takeN_inv htake
    subst hr'
    exact ⟨a, rfl, ha, by simpa using hr⟩
  have e1 : (256 : Nat) ^ 1 = 2 ^ 8 := by decide
  have e4 : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
  have e8 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  cases k with
  | system =>
    change decodeSystem d = some op at h
    unfold decodeSystem at h
    split at h
    · obtain ⟨a, rfl, ha, hr⟩ := read_done_inv h
      subst hr
      exact ⟨rfl, by show a < 2 ^ 64; omega, rfl⟩
    · simp at h
  | token =>
    change decodeToken d = some op at h
    unfold decodeToken at h
    split at h
    · obtain ⟨a, rfl, ha, hr⟩ := read_done_inv h
      subst hr
      exact ⟨rfl, by show a < 2 ^ 64; omega, rfl⟩
    · obtain ⟨a, d, rfl, ha, hd, hr⟩ := read_read_done_inv h
      subst hr
      exact ⟨rfl, by show a < 2 ^ 64 ∧ d < 2 ^ 8; constructor <;> omega, rfl⟩
    · obtain ⟨a, rfl, ha, hr⟩ := read_done_inv h
      subst hr
      exact ⟨rfl, by show a < 2 ^ 64; omega, rfl⟩
    · obtain ⟨a, d, rfl, ha, hd, hr⟩ := read_read_done_inv h
      subst hr
      exact ⟨rfl, by show a < 2 ^ 64 ∧ d < 2 ^ 8; constructor <;> omega, rfl⟩
    · -- tokSetAuthority
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨t, r1⟩, htread, ⟨kk, r2⟩, hkey, hdone⟩ := h
      dsimp only at htread hkey hdone
      obtain ⟨hr2, rfl⟩ := done_inv hdone
      obtain ⟨ht, hr⟩ := readLE_inv htread
      subst hr2
      unfold decodeOptKey at hkey
      split at hkey
      · simp only [Option.some.injEq, Prod.mk.injEq] at hkey
        obtain ⟨rfl, rfl⟩ := hkey
        subst hr
        refine ⟨rfl, ?_, ?_⟩
        · show t < 2 ^ 8 ∧ ∀ key, (none : Option Pubkey) = some key → key.length = 32
          exact ⟨by omega, fun key hkk => by simp at hkk⟩
        · simp [encodeOp]
      · rw [Option.map_eq_some_iff] at hkey
        obtain ⟨⟨key, r''⟩, htake, heq⟩ := hkey
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        obtain ⟨hklen, hr'⟩ := takeN_inv htake
        subst hr'
        subst hr
        refine ⟨rfl, ?_, ?_⟩
        · show t < 2 ^ 8 ∧ ∀ key', (some key : Option Pubkey) = some key' → key'.length = 32
          refine ⟨by omega, fun key' hkk => ?_⟩
          simp only [Option.some.injEq] at hkk
          subst hkk
          exact hklen
        · simp [encodeOp]
      · simp at hkey
    · obtain ⟨hr, rfl⟩ := done_inv h
      subst hr
      exact ⟨rfl, trivial, rfl⟩
    · obtain ⟨a, rfl, ha, hr⟩ := read_done_inv h
      subst hr
      exact ⟨rfl, by show a < 2 ^ 64; omega, rfl⟩
    · obtain ⟨a, d, rfl, ha, hd, hr⟩ := read_read_done_inv h
      subst hr
      exact ⟨rfl, by show a < 2 ^ 64 ∧ d < 2 ^ 8; constructor <;> omega, rfl⟩
    · simp at h
  | computeBudget =>
    change decodeComputeBudget d = some op at h
    unfold decodeComputeBudget at h
    split at h
    · obtain ⟨a, rfl, ha, hr⟩ := read_done_inv h
      subst hr
      exact ⟨rfl, by show a < 2 ^ 32; omega, rfl⟩
    · obtain ⟨a, rfl, ha, hr⟩ := read_done_inv h
      subst hr
      exact ⟨rfl, by show a < 2 ^ 64; omega, rfl⟩
    · simp at h
  | escrow =>
    change (decodeEsc d).map Op.esc = some op at h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    unfold decodeEsc at he
    split at he
    · obtain ⟨a, rfl, ha, hr⟩ := take_done_inv he
      subst hr
      exact ⟨rfl, ha, rfl⟩
    · obtain ⟨a, rfl, ha, hr⟩ := take_done_inv he
      subst hr
      exact ⟨rfl, ha, rfl⟩
    · -- release
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨⟨ph, r1⟩, h1, ⟨pay, r2⟩, h2, ⟨salt, r3⟩, h3, ⟨n, r4⟩, h4,
        ⟨pr, r5⟩, h5, ⟨pv, r6⟩, h6, hdone⟩ := he
      dsimp only at h1 h2 h3 h4 h5 h6 hdone
      obtain ⟨hr6, rfl⟩ := done_inv hdone
      obtain ⟨hphlen, hr0⟩ := takeN_inv h1
      obtain ⟨hpaylen, hr1⟩ := takeN_inv h2
      obtain ⟨hsaltlen, hr2⟩ := takeN_inv h3
      obtain ⟨hn, hr3⟩ := readLE_inv h4
      obtain ⟨hprlen, hr4⟩ := takeN_inv h5
      obtain ⟨hpvlen, hr5⟩ := takeN_inv h6
      subst hr6
      subst hr5
      subst hr4
      subst hr3
      subst hr2
      subst hr1
      subst hr0
      refine ⟨rfl, ?_, ?_⟩
      · show ph.length = 32 ∧ pay.length = 32 ∧ salt.length = 32 ∧
          pr.length < 2 ^ 32 ∧ pv.length = 105
        exact ⟨hphlen, hpaylen, hsaltlen, by omega, hpvlen⟩
      · simp [encodeOp, hprlen]
    · simp only [Option.some.injEq] at he
      subst he
      exact ⟨rfl, trivial, rfl⟩
    · simp only [Option.some.injEq] at he
      subst he
      exact ⟨rfl, trivial, rfl⟩
    · obtain ⟨a, rfl, ha, hr⟩ := take_done_inv he
      subst hr
      exact ⟨rfl, ha, rfl⟩
    · simp at he
  | ata =>
    change decodeAta d = some op at h
    unfold decodeAta at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨rfl, trivial, rfl⟩
    · simp at h
  | memo =>
    change (some (Op.memo d) : Option Op) = some op at h
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, trivial, rfl⟩
