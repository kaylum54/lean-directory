import LeanGuard

namespace LeanGuard

theorem takeN_spec {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    k.length = w ∧ k ++ r = bs := by
  unfold takeN at h
  split at h
  · rename_i hle
    injection h with h1
    injection h1 with h2 h3
    subst h2; subst h3
    constructor
    · simp [List.length_take, Nat.min_eq_left hle]
    · exact List.take_append_drop w bs
  · cases h

theorem encLE_decLE (k : Bytes) : encLE k.length (decLE k) = k := by
  induction k with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [List.length_cons, encLE, decLE]
    have hmod : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
    have hdiv : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
    rw [hmod, hdiv]
    simp [ih]

theorem decLE_lt (k : Bytes) : decLE k < 256 ^ k.length := by
  induction k with
  | nil => simp [decLE]
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [List.length_cons, decLE, Nat.pow_succ]
    omega

theorem readLE_spec {w : Nat} {bs r : Bytes} {n : Nat} (h : readLE w bs = some (n, r)) :
    n < 256 ^ w ∧ encLE w n ++ r = bs := by
  unfold readLE at h
  obtain ⟨⟨k, r'⟩, hk, h2⟩ := Option.map_eq_some_iff.mp h
  injection h2 with h4 h5
  subst h4; subst h5
  obtain ⟨hlen, happ⟩ := takeN_spec hk
  constructor
  · have := decLE_lt k
    rwa [hlen] at this
  · have : encLE w (decLE k) = k := by rw [← hlen]; exact encLE_decLE k
    rw [this]; exact happ

theorem done_spec {α : Type} {a op : α} {r : Bytes} (h : done a r = some op) : r = [] ∧ a = op := by
  unfold done at h
  split at h
  · rename_i hr
    injection h with h1
    exact ⟨hr, h1⟩
  · cases h

theorem decodeOptKey_spec {bs r : Bytes} {k : Option Pubkey}
    (h : decodeOptKey bs = some (k, r)) :
    (k = none ∧ bs = 0 :: r) ∨ ∃ key, k = some key ∧ key.length = 32 ∧ bs = 1 :: (key ++ r) := by
  cases bs with
  | nil => simp [decodeOptKey] at h
  | cons a bs =>
    by_cases ha : a = 0
    · subst ha
      simp [decodeOptKey] at h
      obtain ⟨h1, h2⟩ := h
      subst h1; subst h2
      exact Or.inl ⟨rfl, rfl⟩
    by_cases hb : a = 1
    · subst hb
      have h' : (takeN 32 bs).map (fun x => (some x.1, x.2)) = some (k, r) := h
      obtain ⟨⟨key, r'⟩, hk, h2⟩ := Option.map_eq_some_iff.mp h'
      simp only [] at h2
      injection h2 with h4 h5
      subst h4; subst h5
      obtain ⟨hlen, happ⟩ := takeN_spec hk
      exact Or.inr ⟨key, rfl, hlen, by rw [← happ]⟩
    · simp [decodeOptKey, ha, hb] at h


theorem decodeToken_spec {d : Bytes} {op : Op} (h : decodeToken d = some op) :
    op.kind = .token ∧ op.WellFormed ∧ encodeOp op = d := by
  cases d with
  | nil => simp [decodeToken] at h
  | cons a r =>
    by_cases ha : a = 3
    · subst ha
      simp only [decodeToken] at h
      obtain ⟨⟨n, r1⟩, hread, hdone⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hr1, hop⟩ := done_spec hdone
      subst hr1; subst hop
      obtain ⟨hn, henc⟩ := readLE_spec hread
      simp at henc
      subst henc
      exact ⟨rfl, by show n < 2 ^ 64; omega, rfl⟩
    by_cases ha : a = 12
    · subst ha
      simp only [decodeToken] at h
      obtain ⟨⟨n, r1⟩, hread, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨m, r2⟩, hread2, hdone⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hr2, hop⟩ := done_spec hdone
      subst hr2; subst hop
      obtain ⟨hn, henc⟩ := readLE_spec hread
      obtain ⟨hm, henc2⟩ := readLE_spec hread2
      simp at henc2
      subst henc2; subst henc
      exact ⟨rfl, ⟨by omega, by omega⟩, rfl⟩
    by_cases ha : a = 4
    · subst ha
      simp only [decodeToken] at h
      obtain ⟨⟨n, r1⟩, hread, hdone⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hr1, hop⟩ := done_spec hdone
      subst hr1; subst hop
      obtain ⟨hn, henc⟩ := readLE_spec hread
      simp at henc
      subst henc
      exact ⟨rfl, by show n < 2 ^ 64; omega, rfl⟩
    by_cases ha : a = 13
    · subst ha
      simp only [decodeToken] at h
      obtain ⟨⟨n, r1⟩, hread, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨m, r2⟩, hread2, hdone⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hr2, hop⟩ := done_spec hdone
      subst hr2; subst hop
      obtain ⟨hn, henc⟩ := readLE_spec hread
      obtain ⟨hm, henc2⟩ := readLE_spec hread2
      simp at henc2
      subst henc2; subst henc
      exact ⟨rfl, ⟨by omega, by omega⟩, rfl⟩
    by_cases ha : a = 6
    · subst ha
      simp only [decodeToken] at h
      obtain ⟨⟨t, r1⟩, hread, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, r2⟩, hkey, hdone⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hr2, hop⟩ := done_spec hdone
      subst hr2; subst hop
      obtain ⟨ht, henc⟩ := readLE_spec hread
      rcases decodeOptKey_spec hkey with ⟨hk, hr1⟩ | ⟨key, hk, hlen, hr1⟩
      · subst hk; subst hr1
        refine ⟨rfl, ⟨by omega, by simp⟩, ?_⟩
        rw [← henc]; simp [encodeOp]
      · subst hk; subst hr1
        refine ⟨rfl, ⟨by omega, ?_⟩, ?_⟩
        · intro key' hk'
          injection hk' with hk'
          subst hk'; exact hlen
        · rw [← henc]; simp [encodeOp]
    by_cases ha : a = 9
    · subst ha
      simp only [decodeToken] at h
      obtain ⟨hr, hop⟩ := done_spec h
      subst hr; subst hop
      exact ⟨rfl, trivial, rfl⟩
    by_cases ha : a = 8
    · subst ha
      simp only [decodeToken] at h
      obtain ⟨⟨n, r1⟩, hread, hdone⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hr1, hop⟩ := done_spec hdone
      subst hr1; subst hop
      obtain ⟨hn, henc⟩ := readLE_spec hread
      simp at henc
      subst henc
      exact ⟨rfl, by show n < 2 ^ 64; omega, rfl⟩
    by_cases ha : a = 15
    · subst ha
      simp only [decodeToken] at h
      obtain ⟨⟨n, r1⟩, hread, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨m, r2⟩, hread2, hdone⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hr2, hop⟩ := done_spec hdone
      subst hr2; subst hop
      obtain ⟨hn, henc⟩ := readLE_spec hread
      obtain ⟨hm, henc2⟩ := readLE_spec hread2
      simp at henc2
      subst henc2; subst henc
      exact ⟨rfl, ⟨by omega, by omega⟩, rfl⟩
    · -- need all ne hyps; they were shadowed... see error
      simp_all [decodeToken]

theorem decodeSystem_spec {d : Bytes} {op : Op} (h : decodeSystem d = some op) :
    op.kind = .system ∧ op.WellFormed ∧ encodeOp op = d := by
  cases d with
  | nil => simp [decodeSystem] at h
  | cons a d =>
    cases d with
    | nil => simp [decodeSystem] at h
    | cons b d =>
      cases d with
      | nil => simp [decodeSystem] at h
      | cons c d =>
        cases d with
        | nil => simp [decodeSystem] at h
        | cons e r =>
          by_cases ha : a = 2
          · by_cases hb : b = 0
            · by_cases hc : c = 0
              · by_cases he : e = 0
                · subst ha; subst hb; subst hc; subst he
                  simp only [decodeSystem] at h
                  obtain ⟨⟨n, r1⟩, hread, hdone⟩ := Option.bind_eq_some_iff.mp h
                  obtain ⟨hr1, hop⟩ := done_spec hdone
                  subst hr1; subst hop
                  obtain ⟨hn, henc⟩ := readLE_spec hread
                  simp at henc
                  subst henc
                  exact ⟨rfl, by show n < 2 ^ 64; omega, rfl⟩
                · simp_all [decodeSystem]
              · simp_all [decodeSystem]
            · simp_all [decodeSystem]
          · simp_all [decodeSystem]

theorem decodeComputeBudget_spec {d : Bytes} {op : Op} (h : decodeComputeBudget d = some op) :
    op.kind = .computeBudget ∧ op.WellFormed ∧ encodeOp op = d := by
  cases d with
  | nil => simp [decodeComputeBudget] at h
  | cons a r =>
    by_cases ha : a = 2
    · subst ha
      simp only [decodeComputeBudget] at h
      obtain ⟨⟨n, r1⟩, hread, hdone⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hr1, hop⟩ := done_spec hdone
      subst hr1; subst hop
      obtain ⟨hn, henc⟩ := readLE_spec hread
      simp at henc
      subst henc
      exact ⟨rfl, by show n < 2 ^ 32; omega, rfl⟩
    by_cases ha : a = 3
    · subst ha
      simp only [decodeComputeBudget] at h
      obtain ⟨⟨n, r1⟩, hread, hdone⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hr1, hop⟩ := done_spec hdone
      subst hr1; subst hop
      obtain ⟨hn, henc⟩ := readLE_spec hread
      simp at henc
      subst henc
      exact ⟨rfl, by show n < 2 ^ 64; omega, rfl⟩
    · simp_all [decodeComputeBudget]

theorem decodeAta_spec {d : Bytes} {op : Op} (h : decodeAta d = some op) :
    op.kind = .ata ∧ op.WellFormed ∧ encodeOp op = d := by
  cases d with
  | nil => simp [decodeAta] at h
  | cons a r =>
    by_cases ha : a = 1
    · subst ha
      cases r with
      | nil =>
        simp [decodeAta] at h
        subst h
        exact ⟨rfl, trivial, rfl⟩
      | cons x xs => simp [decodeAta] at h
    · cases r with
      | nil => simp_all [decodeAta]
      | cons x xs => simp [decodeAta] at h

theorem decodeEsc_spec {d : Bytes} {e : EscOp} (h : decodeEsc d = some e) :
    (Op.esc e).WellFormed ∧ encodeOp (.esc e) = d := by
  cases d with
  | nil => simp [decodeEsc] at h
  | cons a r =>
    by_cases ha : a = 0
    · subst ha
      simp only [decodeEsc] at h
      obtain ⟨⟨args, r1⟩, htake, hdone⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hr1, hop⟩ := done_spec hdone
      subst hr1; subst hop
      obtain ⟨hlen, happ⟩ := takeN_spec htake
      simp at happ
      subst happ
      exact ⟨hlen, rfl⟩
    by_cases ha : a = 1
    · subst ha
      simp only [decodeEsc] at h
      obtain ⟨⟨key, r1⟩, htake, hdone⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hr1, hop⟩ := done_spec hdone
      subst hr1; subst hop
      obtain ⟨hlen, happ⟩ := takeN_spec htake
      simp at happ
      subst happ
      exact ⟨hlen, rfl⟩
    by_cases ha : a = 2
    · subst ha
      simp only [decodeEsc] at h
      obtain ⟨⟨ph, r1⟩, htake1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨pay, r2⟩, htake2, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨salt, r3⟩, htake3, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨n, r4⟩, hread, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨proof, r5⟩, htake4, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨pv, r6⟩, htake5, hdone⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hr6, hop⟩ := done_spec hdone
      subst hr6; subst hop
      obtain ⟨hlen1, happ1⟩ := takeN_spec htake1
      obtain ⟨hlen2, happ2⟩ := takeN_spec htake2
      obtain ⟨hlen3, happ3⟩ := takeN_spec htake3
      obtain ⟨hn, henc⟩ := readLE_spec hread
      obtain ⟨hlen4, happ4⟩ := takeN_spec htake4
      obtain ⟨hlen5, happ5⟩ := takeN_spec htake5
      simp at happ5
      subst happ5; subst happ4; subst henc; subst happ3; subst happ2; subst happ1
      subst hlen4
      exact ⟨⟨hlen1, hlen2, hlen3, by omega, hlen5⟩, rfl⟩
    by_cases ha : a = 3
    · subst ha
      cases r with
      | nil =>
        simp [decodeEsc] at h
        subst h
        exact ⟨trivial, rfl⟩
      | cons x xs => simp [decodeEsc] at h
    by_cases ha : a = 4
    · subst ha
      cases r with
      | nil =>
        simp [decodeEsc] at h
        subst h
        exact ⟨trivial, rfl⟩
      | cons x xs => simp [decodeEsc] at h
    by_cases ha : a = 5
    · subst ha
      simp only [decodeEsc] at h
      obtain ⟨⟨key, r1⟩, htake, hdone⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hr1, hop⟩ := done_spec hdone
      subst hr1; subst hop
      obtain ⟨hlen, happ⟩ := takeN_spec htake
      simp at happ
      subst happ
      exact ⟨hlen, rfl⟩
    · simp_all [decodeEsc]

end LeanGuard

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | system => exact decodeSystem_spec h
  | token => exact decodeToken_spec h
  | computeBudget => exact decodeComputeBudget_spec h
  | escrow =>
    obtain ⟨e, he, hop⟩ := Option.map_eq_some_iff.mp h
    subst hop
    obtain ⟨hwf, henc⟩ := decodeEsc_spec he
    exact ⟨rfl, hwf, henc⟩
  | ata => exact decodeAta_spec h
  | memo =>
    injection h with hop
    subst hop
    exact ⟨rfl, trivial, rfl⟩
