import LeanGuard

namespace LeanGuard

/-- Canonical re-encoding of a compiled instruction. -/
def b034_encIx (ix : CIx) : Bytes :=
  encLE 1 ix.progIdx ++ encCompact ix.accts.length ++ ix.accts.map UInt8.ofNat ++
    encCompact ix.data.length ++ ix.data

/-- Canonical re-encoding of a message body. -/
def b034_encBody (m : Msg) : Bytes :=
  encLE 1 m.header.numSig ++ encLE 1 m.header.numROSigned ++
    encLE 1 m.header.numROUnsigned ++ encCompact m.keys.length ++ m.keys.flatten ++
    m.blockhash ++ encCompact m.ixs.length ++ (m.ixs.map b034_encIx).flatten

/-- Canonical re-encoding of a whole message. -/
def b034_encMsg (m : Msg) : Bytes :=
  (if m.versioned then [0x80] else []) ++ b034_encBody m ++
    (if m.versioned then [0] else [])

theorem b034_except_bind_ok {α β : Type} {x : Except Reason α}
    {f : α → Except Reason β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem b034_need_ok {α : Type} {o : Option α} {a : α} (h : need o = .ok a) :
    o = some a := by
  cases o with
  | none => cases h
  | some a' =>
    have h' : a' = a := by injection h
    subst h'; rfl

theorem b034_takeN_spec {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    k.length = w ∧ k ++ r = bs := by
  unfold takeN at h
  split at h
  · rename_i hle
    injection h with h1
    injection h1 with h2 h3
    subst h2; subst h3
    exact ⟨by simp [List.length_take, Nat.min_eq_left hle],
      List.take_append_drop w bs⟩
  · cases h

theorem b034_encLE_decLE (k : Bytes) : encLE k.length (decLE k) = k := by
  induction k with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [List.length_cons, encLE, decLE]
    have hmod : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
    have hdiv : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
    rw [hmod, hdiv]
    simp [ih]

theorem b034_readLE_spec {w : Nat} {bs r : Bytes} {n : Nat}
    (h : readLE w bs = some (n, r)) : encLE w n ++ r = bs := by
  unfold readLE at h
  obtain ⟨⟨k, r'⟩, hk, h2⟩ := Option.map_eq_some_iff.mp h
  injection h2 with h4 h5
  subst h4; subst h5
  obtain ⟨hlen, happ⟩ := b034_takeN_spec hk
  have henc : encLE w (decLE k) = k := by rw [← hlen]; exact b034_encLE_decLE k
  rw [henc]; exact happ

/-- `decCompact` only accepts the canonical encoding. -/
theorem b034_decCompact_spec {bs r : Bytes} {n : Nat}
    (h : decCompact bs = some (n, r)) : encCompact n ++ r = bs := by
  cases bs with
  | nil => simp [decCompact] at h
  | cons b0 r0 =>
    by_cases hb0 : b0 < 0x80
    · have hb0' : b0.toNat < 128 := hb0
      simp only [decCompact, hb0, ↓reduceIte] at h
      injection h with h1
      injection h1 with h2 h3
      subst h2; subst h3
      simp [encCompact, hb0']
    · have hb0' : 128 ≤ b0.toNat := by
        have h' : ¬ b0.toNat < 128 := hb0
        omega
      have hb0lt : b0.toNat < 256 := b0.toNat_lt
      cases r0 with
      | nil => simp [decCompact, hb0] at h
      | cons b1 r1 =>
        by_cases hb1 : b1 < 0x80
        · have hb1' : b1.toNat < 128 := hb1
          by_cases hb1z : b1 = 0
          · simp [decCompact, hb0, hb1z] at h
          · have hb1pos : 1 ≤ b1.toNat := by
              have hne : b1.toNat ≠ 0 := by
                intro hz
                apply hb1z
                have h'' : UInt8.ofNat b1.toNat = b1 := UInt8.ofNat_toNat
                rw [hz] at h''
                exact h''.symm
              omega
            simp only [decCompact, hb0, hb1, hb1z, ↓reduceIte] at h
            injection h with h1
            injection h1 with h2 h3
            subst h2; subst h3
            have hn1 : ¬ (b0.toNat - 0x80 + 128 * b1.toNat) < 0x80 := by omega
            have hn2 : (b0.toNat - 0x80 + 128 * b1.toNat) < 0x4000 := by omega
            have e1 : (b0.toNat - 0x80 + 128 * b1.toNat) % 128 + 128 = b0.toNat := by
              omega
            have e2 : (b0.toNat - 0x80 + 128 * b1.toNat) / 128 = b1.toNat := by omega
            simp only [encCompact, hn1, hn2, ↓reduceIte, e1, e2, UInt8.ofNat_toNat,
              List.cons_append, List.nil_append]
        · have hb1' : 128 ≤ b1.toNat := by
            have h' : ¬ b1.toNat < 128 := hb1
            omega
          have hb1lt : b1.toNat < 256 := b1.toNat_lt
          cases r1 with
          | nil => simp [decCompact, hb0, hb1] at h
          | cons b2 r2 =>
            by_cases hb2 : b2 = 0 ∨ b2 > 3
            · simp [decCompact, hb0, hb1, hb2] at h
            · have hb2' : 1 ≤ b2.toNat ∧ b2.toNat ≤ 3 := by
                have h1 : b2.toNat ≠ 0 := by
                  intro hz
                  apply hb2; left
                  have h'' : UInt8.ofNat b2.toNat = b2 := UInt8.ofNat_toNat
                  rw [hz] at h''
                  exact h''.symm
                have h2 : ¬ b2.toNat > 3 := fun hg => hb2 (Or.inr hg)
                omega
              simp only [decCompact, hb0, hb1, hb2, ↓reduceIte] at h
              injection h with h1
              injection h1 with h2 h3
              subst h2; subst h3
              have hn1 : ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) +
                  16384 * b2.toNat) < 0x80 := by omega
              have hn2 : ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) +
                  16384 * b2.toNat) < 0x4000 := by omega
              have e1 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) +
                  16384 * b2.toNat) % 128 + 128 = b0.toNat := by omega
              have e2 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) +
                  16384 * b2.toNat) / 128 % 128 + 128 = b1.toNat := by omega
              have e3 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) +
                  16384 * b2.toNat) / 16384 = b2.toNat := by omega
              simp only [encCompact, hn1, hn2, ↓reduceIte, e1, e2, e3,
                UInt8.ofNat_toNat, List.cons_append, List.nil_append]

theorem b034_readKeys_spec : ∀ {n : Nat} {bs : Bytes} {keys : List Pubkey} {r : Bytes},
    readKeys n bs = some (keys, r) → keys.length = n ∧ keys.flatten ++ r = bs := by
  intro n
  induction n with
  | zero =>
    intro bs keys r h
    simp only [readKeys, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro bs keys r h
    simp only [readKeys] at h
    obtain ⟨⟨k, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ks, r2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    injection h with h3
    injection h3 with h4 h5
    subst h4; subst h5
    obtain ⟨hlen, happ⟩ := b034_takeN_spec h1
    obtain ⟨hklen, hkapp⟩ := ih h2
    refine ⟨by simp [hklen], ?_⟩
    simp only [List.flatten_cons, List.append_assoc, hkapp]
    exact happ

theorem b034_map_ofNat_toNat : ∀ as : Bytes,
    (as.map UInt8.toNat).map UInt8.ofNat = as := by
  intro as
  induction as with
  | nil => rfl
  | cons a as ih => simp [ih]

theorem b034_readIx_spec {bs r : Bytes} {ix : CIx}
    (h : readIx bs = some (ix, r)) : b034_encIx ix ++ r = bs := by
  simp only [readIx] at h
  obtain ⟨⟨p, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨na, r2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨as, r3⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨nd, r4⟩, h4, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨d, r5⟩, h5, h⟩ := Option.bind_eq_some_iff.mp h
  injection h with h6
  injection h6 with h7 h8
  subst h7; subst h8
  obtain ⟨haslen, hasapp⟩ := b034_takeN_spec h3
  obtain ⟨hdlen, hdapp⟩ := b034_takeN_spec h5
  have e1 := b034_readLE_spec h1
  have e2 := b034_decCompact_spec h2
  have e4 := b034_decCompact_spec h4
  simp only [b034_encIx, List.length_map, haslen, hdlen, b034_map_ofNat_toNat,
    List.append_assoc, hdapp, e4, hasapp, e2]
  exact e1

theorem b034_readIxs_spec : ∀ {n : Nat} {bs : Bytes} {ixs : List CIx} {r : Bytes},
    readIxs n bs = some (ixs, r) →
    ixs.length = n ∧ (ixs.map b034_encIx).flatten ++ r = bs := by
  intro n
  induction n with
  | zero =>
    intro bs ixs r h
    simp only [readIxs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro bs ixs r h
    simp only [readIxs] at h
    obtain ⟨⟨ix, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ixs', r2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    injection h with h3
    injection h3 with h4 h5
    subst h4; subst h5
    have hix := b034_readIx_spec h1
    obtain ⟨hlen, happ⟩ := ih h2
    refine ⟨by simp [hlen], ?_⟩
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, happ]
    exact hix

theorem b034_decodeBody_spec {bs rest : Bytes} {hd : Header} {keys : List Pubkey}
    {bh : Bytes} {ixs : List CIx}
    (h : decodeBody bs = some (hd, keys, bh, ixs, rest)) :
    encLE 1 hd.numSig ++ encLE 1 hd.numROSigned ++ encLE 1 hd.numROUnsigned ++
      encCompact keys.length ++ keys.flatten ++ bh ++ encCompact ixs.length ++
      (ixs.map b034_encIx).flatten ++ rest = bs := by
  simp only [decodeBody] at h
  obtain ⟨⟨s, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ros, r2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨rou, r3⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨nk, r4⟩, h4, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ks, r5⟩, h5, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨bhh, r6⟩, h6, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ni, r7⟩, h7, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ixs', r8⟩, h8, h⟩ := Option.bind_eq_some_iff.mp h
  injection h with h9
  injection h9 with h10 h11
  injection h11 with h12 h13
  injection h13 with h14 h15
  injection h15 with h16 h17
  subst h10; subst h12; subst h14; subst h16; subst h17
  obtain ⟨hklen, hkapp⟩ := b034_readKeys_spec h5
  obtain ⟨hbhlen, hbhapp⟩ := b034_takeN_spec h6
  obtain ⟨hilen, hiapp⟩ := b034_readIxs_spec h8
  have e1 := b034_readLE_spec h1
  have e2 := b034_readLE_spec h2
  have e3 := b034_readLE_spec h3
  have e4 := b034_decCompact_spec h4
  have e7 := b034_decCompact_spec h7
  simp only [hklen, hilen, List.append_assoc, hiapp, e7, hbhapp, hkapp, e4, e3, e2]
  exact e1

theorem b034_lookupsTail_spec {r : Bytes} (h : lookupsTail r = .ok ()) : r = [0] := by
  unfold lookupsTail at h
  cases hc : decCompact r with
  | none => rw [hc] at h; cases h
  | some p =>
    obtain ⟨n, rest⟩ := p
    cases n with
    | zero =>
      cases rest with
      | nil =>
        have hspec := b034_decCompact_spec hc
        simpa [encCompact] using hspec.symm
      | cons x xs => rw [hc] at h; cases h
    | succ n => rw [hc] at h; cases h

/-- A decoded message re-encodes to exactly the bytes it was decoded from. -/
theorem b034_decodeMessage_spec {b : Bytes} {m : Msg}
    (h : decodeMessage b = .ok m) : b = b034_encMsg m := by
  cases b with
  | nil =>
    unfold decodeMessage at h
    obtain ⟨⟨versioned, r⟩, h1, h⟩ := b034_except_bind_ok h
    cases h1
  | cons b0 r =>
    by_cases hlt : b0 < 0x80
    · unfold decodeMessage at h
      simp only [hlt, ↓reduceIte] at h
      obtain ⟨⟨versioned, r'⟩, h1, h⟩ := b034_except_bind_ok h
      obtain ⟨⟨hd, keys, bh, ixs, rest⟩, h2, h⟩ := b034_except_bind_ok h
      have hbody := b034_need_ok h2
      injection h1 with h1'
      injection h1' with hv hr'
      subst hv; subst hr'
      split at h
      · rename_i hcontra
        cases hcontra
      · split at h
        · cases h
        · rename_i hrest
          have hrest' : rest = [] := by
            by_cases hr : rest = []
            · exact hr
            · exact absurd hr hrest
          subst hrest'
          have hm : m = ⟨false, hd, keys, bh, ixs⟩ := by
            injection h with h'
            exact h'.symm
          subst hm
          have hspec := b034_decodeBody_spec hbody
          simp only [List.append_nil] at hspec
          simp only [b034_encMsg, b034_encBody, Bool.false_eq_true, ↓reduceIte,
            List.nil_append, List.append_nil]
          exact hspec.symm
    · by_cases heq : b0 = 0x80
      · subst heq
        unfold decodeMessage at h
        simp only [hlt, ↓reduceIte] at h
        obtain ⟨⟨versioned, r'⟩, h1, h⟩ := b034_except_bind_ok h
        obtain ⟨⟨hd, keys, bh, ixs, rest⟩, h2, h⟩ := b034_except_bind_ok h
        have hbody := b034_need_ok h2
        injection h1 with h1'
        injection h1' with hv hr'
        subst hv; subst hr'
        split at h
        · obtain ⟨u, htail, h⟩ := b034_except_bind_ok h
          have hrest : rest = [0] := b034_lookupsTail_spec htail
          subst hrest
          have hm : m = ⟨true, hd, keys, bh, ixs⟩ := by
            injection h with h'
            exact h'.symm
          subst hm
          have hspec := b034_decodeBody_spec hbody
          simp only [List.append_assoc] at hspec
          simp only [b034_encMsg, b034_encBody, ↓reduceIte, List.cons_append,
            List.nil_append, List.append_assoc]
          exact congrArg (List.cons (0x80 : UInt8)) hspec.symm
        · rename_i hcontra
          cases hcontra rfl
      · unfold decodeMessage at h
        simp only [hlt, heq, ↓reduceIte] at h
        obtain ⟨⟨versioned, r'⟩, h1, h⟩ := b034_except_bind_ok h
        cases h1

theorem b034_decodeTx_spec {b : Bytes} {m : Msg} (h : decodeTx b = .ok m) :
    ∃ sigs : Bytes, sigs.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ b034_encMsg m := by
  unfold decodeTx at h
  obtain ⟨⟨ns, r1⟩, h1, h⟩ := b034_except_bind_ok h
  obtain ⟨⟨sigs, r2⟩, h2, h⟩ := b034_except_bind_ok h
  obtain ⟨m', h3, h⟩ := b034_except_bind_ok h
  have hcompact := b034_decCompact_spec (b034_need_ok h1)
  obtain ⟨hsiglen, hsigapp⟩ := b034_takeN_spec (b034_need_ok h2)
  have hmsg : r2 = b034_encMsg m' := b034_decodeMessage_spec h3
  split at h
  · cases h
  · rename_i hns
    have hns' : ns = m'.header.numSig := Decidable.of_not_not hns
    have hm : m' = m := by injection h
    subst hm
    refine ⟨sigs, ?_, ?_⟩
    · rw [hsiglen, hns']
    · rw [← hcompact, ← hsigapp, hmsg, hns', List.append_assoc]

end LeanGuard

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  obtain ⟨sigs, hlen, hb⟩ := LeanGuard.b034_decodeTx_spec h
  obtain ⟨sigs', hlen', hb'⟩ := LeanGuard.b034_decodeTx_spec h'
  exact ⟨sigs, sigs', LeanGuard.b034_encMsg m, hlen, hlen', hb, hb'⟩
