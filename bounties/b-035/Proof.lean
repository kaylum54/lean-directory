import LeanGuard

namespace LeanGuard

theorem encLE_decLE : ∀ {w : Nat} {k : Bytes}, k.length = w → encLE w (decLE k) = k := by
  intro w
  induction w with
  | zero =>
    intro k hk
    cases k with
    | nil => rfl
    | cons b bs => simp at hk
  | succ w ih =>
    intro k hk
    cases k with
    | nil => simp at hk
    | cons b bs =>
      have hbs : bs.length = w := by simpa using hk
      have hb : b.toNat < 256 := by have h8 := UInt8.toNat_lt b; omega
      have hmod : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
      have hdiv : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
      simp [encLE, decLE, hmod, hdiv, ih hbs]

theorem decLE_lt (k : Bytes) : decLE k < 256 ^ k.length := by
  induction k with
  | nil => simp [decLE]
  | cons b bs ih =>
    have hb : b.toNat < 256 := by have h8 := UInt8.toNat_lt b; omega
    have hpos : 0 < 256 ^ bs.length := Nat.pow_pos (by decide)
    simp only [decLE, List.length_cons, Nat.pow_succ]
    omega

theorem takeN_spec {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    bs = k ++ r ∧ k.length = w := by
  unfold takeN at h
  split at h
  · rename_i hle
    cases h
    exact ⟨by simp, by simp [hle]⟩
  · cases h

theorem readLE_spec {w : Nat} {bs r : Bytes} {n : Nat} (h : readLE w bs = some (n, r)) :
    bs = encLE w n ++ r ∧ n < 256 ^ w := by
  unfold readLE at h
  cases ht : takeN w bs with
  | none => simp [ht] at h
  | some p =>
    obtain ⟨k, r'⟩ := p
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hbs, hk⟩ := takeN_spec ht
    refine ⟨?_, ?_⟩
    · rw [hbs, encLE_decLE hk]
    · have hlt := decLE_lt k
      rw [hk] at hlt
      exact hlt

theorem done_spec {α : Type} {a b : α} {r : Bytes} (h : done a r = some b) :
    b = a ∧ r = [] := by
  unfold done at h
  split at h
  · rename_i hr
    cases h
    exact ⟨rfl, hr⟩
  · cases h

theorem decodeOptKey_spec {bs r : Bytes} {k : Option Pubkey}
    (h : decodeOptKey bs = some (k, r)) :
    (k = none ∧ bs = 0 :: r) ∨ (∃ key, k = some key ∧ key.length = 32 ∧ bs = 1 :: (key ++ r)) := by
  cases bs with
  | nil => simp [decodeOptKey] at h
  | cons b bs =>
    by_cases hb0 : b = 0
    · subst hb0
      simp only [decodeOptKey, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨rfl, rfl⟩
    by_cases hb1 : b = 1
    · subst hb1
      simp only [decodeOptKey] at h
      cases ht : takeN 32 bs with
      | none => simp [ht] at h
      | some p =>
        obtain ⟨key, r'⟩ := p
        rw [ht] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hbs, hk⟩ := takeN_spec ht
        exact Or.inr ⟨key, rfl, hk, by rw [hbs]⟩
    · simp [decodeOptKey, hb0, hb1] at h

theorem lt64 {n : Nat} (h : n < 256 ^ 8) : n < 2 ^ 64 := by
  have he : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  omega

theorem lt8 {n : Nat} (h : n < 256 ^ 1) : n < 2 ^ 8 := by
  have he : (256 : Nat) ^ 1 = 2 ^ 8 := by decide
  omega

theorem lt32 {n : Nat} (h : n < 256 ^ 4) : n < 2 ^ 32 := by
  have he : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
  omega

end LeanGuard

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | system =>
    simp only [decodeOp] at h
    cases d with
    | nil => simp [decodeSystem] at h
    | cons b0 d =>
      by_cases hb0 : b0 = 2
      · subst hb0
        cases d with
        | nil => simp [decodeSystem] at h
        | cons b1 d =>
          by_cases hb1 : b1 = 0
          · subst hb1
            cases d with
            | nil => simp [decodeSystem] at h
            | cons b2 d =>
              by_cases hb2 : b2 = 0
              · subst hb2
                cases d with
                | nil => simp [decodeSystem] at h
                | cons b3 r =>
                  by_cases hb3 : b3 = 0
                  · subst hb3
                    simp only [decodeSystem] at h
                    cases hr : readLE 8 r with
                    | none => simp [hr] at h
                    | some p =>
                      obtain ⟨n, r1⟩ := p
                      rw [hr] at h
                      try simp only [Option.bind_eq_bind, Option.bind_some] at h
                      try dsimp only at h
                      obtain ⟨rfl, rfl⟩ := done_spec h
                      obtain ⟨henc, hlt⟩ := readLE_spec hr
                      refine ⟨rfl, lt64 hlt, ?_⟩
                      simp [encodeOp, henc]
                  · simp [decodeSystem, hb3] at h
              · simp [decodeSystem, hb2] at h
          · simp [decodeSystem, hb1] at h
      · simp [decodeSystem, hb0] at h
  | token =>
    simp only [decodeOp] at h
    cases d with
    | nil => simp [decodeToken] at h
    | cons b r =>
      by_cases hb : b = 3
      · subst hb
        simp only [decodeToken] at h
        cases hr : readLE 8 r with
        | none => simp [hr] at h
        | some p =>
          obtain ⟨a, r1⟩ := p
          rw [hr] at h
          try simp only [Option.bind_eq_bind, Option.bind_some] at h
          try dsimp only at h
          obtain ⟨rfl, rfl⟩ := done_spec h
          obtain ⟨henc, hlt⟩ := readLE_spec hr
          refine ⟨rfl, lt64 hlt, ?_⟩
          simp [encodeOp, henc]
      by_cases hb : b = 12
      · subst hb
        simp only [decodeToken] at h
        cases hr : readLE 8 r with
        | none => simp [hr] at h
        | some p =>
          obtain ⟨a, r1⟩ := p
          rw [hr] at h
          try simp only [Option.bind_eq_bind, Option.bind_some] at h
          try dsimp only at h
          cases hr2 : readLE 1 r1 with
          | none => simp [hr2] at h
          | some p2 =>
            obtain ⟨dec, r2⟩ := p2
            rw [hr2] at h
            try simp only [Option.bind_eq_bind, Option.bind_some] at h
            try dsimp only at h
            obtain ⟨rfl, rfl⟩ := done_spec h
            obtain ⟨henc, hlt⟩ := readLE_spec hr
            obtain ⟨henc2, hlt2⟩ := readLE_spec hr2
            refine ⟨rfl, ⟨lt64 hlt, lt8 hlt2⟩, ?_⟩
            simp [encodeOp, henc, henc2]
      by_cases hb : b = 4
      · subst hb
        simp only [decodeToken] at h
        cases hr : readLE 8 r with
        | none => simp [hr] at h
        | some p =>
          obtain ⟨a, r1⟩ := p
          rw [hr] at h
          try simp only [Option.bind_eq_bind, Option.bind_some] at h
          try dsimp only at h
          obtain ⟨rfl, rfl⟩ := done_spec h
          obtain ⟨henc, hlt⟩ := readLE_spec hr
          refine ⟨rfl, lt64 hlt, ?_⟩
          simp [encodeOp, henc]
      by_cases hb : b = 13
      · subst hb
        simp only [decodeToken] at h
        cases hr : readLE 8 r with
        | none => simp [hr] at h
        | some p =>
          obtain ⟨a, r1⟩ := p
          rw [hr] at h
          try simp only [Option.bind_eq_bind, Option.bind_some] at h
          try dsimp only at h
          cases hr2 : readLE 1 r1 with
          | none => simp [hr2] at h
          | some p2 =>
            obtain ⟨dec, r2⟩ := p2
            rw [hr2] at h
            try simp only [Option.bind_eq_bind, Option.bind_some] at h
            try dsimp only at h
            obtain ⟨rfl, rfl⟩ := done_spec h
            obtain ⟨henc, hlt⟩ := readLE_spec hr
            obtain ⟨henc2, hlt2⟩ := readLE_spec hr2
            refine ⟨rfl, ⟨lt64 hlt, lt8 hlt2⟩, ?_⟩
            simp [encodeOp, henc, henc2]
      by_cases hb : b = 6
      · subst hb
        simp only [decodeToken] at h
        cases hr : readLE 1 r with
        | none => simp [hr] at h
        | some p =>
          obtain ⟨t, r1⟩ := p
          rw [hr] at h
          try simp only [Option.bind_eq_bind, Option.bind_some] at h
          try dsimp only at h
          cases hr2 : decodeOptKey r1 with
          | none => simp [hr2] at h
          | some p2 =>
            obtain ⟨key, r2⟩ := p2
            rw [hr2] at h
            try simp only [Option.bind_eq_bind, Option.bind_some] at h
            try dsimp only at h
            obtain ⟨rfl, rfl⟩ := done_spec h
            obtain ⟨henc, hlt⟩ := readLE_spec hr
            cases decodeOptKey_spec hr2 with
            | inl hspec =>
              obtain ⟨rfl, hr1⟩ := hspec
              refine ⟨rfl, ⟨lt8 hlt, by simp⟩, ?_⟩
              simp [encodeOp, henc, hr1]
            | inr hspec =>
              obtain ⟨key', rfl, hklen, hr1⟩ := hspec
              refine ⟨rfl, ⟨lt8 hlt, ?_⟩, ?_⟩
              · intro key'' hk''
                cases hk''
                exact hklen
              · simp [encodeOp, henc, hr1]
      by_cases hb : b = 9
      · subst hb
        simp only [decodeToken] at h
        obtain ⟨rfl, rfl⟩ := done_spec h
        refine ⟨rfl, trivial, ?_⟩
        simp [encodeOp]
      by_cases hb : b = 8
      · subst hb
        simp only [decodeToken] at h
        cases hr : readLE 8 r with
        | none => simp [hr] at h
        | some p =>
          obtain ⟨a, r1⟩ := p
          rw [hr] at h
          try simp only [Option.bind_eq_bind, Option.bind_some] at h
          try dsimp only at h
          obtain ⟨rfl, rfl⟩ := done_spec h
          obtain ⟨henc, hlt⟩ := readLE_spec hr
          refine ⟨rfl, lt64 hlt, ?_⟩
          simp [encodeOp, henc]
      by_cases hb : b = 15
      · subst hb
        simp only [decodeToken] at h
        cases hr : readLE 8 r with
        | none => simp [hr] at h
        | some p =>
          obtain ⟨a, r1⟩ := p
          rw [hr] at h
          try simp only [Option.bind_eq_bind, Option.bind_some] at h
          try dsimp only at h
          cases hr2 : readLE 1 r1 with
          | none => simp [hr2] at h
          | some p2 =>
            obtain ⟨dec, r2⟩ := p2
            rw [hr2] at h
            try simp only [Option.bind_eq_bind, Option.bind_some] at h
            try dsimp only at h
            obtain ⟨rfl, rfl⟩ := done_spec h
            obtain ⟨henc, hlt⟩ := readLE_spec hr
            obtain ⟨henc2, hlt2⟩ := readLE_spec hr2
            refine ⟨rfl, ⟨lt64 hlt, lt8 hlt2⟩, ?_⟩
            simp [encodeOp, henc, henc2]
      · unfold decodeToken at h; split at h <;> simp_all
  | computeBudget =>
    simp only [decodeOp] at h
    cases d with
    | nil => simp [decodeComputeBudget] at h
    | cons b r =>
      by_cases hb : b = 2
      · subst hb
        simp only [decodeComputeBudget] at h
        cases hr : readLE 4 r with
        | none => simp [hr] at h
        | some p =>
          obtain ⟨u, r1⟩ := p
          rw [hr] at h
          try simp only [Option.bind_eq_bind, Option.bind_some] at h
          try dsimp only at h
          obtain ⟨rfl, rfl⟩ := done_spec h
          obtain ⟨henc, hlt⟩ := readLE_spec hr
          refine ⟨rfl, lt32 hlt, ?_⟩
          simp [encodeOp, henc]
      by_cases hb : b = 3
      · subst hb
        simp only [decodeComputeBudget] at h
        cases hr : readLE 8 r with
        | none => simp [hr] at h
        | some p =>
          obtain ⟨p', r1⟩ := p
          rw [hr] at h
          try simp only [Option.bind_eq_bind, Option.bind_some] at h
          try dsimp only at h
          obtain ⟨rfl, rfl⟩ := done_spec h
          obtain ⟨henc, hlt⟩ := readLE_spec hr
          refine ⟨rfl, lt64 hlt, ?_⟩
          simp [encodeOp, henc]
      · unfold decodeComputeBudget at h; split at h <;> simp_all
  | escrow =>
    simp only [decodeOp] at h
    cases he : decodeEsc d with
    | none => simp [he] at h
    | some e =>
      rw [he] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      cases d with
      | nil => simp [decodeEsc] at he
      | cons b r =>
        by_cases hb : b = 0
        · subst hb
          simp only [decodeEsc] at he
          cases hr : takeN 284 r with
          | none => simp [hr] at he
          | some p =>
            obtain ⟨a, r1⟩ := p
            rw [hr] at he
            try try simp only [Option.bind_eq_bind, Option.bind_some] at he
            try try dsimp only at he
            obtain ⟨rfl, rfl⟩ := done_spec he
            obtain ⟨henc, hlen⟩ := takeN_spec hr
            refine ⟨rfl, hlen, ?_⟩
            simp [encodeOp, henc]
        by_cases hb : b = 1
        · subst hb
          simp only [decodeEsc] at he
          cases hr : takeN 32 r with
          | none => simp [hr] at he
          | some p =>
            obtain ⟨hash, r1⟩ := p
            rw [hr] at he
            try try simp only [Option.bind_eq_bind, Option.bind_some] at he
            try try dsimp only at he
            obtain ⟨rfl, rfl⟩ := done_spec he
            obtain ⟨henc, hlen⟩ := takeN_spec hr
            refine ⟨rfl, hlen, ?_⟩
            simp [encodeOp, henc]
        by_cases hb : b = 2
        · subst hb
          simp only [decodeEsc] at he
          cases hr1 : takeN 32 r with
          | none => simp [hr1] at he
          | some p1 =>
            obtain ⟨ph, r1⟩ := p1
            rw [hr1] at he
            try try simp only [Option.bind_eq_bind, Option.bind_some] at he
            try try dsimp only at he
            cases hr2 : takeN 32 r1 with
            | none => simp [hr2] at he
            | some p2 =>
              obtain ⟨pay, r2⟩ := p2
              rw [hr2] at he
              try try simp only [Option.bind_eq_bind, Option.bind_some] at he
              try try dsimp only at he
              cases hr3 : takeN 32 r2 with
              | none => simp [hr3] at he
              | some p3 =>
                obtain ⟨salt, r3⟩ := p3
                rw [hr3] at he
                try try simp only [Option.bind_eq_bind, Option.bind_some] at he
                try try dsimp only at he
                cases hr4 : readLE 4 r3 with
                | none => simp [hr4] at he
                | some p4 =>
                  obtain ⟨n, r4⟩ := p4
                  rw [hr4] at he
                  try try simp only [Option.bind_eq_bind, Option.bind_some] at he
                  try try dsimp only at he
                  cases hr5 : takeN n r4 with
                  | none => simp [hr5] at he
                  | some p5 =>
                    obtain ⟨proof, r5⟩ := p5
                    rw [hr5] at he
                    try try simp only [Option.bind_eq_bind, Option.bind_some] at he
                    try try dsimp only at he
                    cases hr6 : takeN 105 r5 with
                    | none => simp [hr6] at he
                    | some p6 =>
                      obtain ⟨pv, r6⟩ := p6
                      rw [hr6] at he
                      try try simp only [Option.bind_eq_bind, Option.bind_some] at he
                      try try dsimp only at he
                      obtain ⟨rfl, rfl⟩ := done_spec he
                      obtain ⟨h1, hl1⟩ := takeN_spec hr1
                      obtain ⟨h2, hl2⟩ := takeN_spec hr2
                      obtain ⟨h3, hl3⟩ := takeN_spec hr3
                      obtain ⟨h4, hlt4⟩ := readLE_spec hr4
                      obtain ⟨h5, hl5⟩ := takeN_spec hr5
                      obtain ⟨h6, hl6⟩ := takeN_spec hr6
                      refine ⟨rfl, ⟨hl1, hl2, hl3, ?_, hl6⟩, ?_⟩
                      · rw [hl5]
                        exact lt32 hlt4
                      · simp only [encodeOp]
                        rw [h1, h2, h3, h4, h5, h6, hl5]
                        simp
        by_cases hb : b = 3
        · subst hb
          cases r with
          | nil =>
            simp only [decodeEsc, Option.some.injEq] at he
            subst he
            refine ⟨rfl, trivial, ?_⟩
            simp [encodeOp]
          | cons x xs => simp [decodeEsc] at he
        by_cases hb : b = 4
        · subst hb
          cases r with
          | nil =>
            simp only [decodeEsc, Option.some.injEq] at he
            subst he
            refine ⟨rfl, trivial, ?_⟩
            simp [encodeOp]
          | cons x xs => simp [decodeEsc] at he
        by_cases hb : b = 5
        · subst hb
          simp only [decodeEsc] at he
          cases hr : takeN 32 r with
          | none => simp [hr] at he
          | some p =>
            obtain ⟨key, r1⟩ := p
            rw [hr] at he
            try try simp only [Option.bind_eq_bind, Option.bind_some] at he
            try try dsimp only at he
            obtain ⟨rfl, rfl⟩ := done_spec he
            obtain ⟨henc, hlen⟩ := takeN_spec hr
            refine ⟨rfl, hlen, ?_⟩
            simp [encodeOp, henc]
        · unfold decodeEsc at he; split at he <;> simp_all
  | ata =>
    simp only [decodeOp] at h
    cases d with
    | nil => simp [decodeAta] at h
    | cons b r =>
      by_cases hb : b = 1
      · subst hb
        cases r with
        | nil =>
          simp only [decodeAta, Option.some.injEq] at h
          subst h
          refine ⟨rfl, trivial, ?_⟩
          simp [encodeOp]
        | cons x xs => simp [decodeAta] at h
      · simp [decodeAta, hb] at h
  | memo =>
    simp only [decodeOp, Option.some.injEq] at h
    subst h
    refine ⟨rfl, trivial, ?_⟩
    simp [encodeOp]
