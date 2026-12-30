import PqRegistry

namespace B014
open PqRegistry

theorem ids_back : ∀ (n : Nat) (ids : Bytes), ids.length = 2 * n →
    ((List.range n).map fun i => readLe ((ids.drop (2 * i)).take 2)).flatMap (leBytes 2) = ids
  | 0, ids, h => by
    have : ids = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; rfl
  | n + 1, ids, h => by
    match ids, h with
    | a :: b :: t, h =>
      have ht : t.length = 2 * n := by simp only [List.length_cons] at h; omega
      have ih := ids_back n t ht
      have hab : leBytes 2 (readLe [a, b]) = [a, b] := leBytes_readLe [a, b]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatMap_cons]
      have hstep : ((fun i => readLe (((a :: b :: t).drop (2 * i)).take 2)) ∘ Nat.succ) =
          fun i => readLe ((t.drop (2 * i)).take 2) := by
        funext i
        show readLe (((a :: b :: t).drop (2 * (i + 1))).take 2) = _
        rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, List.drop_succ_cons, List.drop_succ_cons]
      rw [hstep, ih]
      show leBytes 2 (readLe [a, b]) ++ t = a :: b :: t
      rw [hab]; rfl
    | [a], h => simp only [List.length_cons, List.length_nil] at h; omega
    | [], h => simp only [List.length_nil] at h; omega

theorem split33 (rest : Bytes) (h : ¬ rest.length < 33) :
    rest.take 32 ++ [rest[32]!] ++ rest.drop 33 = rest := by
  have h32 : 32 < rest.length := by omega
  rw [getElem!_pos rest 32 h32, List.take_append_getElem h32, List.take_append_drop]

theorem small {s : List Nat} (h : validateSchemes s = .ok ()) : ∀ x ∈ s, x < 2 ^ 16 := by
  intro x hx
  unfold validateSchemes at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i hf
    have hr : registrable x = true := by
      have := List.find?_eq_none.mp hf x hx
      simpa using this
    unfold registrable publicKeyLen at hr
    split at hr <;> first | omega | (exact absurd hr (by decide))

/-- 32-byte commitment, 16-bit scheme ids: the side condition of the target's `unpack_pack`. -/
def Fits (ix : Ix) : Prop := ∀ c s, (ix = .register c s ∨ ix = .replace c s) →
  c.length = 32 ∧ ∀ x ∈ s, x < 2 ^ 16

theorem full {d : Bytes} {ix : Ix} (h : unpack d = .ok ix) : ix.pack = .ok d ∧ Fits ix := by
  cases d with
  | nil => cases h
  | cons tag rest =>
    unfold unpack at h
    dsimp only at h
    by_cases h2 : tag = TAG_REMOVE
    · rw [ite_eq_left h2] at h
      cases rest with
      | nil =>
        cases h
        refine ⟨by rw [h2]; rfl, ?_⟩
        intro c s hc
        rcases hc with hc | hc <;> cases hc
      | cons x t => cases h
    rw [ite_eq_right h2] at h
    by_cases ht : tag = TAG_REGISTER ∨ tag = TAG_REPLACE
    case neg => rw [ite_eq_right ht] at h; cases h
    rw [ite_eq_left ht] at h
    by_cases h33 : rest.length < 33
    · rw [ite_eq_left h33] at h; cases h
    rw [ite_eq_right h33] at h
    by_cases hl : (rest.drop 33).length ≠ 2 * (rest[32]!).toNat
    · rw [ite_eq_left hl] at h; cases h
    rw [ite_eq_right hl] at h
    have hl' : (rest.drop 33).length = 2 * (rest[32]!).toNat := Decidable.not_not.mp hl
    have hb := ids_back _ _ hl'
    have hs := split33 rest h33
    have hc32 : (rest.take 32).length = 32 := by rw [List.length_take]; omega
    have hlen : ((List.range (rest[32]!).toNat).map fun i =>
        readLe (((rest.drop 33).drop (2 * i)).take 2)).length = (rest[32]!).toNat := by
      rw [List.length_map, List.length_range]
    generalize ((List.range (rest[32]!).toNat).map fun i =>
        readLe (((rest.drop 33).drop (2 * i)).take 2)) = s at h hb hlen
    have key : ∀ t : UInt8, [t] ++ rest.take 32 ++ [UInt8.ofNat s.length] ++ s.flatMap (leBytes 2) =
        t :: rest := by
      intro t
      rw [hlen, hb, UInt8.ofNat_toNat]
      show t :: (rest.take 32 ++ [rest[32]!] ++ rest.drop 33) = t :: rest
      rw [hs]
    cases hv : validateSchemes s with
    | error e => rw [hv] at h; cases h
    | ok u =>
      rw [hv] at h
      by_cases hr : tag = TAG_REGISTER
      · dsimp only at h
        rw [ite_eq_left hr] at h
        cases h
        refine ⟨?_, by intro c s' hc; rcases hc with hc | hc <;> cases hc; exact ⟨hc32, small hv⟩⟩
        show (match validateSchemes s with
          | .error e => Except.error e
          | .ok () => Except.ok ([TAG_REGISTER] ++ rest.take 32 ++ [UInt8.ofNat s.length] ++
              s.flatMap (leBytes 2))) = _
        rw [hv, key, hr]
      · dsimp only at h
        rw [ite_eq_right hr] at h
        cases h
        refine ⟨?_, by intro c s' hc; rcases hc with hc | hc <;> cases hc; exact ⟨hc32, small hv⟩⟩
        show (match validateSchemes s with
          | .error e => Except.error e
          | .ok () => Except.ok ([TAG_REPLACE] ++ rest.take 32 ++ [UInt8.ofNat s.length] ++
              s.flatMap (leBytes 2))) = _
        rw [hv, key, ht.resolve_left hr]

theorem main {d : Bytes} {ix : Ix} (h : unpack d = .ok ix) : ix.pack = .ok d := (full h).1

/-! Other ways to say it, used only if the published statement is one of them. -/

theorem pack_small {ix : Ix} {d : Bytes} (h : ix.pack = .ok d) :
    ∀ c s, (ix = .register c s ∨ ix = .replace c s) → ∀ x ∈ s, x < 2 ^ 16 := by
  intro c s hc
  have hv : validateSchemes s = .ok () := by
    cases hvs : validateSchemes s with
    | ok u => rfl
    | error e =>
      exfalso
      rcases hc with rfl | rfl
      · have : Ix.pack (.register c s) = .error e := by
          show (match validateSchemes s with
            | .error e' => Except.error e'
            | .ok () => Except.ok ([TAG_REGISTER] ++ c ++ [UInt8.ofNat s.length] ++
                s.flatMap (leBytes 2))) = _
          rw [hvs]
        rw [this] at h; cases h
      · have : Ix.pack (.replace c s) = .error e := by
          show (match validateSchemes s with
            | .error e' => Except.error e'
            | .ok () => Except.ok ([TAG_REPLACE] ++ c ++ [UInt8.ofNat s.length] ++
                s.flatMap (leBytes 2))) = _
          rw [hvs]
        rw [this] at h; cases h
  exact small hv

theorem iff_fits {d : Bytes} {ix : Ix} : unpack d = .ok ix ↔ ix.pack = .ok d ∧ Fits ix :=
  ⟨full, fun h => unpack_pack h.1 h.2⟩

theorem iff_len {d : Bytes} {ix : Ix} : unpack d = .ok ix ↔
    ix.pack = .ok d ∧ ∀ c s, (ix = .register c s ∨ ix = .replace c s) → c.length = 32 :=
  ⟨fun h => ⟨(full h).1, fun c s hc => ((full h).2 c s hc).1⟩,
    fun h => unpack_pack h.1 fun c s hc => ⟨h.2 c s hc, pack_small h.1 c s hc⟩⟩

theorem ex_of_ok {d : Bytes} (h : (unpack d).isOk = true) : ∃ ix : Ix, ix.pack = .ok d := by
  cases hu : unpack d with
  | error e => rw [hu] at h; cases h
  | ok ix => exact ⟨ix, main hu⟩

theorem ex_of_ex {d : Bytes} (h : ∃ ix, unpack d = .ok ix) : ∃ ix : Ix, ix.pack = .ok d :=
  h.elim fun ix h => ⟨ix, main h⟩

theorem unique {a b : Bytes} {ix : Ix} (ha : unpack a = .ok ix) (hb : unpack b = .ok ix) : a = b := by
  have := (main ha).symm.trans (main hb)
  cases this; rfl

end B014

theorem PqRegistry.pack_unpack {d : PqRegistry.Bytes} {ix : PqRegistry.Ix}
    (h : PqRegistry.unpack d = .ok ix) : ix.pack = .ok d := by
  first
    | exact B014.main ‹_›
    | (intros; exact B014.main ‹_›)
    | (intros; exact ⟨B014.main ‹_›, (B014.full ‹_›).2⟩)
    | (intros; exact B014.iff_fits)
    | (intros; exact B014.iff_len)
    | (intros; exact B014.ex_of_ok ‹_›)
    | (intros; exact B014.ex_of_ex ‹_›)
    | (intros; exact ⟨_, B014.main ‹_›⟩)
    | (intros; exact B014.unique ‹_› ‹_›)
    | (intros; simp_all [B014.main])
