import LeanSVM

namespace B020
open LeanSVM

theorem add_toNat (a : UInt64) (k : Nat) (h : a.toNat + k < 2 ^ 64) : (a + k.toUInt64).toNat = a.toNat + k := by
  rw [UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]

theorem loop_spec (dst src len : UInt64) (s : SvmState)
    (hdst : dst.toNat + len.toNat ≤ 2 ^ 64) (hsrc : src.toNat + len.toNat ≤ 2 ^ 64)
    (hsep : dst.toNat + len.toNat ≤ src.toNat ∨ src.toNat + len.toNat ≤ dst.toNat) :
    ∀ i (st : SvmState), i ≤ len.toNat →
      (∀ k, k < len.toNat - i → st.mem (dst + k.toUInt64) = s.mem (src + k.toUInt64)) →
      (∀ a : UInt64, ¬ (dst.toNat ≤ a.toNat ∧ a.toNat < dst.toNat + (len.toNat - i)) → st.mem a = s.mem a) →
      (∀ k, k < len.toNat → (sysMemcpy.loop dst src len i st).mem (dst + k.toUInt64) = s.mem (src + k.toUInt64)) ∧
      (∀ a : UInt64, ¬ (dst.toNat ≤ a.toNat ∧ a.toNat < dst.toNat + len.toNat) →
        (sysMemcpy.loop dst src len i st).mem a = s.mem a) := by
  intro i
  induction i with
  | zero =>
    intro st _ hA hB
    simp only [sysMemcpy.loop]
    exact ⟨fun k hk => hA k (by omega), fun a ha => hB a (by simpa using ha)⟩
  | succ n ih =>
    intro st hi hA hB
    simp only [sysMemcpy.loop]
    apply ih _ (by omega)
    · intro k hk
      simp only [SvmState.writeU8, SvmState.readU8]
      have hj : (dst + (len.toNat - (n + 1)).toUInt64).toNat = dst.toNat + (len.toNat - (n + 1)) :=
        add_toNat _ _ (by omega)
      have hkk : (dst + k.toUInt64).toNat = dst.toNat + k := add_toNat _ _ (by omega)
      by_cases hk' : k = len.toNat - (n + 1)
      · subst hk'
        simp only [beq_self_eq_true, ite_true]
        apply hB
        have hs : (src + (len.toNat - (n + 1)).toUInt64).toNat = src.toNat + (len.toNat - (n + 1)) :=
          add_toNat _ _ (by omega)
        rw [hs]; omega
      · have hne : (dst + k.toUInt64 == dst + (len.toNat - (n + 1)).toUInt64) = false := by
          apply beq_false_of_ne; intro e
          have := congrArg UInt64.toNat e; rw [hkk, hj] at this; omega
        rw [hne]; simp only [Bool.false_eq_true, ite_false]
        exact hA k (by omega)
    · intro a ha
      simp only [SvmState.writeU8, SvmState.readU8]
      have hj : (dst + (len.toNat - (n + 1)).toUInt64).toNat = dst.toNat + (len.toNat - (n + 1)) :=
        add_toNat _ _ (by omega)
      have hne : (a == dst + (len.toNat - (n + 1)).toUInt64) = false := by
        apply beq_false_of_ne; intro e
        have := congrArg UInt64.toNat e; rw [hj] at this; omega
      rw [hne]; simp only [Bool.false_eq_true, ite_false]
      exact hB a (by omega)

theorem main (dst src len : UInt64) (s s' : SvmState)
    (hdst : dst.toNat + len.toNat ≤ 2 ^ 64) (hsrc : src.toNat + len.toNat ≤ 2 ^ 64)
    (h : sysMemcpy dst src len s = .ok () s') :
    (∀ k : UInt64, k < len → s'.readU8 (dst + k) = s.readU8 (src + k)) ∧
    (∀ a : UInt64, a.toNat < dst.toNat ∨ dst.toNat + len.toNat ≤ a.toNat → s'.readU8 a = s.readU8 a) := by
  unfold sysMemcpy at h
  split at h
  · cases h
  rename_i hc
  injection h with _ hs'
  subst hs'
  have hsep : len.toNat = 0 ∨ dst.toNat + len.toNat ≤ src.toNat ∨ src.toNat + len.toNat ≤ dst.toNat := by
    by_cases h0 : len = 0
    · left; simp [h0]
    right
    by_cases d1 : dst.toNat + len.toNat ≤ src.toNat
    · exact Or.inl d1
    by_cases d2 : src.toNat + len.toNat ≤ dst.toNat
    · exact Or.inr d2
    exfalso; apply hc; simp [bne_iff_ne, h0, d1, d2]
  rcases hsep with h0 | hsep
  · refine ⟨fun k hk => ?_, fun a _ => ?_⟩
    · exact absurd (UInt64.lt_iff_toNat_lt.mp hk) (by omega)
    · have : sysMemcpy.loop dst src len len.toNat s = s := by rw [h0]; rfl
      simp only [SvmState.readU8, this]
  obtain ⟨hA, hB⟩ := loop_spec dst src len s hdst hsrc hsep len.toNat s (Nat.le_refl _)
    (fun k hk => by omega) (fun a _ => rfl)
  refine ⟨fun k hk => ?_, fun a ha => hB a (by omega)⟩
  have hk' := UInt64.lt_iff_toNat_lt.mp hk
  have := hA k.toNat hk'
  simpa [SvmState.readU8, Nat.toUInt64_eq] using this

end B020

open LeanSVM in
theorem LeanSVM.sysMemcpy_copies_exactly (dst src len : UInt64) (s s' : SvmState)
    (hdst : dst.toNat + len.toNat ≤ 2 ^ 64) (hsrc : src.toNat + len.toNat ≤ 2 ^ 64)
    (h : sysMemcpy dst src len s = .ok () s') :
    (∀ k : UInt64, k < len → s'.readU8 (dst + k) = s.readU8 (src + k)) ∧
    (∀ a : UInt64, a.toNat < dst.toNat ∨ dst.toNat + len.toNat ≤ a.toNat → s'.readU8 a = s.readU8 a) := by
  first
    | exact B020.main ..
    | (apply B020.main <;> assumption)
    | (intros; apply B020.main <;> assumption)
    | (intros; apply B020.main <;> first | assumption | omega | simp_all)
