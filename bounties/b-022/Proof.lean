import Geppetto

open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  have htgt_nat : target.toNat ≤ 2 ^ 64 - 256 := by
    have h1 := UInt64.le_iff_toNat_le.mp htgt
    have h2 : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
    omega
  have hrec_nat : (recipient + ABI.accLamportsOffset).toNat + 8 < 2 ^ 64 := by
    have h1 := UInt64.le_iff_toNat_le.mp hrec
    have h2 : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have htadd : ∀ c : UInt64, c.toNat ≤ 100 → (target + c).toNat = target.toNat + c.toNat := by
    intro c hc
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have h40 : (target + 40).toNat = target.toNat + 40 := htadd 40 (by decide)
  have h48 : (target + 48).toNat = target.toNat + 48 := htadd 48 (by decide)
  have h56 : (target + 56).toNat = target.toNat + 56 := htadd 56 (by decide)
  have h64 : (target + 64).toNat = target.toNat + 64 := htadd 64 (by decide)
  have h72 : (target + 72).toNat = target.toNat + 72 := htadd 72 (by decide)
  have h80 : (target + 80).toNat = target.toNat + 80 := htadd 80 (by decide)
  have h88 : (target + 88).toNat = target.toNat + 88 := htadd 88 (by decide)
  have hdisj_nat : (recipient + 72).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + 72).toNat := by
    change recipient + 72 + 8 ≤ target + 40 ∨ target + 88 + 8 ≤ recipient + 72 at hdisj
    have hrec72 : (recipient + 72).toNat + 8 < 2 ^ 64 := hrec_nat
    rcases hdisj with h1 | h2
    · left
      have h1' := UInt64.le_iff_toNat_le.mp h1
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by change (recipient + 72).toNat + 8 < 2 ^ 64; omega), h40] at h1'
      change (recipient + 72).toNat + 8 ≤ target.toNat + 40 at h1'
      exact h1'
    · right
      have h2' := UInt64.le_iff_toNat_le.mp h2
      rw [UInt64.toNat_add, h88, Nat.mod_eq_of_lt (by change target.toNat + 88 + 8 < 2 ^ 64; omega)] at h2'
      change target.toNat + 88 + 8 ≤ (recipient + 72).toNat at h2'
      omega
  have read_disj : ∀ (st : SvmState) (a b v : UInt64),
      a.toNat + 8 < 2 ^ 64 → b.toNat + 8 < 2 ^ 64 →
      (a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) →
      (st.writeU64 a v).readU64 b = st.readU64 b := by
    intro st a b v ha hb hsep
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    apply SvmState.readU64_writeU64_disjoint st a b v _
      (UInt64.le_iff_toNat_le.mpr (by omega))
      (UInt64.le_iff_toNat_le.mpr (by omega))
    rcases hsep with h1 | h2
    · left
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by change a.toNat + 8 < 2 ^ 64; omega)]
      exact h1
    · right
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by change b.toNat + 8 < 2 ^ 64; omega)]
      exact h2
  have owner_zero : ∀ (st : SvmState) (k : UInt64), k < 32 →
      ((((st.writeU64 (target + 40) 0).writeU64 (target + 48) 0).writeU64
        (target + 56) 0).writeU64 (target + 64) 0).mem (target + (40 + k)) = 0 := by
    intro st k hk
    have hk_nat : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
    have hxk : (target + (40 + k)).toNat = target.toNat + 40 + k.toNat := by
      have h40k : (40 + k).toNat = 40 + k.toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by change 40 + k.toNat < 2 ^ 64; omega)]
        rfl
      rw [UInt64.toNat_add, h40k, Nat.mod_eq_of_lt (by omega)]
      omega
    by_cases h1 : k.toNat < 8
    · rw [LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (Or.inl (by omega))]
      rw [LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (Or.inl (by omega))]
      rw [LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (Or.inl (by omega))]
      exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)
    · by_cases h2 : k.toNat < 16
      · rw [LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (Or.inl (by omega))]
        rw [LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (Or.inl (by omega))]
        exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)
      · by_cases h3 : k.toNat < 24
        · rw [LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (Or.inl (by omega))]
          exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)
        · exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)
  simp only [Geppetto.AccountView.close, LeanSVM.Verify.bind_ok_iff,
    LeanSVM.Verify.pubkeyEq_ok_iff, LeanSVM.Verify.require_ok_iff, LeanSVM.AccountView.lamports,
    LeanSVM.Verify.rawLoadU64_ok_iff, LeanSVM.Verify.checkedAdd64_ok_iff,
    LeanSVM.AccountView.setLamports, LeanSVM.Verify.rawStoreU64_ok_iff,
    LeanSVM.AccountView.dataLen] at h
  rcases h with ⟨u₁, s₁, hw₁, u₂, s₂, hw₂, _, s₃, ⟨_, hs₃⟩, _, s₄, ⟨_, hs₄⟩,
    _, s₅, ⟨rfl, hs₅⟩, _, s₆, ⟨rfl, hs₆⟩, _, s₇, ⟨_, rfl, _, hs₇⟩,
    _, s₈, hs₈, _, s₉, hs₉, _, s₁₀, ⟨rfl, hs₁₀⟩, htail⟩
  cases u₁
  cases u₂
  rcases (Geppetto.Verify.requireWritable_ok_iff _ _ _ _).mp hw₁ with ⟨rfl, _⟩
  rcases (Geppetto.Verify.requireWritable_ok_iff _ _ _ _).mp hw₂ with ⟨rfl, _⟩
  subst_vars
  split at htail <;> simp only [LeanSVM.Verify.bind_ok_iff, LeanSVM.Verify.rawStoreU64_ok_iff, exists_const] at htail
  all_goals
    repeat obtain ⟨_, rfl, htail⟩ := htail
    subst_vars
    simp only [LeanSVM.AccountView.ownerPtr, LeanSVM.AccountView.dataPtr,
      ABI.accOwnerOffset, ABI.accDataOffset, ABI.accDataLenOffset, ABI.accLamportsOffset,
      UInt64.add_assoc, UInt64.reduceAdd]
    refine ⟨?_, ?_, ?_, owner_zero _⟩
    · simp (disch := omega) only [read_disj, LeanSVM.Verify.readU64_writeU64_same']
    · simp (disch := omega) only [read_disj, LeanSVM.Verify.readU64_writeU64_same']
    · simp (disch := omega) only [read_disj, LeanSVM.Verify.readU64_writeU64_same']
