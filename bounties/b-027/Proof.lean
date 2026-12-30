import Solana.Wire

namespace B027
open Wire

theorem adv_ok {b : ByteArray} {o n : Nat} (h : ok (adv b o n) = true) :
    adv b o n = o + n ∧ o + n ≤ b.size := by
  unfold adv at *
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [if_pos (by simp [hc.1, hc.2])]; omega
  · simp [ok, bad] at h

theorem adv_bad_not_ok (b : ByteArray) (n : Nat) : ok (adv b bad n) = false := by
  unfold adv ok bad; split <;> simp

theorem skipVarint_ok {b : ByteArray} {o : Nat} (h : skipVarint b o ≠ bad) :
    skipVarint b o = o + varintLen b o ∧ varintLen b o ≠ 0 ∧ o + varintLen b o ≤ b.size := by
  unfold skipVarint at *
  simp only at *
  split at h
  · exact absurd rfl h
  · rename_i hn
    have hn' : varintLen b o ≠ 0 := by simpa using hn
    rw [if_neg hn]
    unfold adv at *
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [if_pos (by simp [hc.1, hc.2])]; exact ⟨rfl, hn', by omega⟩
    · exact absurd rfl h

theorem main (b : ByteArray) (o elemSize : Nat) (hsize : b.size < 2 ^ 64)
    (hok : ok (skipShortVec b o elemSize) = true) :
    skipShortVec b o elemSize = o + varintLen b o + (varint b o).toNat * elemSize ∧
      skipShortVec b o elemSize ≤ b.size := by
  unfold skipShortVec skipN at *
  split at hok
  · simp [ok, bad] at hok
  rename_i hg
  rw [if_neg hg]
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq, not_or,
    not_and] at hg
  obtain ⟨hc, he⟩ := hg
  by_cases hv : skipVarint b o = bad
  · rw [hv, adv_bad_not_ok] at hok; exact absurd hok (by simp)
  obtain ⟨hsv, -, hle⟩ := skipVarint_ok hv
  obtain ⟨hadv, hfit⟩ := adv_ok hok
  rw [hadv, hsv] at *
  have hcs : (varint b o).toNat ≤ b.size := by
    have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hc)
    rw [UInt64.toNat_ofNat'] at this
    omega
  have hprod : ((varint b o) * elemSize.toUInt64).toNat = (varint b o).toNat * elemSize := by
    by_cases e0 : elemSize = 0
    · subst e0; simp
    · have h1 := he e0
      have hcle : (varint b o).toNat * elemSize ≤ b.size := by
        have := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero e0)).mp (by omega : (varint b o).toNat ≤ b.size / elemSize)
        exact this
      by_cases c0 : (varint b o).toNat = 0
      · have : varint b o = 0 := UInt64.toNat_inj.mp (by simpa using c0)
        simp [this]
      · have he' : elemSize < 2 ^ 64 := by
          have : elemSize ≤ (varint b o).toNat * elemSize := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero c0)
          omega
        rw [UInt64.toNat_mul, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt he']
        exact Nat.mod_eq_of_lt (by omega)
  rw [hprod] at hfit ⊢
  exact ⟨by omega, by omega⟩

end B027

theorem Wire.skipShortVec_exact (b : ByteArray) (o elemSize : Nat) (hsize : b.size < 2 ^ 64)
    (hok : Wire.ok (Wire.skipShortVec b o elemSize) = true) :
    Wire.skipShortVec b o elemSize = o + Wire.varintLen b o + (Wire.varint b o).toNat * elemSize ∧
      Wire.skipShortVec b o elemSize ≤ b.size := by
  first
    | exact B027.main ..
    | (apply B027.main <;> assumption)
    | (intros; apply B027.main <;> assumption)
    | (intros; apply B027.main <;> first | assumption | omega | simp_all)
