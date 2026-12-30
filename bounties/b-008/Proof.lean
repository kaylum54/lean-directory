import FoundraPayoutProof

namespace B008
open Foundra.PayoutProof

theorem matches_iff (before after amount : UInt64) :
    balanceMatches before after amount = true ↔ before.toNat = after.toNat + amount.toNat := by
  constructor
  · exact balanceMatchesExact
  · intro h
    have hle : after ≤ before := UInt64.le_iff_toNat_le.mpr (by omega)
    have hsub : before - after = amount := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le before after hle]; omega
    simp [balanceMatches, hle, hsub]

theorem main (expected vaultBefore vaultAfter receiverBefore receiverAfter : UInt64) :
    (payoutFindings expected vaultBefore vaultAfter receiverBefore receiverAfter &&& 1 = 1 ↔
      vaultBefore.toNat ≠ vaultAfter.toNat + expected.toNat) ∧
    (payoutFindings expected vaultBefore vaultAfter receiverBefore receiverAfter &&& 2 = 2 ↔
      receiverAfter.toNat ≠ receiverBefore.toNat + expected.toNat) := by
  have hv := matches_iff vaultBefore vaultAfter expected
  have hr := matches_iff receiverAfter receiverBefore expected
  unfold payoutFindings
  by_cases a : balanceMatches vaultBefore vaultAfter expected = true <;>
  by_cases b : balanceMatches receiverAfter receiverBefore expected = true <;>
  simp only [a, b, ite_true, ite_false, Bool.false_eq_true] <;>
  simp_all <;> decide

end B008

namespace B008Var
open Foundra.PayoutProof

theorem varA_ne_zero (expected vaultBefore vaultAfter receiverBefore receiverAfter : UInt64) :
    (payoutFindings expected vaultBefore vaultAfter receiverBefore receiverAfter &&& 1 ≠ 0 ↔
      vaultBefore.toNat ≠ vaultAfter.toNat + expected.toNat) ∧
    (payoutFindings expected vaultBefore vaultAfter receiverBefore receiverAfter &&& 2 ≠ 0 ↔
      receiverAfter.toNat ≠ receiverBefore.toNat + expected.toNat) := by
  have hv := B008.matches_iff vaultBefore vaultAfter expected
  have hr := B008.matches_iff receiverAfter receiverBefore expected
  unfold payoutFindings
  by_cases a : balanceMatches vaultBefore vaultAfter expected = true <;>
  by_cases b : balanceMatches receiverAfter receiverBefore expected = true <;>
  simp only [a, b, ite_true, ite_false, Bool.false_eq_true] <;>
  simp_all <;> decide

theorem varB_false (before after amount : UInt64) :
    balanceMatches before after amount = false ↔ before.toNat ≠ after.toNat + amount.toNat := by
  have hm := B008.matches_iff before after amount
  cases h : balanceMatches before after amount <;> simp_all

theorem varC_zero_iff (expected vaultBefore vaultAfter receiverBefore receiverAfter : UInt64) :
    payoutFindings expected vaultBefore vaultAfter receiverBefore receiverAfter = 0 ↔
      vaultBefore.toNat = vaultAfter.toNat + expected.toNat ∧
      receiverAfter.toNat = receiverBefore.toNat + expected.toNat := by
  constructor
  · exact noFindingsMeansExactTransfer
  · rintro ⟨hv, hr⟩
    have hv1 := (B008.matches_iff vaultBefore vaultAfter expected).mpr hv
    have hr1 := (B008.matches_iff receiverAfter receiverBefore expected).mpr hr
    simp [payoutFindings, hv1, hr1]

end B008Var

open Foundra.PayoutProof in
theorem Foundra.PayoutProof.payoutFindings_bits (expected vaultBefore vaultAfter receiverBefore receiverAfter : UInt64) :
    (payoutFindings expected vaultBefore vaultAfter receiverBefore receiverAfter &&& 1 = 1 ↔
      vaultBefore.toNat ≠ vaultAfter.toNat + expected.toNat) ∧
    (payoutFindings expected vaultBefore vaultAfter receiverBefore receiverAfter &&& 2 = 2 ↔
      receiverAfter.toNat ≠ receiverBefore.toNat + expected.toNat) := by
  first
    | exact B008.main ..
    | (apply B008.main <;> assumption)
    | (intros
       have hv := B008.matches_iff
       unfold Foundra.PayoutProof.payoutFindings
       split <;> split <;> simp_all [B008.matches_iff] <;> decide)
    | (with_reducible exact B008Var.varA_ne_zero ..)
    | ((with_reducible apply B008Var.varA_ne_zero) <;> assumption)
    | (with_reducible exact B008Var.varB_false ..)
    | ((with_reducible apply B008Var.varB_false) <;> assumption)
    | (with_reducible exact B008Var.varC_zero_iff ..)
    | ((with_reducible apply B008Var.varC_zero_iff) <;> assumption)
