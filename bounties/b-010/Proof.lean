import Foundra.AuraProofMarket

namespace B010
open LeanSVM Foundra.AuraProofMarket

theorem run (votes : Ptr) (state : SvmState) :
    acceptedVerdict votes state = .ok
      (let m := fun a b : Ptr => if state.readU64 a ≠ 0 ∧ state.readU64 a = state.readU64 b ∧
          Verify.readPubkey state (a + 16) = Verify.readPubkey state (b + 16) then state.readU64 a else 0
       if m votes (votes + voteSize) ≠ 0 then m votes (votes + voteSize)
       else if m votes (votes + voteSize + voteSize) ≠ 0 then m votes (votes + voteSize + voteSize)
       else m (votes + voteSize) (votes + voteSize + voteSize)) state := by
  simp only [acceptedVerdict, Bind.bind, SolanaM.bind, matchingVerdictReadsExactPair, Pure.pure,
    bne_iff_ne, ne_eq]
  by_cases h1 : (if state.readU64 votes ≠ 0 ∧ state.readU64 votes = state.readU64 (votes + voteSize) ∧
      Verify.readPubkey state (votes + 16) = Verify.readPubkey state (votes + voteSize + 16)
      then state.readU64 votes else 0) = 0
  · simp only [h1, ite_false, not_true_eq_false, SolanaM.bind, matchingVerdictReadsExactPair]
    by_cases h2 : (if state.readU64 votes ≠ 0 ∧ state.readU64 votes = state.readU64 (votes + voteSize + voteSize) ∧
        Verify.readPubkey state (votes + 16) = Verify.readPubkey state (votes + voteSize + voteSize + 16)
        then state.readU64 votes else 0) = 0
    · simp only [h2, ite_false, not_true_eq_false, matchingVerdictReadsExactPair]
    · simp only [h2, not_false_eq_true, ite_true, SolanaM.pure]
  · simp only [h1, not_false_eq_true, ite_true, SolanaM.pure]

theorem key (A B C : Prop) [Decidable A] [Decidable B] [Decidable C] (x y : UInt64)
    (hA : A → x ≠ 0) (hB : B → x ≠ 0) (hC : C → y ≠ 0) :
    ((if (if A then x else 0) ≠ 0 then (if A then x else 0)
      else if (if B then x else 0) ≠ 0 then (if B then x else 0) else (if C then y else 0)) ≠ 0) ↔
      A ∨ B ∨ C := by
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> simp_all

theorem main (votes : Ptr) (state s' : SvmState)
    (verdict : UInt64) (h : acceptedVerdict votes state = .ok verdict s') :
    verdict ≠ 0 ↔
      (state.readU64 votes ≠ 0 ∧ state.readU64 votes = state.readU64 (votes + voteSize) ∧
        Verify.readPubkey state (votes + 16) = Verify.readPubkey state (votes + voteSize + 16)) ∨
      (state.readU64 votes ≠ 0 ∧ state.readU64 votes = state.readU64 (votes + voteSize + voteSize) ∧
        Verify.readPubkey state (votes + 16) = Verify.readPubkey state (votes + voteSize + voteSize + 16)) ∨
      (state.readU64 (votes + voteSize) ≠ 0 ∧
        state.readU64 (votes + voteSize) = state.readU64 (votes + voteSize + voteSize) ∧
        Verify.readPubkey state (votes + voteSize + 16) =
          Verify.readPubkey state (votes + voteSize + voteSize + 16)) := by
  rw [run] at h
  injection h with hv
  subst hv
  exact key _ _ _ _ _ (fun h => h.1) (fun h => h.1) (fun h => h.1)

end B010

open LeanSVM Foundra.AuraProofMarket in
theorem Foundra.AuraProofMarket.acceptedVerdict_nonzero_iff_quorum (votes : Ptr) (state s' : SvmState)
    (verdict : UInt64) (h : acceptedVerdict votes state = .ok verdict s') :
    verdict ≠ 0 ↔
      (state.readU64 votes ≠ 0 ∧ state.readU64 votes = state.readU64 (votes + voteSize) ∧
        Verify.readPubkey state (votes + 16) = Verify.readPubkey state (votes + voteSize + 16)) ∨
      (state.readU64 votes ≠ 0 ∧ state.readU64 votes = state.readU64 (votes + voteSize + voteSize) ∧
        Verify.readPubkey state (votes + 16) = Verify.readPubkey state (votes + voteSize + voteSize + 16)) ∨
      (state.readU64 (votes + voteSize) ≠ 0 ∧
        state.readU64 (votes + voteSize) = state.readU64 (votes + voteSize + voteSize) ∧
        Verify.readPubkey state (votes + voteSize + 16) =
          Verify.readPubkey state (votes + voteSize + voteSize + 16)) := by
  first
    | exact B010.main ..
    | (apply B010.main <;> assumption)
    | (intros; apply B010.main <;> assumption)
    | (intros; apply B010.main <;> first | assumption | omega | simp_all)
