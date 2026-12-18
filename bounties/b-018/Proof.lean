import LeanMultisig.Model.Proofs

open LeanMultisig.Model.Proofs

namespace LeanMultisig.Model

private def RunGood (ms : Multisig) (q : Proposal) : Prop :=
  q.approved.Nodup ∧ q.rejected.Nodup ∧
  (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
  (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
  (∀ t, q.status = ProposalStatus.approved t → ms.threshold ≤ q.approved.length)

private theorem approve_step_good
    (ms : Multisig) (q q' : Proposal) (member : Pubkey) (now : Int)
    (hgood : RunGood ms q)
    (h : proposalApprove ms q member now = .ok q') :
    RunGood ms q' := by
  have hperm : ms.memberHasPermission member .vote = true :=
    (proposalApprove_requires_vote ms q q' member now h).2
  unfold proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active t =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      rename_i _ _ _ hnotA
      have hnotMem : member ∉ q.approved := by
        intro hmem
        exact hnotA (List.contains_iff_mem.mpr hmem)
      cases h
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact nodup_insertKeySorted_of_not_mem member q.approved hgood.1 hnotMem
      · exact nodup_removeKey member q.rejected hgood.2.1
      · intro k hk hkr
        rw [mem_insertKeySorted] at hk
        cases hk with
        | inl hkm =>
            subst hkm
            exact not_mem_removeKey_of_nodup k q.rejected hgood.2.1 hkr
        | inr hka =>
            exact hgood.2.2.1 k hka (mem_removeKey_imp member k q.rejected hkr)
      · intro k hk
        rw [mem_insertKeySorted] at hk
        cases hk with
        | inl hkm => subst hkm; exact hperm
        | inr hka => exact hgood.2.2.2.1 k hka
      · intro t' ht'
        by_cases hc : (insertKeySorted member q.approved).length ≥ ms.threshold
        · exact hc
        · simp only [hc, ↓reduceIte] at ht'
          cases ht'
  | _ => rw [hst] at h; cases h

private theorem reject_step_good
    (ms : Multisig) (q q' : Proposal) (member : Pubkey) (now : Int)
    (hgood : RunGood ms q)
    (h : proposalReject ms q member now = .ok q') :
    RunGood ms q' := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active t =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      rename_i _ _ _ hnotR
      have hnotMem : member ∉ q.rejected := by
        intro hmem
        exact hnotR (List.contains_iff_mem.mpr hmem)
      cases h
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact nodup_removeKey member q.approved hgood.1
      · exact nodup_insertKeySorted_of_not_mem member q.rejected hgood.2.1 hnotMem
      · intro k hk hkr
        rw [mem_insertKeySorted] at hkr
        cases hkr with
        | inl hkm =>
            subst hkm
            exact not_mem_removeKey_of_nodup k q.approved hgood.1 hk
        | inr hkr' =>
            exact hgood.2.2.1 k (mem_removeKey_imp member k q.approved hk) hkr'
      · intro k hk
        exact hgood.2.2.2.1 k (mem_removeKey_imp member k q.approved hk)
      · intro t' ht'
        by_cases hc : (insertKeySorted member q.rejected).length ≥ ms.cutoff
        · simp only [hc, ↓reduceIte] at ht'
          cases ht'
        · simp only [hc, ↓reduceIte] at ht'
          cases ht'
  | _ => rw [hst] at h; cases h

private theorem foldlM_good
    (ms : Multisig) (votes : List (Bool × Pubkey × Int)) :
    ∀ (q q' : Proposal), RunGood ms q →
      votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        q = .ok q' → RunGood ms q' := by
  induction votes with
  | nil =>
      intro q q' hq h
      simp only [List.foldlM, pure, Except.pure] at h
      cases h
      exact hq
  | cons v vs ih =>
      intro q q' hq h
      simp only [List.foldlM, bind, Except.bind] at h
      cases hv : (if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2) with
      | error e => rw [hv] at h; cases h
      | ok q1 =>
          rw [hv] at h
          refine ih q1 q' ?_ h
          by_cases hb : v.1
          · simp only [hb] at hv
            exact approve_step_good ms q q1 v.2.1 v.2.2 hq hv
          · simp only [hb] at hv
            exact reject_step_good ms q q1 v.2.1 v.2.2 hq hv

private theorem runGood_of_create
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 : Proposal)
    (h : proposalCreate ms multisigKey creator txIndex false created = .ok p0) :
    RunGood ms p0 := by
  unfold proposalCreate at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp

end LeanMultisig.Model

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  have hp0 : RunGood ms p0 := runGood_of_create ms multisigKey creator txIndex created p0 hcreate
  have hp : RunGood ms p := foldlM_good ms votes p0 p hp0 hrun
  exact ⟨hp.1, hp.2.2.2.1, hp.2.2.2.2 ts happ⟩
