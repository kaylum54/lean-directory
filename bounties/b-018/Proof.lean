import LeanMultisig.Model.Proofs

namespace LeanMultisig.Model

open LeanMultisig.Model.Proofs

private def ApprovedInv (ms : Multisig) (q : Proposal) : Prop :=
  q.approved.Nodup ∧ q.rejected.Nodup ∧
    (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
    (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
    (∀ t : Int, q.status = .approved t → ms.threshold ≤ q.approved.length)

private theorem approvedInv_approve (ms : Multisig) (q q' : Proposal)
    (member : Pubkey) (now : Int) (hinv : ApprovedInv ms q)
    (h : proposalApprove ms q member now = .ok q') : ApprovedInv ms q' := by
  obtain ⟨hndA, hndR, hdisj, hvote, _⟩ := hinv
  have hpres := proposalApprove_preserves_disjoint_and_nodup ms q q' member now hndA hndR hdisj h
  have hmember := (proposalApprove_requires_vote ms q q' member now h).2
  refine ⟨hpres.1, hpres.2.1, hpres.2.2, ?_, ?_⟩
  · intro k hk
    -- characterise q'.approved by unfolding the successful approve step
    unfold proposalApprove at h
    split at h; · cases h
    split at h; · cases h
    cases hst : q.status with
    | active _ =>
        rw [hst] at h
        dsimp only at h
        split at h; · cases h
        split at h; · cases h
        cases h
        dsimp only at hk
        rw [mem_insertKeySorted] at hk
        cases hk with
        | inl hkm => rw [hkm]; exact hmember
        | inr hkq => exact hvote k hkq
    | _ => rw [hst] at h; cases h
  · intro t ht
    exact proposalApprove_approved_implies_threshold ms q q' member now t h ht

private theorem approvedInv_reject (ms : Multisig) (q q' : Proposal)
    (member : Pubkey) (now : Int) (hinv : ApprovedInv ms q)
    (h : proposalReject ms q member now = .ok q') : ApprovedInv ms q' := by
  obtain ⟨hndA, hndR, hdisj, hvote, _⟩ := hinv
  have hpres := proposalReject_preserves_disjoint_and_nodup ms q q' member now hndA hndR hdisj h
  refine ⟨hpres.1, hpres.2.1, hpres.2.2, ?_, ?_⟩
  · intro k hk
    unfold proposalReject at h
    split at h; · cases h
    split at h; · cases h
    cases hst : q.status with
    | active _ =>
        rw [hst] at h
        dsimp only at h
        split at h; · cases h
        split at h; · cases h
        cases h
        dsimp only at hk
        exact hvote k (mem_removeKey_imp member k q.approved hk)
    | _ => rw [hst] at h; cases h
  · intro t ht
    exfalso
    unfold proposalReject at h
    split at h; · cases h
    split at h; · cases h
    cases hst : q.status with
    | active _ =>
        rw [hst] at h
        dsimp only at h
        split at h; · cases h
        split at h; · cases h
        cases h
        dsimp only at ht
        split at ht
        · cases ht
        · cases ht
    | _ => rw [hst] at h; cases h

private theorem approvedInv_fold (ms : Multisig) :
    ∀ (votes : List (Bool × Pubkey × Int)) (q p : Proposal),
      ApprovedInv ms q →
      votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        q = .ok p →
      ApprovedInv ms p
  | [], q, p, hinv, h => by
      simp only [List.foldlM_nil] at h
      cases h
      exact hinv
  | v :: vs, q, p, hinv, h => by
      simp only [List.foldlM_cons] at h
      cases hv : v.1 with
      | true =>
          simp only [hv, ↓reduceIte] at h
          cases hstep : proposalApprove ms q v.2.1 v.2.2 with
          | error e => rw [hstep] at h; cases h
          | ok q' =>
              rw [hstep] at h
              exact approvedInv_fold ms vs q' p
                (approvedInv_approve ms q q' v.2.1 v.2.2 hinv hstep) h
      | false =>
          simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
          cases hstep : proposalReject ms q v.2.1 v.2.2 with
          | error e => rw [hstep] at h; cases h
          | ok q' =>
              rw [hstep] at h
              exact approvedInv_fold ms vs q' p
                (approvedInv_reject ms q q' v.2.1 v.2.2 hinv hstep) h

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
  have hcreate' := hcreate
  unfold proposalCreate at hcreate'
  split at hcreate'; · cases hcreate'
  split at hcreate'; · cases hcreate'
  split at hcreate'; · cases hcreate'
  split at hcreate'; · cases hcreate'
  cases hcreate'
  have hinv : LeanMultisig.Model.ApprovedInv ms
      { multisig := multisigKey, transactionIndex := txIndex,
        status := (if false then ProposalStatus.draft created else ProposalStatus.active created),
        approved := [], rejected := [], cancelled := [] } := by
    refine ⟨by simp, by simp, by simp, by simp, ?_⟩
    intro t ht
    simp at ht
  have hfin := LeanMultisig.Model.approvedInv_fold ms votes _ p hinv hrun
  obtain ⟨hnd, _, _, hvote, hthresh⟩ := hfin
  exact ⟨hnd, hvote, hthresh ts happ⟩
