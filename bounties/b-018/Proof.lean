import LeanMultisig.Model.Proofs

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
  -- Invariant maintained by every vote step, starting from creation:
  -- both vote lists are duplicate-free and disjoint, every approver holds
  -- the vote permission, and an Approved status already meets threshold.
  have approve_approved : ∀ (q q' : Proposal) (member : Pubkey) (now : Int),
      proposalApprove ms q member now = .ok q' →
      q'.approved = insertKeySorted member q.approved := by
    intro q q' member now h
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
        rfl
    | _ => rw [hst] at h; cases h
  have reject_approved : ∀ (q q' : Proposal) (member : Pubkey) (now : Int),
      proposalReject ms q member now = .ok q' →
      q'.approved = removeKey member q.approved := by
    intro q q' member now h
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
        rfl
    | _ => rw [hst] at h; cases h
  have reject_not_approved : ∀ (q q' : Proposal) (member : Pubkey) (now t : Int),
      proposalReject ms q member now = .ok q' → q'.status ≠ .approved t := by
    intro q q' member now t h ht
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
  have stepApprove : ∀ (q q' : Proposal) (member : Pubkey) (now : Int),
      (q.approved.Nodup ∧ q.rejected.Nodup ∧
        (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
        (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ t : Int, q.status = .approved t → ms.threshold ≤ q.approved.length)) →
      proposalApprove ms q member now = .ok q' →
      (q'.approved.Nodup ∧ q'.rejected.Nodup ∧
        (∀ k, k ∈ q'.approved → k ∉ q'.rejected) ∧
        (∀ k ∈ q'.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ t : Int, q'.status = .approved t → ms.threshold ≤ q'.approved.length)) := by
    intro q q' member now hq h
    obtain ⟨hndA, hndR, hdisj, hperm, -⟩ := hq
    have hpres := LeanMultisig.Model.Proofs.proposalApprove_preserves_disjoint_and_nodup
      ms q q' member now hndA hndR hdisj h
    have hvote := (LeanMultisig.Model.Proofs.proposalApprove_requires_vote
      ms q q' member now h).2
    refine ⟨hpres.1, hpres.2.1, hpres.2.2, ?_, ?_⟩
    · intro k hk
      rw [approve_approved q q' member now h,
        LeanMultisig.Model.Proofs.mem_insertKeySorted] at hk
      cases hk with
      | inl hkm => subst hkm; exact hvote
      | inr hk' => exact hperm k hk'
    · intro t ht
      exact LeanMultisig.Model.Proofs.proposalApprove_approved_implies_threshold
        ms q q' member now t h ht
  have stepReject : ∀ (q q' : Proposal) (member : Pubkey) (now : Int),
      (q.approved.Nodup ∧ q.rejected.Nodup ∧
        (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
        (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ t : Int, q.status = .approved t → ms.threshold ≤ q.approved.length)) →
      proposalReject ms q member now = .ok q' →
      (q'.approved.Nodup ∧ q'.rejected.Nodup ∧
        (∀ k, k ∈ q'.approved → k ∉ q'.rejected) ∧
        (∀ k ∈ q'.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ t : Int, q'.status = .approved t → ms.threshold ≤ q'.approved.length)) := by
    intro q q' member now hq h
    obtain ⟨hndA, hndR, hdisj, hperm, -⟩ := hq
    have hpres := LeanMultisig.Model.Proofs.proposalReject_preserves_disjoint_and_nodup
      ms q q' member now hndA hndR hdisj h
    refine ⟨hpres.1, hpres.2.1, hpres.2.2, ?_, ?_⟩
    · intro k hk
      rw [reject_approved q q' member now h] at hk
      exact hperm k (LeanMultisig.Model.Proofs.mem_removeKey_imp member k q.approved hk)
    · intro t ht
      exact absurd ht (reject_not_approved q q' member now t h)
  have key : ∀ (vs : List (Bool × Pubkey × Int)) (q q' : Proposal),
      (q.approved.Nodup ∧ q.rejected.Nodup ∧
        (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
        (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ t : Int, q.status = .approved t → ms.threshold ≤ q.approved.length)) →
      vs.foldlM (fun (r : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms r v.2.1 v.2.2
        else proposalReject ms r v.2.1 v.2.2) q = .ok q' →
      (q'.approved.Nodup ∧ q'.rejected.Nodup ∧
        (∀ k, k ∈ q'.approved → k ∉ q'.rejected) ∧
        (∀ k ∈ q'.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ t : Int, q'.status = .approved t → ms.threshold ≤ q'.approved.length)) := by
    intro vs
    induction vs with
    | nil =>
        intro q q' hq h
        simp only [List.foldlM_nil] at h
        have hqq : q = q' := Except.ok.inj h
        subst hqq
        exact hq
    | cons v vs ih =>
        intro q q' hq h
        obtain ⟨b, member, now⟩ := v
        cases b with
        | true =>
            rw [List.foldlM_cons] at h
            dsimp only at h
            cases hstep : proposalApprove ms q member now with
            | error e => simp only [hstep] at h; cases h
            | ok q1 =>
                simp only [hstep] at h
                exact ih q1 q' (stepApprove q q1 member now hq hstep) h
        | false =>
            rw [List.foldlM_cons] at h
            dsimp only at h
            cases hstep : proposalReject ms q member now with
            | error e => simp only [hstep] at h; cases h
            | ok q1 =>
                simp only [hstep] at h
                exact ih q1 q' (stepReject q q1 member now hq hstep) h
  have hinit : (p0.approved.Nodup ∧ p0.rejected.Nodup ∧
      (∀ k, k ∈ p0.approved → k ∉ p0.rejected) ∧
      (∀ k ∈ p0.approved, ms.memberHasPermission k .vote = true) ∧
      (∀ t : Int, p0.status = .approved t → ms.threshold ≤ p0.approved.length)) := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    refine ⟨by simp, by simp, by simp, by simp, ?_⟩
    intro t ht
    simp at ht
  have hfin := key votes p0 p hinit hrun
  exact ⟨hfin.1, hfin.2.2.2.1, hfin.2.2.2.2 ts happ⟩
