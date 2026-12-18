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
  -- Membership in the approval list after one approve step.
  have approve_mem : ∀ (q q' : Proposal) (member : Pubkey) (now : Int),
      proposalApprove ms q member now = .ok q' →
      ∀ k ∈ q'.approved, k = member ∨ k ∈ q.approved := by
    intro q q' member now h k hk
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
        rwa [Proofs.mem_insertKeySorted] at hk
    | _ => rw [hst] at h; cases h
  -- Membership in the approval list after one reject step comes from before.
  have reject_mem : ∀ (q q' : Proposal) (member : Pubkey) (now : Int),
      proposalReject ms q member now = .ok q' →
      ∀ k ∈ q'.approved, k ∈ q.approved := by
    intro q q' member now h k hk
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
        exact Proofs.mem_removeKey_imp member k q.approved hk
    | _ => rw [hst] at h; cases h
  -- A reject step never leaves the proposal Approved.
  have reject_not_approved : ∀ (q q' : Proposal) (member : Pubkey) (now t : Int),
      proposalReject ms q member now = .ok q' → q'.status ≠ .approved t := by
    intro q q' member now t h happ'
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
        dsimp only at happ'
        split at happ'
        · cases happ'
        · cases happ'
    | _ => rw [hst] at h; cases h
  -- Invariant carried along the whole vote run: approval/rejection lists are
  -- duplicate-free and disjoint, every approver holds the vote permission,
  -- and an Approved status already implies the threshold is met.
  have gen : ∀ (vs : List (Bool × Pubkey × Int)) (q0 q : Proposal),
      q0.approved.Nodup → q0.rejected.Nodup →
      (∀ k, k ∈ q0.approved → k ∉ q0.rejected) →
      (∀ k ∈ q0.approved, ms.memberHasPermission k .vote = true) →
      (∀ t, q0.status = .approved t → ms.threshold ≤ q0.approved.length) →
      vs.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        q0 = .ok q →
      q.approved.Nodup ∧ q.rejected.Nodup ∧
        (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
        (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ t, q.status = .approved t → ms.threshold ≤ q.approved.length) := by
    intro vs
    induction vs with
    | nil =>
        intro q0 q hndA hndR hdisj hvote hthr hrun'
        simp only [List.foldlM_nil] at hrun'
        cases hrun'
        exact ⟨hndA, hndR, hdisj, hvote, hthr⟩
    | cons v vs ih =>
        intro q0 q hndA hndR hdisj hvote hthr hrun'
        rw [List.foldlM_cons] at hrun'
        cases hstep : (if v.1 then proposalApprove ms q0 v.2.1 v.2.2
                        else proposalReject ms q0 v.2.1 v.2.2) with
        | error e =>
            rw [hstep] at hrun'
            cases hrun'
        | ok q1 =>
            rw [hstep] at hrun'
            dsimp only [bind, Except.bind] at hrun'
            -- Invariant after the first vote, split on approve vs reject.
            have hinv : q1.approved.Nodup ∧ q1.rejected.Nodup ∧
                (∀ k, k ∈ q1.approved → k ∉ q1.rejected) ∧
                (∀ k ∈ q1.approved, ms.memberHasPermission k .vote = true) ∧
                (∀ t, q1.status = .approved t → ms.threshold ≤ q1.approved.length) := by
              cases hv : v.1 with
              | true =>
                  simp only [hv, ↓reduceIte] at hstep
                  obtain ⟨h1, h2, h3⟩ :=
                    Proofs.proposalApprove_preserves_disjoint_and_nodup
                      ms q0 q1 v.2.1 v.2.2 hndA hndR hdisj hstep
                  refine ⟨h1, h2, h3, ?_, ?_⟩
                  · intro k hk
                    cases approve_mem q0 q1 v.2.1 v.2.2 hstep k hk with
                    | inl hkm =>
                        subst hkm
                        exact (Proofs.proposalApprove_requires_vote
                          ms q0 q1 v.2.1 v.2.2 hstep).2
                    | inr hk0 => exact hvote k hk0
                  · intro t ht
                    exact Proofs.proposalApprove_approved_implies_threshold
                      ms q0 q1 v.2.1 v.2.2 t hstep ht
              | false =>
                  simp only [hv, Bool.false_eq_true, ↓reduceIte] at hstep
                  obtain ⟨h1, h2, h3⟩ :=
                    Proofs.proposalReject_preserves_disjoint_and_nodup
                      ms q0 q1 v.2.1 v.2.2 hndA hndR hdisj hstep
                  refine ⟨h1, h2, h3, ?_, ?_⟩
                  · intro k hk
                    exact hvote k (reject_mem q0 q1 v.2.1 v.2.2 hstep k hk)
                  · intro t ht
                    exact absurd ht
                      (reject_not_approved q0 q1 v.2.1 v.2.2 t hstep)
            exact ih q1 q hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2.1
              hinv.2.2.2.2 hrun'
  -- The freshly created (non-draft) proposal starts Active with empty lists.
  have hp0 : p0.approved = [] ∧ p0.rejected = [] ∧ p0.status = .active created := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hnd, -, -, hvote, hthr⟩ := gen votes p0 p
    (by rw [hp0.1]; exact List.nodup_nil)
    (by rw [hp0.2.1]; exact List.nodup_nil)
    (by rw [hp0.1]; intro k hk; cases hk)
    (by rw [hp0.1]; intro k hk; cases hk)
    (by intro t ht; rw [hp0.2.2] at ht; cases ht)
    hrun
  exact ⟨hnd, hvote, hthr ts happ⟩
