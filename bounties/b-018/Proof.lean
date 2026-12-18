import LeanMultisig.Model.Proofs

open LeanMultisig.Model
open LeanMultisig.Model.Proofs

private def B018Inv (ms : Multisig) (q : Proposal) : Prop :=
  q.approved.Nodup ∧ q.rejected.Nodup ∧
    (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
    (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
    (∀ ts, q.status = .approved ts → ms.threshold ≤ q.approved.length)

private theorem approve_approved_eq (ms : Multisig) (p p' : Proposal)
    (member : Pubkey) (now : Int)
    (h : proposalApprove ms p member now = .ok p') :
    p'.approved = insertKeySorted member p.approved := by
  unfold proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | active _ =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      rfl
  | _ => rw [hst] at h; cases h

private theorem reject_approved_eq (ms : Multisig) (p p' : Proposal)
    (member : Pubkey) (now : Int)
    (h : proposalReject ms p member now = .ok p') :
    p'.approved = removeKey member p.approved := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | active _ =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      rfl
  | _ => rw [hst] at h; cases h

private theorem reject_status_not_approved (ms : Multisig) (p p' : Proposal)
    (member : Pubkey) (now : Int)
    (h : proposalReject ms p member now = .ok p') :
    ∀ ts, p'.status ≠ .approved ts := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | active t0 =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      intro ts hcon
      dsimp only at hcon
      split at hcon <;> cases hcon
  | _ => rw [hst] at h; cases h

private theorem inv_approve (ms : Multisig) (p p' : Proposal)
    (member : Pubkey) (now : Int) (hinv : B018Inv ms p)
    (h : proposalApprove ms p member now = .ok p') : B018Inv ms p' := by
  obtain ⟨hndA, hndR, hdisj, hperm, _⟩ := hinv
  obtain ⟨hndA', hndR', hdisj'⟩ :=
    proposalApprove_preserves_disjoint_and_nodup ms p p' member now hndA hndR hdisj h
  refine ⟨hndA', hndR', hdisj', ?_, ?_⟩
  · intro k hk
    rw [approve_approved_eq ms p p' member now h, mem_insertKeySorted] at hk
    cases hk with
    | inl hkm =>
        rw [hkm]
        exact (proposalApprove_requires_vote ms p p' member now h).2
    | inr hk => exact hperm k hk
  · intro ts happ
    exact proposalApprove_approved_implies_threshold ms p p' member now ts h happ

private theorem inv_reject (ms : Multisig) (p p' : Proposal)
    (member : Pubkey) (now : Int) (hinv : B018Inv ms p)
    (h : proposalReject ms p member now = .ok p') : B018Inv ms p' := by
  obtain ⟨hndA, hndR, hdisj, hperm, _⟩ := hinv
  obtain ⟨hndA', hndR', hdisj'⟩ :=
    proposalReject_preserves_disjoint_and_nodup ms p p' member now hndA hndR hdisj h
  refine ⟨hndA', hndR', hdisj', ?_, ?_⟩
  · intro k hk
    rw [reject_approved_eq ms p p' member now h] at hk
    exact hperm k (mem_removeKey_imp member k p.approved hk)
  · intro ts happ
    exact absurd happ (reject_status_not_approved ms p p' member now h ts)

private theorem inv_foldl (ms : Multisig) :
    ∀ (votes : List (Bool × Pubkey × Int)) (q p : Proposal),
      B018Inv ms q →
      votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2
        else proposalReject ms q v.2.1 v.2.2) q = .ok p →
      B018Inv ms p
  | [], q, p, hinv, hrun => by
      simp only [List.foldlM] at hrun
      cases hrun
      exact hinv
  | v :: vs, q, p, hinv, hrun => by
      simp only [List.foldlM] at hrun
      cases hstep : (if v.1 then proposalApprove ms q v.2.1 v.2.2
          else proposalReject ms q v.2.1 v.2.2) with
      | error e =>
          rw [hstep] at hrun
          cases hrun
      | ok q' =>
          rw [hstep] at hrun
          dsimp only [bind, Except.bind] at hrun
          have hinv' : B018Inv ms q' := by
            by_cases hv : v.1 = true
            · simp only [hv, ↓reduceIte] at hstep
              exact inv_approve ms q q' v.2.1 v.2.2 hinv hstep
            · have hv' : v.1 = false := by cases h : v.1 <;> simp_all
              simp only [hv', Bool.false_eq_true, ↓reduceIte] at hstep
              exact inv_reject ms q q' v.2.1 v.2.2 hinv hstep
          exact inv_foldl ms vs q' p hinv' hrun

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
  have hinv0 : B018Inv ms p0 := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    exact ⟨by simp, by simp, by simp, by simp, by intro ts' hcon; cases hcon⟩
  have hinv := inv_foldl ms votes p0 p hinv0 hrun
  exact ⟨hinv.1, hinv.2.2.2.1, hinv.2.2.2.2 ts happ⟩
