import LeanMultisig.Model.Proofs

open LeanMultisig.Model

private theorem approve_mem (ms : Multisig) (q q' : Proposal) (member : Pubkey) (now : Int)
    (h : proposalApprove ms q member now = .ok q') :
    ∀ k ∈ q'.approved, k = member ∨ k ∈ q.approved := by
  unfold proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      intro k hk
      exact (Proofs.mem_insertKeySorted member k q.approved).mp hk
  | _ => rw [hst] at h; cases h

private theorem reject_mem (ms : Multisig) (q q' : Proposal) (member : Pubkey) (now : Int)
    (h : proposalReject ms q member now = .ok q') :
    ∀ k ∈ q'.approved, k ∈ q.approved := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      intro k hk
      exact Proofs.mem_removeKey_imp member k q.approved hk
  | _ => rw [hst] at h; cases h

private theorem reject_not_approved (ms : Multisig) (q q' : Proposal) (member : Pubkey) (now ts : Int)
    (h : proposalReject ms q member now = .ok q') :
    q'.status ≠ .approved ts := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active ts' =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      dsimp only
      split
      · intro hc; cases hc
      · intro hc; cases hc
  | _ => rw [hst] at h; cases h

private def VoteInv (ms : Multisig) (q : Proposal) : Prop :=
  q.approved.Nodup ∧ q.rejected.Nodup ∧ (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
  (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
  (∀ ts, q.status = .approved ts → ms.threshold ≤ q.approved.length)

private theorem inv_approve {ms : Multisig} {q q' : Proposal} {member : Pubkey} {now : Int}
    (hinv : VoteInv ms q) (h : proposalApprove ms q member now = .ok q') : VoteInv ms q' := by
  obtain ⟨hndA, hndR, hdisj, hperm, _⟩ := hinv
  obtain ⟨h1, h2, h3⟩ :=
    Proofs.proposalApprove_preserves_disjoint_and_nodup ms q q' member now hndA hndR hdisj h
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · intro k hk
    rcases approve_mem ms q q' member now h k hk with hkm | hkq
    · rw [hkm]
      exact (Proofs.proposalApprove_requires_vote ms q q' member now h).2
    · exact hperm k hkq
  · intro ts happ
    exact Proofs.proposalApprove_approved_implies_threshold ms q q' member now ts h happ

private theorem inv_reject {ms : Multisig} {q q' : Proposal} {member : Pubkey} {now : Int}
    (hinv : VoteInv ms q) (h : proposalReject ms q member now = .ok q') : VoteInv ms q' := by
  obtain ⟨hndA, hndR, hdisj, hperm, _⟩ := hinv
  obtain ⟨h1, h2, h3⟩ :=
    Proofs.proposalReject_preserves_disjoint_and_nodup ms q q' member now hndA hndR hdisj h
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · intro k hk
    exact hperm k (reject_mem ms q q' member now h k hk)
  · intro ts happ
    exact absurd happ (reject_not_approved ms q q' member now ts h)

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
  have hinv0 : VoteInv ms p0 := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    refine ⟨by simp, by simp, by simp, by simp, ?_⟩
    intro ts' hst
    cases hst
  have key : ∀ (vs : List (Bool × Pubkey × Int)) (q qf : Proposal),
      VoteInv ms q →
      vs.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        q = .ok qf →
      VoteInv ms qf := by
    intro vs
    induction vs with
    | nil =>
        intro q qf hinv h
        simp only [List.foldlM_nil] at h
        have hqq : q = qf := Except.ok.inj h
        subst hqq
        exact hinv
    | cons v vs ih =>
        intro q qf hinv h
        simp only [List.foldlM_cons] at h
        -- h : (do let q' ← step q v; foldlM ... q') = .ok qf
        cases hstep : (if v.1 then proposalApprove ms q v.2.1 v.2.2
                       else proposalReject ms q v.2.1 v.2.2) with
        | error e =>
            rw [hstep] at h
            cases h
        | ok q' =>
            rw [hstep] at h
            dsimp only [bind, Except.bind] at h
            apply ih q' qf _ h
            by_cases hv : v.1 = true
            · rw [hv] at hstep
              simp only [↓reduceIte] at hstep
              exact inv_approve hinv hstep
            · have hvf : v.1 = false := by cases hvv : v.1 <;> simp_all
              rw [hvf] at hstep
              simp only [Bool.false_eq_true, ↓reduceIte] at hstep
              exact inv_reject hinv hstep
  have hinv := key votes p0 p hinv0 hrun
  exact ⟨hinv.1, hinv.2.2.2.1, hinv.2.2.2.2 ts happ⟩
