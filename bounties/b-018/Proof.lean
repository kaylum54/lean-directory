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
  have hbase :
      p0.approved.Nodup ∧
      p0.rejected.Nodup ∧
      (∀ k, k ∈ p0.approved → k ∉ p0.rejected) ∧
      (∀ k ∈ p0.approved, ms.memberHasPermission k .vote = true) ∧
      (∀ ts', p0.status = .approved ts' → ms.threshold ≤ p0.approved.length) := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    refine ⟨List.nodup_nil, List.nodup_nil, ?_, ?_, ?_⟩
    · intro k hk; cases hk
    · intro k hk; cases hk
    · intro ts' hst; cases hst
  have hstep :
      ∀ (q q' : Proposal) (v : Bool × Pubkey × Int),
        q.approved.Nodup ∧
        q.rejected.Nodup ∧
        (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
        (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ ts', q.status = .approved ts' → ms.threshold ≤ q.approved.length) →
        (if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2) = .ok q' →
        q'.approved.Nodup ∧
        q'.rejected.Nodup ∧
        (∀ k, k ∈ q'.approved → k ∉ q'.rejected) ∧
        (∀ k ∈ q'.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ ts', q'.status = .approved ts' → ms.threshold ≤ q'.approved.length) := by
    intro q q' v hinv hok
    obtain ⟨hndA, hndR, hdisj, hvoters, _⟩ := hinv
    cases hv : v.1
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hok
      obtain ⟨hndA', hndR', hdisj'⟩ :=
        Proofs.proposalReject_preserves_disjoint_and_nodup ms q q' v.2.1 v.2.2 hndA hndR hdisj hok
      refine ⟨hndA', hndR', hdisj', ?_, ?_⟩
      · intro k hk
        unfold proposalReject at hok
        split at hok; · cases hok
        split at hok; · cases hok
        cases hst : q.status with
        | active _ =>
            rw [hst] at hok
            dsimp only at hok
            split at hok; · cases hok
            split at hok; · cases hok
            cases hok
            exact hvoters k (Proofs.mem_removeKey_imp v.2.1 k q.approved hk)
        | _ => rw [hst] at hok; cases hok
      · intro ts' hst'
        unfold proposalReject at hok
        split at hok; · cases hok
        split at hok; · cases hok
        cases hst : q.status with
        | active _ =>
            rw [hst] at hok
            dsimp only at hok
            split at hok; · cases hok
            split at hok; · cases hok
            cases hok
            dsimp only at hst'
            split at hst'
            · cases hst'
            · cases hst'
        | _ => rw [hst] at hok; cases hok
    · simp only [hv, ↓reduceIte] at hok
      obtain ⟨hndA', hndR', hdisj'⟩ :=
        Proofs.proposalApprove_preserves_disjoint_and_nodup ms q q' v.2.1 v.2.2 hndA hndR hdisj hok
      have hperm : ms.memberHasPermission v.2.1 .vote = true :=
        (Proofs.proposalApprove_requires_vote ms q q' v.2.1 v.2.2 hok).2
      refine ⟨hndA', hndR', hdisj', ?_, ?_⟩
      · intro k hk
        unfold proposalApprove at hok
        split at hok; · cases hok
        split at hok; · cases hok
        cases hst : q.status with
        | active _ =>
            rw [hst] at hok
            dsimp only at hok
            split at hok; · cases hok
            split at hok; · cases hok
            cases hok
            dsimp only at hk
            rw [Proofs.mem_insertKeySorted] at hk
            cases hk with
            | inl hkeq => subst hkeq; exact hperm
            | inr hkold => exact hvoters k hkold
        | _ => rw [hst] at hok; cases hok
      · intro ts' hst'
        exact Proofs.proposalApprove_approved_implies_threshold ms q q' v.2.1 v.2.2 ts' hok hst'
  have hfold :
      ∀ (vs : List (Bool × Pubkey × Int)) (q0 q : Proposal),
        q0.approved.Nodup ∧
        q0.rejected.Nodup ∧
        (∀ k, k ∈ q0.approved → k ∉ q0.rejected) ∧
        (∀ k ∈ q0.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ ts', q0.status = .approved ts' → ms.threshold ≤ q0.approved.length) →
        vs.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
            if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
            q0 = .ok q →
        q.approved.Nodup ∧
        q.rejected.Nodup ∧
        (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
        (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ ts', q.status = .approved ts' → ms.threshold ≤ q.approved.length) := by
    intro vs
    induction vs with
    | nil =>
        intro q0 q hinv hok
        simp only [List.foldlM_nil, pure, Except.pure] at hok
        cases hok
        exact hinv
    | cons v vs ih =>
        intro q0 q hinv hok
        simp only [List.foldlM_cons, bind, Except.bind] at hok
        cases h1 : (if v.1 then proposalApprove ms q0 v.2.1 v.2.2 else proposalReject ms q0 v.2.1 v.2.2) with
        | error e => rw [h1] at hok; cases hok
        | ok q1 =>
            rw [h1] at hok
            exact ih q1 q (hstep q0 q1 v hinv h1) hok
  obtain ⟨hndA, _, _, hvoters, hthresh⟩ := hfold votes p0 p hbase hrun
  exact ⟨hndA, hvoters, hthresh ts happ⟩
