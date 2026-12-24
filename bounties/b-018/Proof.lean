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
  have hp0 : p0.approved = [] ∧ p0.rejected = [] ∧
      (∀ t : Int, p0.status ≠ .approved t) := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    exact ⟨rfl, rfl, by intro t h; cases h⟩
  have aux : ∀ (vs : List (Bool × Pubkey × Int)) (q r : Proposal),
      q.approved.Nodup → q.rejected.Nodup →
      (∀ k, k ∈ q.approved → k ∉ q.rejected) →
      (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) →
      (∀ t : Int, q.status = .approved t → ms.threshold ≤ q.approved.length) →
      vs.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        q = .ok r →
      r.approved.Nodup ∧ r.rejected.Nodup ∧
        (∀ k, k ∈ r.approved → k ∉ r.rejected) ∧
        (∀ k ∈ r.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ t : Int, r.status = .approved t → ms.threshold ≤ r.approved.length) := by
    intro vs
    induction vs with
    | nil =>
        intro q r h1 h2 h3 h4 h5 hrun
        simp only [List.foldlM_nil] at hrun
        cases hrun
        exact ⟨h1, h2, h3, h4, h5⟩
    | cons v vs ih =>
        intro q r h1 h2 h3 h4 h5 hrun
        rw [List.foldlM_cons] at hrun
        obtain ⟨q', hstep, hrest⟩ : ∃ q',
            (if v.1 then proposalApprove ms q v.2.1 v.2.2
             else proposalReject ms q v.2.1 v.2.2) = .ok q' ∧
            vs.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
              if v.1 then proposalApprove ms q v.2.1 v.2.2
              else proposalReject ms q v.2.1 v.2.2) q' = .ok r := by
          cases hstep : (if v.1 then proposalApprove ms q v.2.1 v.2.2
              else proposalReject ms q v.2.1 v.2.2) with
          | error e => rw [hstep] at hrun; cases hrun
          | ok q' => exact ⟨q', rfl, by rw [hstep] at hrun; exact hrun⟩
        -- invariants for q'
        have hq' : q'.approved.Nodup ∧ q'.rejected.Nodup ∧
            (∀ k, k ∈ q'.approved → k ∉ q'.rejected) ∧
            (∀ k ∈ q'.approved, ms.memberHasPermission k .vote = true) ∧
            (∀ t : Int, q'.status = .approved t → ms.threshold ≤ q'.approved.length) := by
          cases hv : v.1 with
          | true =>
              simp only [hv, ↓reduceIte] at hstep
              obtain ⟨ha, hr, hd⟩ :=
                LeanMultisig.Model.Proofs.proposalApprove_preserves_disjoint_and_nodup
                  ms q q' v.2.1 v.2.2 h1 h2 h3 hstep
              have hvote := (LeanMultisig.Model.Proofs.proposalApprove_requires_vote
                ms q q' v.2.1 v.2.2 hstep).2
              refine ⟨ha, hr, hd, ?_, ?_⟩
              · -- voters: unfold to see approved' = insert
                have hstep2 := hstep
                unfold proposalApprove at hstep2
                split at hstep2; · cases hstep2
                split at hstep2; · cases hstep2
                cases hst : q.status with
                | active _ =>
                    rw [hst] at hstep2
                    dsimp only at hstep2
                    split at hstep2; · cases hstep2
                    split at hstep2; · cases hstep2
                    cases hstep2
                    intro k hk
                    dsimp only at hk
                    rw [LeanMultisig.Model.Proofs.mem_insertKeySorted] at hk
                    cases hk with
                    | inl hkm => subst hkm; exact hvote
                    | inr hka => exact h4 k hka
                | _ => rw [hst] at hstep2; cases hstep2
              · intro t ht
                exact LeanMultisig.Model.Proofs.proposalApprove_approved_implies_threshold
                  ms q q' v.2.1 v.2.2 t hstep ht
          | false =>
              simp only [hv, Bool.false_eq_true, ↓reduceIte] at hstep
              obtain ⟨ha, hr, hd⟩ :=
                LeanMultisig.Model.Proofs.proposalReject_preserves_disjoint_and_nodup
                  ms q q' v.2.1 v.2.2 h1 h2 h3 hstep
              refine ⟨ha, hr, hd, ?_, ?_⟩
              · have hstep2 := hstep
                unfold proposalReject at hstep2
                split at hstep2; · cases hstep2
                split at hstep2; · cases hstep2
                cases hst : q.status with
                | active _ =>
                    rw [hst] at hstep2
                    dsimp only at hstep2
                    split at hstep2; · cases hstep2
                    split at hstep2; · cases hstep2
                    cases hstep2
                    intro k hk
                    dsimp only at hk
                    exact h4 k (LeanMultisig.Model.Proofs.mem_removeKey_imp v.2.1 k q.approved hk)
                | _ => rw [hst] at hstep2; cases hstep2
              · intro t ht
                exfalso
                have hstep2 := hstep
                unfold proposalReject at hstep2
                split at hstep2; · cases hstep2
                split at hstep2; · cases hstep2
                cases hst : q.status with
                | active _ =>
                    rw [hst] at hstep2
                    dsimp only at hstep2
                    split at hstep2; · cases hstep2
                    split at hstep2; · cases hstep2
                    cases hstep2
                    dsimp only at ht
                    split at ht <;> cases ht
                | _ => rw [hst] at hstep2; cases hstep2
        exact ih q' r hq'.1 hq'.2.1 hq'.2.2.1 hq'.2.2.2.1 hq'.2.2.2.2 hrest
  obtain ⟨ha, -, -, hvoters, hthr⟩ := aux votes p0 p
    (by rw [hp0.1]; exact List.nodup_nil)
    (by rw [hp0.2.1]; exact List.nodup_nil)
    (by intro k hk; rw [hp0.1] at hk; cases hk)
    (by intro k hk; rw [hp0.1] at hk; cases hk)
    (by intro t ht; exact absurd ht (hp0.2.2 t))
    hrun
  exact ⟨ha, hvoters, hthr ts happ⟩
