import LeanMultisig.Model.Proofs

open LeanMultisig.Model

private theorem step_inv (ms : Multisig) (q q' : Proposal) (b : Bool)
    (member : Pubkey) (now : Int)
    (hnd : q.approved.Nodup)
    (hperm : ∀ k ∈ q.approved, ms.memberHasPermission k .vote = true)
    (hstep : (if b then proposalApprove ms q member now
              else proposalReject ms q member now) = .ok q') :
    q'.approved.Nodup ∧
      (∀ k ∈ q'.approved, ms.memberHasPermission k .vote = true) ∧
      (∀ ts, q'.status = .approved ts → ms.threshold ≤ q'.approved.length) := by
  cases b with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      unfold proposalReject at hstep
      split at hstep; · cases hstep
      split at hstep; · cases hstep
      cases hst : q.status with
      | active _ =>
          rw [hst] at hstep
          dsimp only at hstep
          split at hstep; · cases hstep
          split at hstep; · cases hstep
          cases hstep
          refine ⟨LeanMultisig.Model.Proofs.nodup_removeKey member q.approved hnd, ?_, ?_⟩
          · intro k hk
            exact hperm k (LeanMultisig.Model.Proofs.mem_removeKey_imp member k q.approved hk)
          · intro ts happ
            dsimp only at happ
            split at happ
            · cases happ
            · cases happ
      | _ => rw [hst] at hstep; cases hstep
  | true =>
      simp only [↓reduceIte] at hstep
      have hgate : ms.memberHasPermission member .vote = true :=
        (LeanMultisig.Model.Proofs.proposalApprove_requires_vote ms q q' member now hstep).2
      have hthr : ∀ ts, q'.status = .approved ts → ms.threshold ≤ q'.approved.length :=
        fun ts happ =>
          LeanMultisig.Model.Proofs.proposalApprove_approved_implies_threshold
            ms q q' member now ts hstep happ
      unfold proposalApprove at hstep
      split at hstep; · cases hstep
      split at hstep; · cases hstep
      cases hst : q.status with
      | active _ =>
          rw [hst] at hstep
          dsimp only at hstep
          split at hstep; · cases hstep
          split at hstep; · cases hstep
          rename_i _ _ _ hnotA
          have hnotMem : member ∉ q.approved := by
            intro hmem
            exact hnotA (List.contains_iff_mem.mpr hmem)
          cases hstep
          refine ⟨LeanMultisig.Model.Proofs.nodup_insertKeySorted_of_not_mem
                    member q.approved hnd hnotMem, ?_, hthr⟩
          intro k hk
          rw [LeanMultisig.Model.Proofs.mem_insertKeySorted] at hk
          cases hk with
          | inl hkm => subst hkm; exact hgate
          | inr hka => exact hperm k hka
      | _ => rw [hst] at hstep; cases hstep

private theorem run_inv (ms : Multisig) :
    ∀ (votes : List (Bool × Pubkey × Int)) (q p : Proposal),
      q.approved.Nodup →
      (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) →
      (∀ ts, q.status = .approved ts → ms.threshold ≤ q.approved.length) →
      votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
          if v.1 then proposalApprove ms q v.2.1 v.2.2
          else proposalReject ms q v.2.1 v.2.2) q = .ok p →
      p.approved.Nodup ∧
        (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ ts, p.status = .approved ts → ms.threshold ≤ p.approved.length)
  | [], q, p, hnd, hperm, hthr, hrun => by
      simp only [List.foldlM, pure, Except.pure] at hrun
      cases hrun
      exact ⟨hnd, hperm, hthr⟩
  | v :: vs, q, p, hnd, hperm, hthr, hrun => by
      obtain ⟨b, member, now⟩ := v
      rw [List.foldlM_cons] at hrun
      dsimp only at hrun
      cases hstep : (if b then proposalApprove ms q member now
                     else proposalReject ms q member now) with
      | error e =>
          rw [hstep] at hrun
          cases hrun
      | ok q' =>
          rw [hstep] at hrun
          dsimp only [bind, Except.bind] at hrun
          obtain ⟨hnd', hperm', hthr'⟩ := step_inv ms q q' b member now hnd hperm hstep
          exact run_inv ms vs q' p hnd' hperm' hthr' hrun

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
  have hinv : p0.approved.Nodup ∧
      (∀ k ∈ p0.approved, ms.memberHasPermission k .vote = true) ∧
      (∀ ts, p0.status = .approved ts → ms.threshold ≤ p0.approved.length) := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    refine ⟨List.nodup_nil, by simp, ?_⟩
    intro ts happ
    dsimp only at happ
    cases happ
  obtain ⟨hnd, hperm, hthr⟩ := run_inv ms votes p0 p hinv.1 hinv.2.1 hinv.2.2 hrun
  exact ⟨hnd, hperm, hthr ts happ⟩
