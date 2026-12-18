import LeanMultisig.Model.Proofs

open LeanMultisig.Model LeanMultisig.Model.Proofs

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
  let step : Proposal → Bool × Pubkey × Int → Except MultisigError Proposal :=
    fun q v => if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2
  let Inv : Proposal → Prop := fun q =>
    q.approved.Nodup ∧ q.rejected.Nodup ∧ (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
    (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
    (∀ ts', q.status = .approved ts' → ms.threshold ≤ q.approved.length)
  have hstep : ∀ (q q' : Proposal) (v : Bool × Pubkey × Int),
      step q v = .ok q' → Inv q → Inv q' := by
    intro q q' v h hInv
    unfold Inv at hInv
    obtain ⟨hnd, hndR, hdisj, hperm, hthr⟩ := hInv
    unfold step at h
    cases hv : v.1
    · have h' : proposalReject ms q v.2.1 v.2.2 = .ok q' := by
        rw [hv] at h
        exact h
      obtain ⟨h1, h2, h3⟩ :=
        proposalReject_preserves_disjoint_and_nodup ms q q' v.2.1 v.2.2 hnd hndR hdisj h'
      have key : q'.approved = removeKey v.2.1 q.approved ∧
          ∀ ts', ¬ q'.status = .approved ts' := by
        unfold proposalReject at h'
        split at h'
        · cases h'
        split at h'
        · cases h'
        cases hst : q.status with
        | active ts0 =>
          rw [hst] at h'
          dsimp only at h'
          split at h'
          · cases h'
          split at h'
          · cases h'
          cases h'
          refine ⟨rfl, ?_⟩
          intro ts' heq
          split at heq
          · cases heq
          · cases heq
        | _ =>
          rw [hst] at h'
          dsimp only at h'
          cases h'
      obtain ⟨hA, hNS⟩ := key
      refine ⟨h1, h2, h3, ?_, ?_⟩
      · intro k hk
        rw [hA] at hk
        exact hperm k (mem_removeKey_imp v.2.1 k q.approved hk)
      · intro ts' heq
        exact absurd heq (hNS ts')
    · have h' : proposalApprove ms q v.2.1 v.2.2 = .ok q' := by
        rw [hv] at h
        exact h
      obtain ⟨h1, h2, h3⟩ :=
        proposalApprove_preserves_disjoint_and_nodup ms q q' v.2.1 v.2.2 hnd hndR hdisj h'
      have hA : q'.approved = insertKeySorted v.2.1 q.approved := by
        unfold proposalApprove at h'
        split at h'
        · cases h'
        split at h'
        · cases h'
        cases hst : q.status with
        | active ts0 =>
          rw [hst] at h'
          dsimp only at h'
          split at h'
          · cases h'
          split at h'
          · cases h'
          cases h'
          rfl
        | _ =>
          rw [hst] at h'
          dsimp only at h'
          cases h'
      refine ⟨h1, h2, h3, ?_, ?_⟩
      · intro k hk
        rw [hA, mem_insertKeySorted] at hk
        rcases hk with hkm | hka
        · rw [hkm]
          exact (proposalApprove_requires_vote ms q q' v.2.1 v.2.2 h').2
        · exact hperm k hka
      · intro ts' heq
        exact proposalApprove_approved_implies_threshold ms q q' v.2.1 v.2.2 ts' h' heq
  have base : Inv p0 := by
    unfold Inv
    unfold proposalCreate at hcreate
    repeat' split at hcreate
    all_goals try cases hcreate
    all_goals simp
  have hmain : ∀ (vs : List (Bool × Pubkey × Int)) (q : Proposal),
      Inv q → ∀ q', vs.foldlM step q = .ok q' → Inv q' := by
    intro vs
    induction vs with
    | nil =>
      intro q hq q' h
      cases h
      exact hq
    | cons v rest ih =>
      intro q hq q' h
      simp only [List.foldlM] at h
      cases hs : step q v with
      | error e =>
        rw [hs] at h
        cases h
      | ok q1 =>
        rw [hs] at h
        exact ih q1 (hstep q q1 v hs hq) q' h
  have hfin : Inv p := hmain votes p0 base p hrun
  obtain ⟨hnd, _, _, hperm, hthr⟩ := hfin
  exact ⟨hnd, hperm, hthr ts happ⟩
