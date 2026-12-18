import LeanMultisig.Model.Proofs

open LeanMultisig.Model LeanMultisig.Model.Proofs

namespace BallotRun

def Safe (m : Multisig) (p : Proposal) : Prop :=
  p.approved.Nodup ∧ p.rejected.Nodup ∧ (∀ k ∈ p.approved, k ∉ p.rejected) ∧
  (∀ k ∈ p.approved, m.memberHasPermission k .vote = true) ∧
  (∀ ts, p.status = .approved ts → m.threshold ≤ p.approved.length)

theorem yes {m : Multisig} {q r : Proposal} {k : Pubkey} {t : Int}
    (safe : Safe m q) (h : proposalApprove m q k t = .ok r) : Safe m r := by
  obtain ⟨na,nr,dis,voters,_⟩ := safe
  obtain ⟨a,b,c⟩ := proposalApprove_preserves_disjoint_and_nodup _ _ _ _ _ na nr dis h
  refine ⟨a,b,c,?_,fun ts => proposalApprove_approved_implies_threshold _ _ _ _ _ ts h⟩
  have eligible := proposalApprove_requires_vote _ _ _ _ _ h
  unfold proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  cases hs : q.status with
  | active u =>
    rw [hs] at h
    dsimp only at h
    split at h; · cases h
    split at h; · cases h
    cases h
    intro x hx
    rcases (mem_insertKeySorted k x q.approved).mp hx with rfl|old
    · exact eligible.2
    · exact voters x old
  | _ => rw [hs] at h; cases h

theorem no {m : Multisig} {q r : Proposal} {k : Pubkey} {t : Int}
    (safe : Safe m q) (h : proposalReject m q k t = .ok r) : Safe m r := by
  obtain ⟨na,nr,dis,voters,_⟩ := safe
  obtain ⟨a,b,c⟩ := proposalReject_preserves_disjoint_and_nodup _ _ _ _ _ na nr dis h
  refine ⟨a,b,c,?_⟩
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hs : q.status with
  | active u =>
    rw [hs] at h
    dsimp only at h
    split at h; · cases h
    split at h; · cases h
    cases h
    refine ⟨fun x hx => voters x (mem_removeKey_imp k x _ hx), ?_⟩
    intro ts he
    dsimp only at he
    split at he
    · cases he
    · cases he
  | _ => rw [hs] at h; cases h
end BallotRun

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
  have base : BallotRun.Safe ms p0 := by
    unfold proposalCreate at hcreate
    iterate 4
      split at hcreate; · cases hcreate
    cases hcreate
    simp [BallotRun.Safe]
  suffices safe : BallotRun.Safe ms p from
    ⟨safe.1,safe.2.2.2.1,safe.2.2.2.2 ts happ⟩
  clear hcreate happ
  induction votes generalizing p0 with
  | nil =>
    change Except.ok p0 = (Except.ok p : Except MultisigError Proposal) at hrun
    cases hrun
    exact base
  | cons v vs ih =>
    obtain ⟨flag,k,t⟩ := v
    cases flag
    · cases he : proposalReject ms p0 k t with
      | error e => simp [List.foldlM_cons,he,Bind.bind,Except.bind] at hrun
      | ok q =>
        refine ih q ?_ (BallotRun.no base he)
        simpa [List.foldlM_cons,he,Bind.bind,Except.bind] using hrun
    · cases he : proposalApprove ms p0 k t with
      | error e => simp [List.foldlM_cons,he,Bind.bind,Except.bind] at hrun
      | ok q =>
        refine ih q ?_ (BallotRun.yes base he)
        simpa [List.foldlM_cons,he,Bind.bind,Except.bind] using hrun
