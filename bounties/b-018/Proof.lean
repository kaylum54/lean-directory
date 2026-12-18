import LeanMultisig.Model.Proofs

namespace LeanMultisig.Model
open Proofs

-- Track only the approvals. Rejection can remove a key, but never adds one.
private def voteInvariant (ms : Multisig) (q : Proposal) : Prop :=
  q.approved.Nodup ∧
  (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
  (∀ ts, q.status = .approved ts → ms.threshold ≤ q.approved.length)

private theorem approveStep {ms : Multisig} {q r : Proposal} {k : Pubkey} {t : Int}
    (inv : voteInvariant ms q) (ok : proposalApprove ms q k t = .ok r) :
    voteInvariant ms r := by
  have perm := (proposalApprove_requires_vote _ _ _ _ _ ok).2
  have quorum := fun ts => proposalApprove_approved_implies_threshold _ _ _ _ _ ts ok
  unfold proposalApprove at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  cases hs : q.status <;> rw [hs] at ok <;> try cases ok
  dsimp only at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  rename_i fresh
  cases ok
  refine ⟨?_, ?_, quorum⟩
  · exact nodup_insertKeySorted_of_not_mem k q.approved inv.1
      (fun hk => fresh (List.contains_iff_mem.mpr hk))
  · intro x hx
    rcases (mem_insertKeySorted k x q.approved).mp hx with rfl | old
    · exact perm
    · exact inv.2.1 x old

private theorem rejectStep {ms : Multisig} {q r : Proposal} {k : Pubkey} {t : Int}
    (inv : voteInvariant ms q) (ok : proposalReject ms q k t = .ok r) :
    voteInvariant ms r := by
  unfold proposalReject at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  cases hs : q.status <;> rw [hs] at ok <;> try cases ok
  dsimp only at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  cases ok
  refine ⟨nodup_removeKey k _ inv.1, fun x hx =>
    inv.2.1 x (mem_removeKey_imp k x _ hx), ?_⟩
  intro ts h
  dsimp only at h
  split at h <;> cases h

private def voteStep (ms : Multisig) (q : Proposal) (v : Bool × Pubkey × Int) :=
  if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2

private theorem runVotes {ms : Multisig} {q p : Proposal} (vs : List (Bool × Pubkey × Int))
    (inv : voteInvariant ms q) (run : vs.foldlM (voteStep ms) q = .ok p) :
    voteInvariant ms p := by
  induction vs generalizing q with
  | nil =>
    change Except.ok q = (Except.ok p : Except MultisigError Proposal) at run
    cases run
    exact inv
  | cons v vs ih =>
    rw [List.foldlM_cons] at run
    cases step : voteStep ms q v with
    | error e => rw [step] at run; cases run
    | ok r =>
      rw [step] at run
      apply ih (q := r) _ run
      unfold voteStep at step
      split at step
      · exact approveStep inv step
      · exact rejectStep inv step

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
  have start : voteInvariant ms p0 := by
    unfold proposalCreate at hcreate
    iterate 4 (split at hcreate; · cases hcreate)
    cases hcreate
    simp [voteInvariant]
  have finish := runVotes votes start hrun
  exact ⟨finish.1, finish.2.1, finish.2.2 ts happ⟩
