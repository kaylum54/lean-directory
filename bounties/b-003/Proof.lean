import LeanBunker.Model.Trace

open LeanBunker.Model
namespace VoteEvidence
variable {T : Sorts}

-- Only a present key can have a live vote. This also rules out changing a
-- voting key during setup, since addKey writes only an absent slot.
def Backed (o : Oracle T) (s : State T) : Prop :=
  ∀ j, s.approvals j = true → s.present j = true ∧
    ∃ σ, o.valid (s.keys j) s.nonce s.pendingHash σ = .ok true

theorem preserve (o : Oracle T) (s t : State T) (ins : Instr T)
    (hs : Backed o s) (h : step o s ins = .ok t) : Backed o t := by
  intro j hj
  cases ins with
  | addKey c sg idx raw =>
    obtain ⟨_, _, _, hi, k, _, empty, _, rfl⟩ := step_addKey_ok h
    obtain ⟨present, sig⟩ := hs j hj
    have ne : j ≠ ⟨idx, hi⟩ := by
      intro eq
      subst j
      rw [empty] at present
      contradiction
    simpa only [setBit, setKey, ne, ↓reduceIte] using And.intro present sig
  | finalize c sg =>
    obtain ⟨_, _, _, _, _, rfl⟩ := step_finalize_ok h
    exact hs j hj
  | propose hash idx σ =>
    obtain ⟨_, hi, _, present, valid, hjoin | hnew⟩ := step_propose_ok h
    · obtain ⟨_, heq, _, rfl⟩ := hjoin
      subst hash
      by_cases eq : j = ⟨idx, hi⟩
      · subst j
        exact ⟨present, σ, valid⟩
      · exact hs j (by simpa only [setBit, eq, ↓reduceIte] using hj)
    · obtain ⟨_, rfl⟩ := hnew
      have eq : j = ⟨idx, hi⟩ := of_decide_eq_true hj
      subst j
      exact ⟨present, σ, valid⟩
  | approve idx σ =>
    obtain ⟨_, _, hi, _, present, _, valid, rfl⟩ := step_approve_ok h
    by_cases eq : j = ⟨idx, hi⟩
    · subst j
      exact ⟨present, σ, valid⟩
    · exact hs j (by simpa only [setBit, eq, ↓reduceIte] using hj)
  | execute a c =>
    rw [(I8_execution_completes o s t (.execute a c) rfl h).2.1 j] at hj
    contradiction
  | executeWithSigs es a c =>
    rw [(I8_execution_completes o s t (.executeWithSigs es a c) rfl h).2.1 j] at hj
    contradiction

theorem reachable (o : Oracle T) (s : State T) (hr : Reachable o s) : Backed o s := by
  obtain ⟨_, _, _, _, _, s0, tr, hi, rfl⟩ := hr
  apply runs_preserves (Backed o) o (preserve o) tr s0
  unfold init at hi
  split at hi
  · cases hi
    intro j hj
    cases hj
  · cases hi

end VoteEvidence

theorem LeanBunker.Model.execute_backed_by_current_signatures {T : Sorts} (o : Oracle T)
    (s s' : State T) (action : T.Bytes) (ctx : T.Ctx) (hr : Reachable o s)
    (h : step o s (.execute action ctx) = .ok s') :
    ∃ S : List Slot, S.Nodup ∧ s.threshold ≤ S.length ∧
      ∀ i ∈ S, s.present i = true ∧ i.val < s.keyCount ∧
        ∃ σ : T.Sig, o.valid (s.keys i) s.nonce (o.sha action) σ = .ok true := by
  obtain ⟨_, _, heq, q, nd, size, votes⟩ := I1_execute_needs_quorum o s s' action ctx h
  refine ⟨q, nd, size, fun j hj => ?_⟩
  obtain ⟨bit, present, range⟩ := votes j hj
  rw [heq]
  exact ⟨present, range, (VoteEvidence.reachable o s hr j bit).2⟩
