import LeanBunker.Model.Trace

open LeanBunker.Model

/-- Every set approval bit is backed by a signature the oracle accepts for that slot's
current key, at the current nonce, over the pending hash; the slot is present and a
proposal is pending. -/
private def ApprovalsBacked {T : Sorts} (o : Oracle T) (s : State T) : Prop :=
  ∀ i : Slot, s.approvals i = true → s.present i = true ∧ s.pending = true ∧
    ∃ σ : T.Sig, o.valid (s.keys i) s.nonce s.pendingHash σ = .ok true

private theorem approvalsBacked_step {T : Sorts} (o : Oracle T) (s s' : State T)
    (instr : Instr T) (hQ : ApprovalsBacked o s) (h : step o s instr = .ok s') :
    ApprovalsBacked o s' := by
  cases instr with
  | addKey caller signs idx raw =>
    obtain ⟨-, -, -, hi, k, -, hpres, -, rfl⟩ := step_addKey_ok h
    intro i hai
    obtain ⟨hpi, hpend, σ, hσ⟩ := hQ i hai
    have hne : i ≠ ⟨idx, hi⟩ := fun he => by rw [he, hpres] at hpi; cases hpi
    refine ⟨?_, hpend, σ, ?_⟩
    · show setBit s.present ⟨idx, hi⟩ i = true
      simp [setBit, hne, hpi]
    · show o.valid (setKey s.keys ⟨idx, hi⟩ k i) s.nonce s.pendingHash σ = .ok true
      simp [setKey, hne, hσ]
  | finalize caller signs =>
    obtain ⟨-, -, -, -, -, rfl⟩ := step_finalize_ok h
    exact hQ
  | propose hash idx σ =>
    obtain ⟨-, hi, -, hpres, hval, hcase⟩ := step_propose_ok h
    rcases hcase with ⟨hpend, hhash, -, rfl⟩ | ⟨-, rfl⟩
    · intro i hai
      by_cases he : i = ⟨idx, hi⟩
      · subst he
        exact ⟨hpres, hpend, σ, by rw [hhash]; exact hval⟩
      · have hai' : s.approvals i = true := by
          simpa [setBit, he] using hai
        exact hQ i hai'
    · intro i hai
      have he : i = ⟨idx, hi⟩ := by
        have := hai
        simp only [onlyBit, decide_eq_true_eq] at this
        exact this
      subst he
      exact ⟨hpres, rfl, σ, hval⟩
  | approve idx σ =>
    obtain ⟨-, hpend, hi, -, hpres, -, hval, rfl⟩ := step_approve_ok h
    intro i hai
    by_cases he : i = ⟨idx, hi⟩
    · subst he
      exact ⟨hpres, hpend, σ, hval⟩
    · have hai' : s.approvals i = true := by
        simpa [setBit, he] using hai
      exact hQ i hai'
  | execute action ctx =>
    obtain ⟨-, -, -, -, -, hrun⟩ := step_execute_ok h
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok hrun
    intro i hai
    cases hai
  | executeWithSigs entries action ctx =>
    obtain ⟨-, -, -, -, -, hrun⟩ := step_executeWithSigs_ok h
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok hrun
    intro i hai
    cases hai

private theorem approvalsBacked_reachable {T : Sorts} (o : Oracle T) (s : State T)
    (hr : Reachable o s) : ApprovalsBacked o s := by
  obtain ⟨a, t, n, zk, zh, s0, tr, hi, rfl⟩ := hr
  refine runs_preserves (ApprovalsBacked o) o
    (fun s s' instr hQ h => approvalsBacked_step o s s' instr hQ h) tr s0 ?_
  unfold init at hi
  split at hi
  · cases hi
    intro i hai
    cases hai
  · cases hi

theorem LeanBunker.Model.execute_backed_by_current_signatures {T : Sorts} (o : Oracle T)
    (s s' : State T) (action : T.Bytes) (ctx : T.Ctx) (hr : Reachable o s)
    (h : step o s (.execute action ctx) = .ok s') :
    ∃ S : List Slot, S.Nodup ∧ s.threshold ≤ S.length ∧
      ∀ i ∈ S, s.present i = true ∧ i.val < s.keyCount ∧
        ∃ σ : T.Sig, o.valid (s.keys i) s.nonce (o.sha action) σ = .ok true := by
  obtain ⟨-, -, hsha, q, hnodup, hlen, hq⟩ :=
    I1_execute_needs_quorum o s s' action ctx h
  have hQ := approvalsBacked_reachable o s hr
  refine ⟨q, hnodup, hlen, fun i hi => ?_⟩
  obtain ⟨happ, hpres, hval⟩ := hq i hi
  obtain ⟨-, -, σ, hσ⟩ := hQ i happ
  exact ⟨hpres, hval, σ, by rw [hsha]; exact hσ⟩
