import LeanBunker.Model.Trace

namespace LeanBunker.Model

variable {T : Sorts}

/-- Invariant: every set approval bit is backed by a signature the oracle accepts for that
    slot's current key, at the current nonce, over the pending hash; the slot is present. -/
private def ApprovalsBacked (o : Oracle T) (s : State T) : Prop :=
  ∀ i : Slot, s.approvals i = true → s.present i = true ∧
    ∃ σ : T.Sig, o.valid (s.keys i) s.nonce s.pendingHash σ = .ok true

private theorem approvalsBacked_init (o : Oracle T) {a : T.Addr} {t n : Nat}
    {zk : T.Key} {zh : T.Hash} {s : State T} (h : init a t n zk zh = .ok s) :
    ApprovalsBacked o s := by
  unfold init at h
  split at h
  · cases h
    intro i hai
    simp [noBits] at hai
  · cases h

private theorem approvalsBacked_step (o : Oracle T) {s s' : State T} {i : Instr T}
    (hs : ApprovalsBacked o s) (h : step o s i = .ok s') : ApprovalsBacked o s' := by
  cases i with
  | addKey c sg idx raw =>
    obtain ⟨-, -, -, hi, k, -, habs, -, rfl⟩ := step_addKey_ok h
    intro j haj
    obtain ⟨hp, σ, hσ⟩ := hs j haj
    have hne : j ≠ ⟨idx, hi⟩ := fun he => by
      rw [he, habs] at hp
      cases hp
    refine ⟨?_, σ, ?_⟩
    · show setBit s.present ⟨idx, hi⟩ j = true
      simp [setBit, hne, hp]
    · show o.valid (setKey s.keys ⟨idx, hi⟩ k j) s.nonce s.pendingHash σ = .ok true
      simp [setKey, hne, hσ]
  | finalize c sg =>
    obtain ⟨-, -, -, -, -, rfl⟩ := step_finalize_ok h
    intro j haj
    exact hs j haj
  | propose hash idx σ =>
    obtain ⟨-, hi, -, hp, hval, hor⟩ := step_propose_ok h
    rcases hor with ⟨-, hhash, -, rfl⟩ | ⟨-, rfl⟩
    · intro j haj
      by_cases hje : j = ⟨idx, hi⟩
      · subst hje
        refine ⟨hp, σ, ?_⟩
        rw [hhash]
        exact hval
      · have haj' : s.approvals j = true := by simpa [setBit, hje] using haj
        exact hs j haj'
    · intro j haj
      have hje : j = ⟨idx, hi⟩ := by simpa [onlyBit] using haj
      subst hje
      exact ⟨hp, σ, hval⟩
  | approve idx σ =>
    obtain ⟨-, -, hi, -, hp, -, hval, rfl⟩ := step_approve_ok h
    intro j haj
    by_cases hje : j = ⟨idx, hi⟩
    · subst hje
      exact ⟨hp, σ, hval⟩
    · have haj' : s.approvals j = true := by simpa [setBit, hje] using haj
      exact hs j haj'
  | execute b c =>
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok (step_execute_ok h).2.2.2.2.2
    intro j haj
    simp [noBits] at haj
  | executeWithSigs es b c =>
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok (step_executeWithSigs_ok h).2.2.2.2.2
    intro j haj
    simp [noBits] at haj

private theorem approvalsBacked_reachable (o : Oracle T) {s : State T}
    (hr : Reachable o s) : ApprovalsBacked o s := by
  obtain ⟨a, t, n, zk, zh, s0, tr, hi, rfl⟩ := hr
  exact runs_preserves (ApprovalsBacked o) o
    (fun _ _ _ hs h => approvalsBacked_step o hs h) tr s0 (approvalsBacked_init o hi)

end LeanBunker.Model

open LeanBunker.Model

theorem LeanBunker.Model.execute_backed_by_current_signatures {T : Sorts} (o : Oracle T)
    (s s' : State T) (action : T.Bytes) (ctx : T.Ctx) (hr : Reachable o s)
    (h : step o s (.execute action ctx) = .ok s') :
    ∃ S : List Slot, S.Nodup ∧ s.threshold ≤ S.length ∧
      ∀ i ∈ S, s.present i = true ∧ i.val < s.keyCount ∧
        ∃ σ : T.Sig, o.valid (s.keys i) s.nonce (o.sha action) σ = .ok true := by
  obtain ⟨-, -, hhash, q, hnd, hlen, hq⟩ :=
    LeanBunker.Model.I1_execute_needs_quorum o s s' action ctx h
  have hback := LeanBunker.Model.approvalsBacked_reachable o hr
  refine ⟨q, hnd, hlen, fun i hi => ?_⟩
  obtain ⟨ha, hp, hk⟩ := hq i hi
  obtain ⟨-, σ, hσ⟩ := hback i ha
  exact ⟨hp, hk, σ, by rw [hhash]; exact hσ⟩
