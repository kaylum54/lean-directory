import LeanBunker.Model.Trace

namespace LeanBunker.Model

variable {T : Sorts}

/-- While a proposal is pending, every set approval bit is backed by a signature the oracle
    accepts for that slot's current key, at the current nonce, over the pending hash. -/
private def ApprovalsBacked (o : Oracle T) (s : State T) : Prop :=
  s.pending = true → ∀ i : Slot, s.approvals i = true →
    s.present i = true ∧ i.val < s.keyCount ∧
      ∃ σ : T.Sig, o.valid (s.keys i) s.nonce s.pendingHash σ = .ok true

private theorem approvalsBacked_step (o : Oracle T) (s s' : State T) (x : Instr T)
    (hs : ApprovalsBacked o s) (h : step o s x = .ok s') : ApprovalsBacked o s' := by
  intro hpend i happ
  cases x with
  | addKey c sg idx raw =>
    obtain ⟨-, -, -, hi, k, hk, hpres, -, rfl⟩ := step_addKey_ok h
    obtain ⟨hp, hlt, σ, hσ⟩ := hs hpend i happ
    have hne : i ≠ ⟨idx, hi⟩ := by
      intro he; rw [he, hpres] at hp; cases hp
    refine ⟨?_, hlt, σ, ?_⟩
    · simp only [setBit]; rw [ite_eq_right hne]; exact hp
    · simp only [setKey]; rw [ite_eq_right hne]; exact hσ
  | finalize c sg =>
    obtain ⟨-, -, -, -, -, rfl⟩ := step_finalize_ok h
    exact hs hpend i happ
  | propose hash idx σ =>
    obtain ⟨-, hi, hk, hpres, hval, hcase⟩ := step_propose_ok h
    rcases hcase with ⟨hsp, hsh, -, rfl⟩ | ⟨-, rfl⟩
    · simp only [setBit] at happ
      by_cases he : i = ⟨idx, hi⟩
      · subst he
        exact ⟨hpres, hk, σ, by rw [hsh]; exact hval⟩
      · rw [ite_eq_right he] at happ
        obtain ⟨hp, hlt, τ, hτ⟩ := hs hsp i happ
        exact ⟨hp, hlt, τ, by simpa [hsh] using hτ⟩
    · simp only [onlyBit, decide_eq_true_eq] at happ
      subst happ
      exact ⟨hpres, hk, σ, hval⟩
  | approve idx σ =>
    obtain ⟨-, hsp, hi, hk, hpres, -, hval, rfl⟩ := step_approve_ok h
    simp only [setBit] at happ
    by_cases he : i = ⟨idx, hi⟩
    · subst he
      exact ⟨hpres, hk, σ, hval⟩
    · rw [ite_eq_right he] at happ
      exact hs hsp i happ
  | execute action ctx =>
    obtain ⟨-, -, -, -, -, hrun⟩ := step_execute_ok h
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok hrun
    cases hpend
  | executeWithSigs entries action ctx =>
    obtain ⟨-, -, -, -, -, hrun⟩ := step_executeWithSigs_ok h
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok hrun
    cases hpend

private theorem approvalsBacked_reachable (o : Oracle T) (s : State T)
    (hr : Reachable o s) : ApprovalsBacked o s := by
  obtain ⟨a, t, n, zk, zh, s0, tr, hi, rfl⟩ := hr
  refine runs_preserves (ApprovalsBacked o) o
    (fun s s' x hs h => approvalsBacked_step o s s' x hs h) tr s0 ?_
  unfold init at hi
  split at hi
  · cases hi
    intro hpend
    cases hpend
  · cases hi

end LeanBunker.Model

theorem LeanBunker.Model.execute_backed_by_current_signatures {T : Sorts} (o : Oracle T)
    (s s' : State T) (action : T.Bytes) (ctx : T.Ctx) (hr : Reachable o s)
    (h : step o s (.execute action ctx) = .ok s') :
    ∃ S : List Slot, S.Nodup ∧ s.threshold ≤ S.length ∧
      ∀ i ∈ S, s.present i = true ∧ i.val < s.keyCount ∧
        ∃ σ : T.Sig, o.valid (s.keys i) s.nonce (o.sha action) σ = .ok true := by
  obtain ⟨-, hpend, hthr, hsha, -, -⟩ := LeanBunker.Model.step_execute_ok h
  have hbacked := LeanBunker.Model.approvalsBacked_reachable o s hr hpend
  refine ⟨LeanBunker.Model.allSlots.filter
      (fun j => s.approvals j && s.present j && decide (j.val < s.keyCount)),
    (List.filter_sublist).nodup LeanBunker.Model.allSlots_nodup, hthr, ?_⟩
  intro i hi
  rw [List.mem_filter] at hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨hp, hlt, σ, hσ⟩ := hbacked i hi.2.1.1
  exact ⟨hp, hlt, σ, by rw [hsha]; exact hσ⟩
