import LeanBunker.Model.Trace

namespace LeanBunker.Model

variable {T : Sorts}

/-- Every standing approval bit belongs to a present slot and is backed by a signature the
    verifier accepts for that slot's key, at the bunker's current nonce, over the pending hash. -/
def ApprovalsSigned (o : Oracle T) (s : State T) : Prop :=
  ∀ i : Slot, s.approvals i = true → s.present i = true ∧
    ∃ σ : T.Sig, o.valid (s.keys i) s.nonce s.pendingHash σ = .ok true

/-- A successful action clears every approval bit. -/
theorem runAction_approvals {o : Oracle T} {s s' : State T} {b : T.Bytes} {c : T.Ctx}
    (h : runAction o s b c = .ok s') : s'.approvals = noBits := by
  unfold runAction at h
  split at h
  · cases h
  · rename_i a ha
    split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · cases h; rfl
      · cases h; rfl

/-- A new bunker has no approval bit set. -/
theorem approvalsSigned_init {o : Oracle T} {a : T.Addr} {t n : Nat} {zk : T.Key} {zh : T.Hash}
    {s : State T} (h : init a t n zk zh = .ok s) : ApprovalsSigned o s := by
  unfold init at h
  split at h
  · cases h
    intro i hi
    simp [noBits] at hi
  · cases h

/-- Every successful instruction keeps the invariant. -/
theorem approvalsSigned_step (o : Oracle T) (s s' : State T) (i : Instr T)
    (hs : ApprovalsSigned o s) (h : step o s i = .ok s') : ApprovalsSigned o s' := by
  cases i with
  | addKey c sg idx raw =>
    obtain ⟨-, -, -, hi3, k, -, hpe, -, rfl⟩ := step_addKey_ok h
    intro j hj
    obtain ⟨hp, σ, hσ⟩ := hs j hj
    have hne : j ≠ ⟨idx, hi3⟩ := by
      intro he; rw [he] at hp; rw [hp] at hpe; cases hpe
    refine ⟨by simp [setBit, hp], σ, ?_⟩
    simpa [setKey, hne] using hσ
  | finalize c sg =>
    obtain ⟨-, -, -, -, -, rfl⟩ := step_finalize_ok h
    exact hs
  | propose hash idx σ0 =>
    obtain ⟨-, hi3, -, hp, hv, hcase⟩ := step_propose_ok h
    rcases hcase with ⟨-, hph, -, rfl⟩ | ⟨-, rfl⟩
    · intro j hj
      by_cases he : j = ⟨idx, hi3⟩
      · subst he
        exact ⟨hp, σ0, by rw [hph]; exact hv⟩
      · have hj' : s.approvals j = true := by simpa [setBit, he] using hj
        exact hs j hj'
    · intro j hj
      have he : j = ⟨idx, hi3⟩ := by simpa [onlyBit] using hj
      subst he
      exact ⟨hp, σ0, hv⟩
  | approve idx σ0 =>
    obtain ⟨-, -, hi3, -, hp, -, hv, rfl⟩ := step_approve_ok h
    intro j hj
    by_cases he : j = ⟨idx, hi3⟩
    · subst he
      exact ⟨hp, σ0, hv⟩
    · have hj' : s.approvals j = true := by simpa [setBit, he] using hj
      exact hs j hj'
  | execute b c =>
    obtain ⟨-, -, -, -, -, hr⟩ := step_execute_ok h
    intro j hj
    rw [runAction_approvals hr] at hj
    simp [noBits] at hj
  | executeWithSigs es b c =>
    obtain ⟨-, -, -, -, -, hr⟩ := step_executeWithSigs_ok h
    intro j hj
    rw [runAction_approvals hr] at hj
    simp [noBits] at hj

/-- Hence every reachable bunker satisfies it. -/
theorem approvalsSigned_reachable (o : Oracle T) (s : State T) (hr : Reachable o s) :
    ApprovalsSigned o s := by
  obtain ⟨a, t, n, zk, zh, s0, tr, hi, rfl⟩ := hr
  exact runs_preserves (ApprovalsSigned o) o (approvalsSigned_step o) tr s0
    (approvalsSigned_init hi)

end LeanBunker.Model

theorem LeanBunker.Model.execute_backed_by_current_signatures {T : Sorts} (o : Oracle T)
    (s s' : State T) (action : T.Bytes) (ctx : T.Ctx) (hr : Reachable o s)
    (h : step o s (.execute action ctx) = .ok s') :
    ∃ S : List Slot, S.Nodup ∧ s.threshold ≤ S.length ∧
      ∀ i ∈ S, s.present i = true ∧ i.val < s.keyCount ∧
        ∃ σ : T.Sig, o.valid (s.keys i) s.nonce (o.sha action) σ = .ok true := by
  obtain ⟨-, -, hq, hh, -, -⟩ := step_execute_ok h
  have hinv := approvalsSigned_reachable o s hr
  refine ⟨allSlots.filter fun j => s.approvals j && s.present j && decide (j.val < s.keyCount),
    List.Sublist.nodup List.filter_sublist allSlots_nodup, hq, ?_⟩
  intro i hi
  have hi' := (List.mem_filter.1 hi).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi'
  obtain ⟨⟨ha, hp⟩, hk⟩ := hi'
  obtain ⟨-, σ, hσ⟩ := hinv i ha
  exact ⟨hp, hk, σ, by rw [hh]; exact hσ⟩
