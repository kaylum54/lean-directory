import LeanBunker.Model.Trace

open LeanBunker.Model

/-!
# A successful model Execute is backed by current signatures

Proof for Lean Directory bounty b-003. The missing link between approval bits
and signatures is a reachable-state invariant: whenever a proposal is pending,
the bunker is finalized and every set approval bit is backed by a signature the
oracle accepts for that slot's current key, at the current nonce, over the
pending hash. Propose/Approve establish the backing for the bit they set (and
preserve the others, since keys, nonce and pending hash do not move);
AddKey/Finalize cannot run while a proposal is pending (pending implies
finalized, they require unfinalized); executions clear `pending`. A successful
Execute then has `sha action = pendingHash` and at least `threshold` counted
approval bits, which are exactly the required distinct slots.
-/

/-- The invariant: a pending proposal implies finalized, and every approval
    bit is backed by an oracle-accepted signature at the current nonce over
    the pending hash. -/
private def Backed {T : Sorts} (o : Oracle T) (s : State T) : Prop :=
  s.pending = true → s.finalized = true ∧
    ∀ i : Slot, s.approvals i = true →
      ∃ σ : T.Sig, o.valid (s.keys i) s.nonce s.pendingHash σ = .ok true

private theorem backed_step {T : Sorts} (o : Oracle T) :
    ∀ (s s' : State T) (i : Instr T), Backed o s → step o s i = .ok s' → Backed o s' := by
  intro s s' i hs h
  cases i with
  | addKey c sg idx raw =>
    obtain ⟨-, -, hf, -, -, -, -, -, rfl⟩ := step_addKey_ok h
    intro hp
    exact absurd (hs hp).1 (by simp [hf])
  | finalize c sg =>
    obtain ⟨-, -, hf, -, -, rfl⟩ := step_finalize_ok h
    intro hp
    exact absurd (hs hp).1 (by simp [hf])
  | propose hash idx σ =>
    obtain ⟨hf, hi, -, -, hv, hcase⟩ := step_propose_ok h
    rcases hcase with ⟨hpend, hhash, -, rfl⟩ | ⟨-, rfl⟩
    · intro _
      refine ⟨hf, fun j hj => ?_⟩
      by_cases hji : j = ⟨idx, hi⟩
      · subst hji
        exact ⟨σ, by rw [hhash]; exact hv⟩
      · have hj' : s.approvals j = true := by
          simpa [setBit, hji] using hj
        exact (hs hpend).2 j hj'
    · intro _
      refine ⟨hf, fun j hj => ?_⟩
      have hji : j = ⟨idx, hi⟩ := by
        simpa [onlyBit] using hj
      subst hji
      exact ⟨σ, hv⟩
  | approve idx σ =>
    obtain ⟨hf, hpend, hi, -, -, -, hv, rfl⟩ := step_approve_ok h
    intro _
    refine ⟨hf, fun j hj => ?_⟩
    by_cases hji : j = ⟨idx, hi⟩
    · subst hji
      exact ⟨σ, hv⟩
    · have hj' : s.approvals j = true := by
        simpa [setBit, hji] using hj
      exact (hs hpend).2 j hj'
  | execute b c =>
    obtain ⟨-, -, -, -, -, hr⟩ := step_execute_ok h
    obtain ⟨-, -, -, rfl⟩ := runAction_ok hr
    intro hp
    simp at hp
  | executeWithSigs es b c =>
    obtain ⟨-, -, -, -, -, hr⟩ := step_executeWithSigs_ok h
    obtain ⟨-, -, -, rfl⟩ := runAction_ok hr
    intro hp
    simp at hp

private theorem backed_init {T : Sorts} (o : Oracle T) {a : T.Addr} {t n : Nat}
    {zk : T.Key} {zh : T.Hash} {s0 : State T} (hi : init a t n zk zh = .ok s0) :
    Backed o s0 := by
  unfold init at hi
  split at hi
  · cases hi
    intro hp
    simp at hp
  · cases hi

private theorem backed_reachable {T : Sorts} (o : Oracle T) {s : State T}
    (hr : Reachable o s) : Backed o s := by
  obtain ⟨a, t, n, zk, zh, s0, tr, hi, rfl⟩ := hr
  exact runs_preserves (Backed o) o (backed_step o) tr s0 (backed_init o hi)

theorem LeanBunker.Model.execute_backed_by_current_signatures {T : Sorts} (o : Oracle T)
    (s s' : State T) (action : T.Bytes) (ctx : T.Ctx) (hr : Reachable o s)
    (h : step o s (.execute action ctx) = .ok s') :
    ∃ S : List Slot, S.Nodup ∧ s.threshold ≤ S.length ∧
      ∀ i ∈ S, s.present i = true ∧ i.val < s.keyCount ∧
        ∃ σ : T.Sig, o.valid (s.keys i) s.nonce (o.sha action) σ = .ok true := by
  obtain ⟨-, hpend, hq, hsha, -, -⟩ := step_execute_ok h
  have hbacked := backed_reachable o hr hpend
  refine ⟨allSlots.filter
      (fun j => s.approvals j && s.present j && decide (j.val < s.keyCount)),
    List.filter_sublist.nodup allSlots_nodup, hq, fun i hi => ?_⟩
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨-, ⟨happ, hpres⟩, hlt⟩ := hi
  obtain ⟨σ, hv⟩ := hbacked.2 i happ
  exact ⟨hpres, hlt, σ, by rw [hsha]; exact hv⟩
