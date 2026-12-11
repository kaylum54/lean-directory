/-
  `LeanBunker.Model.execute_backed_by_current_signatures`: a successful Execute implies
  `threshold` distinct present slots below `key_count`, each with an oracle-accepted signature
  at the CURRENT nonce over the action hash.

  The quorum half is `I1_execute_needs_quorum`. The signature half is the invariant
  `ApprovalsSigned`: every set approval bit names a present slot below `key_count` with a valid
  signature over `(nonce, pendingHash)`; a successful Execute also has `pendingHash = sha action`.
-/
import LeanBunker.Model.Trace

namespace LeanBunker.Model

variable {T : Sorts}

/-- Every set approval bit names a present slot below `key_count` whose key has a signature the
    oracle accepts over `(current nonce, pending hash)`. -/
def ApprovalsSigned (o : Oracle T) (s : State T) : Prop :=
  ∀ i : Slot, s.approvals i = true →
    s.present i = true ∧ i.val < s.keyCount ∧
      ∃ σ : T.Sig, o.valid (s.keys i) s.nonce s.pendingHash σ = .ok true

/-- A set bit of `setBit f i` is either `i`, or was already set in `f`. -/
theorem setBit_true_iff {f : Slot → Bool} {i j : Slot} :
    setBit f i j = true ↔ j = i ∨ f j = true := by
  simp only [setBit]
  split <;> simp_all

/-- A new bunker has no approval bit, so the invariant holds. -/
theorem approvalsSigned_init (o : Oracle T) (a : T.Addr) (t n : Nat) (zk : T.Key) (zh : T.Hash)
    (s : State T) (h : init a t n zk zh = .ok s) : ApprovalsSigned o s := by
  unfold init at h
  split at h
  · cases h
    intro i hi
    simp [noBits] at hi
  · cases h

/-- Every successful instruction keeps the invariant: Propose and Approve are the only writers,
    and both check the signature they record before setting the bit. -/
theorem approvalsSigned_step (o : Oracle T) (s s' : State T) (i : Instr T)
    (hs : ApprovalsSigned o s) (h : step o s i = .ok s') : ApprovalsSigned o s' := by
  unfold ApprovalsSigned at hs ⊢
  cases i with
  | addKey c sg idx raw =>
    obtain ⟨-, -, -, hi, k, hkc, hpf, -, rfl⟩ := step_addKey_ok h
    intro j ha
    obtain ⟨hpr, hk, σ, hv⟩ := hs j ha
    have hne : j ≠ ⟨idx, hi⟩ := by
      intro he
      subst he
      rw [hpf] at hpr
      cases hpr
    exact ⟨by simpa [setBit, hne] using hpr, hk, σ, by simpa [setKey, hne] using hv⟩
  | finalize c sg =>
    obtain ⟨-, -, -, -, -, rfl⟩ := step_finalize_ok h
    intro j ha
    exact hs j ha
  | propose hash idx σ =>
    obtain ⟨-, hi, hk, hpr, hval, hcase⟩ := step_propose_ok h
    rcases hcase with ⟨-, hph, -, rfl⟩ | ⟨-, rfl⟩
    · intro j ha
      rcases setBit_true_iff.1 ha with rfl | ha
      · exact ⟨hpr, hk, σ, by simpa [hph] using hval⟩
      · exact hs j ha
    · intro j ha
      have hjg : j = ⟨idx, hi⟩ := by
        have hd : decide (j = ⟨idx, hi⟩) = true := by
          simpa only [onlyBit] using ha
        exact of_decide_eq_true hd
      subst hjg
      exact ⟨hpr, hk, σ, by simpa using hval⟩
  | approve idx σ =>
    obtain ⟨-, -, hi, hk, hpr, -, hval, rfl⟩ := step_approve_ok h
    intro j ha
    rcases setBit_true_iff.1 ha with rfl | ha
    · exact ⟨hpr, hk, σ, by simpa using hval⟩
    · exact hs j ha
  | execute b c =>
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok (step_execute_ok h).2.2.2.2.2
    intro j ha
    simp [noBits] at ha
  | executeWithSigs es b c =>
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok (step_executeWithSigs_ok h).2.2.2.2.2
    intro j ha
    simp [noBits] at ha

/-- The invariant holds on every reachable bunker. -/
theorem approvalsSigned_reachable (o : Oracle T) (s : State T) (hr : Reachable o s) :
    ApprovalsSigned o s := by
  obtain ⟨a, t, n, zk, zh, s0, tr, hi, rfl⟩ := hr
  refine runs_preserves (ApprovalsSigned o) o (fun s s' i hs h => approvalsSigned_step o s s' i hs h)
    tr s0 ?_
  exact approvalsSigned_init o a t n zk zh s0 hi

end LeanBunker.Model

open LeanBunker.Model

/-- A successful model Execute has at least `threshold` distinct present slots below
    `key_count`, each with a signature the oracle accepts for that slot's key, over the action
    hash, at the current nonce. -/
theorem LeanBunker.Model.execute_backed_by_current_signatures {T : Sorts} (o : Oracle T)
    (s s' : State T) (action : T.Bytes) (ctx : T.Ctx) (hr : Reachable o s)
    (h : step o s (.execute action ctx) = .ok s') :
    ∃ S : List Slot, S.Nodup ∧ s.threshold ≤ S.length ∧
      ∀ i ∈ S, s.present i = true ∧ i.val < s.keyCount ∧
        ∃ σ : T.Sig, o.valid (s.keys i) s.nonce (o.sha action) σ = .ok true := by
  obtain ⟨-, -, hh, S, hnd, hlen, hall⟩ := I1_execute_needs_quorum o s s' action ctx h
  have hinv := approvalsSigned_reachable o s hr
  refine ⟨S, hnd, hlen, fun i hi => ?_⟩
  obtain ⟨ha, -, -⟩ := hall i hi
  obtain ⟨hpr, hk, σ, hv⟩ := hinv i ha
  exact ⟨hpr, hk, σ, by rw [hh]; exact hv⟩
