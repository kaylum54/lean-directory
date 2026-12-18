import LeanBunker.Model.Trace

theorem LeanBunker.Model.execute_backed_by_current_signatures {T : Sorts} (o : Oracle T)
    (s s' : State T) (action : T.Bytes) (ctx : T.Ctx) (hr : Reachable o s)
    (h : step o s (.execute action ctx) = .ok s') :
    ∃ S : List Slot, S.Nodup ∧ s.threshold ≤ S.length ∧
      ∀ i ∈ S, s.present i = true ∧ i.val < s.keyCount ∧
        ∃ σ : T.Sig, o.valid (s.keys i) s.nonce (o.sha action) σ = .ok true := by
  -- Invariant: every approval bit of a pending proposal is backed by a signature
  -- accepted for that slot's key at the current nonce and the pending hash.
  have hpres : ∀ (s s' : State T) (i : Instr T),
      (s.pending = true → ∀ j : Slot, s.approvals j = true →
        s.present j = true ∧ j.val < s.keyCount ∧
        ∃ σ : T.Sig, o.valid (s.keys j) s.nonce s.pendingHash σ = .ok true) →
      step o s i = .ok s' →
      (s'.pending = true → ∀ j : Slot, s'.approvals j = true →
        s'.present j = true ∧ j.val < s'.keyCount ∧
        ∃ σ : T.Sig, o.valid (s'.keys j) s'.nonce s'.pendingHash σ = .ok true) := by
    intro s s' i hs h
    cases i with
    | addKey caller signs index raw =>
      obtain ⟨-, -, -, hi, k, -, hpresent_false, -, rfl⟩ := step_addKey_ok h
      intro hp j hj
      obtain ⟨hpresent, hlt, σ, hσ⟩ := hs hp j hj
      refine ⟨?_, hlt, σ, ?_⟩
      · show setBit s.present ⟨index, hi⟩ j = true
        by_cases hji : j = ⟨index, hi⟩
        · subst hji; simp [setBit]
        · simp [setBit, hji, hpresent]
      · show o.valid (setKey s.keys ⟨index, hi⟩ k j) s.nonce s.pendingHash σ = .ok true
        by_cases hji : j = ⟨index, hi⟩
        · subst hji; rw [hpresent] at hpresent_false; cases hpresent_false
        · simpa [setKey, hji] using hσ
    | finalize caller signs =>
      obtain ⟨-, -, -, -, -, rfl⟩ := step_finalize_ok h
      intro hp j hj
      exact hs hp j hj
    | propose hash index sig =>
      obtain ⟨-, hi, hkc, hpresent_i, hvalid, hcase⟩ := step_propose_ok h
      rcases hcase with ⟨hp_old, hhash, -, rfl⟩ | ⟨-, rfl⟩
      · intro _hp j hj
        by_cases hji : j = ⟨index, hi⟩
        · subst hji
          refine ⟨hpresent_i, hkc, sig, ?_⟩
          show o.valid (s.keys ⟨index, hi⟩) s.nonce s.pendingHash sig = .ok true
          rw [hhash]; exact hvalid
        · have hj' : s.approvals j = true := by simpa [setBit, hji] using hj
          exact hs hp_old j hj'
      · intro _hp j hj
        have hji : j = ⟨index, hi⟩ := by simpa [onlyBit] using hj
        subst hji
        refine ⟨hpresent_i, hkc, sig, ?_⟩
        show o.valid (s.keys ⟨index, hi⟩) s.nonce hash sig = .ok true
        exact hvalid
    | approve index sig =>
      obtain ⟨-, hp_old, hi, hkc, hpresent_i, -, hvalid, rfl⟩ := step_approve_ok h
      intro _hp j hj
      by_cases hji : j = ⟨index, hi⟩
      · subst hji
        exact ⟨hpresent_i, hkc, sig, hvalid⟩
      · have hj' : s.approvals j = true := by simpa [setBit, hji] using hj
        exact hs hp_old j hj'
    | execute action ctx =>
      obtain ⟨-, -, -, -, -, hrun⟩ := step_execute_ok h
      obtain ⟨ks, t, -, rfl⟩ := runAction_ok hrun
      intro hp
      cases hp
    | executeWithSigs entries action ctx =>
      obtain ⟨-, -, -, -, -, hrun⟩ := step_executeWithSigs_ok h
      obtain ⟨ks, t, -, rfl⟩ := runAction_ok hrun
      intro hp
      cases hp
  obtain ⟨initializer, threshold, keyCount, zk, zh, s0, tr, hinit, rfl⟩ := hr
  have h0 : s0.pending = true → ∀ j : Slot, s0.approvals j = true →
      s0.present j = true ∧ j.val < s0.keyCount ∧
      ∃ σ : T.Sig, o.valid (s0.keys j) s0.nonce s0.pendingHash σ = .ok true := by
    unfold init at hinit
    split at hinit
    · cases hinit; intro hp; cases hp
    · cases hinit
  have hinv := runs_preserves
    (fun s => s.pending = true → ∀ j : Slot, s.approvals j = true →
      s.present j = true ∧ j.val < s.keyCount ∧
      ∃ σ : T.Sig, o.valid (s.keys j) s.nonce s.pendingHash σ = .ok true)
    o hpres tr s0 h0
  obtain ⟨-, hp, hsha, q, hnodup, hlen, hq⟩ :=
    I1_execute_needs_quorum o _ s' action ctx h
  refine ⟨q, hnodup, hlen, fun i hi => ?_⟩
  obtain ⟨happ, hpresent, hlt⟩ := hq i hi
  obtain ⟨-, -, σ, hσ⟩ := hinv hp i happ
  exact ⟨hpresent, hlt, σ, by rw [hsha]; exact hσ⟩
