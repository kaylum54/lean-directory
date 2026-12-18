import Geppetto

open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  simp only [show ABI.accLamportsOffset = (72 : UInt64) from rfl,
    show ABI.accOwnerOffset = (40 : UInt64) from rfl,
    show ABI.accDataLenOffset = (80 : UInt64) from rfl,
    show ABI.accDataOffset = (88 : UInt64) from rfl] at hrec hdisj ⊢
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h48 : (48 : UInt64).toNat = 48 := rfl
  have h56 : (56 : UInt64).toNat = 56 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have h80 : (80 : UInt64).toNat = 80 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h96 : (96 : UInt64).toNat = 96 := rfl
  have hF7 : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
  have htN : target.toNat ≤ 2 ^ 64 - 256 := UInt64.le_iff_toNat_le.mp htgt
  have hAN : (recipient + 72).toNat ≤ 2 ^ 64 - 9 := UInt64.le_iff_toNat_le.mp hrec
  have haddGen : ∀ a c : UInt64, a.toNat + c.toNat < 2 ^ 64 →
      (a + c).toNat = a.toNat + c.toNat := by
    intro a c hc
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hc]
  have haddT : ∀ c : UInt64, c.toNat ≤ 200 → (target + c).toNat = target.toNat + c.toNat :=
    fun c hc => haddGen target c (by omega)
  have hnorm : ∀ c1 c2 : UInt64, target + c1 + c2 = target + (c1 + c2) := by
    intro c1 c2
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_add]
    exact BitVec.add_assoc _ _ _
  have hdN : (recipient + 72).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + 72).toNat := by
    rcases hdisj with hd | hd
    · left
      have hle := UInt64.le_iff_toNat_le.mp hd
      rw [haddGen _ 8 (by omega), haddT 40 (by decide)] at hle
      omega
    · right
      have hle := UInt64.le_iff_toNat_le.mp hd
      rw [hnorm 88 8, show (88 + 8 : UInt64) = 96 from rfl, haddT 96 (by decide)] at hle
      omega
  have hboundT : ∀ c : UInt64, c.toNat ≤ 200 → target + c ≤ 0xFFFFFFFFFFFFFFF7 := by
    intro c hc
    apply UInt64.le_iff_toNat_le.mpr
    rw [haddT c hc]
    omega
  have hdisjT : ∀ c1 c2 : UInt64, c1.toNat ≤ 200 → c2.toNat ≤ 200 →
      (c1.toNat + 8 ≤ c2.toNat ∨ c2.toNat + 8 ≤ c1.toNat) →
      (target + c1) + 8 ≤ target + c2 ∨ (target + c2) + 8 ≤ target + c1 := by
    intro c1 c2 h1 h2 hd
    rcases hd with hd | hd
    · left
      apply UInt64.le_iff_toNat_le.mpr
      rw [haddGen _ 8 (by rw [haddT c1 h1]; omega), haddT c1 h1, haddT c2 h2]
      omega
    · right
      apply UInt64.le_iff_toNat_le.mpr
      rw [haddGen _ 8 (by rw [haddT c2 h2]; omega), haddT c2 h2, haddT c1 h1]
      omega
  have hdisjA : ∀ c : UInt64, 40 ≤ c.toNat → c.toNat ≤ 88 →
      (recipient + 72) + 8 ≤ target + c ∨ (target + c) + 8 ≤ recipient + 72 := by
    intro c hc1 hc2
    rcases hdN with hd | hd
    · left
      apply UInt64.le_iff_toNat_le.mpr
      rw [haddGen _ 8 (by omega), haddT c (by omega)]
      omega
    · right
      apply UInt64.le_iff_toNat_le.mpr
      rw [haddGen _ 8 (by rw [haddT c (by omega)]; omega), haddT c (by omega)]
      omega
  have hrT : ∀ (st : SvmState) (c1 c2 v : UInt64), c1.toNat ≤ 200 → c2.toNat ≤ 200 →
      (c1.toNat + 8 ≤ c2.toNat ∨ c2.toNat + 8 ≤ c1.toNat) →
      (st.writeU64 (target + c1) v).readU64 (target + c2) = st.readU64 (target + c2) :=
    fun st c1 c2 v h1 h2 hd => SvmState.readU64_writeU64_disjoint st _ _ v
      (hdisjT c1 c2 h1 h2 hd) (hboundT c1 h1) (hboundT c2 h2)
  have hrA : ∀ (st : SvmState) (c v : UInt64), 40 ≤ c.toNat → c.toNat ≤ 88 →
      (st.writeU64 (target + c) v).readU64 (recipient + 72) = st.readU64 (recipient + 72) :=
    fun st c v h1 h2 => SvmState.readU64_writeU64_disjoint st _ _ v
      ((hdisjA c h1 h2).symm) (hboundT c (by omega)) hrec
  have hrTA : ∀ (st : SvmState) (c v : UInt64), 40 ≤ c.toNat → c.toNat ≤ 88 →
      (st.writeU64 (recipient + 72) v).readU64 (target + c) = st.readU64 (target + c) :=
    fun st c v h1 h2 => SvmState.readU64_writeU64_disjoint st _ _ v
      (hdisjA c h1 h2) hrec (hboundT c (by omega))
  have hmOutT : ∀ (st : SvmState) (c v x : UInt64), c.toNat ≤ 200 →
      (x.toNat < target.toNat + c.toNat ∨ target.toNat + c.toNat + 8 ≤ x.toNat) →
      (st.writeU64 (target + c) v).mem x = st.mem x := by
    intro st c v x hc hx
    apply SvmState.mem_writeU64_outside st _ x v (hboundT c hc)
    rcases hx with hx | hx
    · left
      apply UInt64.lt_iff_toNat_lt.mpr
      rw [haddT c hc]
      omega
    · right
      apply UInt64.le_iff_toNat_le.mpr
      rw [haddGen _ 8 (by rw [haddT c hc]; omega), haddT c hc]
      omega
  have hmZeroT : ∀ (st : SvmState) (c x : UInt64), c.toNat ≤ 200 →
      target.toNat + c.toNat ≤ x.toNat → x.toNat < target.toNat + c.toNat + 8 →
      (st.writeU64 (target + c) 0).mem x = 0 := by
    intro st c x hc h1 h2
    exact LeanSVM.CPI.mem_writeU64_zero_inside st _ x
      (by rw [haddT c hc]; omega) (by rw [haddT c hc]; omega) (by rw [haddT c hc]; omega)
  -- Peel the checks, exactly as in close_requires_writable_and_no_overflow.
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    rcases (Geppetto.Verify.requireWritable_ok_iff target _ s sw1).mp hw1 with ⟨hsw1, -⟩
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      rcases (Geppetto.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2 with ⟨hsw2, -⟩
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target) (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hsp := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame
        rw [hsp.2] at h
        cases isSame
        · unfold SolanaM.require at h; simp [SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            rw [hadd] at h; dsimp only at h
            have hspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
            obtain ⟨-, hnew, -, hsadd⟩ := hspec
            rw [hsadd] at h
            unfold LeanSVM.AccountView.setLamports LeanSVM.AccountView.dataLen
              LeanSVM.AccountView.dataPtr LeanSVM.AccountView.ownerPtr
              LeanSVM.rawStoreU64 LeanSVM.rawLoadU64 at h
            dsimp only [bind, SolanaM.bind] at h
            -- The remaining computation is a fixed sequence of writeU64 stores.
            have finish : ∀ s1 : SvmState,
                s' = ((((s1.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64
                      (target + 48) 0).writeU64 (target + 56) 0).writeU64 (target + 64) 0 →
                s1.readU64 (target + 72) = 0 →
                s1.readU64 (recipient + 72) =
                  s.readU64 (recipient + 72) + s.readU64 (target + 72) →
                s'.readU64 (target + 72) = 0 ∧
                s'.readU64 (recipient + 72) =
                  s.readU64 (recipient + 72) + s.readU64 (target + 72) ∧
                s'.readU64 (target + 80) = 0 ∧
                ∀ k : UInt64, k < 32 → s'.mem (target + 40 + k) = 0 := by
              intro s1 hs' hlam hrecLam
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [hs', hrT _ 64 72 0 (by decide) (by decide) (Or.inl (by decide)),
                  hrT _ 56 72 0 (by decide) (by decide) (Or.inl (by decide)),
                  hrT _ 48 72 0 (by decide) (by decide) (Or.inl (by decide)),
                  hrT _ 40 72 0 (by decide) (by decide) (Or.inl (by decide)),
                  hrT _ 80 72 0 (by decide) (by decide) (Or.inr (by decide))]
                exact hlam
              · rw [hs', hrA _ 64 0 (by decide) (by decide), hrA _ 56 0 (by decide) (by decide),
                  hrA _ 48 0 (by decide) (by decide), hrA _ 40 0 (by decide) (by decide),
                  hrA _ 80 0 (by decide) (by decide)]
                exact hrecLam
              · rw [hs', hrT _ 64 80 0 (by decide) (by decide) (Or.inl (by decide)),
                  hrT _ 56 80 0 (by decide) (by decide) (Or.inl (by decide)),
                  hrT _ 48 80 0 (by decide) (by decide) (Or.inl (by decide)),
                  hrT _ 40 80 0 (by decide) (by decide) (Or.inl (by decide)),
                  SvmState.readU64_writeU64_same]
              · intro k hk
                have hkN : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
                have hxN : (target + 40 + k).toNat = target.toNat + 40 + k.toNat := by
                  rw [haddGen _ k (by rw [haddT 40 (by decide)]; omega), haddT 40 (by decide)]
                  omega
                by_cases h1 : k.toNat < 8
                · rw [hs', hmOutT _ 64 0 _ (by decide) (Or.inl (by rw [hxN]; omega)),
                    hmOutT _ 56 0 _ (by decide) (Or.inl (by rw [hxN]; omega)),
                    hmOutT _ 48 0 _ (by decide) (Or.inl (by rw [hxN]; omega))]
                  exact hmZeroT _ 40 _ (by decide) (by rw [hxN]; omega) (by rw [hxN]; omega)
                · by_cases h2 : k.toNat < 16
                  · rw [hs', hmOutT _ 64 0 _ (by decide) (Or.inl (by rw [hxN]; omega)),
                      hmOutT _ 56 0 _ (by decide) (Or.inl (by rw [hxN]; omega))]
                    exact hmZeroT _ 48 _ (by decide) (by rw [hxN]; omega) (by rw [hxN]; omega)
                  · by_cases h3 : k.toNat < 24
                    · rw [hs', hmOutT _ 64 0 _ (by decide) (Or.inl (by rw [hxN]; omega))]
                      exact hmZeroT _ 56 _ (by decide) (by rw [hxN]; omega) (by rw [hxN]; omega)
                    · rw [hs']
                      exact hmZeroT _ 64 _ (by decide) (by rw [hxN]; omega) (by rw [hxN]; omega)
            simp only [show ABI.accLamportsOffset = (72 : UInt64) from rfl,
              show ABI.accOwnerOffset = (40 : UInt64) from rfl,
              show ABI.accDataLenOffset = (80 : UInt64) from rfl,
              show ABI.accDataOffset = (88 : UInt64) from rfl] at h
            by_cases hdlen : 8 ≤ ((s.writeU64 (target + 72) 0).writeU64
                (recipient + 72) newRec).readU64 (target + 80)
            · rw [ite_eq_left hdlen] at h
              dsimp only [SolanaM.bind] at h
              have hs' : s' = (((((((s.writeU64 (target + 72) 0).writeU64
                    (recipient + 72) newRec).writeU64 (target + 88) 0).writeU64
                    (target + 80) 0).writeU64 (target + 40) 0).writeU64
                    (target + 48) 0).writeU64 (target + 56) 0).writeU64 (target + 64) 0 := by
                have h2 := h
                rw [hnorm 40 8, hnorm 40 16, hnorm 40 24] at h2
                injection h2 with _ h3
                exact h3.symm
              exact finish _ hs'
                (by rw [hrT _ 88 72 0 (by decide) (by decide) (Or.inr (by decide)),
                      hrTA _ 72 newRec (by decide) (by decide),
                      SvmState.readU64_writeU64_same])
                (by rw [hrA _ 88 0 (by decide) (by decide),
                      SvmState.readU64_writeU64_same]
                    exact hnew)
            · rw [ite_eq_right hdlen] at h
              dsimp only [SolanaM.bind] at h
              have hs' : s' = ((((((s.writeU64 (target + 72) 0).writeU64
                    (recipient + 72) newRec).writeU64 (target + 80) 0).writeU64
                    (target + 40) 0).writeU64 (target + 48) 0).writeU64
                    (target + 56) 0).writeU64 (target + 64) 0 := by
                have h2 := h
                rw [hnorm 40 8, hnorm 40 16, hnorm 40 24] at h2
                injection h2 with _ h3
                exact h3.symm
              exact finish _ hs'
                (by rw [hrTA _ 72 newRec (by decide) (by decide),
                      SvmState.readU64_writeU64_same])
                (by rw [SvmState.readU64_writeU64_same]; exact hnew)
        · unfold SolanaM.require at h; simp [SolanaM.fail] at h
