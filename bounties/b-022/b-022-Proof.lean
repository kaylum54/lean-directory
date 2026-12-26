import Geppetto

open LeanSVM in
private theorem close_finish_aux (target recipient : AccountView) (s st : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (hst72 : st.readU64 (target + 72) = 0)
    (hstR : st.readU64 (recipient + 72) =
      s.readU64 (recipient + 72) + s.readU64 (target + 72)) :
    let sf := ((((st.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64
        (target + 48) 0).writeU64 (target + 56) 0).writeU64 (target + 64) 0
    sf.readU64 (target + 72) = 0 ∧
    sf.readU64 (recipient + 72) =
      s.readU64 (recipient + 72) + s.readU64 (target + 72) ∧
    sf.readU64 (target + 80) = 0 ∧
    ∀ k : UInt64, k < 32 → sf.mem (target + 40 + k) = 0 := by
  have hrec72 : recipient + 72 ≤ 0xFFFFFFFFFFFFFFF7 := hrec
  have hdisj72 : recipient + 72 + 8 ≤ target + 40 ∨ target + 88 + 8 ≤ recipient + 72 := hdisj
  -- Address arithmetic in Nat: no wraparound for target offsets or recipient lamports.
  have htN : target.toNat + 256 ≤ 2 ^ 64 := by
    have hle := UInt64.le_iff_toNat_le.mp htgt
    have hmax : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
    omega
  have hrecN : (recipient + 72).toNat + 9 ≤ 2 ^ 64 := by
    have hle := UInt64.le_iff_toNat_le.mp hrec72
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have hT : ∀ c : UInt64, c.toNat ≤ 200 → (target + c).toNat = target.toNat + c.toNat := by
    intro c hc
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have h40 : (target + 40).toNat = target.toNat + 40 := hT 40 (by decide)
  have h48 : (target + 48).toNat = target.toNat + 48 := hT 48 (by decide)
  have h56 : (target + 56).toNat = target.toNat + 56 := hT 56 (by decide)
  have h64 : (target + 64).toNat = target.toNat + 64 := hT 64 (by decide)
  have h72 : (target + 72).toNat = target.toNat + 72 := hT 72 (by decide)
  have h80 : (target + 80).toNat = target.toNat + 80 := hT 80 (by decide)
  have h88 : (target + 88).toNat = target.toNat + 88 := hT 88 (by decide)
  have h96 : (target + 96).toNat = target.toNat + 96 := hT 96 (by decide)
  have hdisjN : (recipient + 72).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + 72).toNat := by
    rcases hdisj72 with hd | hd
    · have hle := UInt64.le_iff_toNat_le.mp hd
      have hR8 : (recipient + 72 + 8).toNat = (recipient + 72).toNat + 8 := by
        have h8n : (8 : UInt64).toNat = 8 := rfl
        rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), h8n]
      rw [hR8, h40] at hle
      exact Or.inl hle
    · have hle := UInt64.le_iff_toNat_le.mp hd
      have e96 : target + 88 + 8 = target + 96 := UInt64.add_assoc target 88 8
      rw [e96, h96] at hle
      exact Or.inr hle
  -- Read-over-write helpers.
  have disj : ∀ (a b : UInt64),
      a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat →
      a.toNat + 8 ≤ 2 ^ 64 → b.toNat + 8 ≤ 2 ^ 64 →
      ∀ (st : SvmState) (v : UInt64), (st.writeU64 a v).readU64 b = st.readU64 b :=
    fun a b hd ha hb st v =>
      LeanSVM.Verify.readU64_writeU64_disjoint_span st a b v ha hb hd
  have memOut : ∀ (a x : UInt64) (st : SvmState) (v : UInt64),
      ¬ (a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8) → a.toNat + 8 ≤ 2 ^ 64 →
      (st.writeU64 a v).mem x = st.mem x :=
    fun a x st v hx ha => LeanSVM.Verify.mem_writeU64_outside_span st a x v ha hx
  have memZero : ∀ (a x : UInt64) (st : SvmState),
      a.toNat ≤ x.toNat → x.toNat < a.toNat + 8 → a.toNat + 8 < 2 ^ 64 →
      (st.writeU64 a 0).mem x = 0 :=
    fun a x st h1 h2 h3 => LeanSVM.CPI.mem_writeU64_zero_inside st a x h3 h1 h2
  have bT : ∀ c : UInt64, c.toNat ≤ 96 → (target + c).toNat + 8 ≤ 2 ^ 64 := by
    intro c hc; rw [hT c (by omega)]; omega
  have bTs : ∀ c : UInt64, c.toNat ≤ 96 → (target + c).toNat + 8 < 2 ^ 64 := by
    intro c hc; rw [hT c (by omega)]; omega
  have disjT : ∀ {a b : UInt64}, a.toNat ≤ 96 → b.toNat ≤ 96 →
      a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat →
      ∀ (st : SvmState) (v : UInt64),
        (st.writeU64 (target + a) v).readU64 (target + b) = st.readU64 (target + b) := by
    intro a b ha hb hd st v
    apply disj
    · rw [hT a (by omega), hT b (by omega)]; omega
    · exact bT a ha
    · exact bT b hb
  have disjR : ∀ {a : UInt64}, a.toNat ≤ 88 → 40 ≤ a.toNat →
      ∀ (st : SvmState) (v : UInt64),
        (st.writeU64 (target + a) v).readU64 (recipient + 72) =
          st.readU64 (recipient + 72) := by
    intro a ha ha40 st v
    apply disj
    · rw [hT a (by omega)]; omega
    · exact bT a (by omega)
    · omega
  have disjRT : ∀ (st : SvmState) (v : UInt64),
      (st.writeU64 (recipient + 72) v).readU64 (target + 72) =
        st.readU64 (target + 72) := by
    intro st v
    apply disj
    · omega
    · omega
    · exact bT 72 (by decide)
  show (((((st.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64
        (target + 48) 0).writeU64 (target + 56) 0).writeU64 (target + 64) 0).readU64
        (target + 72) = 0 ∧
      (((((st.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64
        (target + 48) 0).writeU64 (target + 56) 0).writeU64 (target + 64) 0).readU64
        (recipient + 72) = s.readU64 (recipient + 72) + s.readU64 (target + 72) ∧
      (((((st.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64
        (target + 48) 0).writeU64 (target + 56) 0).writeU64 (target + 64) 0).readU64
        (target + 80) = 0 ∧
      ∀ k : UInt64, k < 32 →
        (((((st.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64
          (target + 48) 0).writeU64 (target + 56) 0).writeU64 (target + 64) 0).mem
          (target + 40 + k) = 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [disjT (a := 64) (b := 72) (by decide) (by decide) (by decide),
      disjT (a := 56) (b := 72) (by decide) (by decide) (by decide),
      disjT (a := 48) (b := 72) (by decide) (by decide) (by decide),
      disjT (a := 40) (b := 72) (by decide) (by decide) (by decide),
      disjT (a := 80) (b := 72) (by decide) (by decide) (by decide)]
    exact hst72
  · rw [disjR (a := 64) (by decide) (by decide),
      disjR (a := 56) (by decide) (by decide),
      disjR (a := 48) (by decide) (by decide),
      disjR (a := 40) (by decide) (by decide),
      disjR (a := 80) (by decide) (by decide)]
    exact hstR
  · rw [disjT (a := 64) (b := 80) (by decide) (by decide) (by decide),
      disjT (a := 56) (b := 80) (by decide) (by decide) (by decide),
      disjT (a := 48) (b := 80) (by decide) (by decide) (by decide),
      disjT (a := 40) (b := 80) (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same st (target + 80) 0
  · intro k hk
    have hkN : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
    have h40k : (40 + k).toNat = 40 + k.toNat := by
      have h40n : (40 : UInt64).toNat = 40 := rfl
      rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), h40n]
    have hxN : (target + 40 + k).toNat = target.toNat + 40 + k.toNat := by
      rw [UInt64.add_assoc, hT (40 + k) (by rw [h40k]; omega), h40k]
      omega
    by_cases hk8 : k.toNat < 8
    · rw [memOut (target + 64) (target + 40 + k) _ _ (by omega) (bT 64 (by decide)),
        memOut (target + 56) (target + 40 + k) _ _ (by omega) (bT 56 (by decide)),
        memOut (target + 48) (target + 40 + k) _ _ (by omega) (bT 48 (by decide))]
      exact memZero (target + 40) (target + 40 + k) _ (by omega) (by omega) (bTs 40 (by decide))
    · by_cases hk16 : k.toNat < 16
      · rw [memOut (target + 64) (target + 40 + k) _ _ (by omega) (bT 64 (by decide)),
          memOut (target + 56) (target + 40 + k) _ _ (by omega) (bT 56 (by decide))]
        exact memZero (target + 48) (target + 40 + k) _ (by omega) (by omega) (bTs 48 (by decide))
      · by_cases hk24 : k.toNat < 24
        · rw [memOut (target + 64) (target + 40 + k) _ _ (by omega) (bT 64 (by decide))]
          exact memZero (target + 56) (target + 40 + k) _ (by omega) (by omega) (bTs 56 (by decide))
        · exact memZero (target + 64) (target + 40 + k) _ (by omega) (by omega) (bTs 64 (by decide))
open LeanSVM in
private theorem readU64_writeU64_target_disj (target : AccountView)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00) {a b : UInt64}
    (ha : a.toNat ≤ 96) (hb : b.toNat ≤ 96)
    (hd : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)
    (st : SvmState) (v : UInt64) :
    (st.writeU64 (target + a) v).readU64 (target + b) = st.readU64 (target + b) := by
  have htN : target.toNat + 256 ≤ 2 ^ 64 := by
    have hle := UInt64.le_iff_toNat_le.mp htgt
    have hmax : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
    omega
  have hT : ∀ c : UInt64, c.toNat ≤ 200 → (target + c).toNat = target.toNat + c.toNat := by
    intro c hc
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  apply LeanSVM.Verify.readU64_writeU64_disjoint_span
  · rw [hT a (by omega)]; omega
  · rw [hT b (by omega)]; omega
  · show (target + a).toNat + 8 ≤ (target + b).toNat ∨
      (target + b).toNat + 8 ≤ (target + a).toNat
    rw [hT a (by omega), hT b (by omega)]; omega

open LeanSVM in
private theorem readU64_writeU64_target_recipient (target recipient : AccountView)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    {a : UInt64} (ha : a.toNat ≤ 88) (ha40 : 40 ≤ a.toNat)
    (st : SvmState) (v : UInt64) :
    (st.writeU64 (target + a) v).readU64 (recipient + 72) =
      st.readU64 (recipient + 72) := by
  have hrec72 : recipient + 72 ≤ 0xFFFFFFFFFFFFFFF7 := hrec
  have hdisj72 : recipient + 72 + 8 ≤ target + 40 ∨ target + 88 + 8 ≤ recipient + 72 := hdisj
  have htN : target.toNat + 256 ≤ 2 ^ 64 := by
    have hle := UInt64.le_iff_toNat_le.mp htgt
    have hmax : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
    omega
  have hrecN : (recipient + 72).toNat + 9 ≤ 2 ^ 64 := by
    have hle := UInt64.le_iff_toNat_le.mp hrec72
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have hT : ∀ c : UInt64, c.toNat ≤ 200 → (target + c).toNat = target.toNat + c.toNat := by
    intro c hc
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have h40 : (target + 40).toNat = target.toNat + 40 := hT 40 (by decide)
  have h96 : (target + 96).toNat = target.toNat + 96 := hT 96 (by decide)
  have hdisjN : (recipient + 72).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + 72).toNat := by
    rcases hdisj72 with hd | hd
    · have hle := UInt64.le_iff_toNat_le.mp hd
      have hR8 : (recipient + 72 + 8).toNat = (recipient + 72).toNat + 8 := by
        have h8n : (8 : UInt64).toNat = 8 := rfl
        rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), h8n]
      rw [hR8, h40] at hle
      exact Or.inl hle
    · have hle := UInt64.le_iff_toNat_le.mp hd
      have e96 : target + 88 + 8 = target + 96 := UInt64.add_assoc target 88 8
      rw [e96, h96] at hle
      exact Or.inr hle
  apply LeanSVM.Verify.readU64_writeU64_disjoint_span
  · rw [hT a (by omega)]; omega
  · omega
  · show (target + a).toNat + 8 ≤ (recipient + 72).toNat ∨
      (recipient + 72).toNat + 8 ≤ (target + a).toNat
    rw [hT a (by omega)]; omega

open LeanSVM in
private theorem readU64_writeU64_recipient_target (target recipient : AccountView)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (st : SvmState) (v : UInt64) :
    (st.writeU64 (recipient + 72) v).readU64 (target + 72) =
      st.readU64 (target + 72) := by
  have hrec72 : recipient + 72 ≤ 0xFFFFFFFFFFFFFFF7 := hrec
  have hdisj72 : recipient + 72 + 8 ≤ target + 40 ∨ target + 88 + 8 ≤ recipient + 72 := hdisj
  have htN : target.toNat + 256 ≤ 2 ^ 64 := by
    have hle := UInt64.le_iff_toNat_le.mp htgt
    have hmax : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
    omega
  have hrecN : (recipient + 72).toNat + 9 ≤ 2 ^ 64 := by
    have hle := UInt64.le_iff_toNat_le.mp hrec72
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have hT : ∀ c : UInt64, c.toNat ≤ 200 → (target + c).toNat = target.toNat + c.toNat := by
    intro c hc
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have h40 : (target + 40).toNat = target.toNat + 40 := hT 40 (by decide)
  have h72 : (target + 72).toNat = target.toNat + 72 := hT 72 (by decide)
  have h96 : (target + 96).toNat = target.toNat + 96 := hT 96 (by decide)
  have hdisjN : (recipient + 72).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + 72).toNat := by
    rcases hdisj72 with hd | hd
    · have hle := UInt64.le_iff_toNat_le.mp hd
      have hR8 : (recipient + 72 + 8).toNat = (recipient + 72).toNat + 8 := by
        have h8n : (8 : UInt64).toNat = 8 := rfl
        rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), h8n]
      rw [hR8, h40] at hle
      exact Or.inl hle
    · have hle := UInt64.le_iff_toNat_le.mp hd
      have e96 : target + 88 + 8 = target + 96 := UInt64.add_assoc target 88 8
      rw [e96, h96] at hle
      exact Or.inr hle
  apply LeanSVM.Verify.readU64_writeU64_disjoint_span
  · omega
  · rw [h72]; omega
  · show (recipient + 72).toNat + 8 ≤ (target + 72).toNat ∨
      (target + 72).toNat + 8 ≤ (recipient + 72).toNat
    rw [h72]; omega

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
  show s'.readU64 (target + 72) = 0 ∧
    s'.readU64 (recipient + 72) = s.readU64 (recipient + 72) + s.readU64 (target + 72) ∧
    s'.readU64 (target + 80) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + 40 + k) = 0
  -- Extract the exact final state from a successful `close`.
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target
      Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    rcases (Geppetto.Verify.requireWritable_ok_iff target _ s sw1).mp hw1 with ⟨hsw1, -⟩
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient
        Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      rcases (Geppetto.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2 with ⟨hsw2, -⟩
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target)
          (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hsp := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame
        rw [hsp.2] at h
        cases isSame
        · unfold SolanaM.require at h; simp only [Bool.not_false, ↓reduceIte, SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only [ABI.accLamportsOffset] at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + 72))
              (s.readU64 (target + 72)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            rw [hadd] at h; dsimp only at h
            have hspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
            obtain ⟨-, hnew, -, hsadd⟩ := hspec
            rw [hsadd, hnew] at h
            unfold LeanSVM.AccountView.setLamports LeanSVM.AccountView.dataLen
              LeanSVM.AccountView.dataPtr LeanSVM.AccountView.ownerPtr
              LeanSVM.rawStoreU64 LeanSVM.rawLoadU64 at h
            dsimp only [bind, SolanaM.bind, SolanaM.pure, Pure.pure,
              ABI.accLamportsOffset, ABI.accDataLenOffset, ABI.accDataOffset,
              ABI.accOwnerOffset] at h
            have e48 : target + 40 + 8 = target + 48 := UInt64.add_assoc target 40 8
            have e56 : target + 40 + 16 = target + 56 := UInt64.add_assoc target 40 16
            have e64 : target + 40 + 24 = target + 64 := UInt64.add_assoc target 40 24
            by_cases hdlen : ((s.writeU64 (target + 72) 0).writeU64 (recipient + 72)
                (s.readU64 (recipient + 72) + s.readU64 (target + 72))).readU64
                (target + 80) ≥ 8
            · simp only [hdlen, ↓reduceIte] at h
              cases h
              rw [e48, e56, e64]
              apply close_finish_aux target recipient s _ htgt hrec hdisj
              · rw [readU64_writeU64_target_disj target htgt (a := 88) (b := 72)
                    (by decide) (by decide) (by decide),
                  readU64_writeU64_recipient_target target recipient htgt hrec hdisj]
                exact SvmState.readU64_writeU64_same s (target + 72) 0
              · rw [readU64_writeU64_target_recipient target recipient htgt hrec hdisj
                    (a := 88) (by decide) (by decide)]
                exact SvmState.readU64_writeU64_same _ (recipient + 72) _
            · simp only [hdlen, ↓reduceIte] at h
              cases h
              rw [e48, e56, e64]
              apply close_finish_aux target recipient s _ htgt hrec hdisj
              · rw [readU64_writeU64_recipient_target target recipient htgt hrec hdisj]
                exact SvmState.readU64_writeU64_same s (target + 72) 0
              · exact SvmState.readU64_writeU64_same _ (recipient + 72) _
        · unfold SolanaM.require at h; simp [SolanaM.fail] at h

