import Program

namespace B007
open LeanSVM Kit Program

theorem bind_err {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s' : SvmState} {e : UInt64}
    (h : (m >>= f) s = .err e s') :
    (∃ s1, m s = .err e s1) ∨ (∃ a s1, m s = .ok a s1 ∧ f a s1 = .err e s') := by
  simp only [Bind.bind, SolanaM.bind] at h
  cases hm : m s with
  | ok a s1 => rw [hm] at h; exact Or.inr ⟨a, s1, rfl, h⟩
  | err c s1 => rw [hm] at h; injection h with hc _; subst hc; exact Or.inl ⟨s1, rfl⟩

theorem live_of_noerr {α : Type} {m : SolanaM α} {s : SvmState} (h : ∀ e s', m s ≠ .err e s') :
    ∃ a s', m s = .ok a s' := by
  cases hm : m s with
  | ok a s' => exact ⟨a, s', rfl⟩
  | err e s' => exact absurd hm (h e s')

theorem md_noerr (a b d : UInt64) (s : SvmState) (hd : d ≠ 0) (hfit : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∀ e s', Kit.MD.mulDiv64 a b d s ≠ .err e s' := by
  intro e s' h
  unfold Kit.MD.mulDiv64 at h
  rcases bind_err h with ⟨s1, h1⟩ | ⟨u, s1, h1, h2⟩
  · unfold SolanaM.require at h1
    simp only [bne_iff_ne, ne_eq, hd, not_false_eq_true, ite_true, SolanaM.pure] at h1
    cases h1
  · obtain ⟨-, rfl⟩ := require_ok h1
    split at h2
    · simp [Pure.pure, SolanaM.pure] at h2
    split at h2
    · simp [Pure.pure, SolanaM.pure] at h2
    rcases bind_err h2 with ⟨s2, h3⟩ | ⟨p, s2, h3, h4⟩
    · simp [stackAlloc, rawStackAlloc] at h3
    rcases bind_err h4 with ⟨s3, h5⟩ | ⟨u2, s3, h5, h6⟩
    · have := (Kit.MD.mulDiv128Slow_err a b d p e s2 s3 hd h5).1
      omega
    · simp [rawLoadU64] at h6

theorem req_noerr {c : Bool} {code : UInt64} {s : SvmState} (hc : c = true) :
    ∀ e s', SolanaM.require c code s ≠ .err e s' := by
  intro e s' h; unfold SolanaM.require at h; simp [hc, Pure.pure, SolanaM.pure] at h

theorem ceil_succ (n d : Nat) (hd : 0 < d) (h : n % d ≠ 0) : (n + d - 1) / d = n / d + 1 := by
  have e0 := Nat.div_add_mod n d
  have hr : n % d < d := Nat.mod_lt _ hd
  have e1 : d * (n / d + 1) = d * (n / d) + d := Nat.mul_succ d _
  have : n + d - 1 = (n % d - 1) + d * (n / d + 1) := by omega
  rw [this, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (by omega)]
  omega

theorem floor_le_ceil (n d : Nat) (hd : 0 < d) : n / d ≤ (n + d - 1) / d := Nat.div_le_div_right (by omega)

theorem mdc_noerr (a b d : UInt64) (s : SvmState) (hsp : 8 ≤ s.stackSp.toNat) (hd : d ≠ 0)
    (hfit : (a.toNat * b.toNat + d.toNat - 1) / d.toNat < 2 ^ 64) :
    ∀ e s', Kit.MD.mulDiv64Ceil a b d s ≠ .err e s' := by
  intro e s' h
  have hdp : 0 < d.toNat := by
    have : d.toNat ≠ 0 := fun hz => hd (UInt64.toNat_inj.mp hz)
    omega
  unfold Kit.MD.mulDiv64Ceil at h
  rcases bind_err h with ⟨s1, h1⟩ | ⟨u, s1, h1, h2⟩
  · exact req_noerr (by simpa using hd) _ _ h1
  obtain ⟨-, hs1⟩ := require_ok h1
  rw [hs1] at h2
  split at h2
  · simp [Pure.pure, SolanaM.pure] at h2
  rcases bind_err h2 with ⟨s2, h3⟩ | ⟨q, s2, h3, h4⟩
  · exact md_noerr a b d s hd (Nat.lt_of_le_of_lt (floor_le_ceil _ _ hdp) hfit) _ _ h3
  obtain ⟨_, hq, _, _⟩ := Kit.MD.mulDiv64_ok_spec a b d q s s2 hsp h3
  have hfin : ∀ (hr : a.toNat * b.toNat % d.toNat ≠ 0), checkedAdd64 q 1 s2 ≠ .err e s' := by
    intro hr hc
    rw [checkedAdd64_eq] at hc
    split at hc
    · cases hc
    rename_i hov
    apply hov
    have := ceil_succ _ _ hdp hr
    simp only [UInt64.toNat_one]; omega
  split at h4
  · rename_i hfast
    split at h4
    · simp [Pure.pure, SolanaM.pure] at h4
    · rename_i hrem
      apply hfin _ h4
      intro h0
      apply hrem
      have hab : (a ||| b).toNat ≤ 4294967295 := UInt64.le_iff_toNat_le.mp hfast
      have ha : a.toNat ≤ 4294967295 := Nat.le_trans Nat.left_le_or hab
      have hb : b.toNat ≤ 4294967295 := Nat.le_trans Nat.right_le_or hab
      have hm : (a * b).toNat = a.toNat * b.toNat := by
        rw [UInt64.toNat_mul]; apply Nat.mod_eq_of_lt
        have := Nat.mul_le_mul ha hb; omega
      simp only [beq_iff_eq]
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mod, hm, h0]; rfl
  · split at h4
    · simp [Pure.pure, SolanaM.pure] at h4
    · rename_i heq
      apply hfin _ h4
      intro h0
      apply heq
      simp only [beq_iff_eq]
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mul, UInt64.toNat_mul, hq]
      have := Nat.div_add_mod (a.toNat * b.toNat) d.toNat
      rw [h0, Nat.add_zero] at this
      rw [Nat.mul_comm, this]

theorem cu_noerr (P S T D H M : UInt64) (s : SvmState) (hsp : 8 ≤ s.stackSp.toNat)
    (hun : provesUnhealthy P.toNat S.toNat T.toNat D.toNat H.toNat M.toNat = true) (hH : H.toNat ≤ 10000)
    (hx : P.toNat * (10000 - H.toNat) < 2 ^ 64) (hy : D.toNat * (10000 + M.toNat) < 2 ^ 64) :
    ∀ e s', checkUnhealthy P S T D H M s ≠ .err e s' := by
  intro e s' h
  unfold provesUnhealthy at hun
  split at hun
  · cases hun
  rename_i hc0
  simp only [not_or, Nat.not_lt] at hc0
  obtain ⟨hS0, hST, hD0⟩ := hc0
  have hlt := of_decide_eq_true hun
  simp only [BPS] at hlt
  have hsub : (10000 - H).toNat = 10000 - H.toNat := Program.u64_sub (by simpa using hH)
  unfold checkUnhealthy at h
  rcases bind_err h with ⟨s1, h1⟩ | ⟨_, s1, h1, h⟩
  · refine req_noerr ?_ _ _ h1
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    refine ⟨⟨fun z => hS0 (by rw [z]; rfl), UInt64.le_iff_toNat_le.mpr hST⟩, fun z => hD0 (by rw [z]; rfl)⟩
  obtain ⟨-, hs⟩ := require_ok h1
  rw [hs] at h
  rcases bind_err h with ⟨s1, h1⟩ | ⟨_, s2, h1, h⟩
  · exact req_noerr (by simpa using UInt64.le_iff_toNat_le.mpr (by simpa using hH)) _ _ h1
  obtain ⟨-, hs⟩ := require_ok h1
  rw [hs] at h
  rcases bind_err h with ⟨s1, h1⟩ | ⟨x, s3, h1, h⟩
  · rw [checkedMul64_eq, if_pos (by rw [hsub]; exact hx)] at h1; cases h1
  obtain ⟨hxv, _, hs⟩ := checkedMul64_ok h1
  rw [hs] at h
  rcases bind_err h with ⟨s1, h1⟩ | ⟨km, s4, h1, h⟩
  · rw [checkedAdd64_eq, if_pos] at h1; · cases h1
    have : 10000 + M.toNat ≤ D.toNat * (10000 + M.toNat) := Nat.le_mul_of_pos_left _ (by omega)
    simp; omega
  obtain ⟨hkm, _, hs⟩ := checkedAdd64_ok h1
  rw [hs] at h
  rcases bind_err h with ⟨s1, h1⟩ | ⟨y, s5, h1, h⟩
  · rw [checkedMul64_eq, if_pos (by rw [hkm]; simpa using hy)] at h1; cases h1
  obtain ⟨hyv, _, hs⟩ := checkedMul64_ok h1
  rw [hs] at h
  have hk : km.toNat = 10000 + M.toNat := by rw [hkm]; rfl
  have hxT : x.toNat * T.toNat < y.toNat * S.toNat := by
    rw [hxv, hsub, hyv, hk]; rw [Nat.mul_right_comm]; exact hlt
  have hSp : 0 < S.toNat := by omega
  have hq : x.toNat * T.toNat / S.toNat < y.toNat := (Nat.div_lt_iff_lt_mul hSp).mpr hxT
  rcases bind_err h with ⟨s1, h1⟩ | ⟨q, s6, h1, h⟩
  · rw [Kit.MD.slow_eq] at h1
    exact md_noerr x T S s (fun z => by rw [z] at hSp; exact absurd hSp (by decide)) (Nat.lt_of_lt_of_le hq (Nat.le_of_lt y.toNat_lt)) _ _ h1
  obtain ⟨_, hqv, _, _⟩ := Kit.mulDiv64_ok 8 hsp (by omega) h1
  refine req_noerr ?_ _ _ h
  simp only [decide_eq_true_eq]
  exact UInt64.lt_iff_toNat_lt.mpr (by rw [hqv]; exact hq)

theorem sl_noerr (P D S T B : UInt64) (s : SvmState) (hsp : 16 ≤ s.stackSp.toNat)
    (hST : S.toNat ≤ T.toNat) (hT : 0 < T.toNat) (hB : B.toNat ≤ 10000) :
    ∀ e s', splitLiq P D S T B s ≠ .err e s' := by
  intro e s' h
  have hT0 : T ≠ 0 := fun z => by rw [z] at hT; exact absurd hT (by decide)
  have hceil : (D.toNat * S.toNat + T.toNat - 1) / T.toNat ≤ D.toNat := by
    have h1 : D.toNat * S.toNat ≤ D.toNat * T.toNat := Nat.mul_le_mul_left _ hST
    have h2 : (D.toNat + 1) * T.toNat = D.toNat * T.toNat + T.toNat := Nat.succ_mul _ _
    have : (D.toNat * S.toNat + T.toNat - 1) / T.toNat < D.toNat + 1 :=
      (Nat.div_lt_iff_lt_mul hT).mpr (by omega)
    omega
  unfold splitLiq at h
  rcases bind_err h with ⟨s1, h1⟩ | ⟨share, s2, h1, h⟩
  · rw [Kit.MD.ceil_eq] at h1
    exact mdc_noerr D S T s (by omega) hT0 (Nat.lt_of_le_of_lt hceil D.toNat_lt) _ _ h1
  obtain ⟨_, hsh, hst2⟩ := Kit.mulDiv64Ceil_ok 16 hsp (by omega) h1
  rcases bind_err h with ⟨s1, h1⟩ | ⟨b, s3, h1, h⟩
  · rw [Kit.MD.slow_eq] at h1
    refine md_noerr share B 10000 s2 (by decide) ?_ _ _ h1
    have hle : share.toNat * B.toNat ≤ share.toNat * 10000 := Nat.mul_le_mul_left _ hB
    have : share.toNat * B.toNat / (10000 : UInt64).toNat ≤ share.toNat := by
      show share.toNat * B.toNat / 10000 ≤ share.toNat
      exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm 10000 share.toNat]; exact hle)
    exact Nat.lt_of_le_of_lt this share.toNat_lt
  simp [Pure.pure, SolanaM.pure] at h

theorem write5_noerr (out : AccountView) (a b c d e0 : UInt64) (s : SvmState) :
    ∀ e s', write5 out a b c d e0 s ≠ .err e s' := by
  intro e s' h
  unfold write5 at h
  simp only [AccountView.writeDataU64, bind_apply, rawStoreU64] at h
  cases h

theorem main (out : AccountView) (P S T D H M B I : UInt64) (s : SvmState)
    (hsp : 24 ≤ s.stackSp.toNat)
    (hun : provesUnhealthy P.toNat S.toNat T.toNat D.toNat H.toNat M.toNat = true)
    (hH : H.toNat ≤ 10000) (hB : B.toNat ≤ 10000)
    (hx : P.toNat * (10000 - H.toNat) < 2 ^ 64) (hy : D.toNat * (10000 + M.toNat) < 2 ^ 64) :
    ∃ s', liquidate out P S T D H M B I s = .ok () s' := by
  obtain ⟨u, s', h⟩ := live_of_noerr (m := liquidate out P S T D H M B I) (s := s) (by
    intro e s' h
    unfold liquidate at h
    rcases bind_err h with ⟨s1, h1⟩ | ⟨_, s1, h1, h⟩
    · exact cu_noerr P S T D H M s (by omega) hun hH hx hy _ _ h1
    obtain ⟨_, hS, hST, _, hst1⟩ := checkUnhealthy_ok 24 hsp (by omega) h1
    rcases bind_err h with ⟨s2, h2⟩ | ⟨⟨r, b, l⟩, s2, h2, h⟩
    · exact sl_noerr P D S T B s1 (by omega) hST (by omega) hB _ _ h2
    simp only at h
    split at h
    · exact write5_noerr _ _ _ _ _ _ _ _ _ h
    · exact write5_noerr _ _ _ _ _ _ _ _ _ h)
  exact ⟨s', h⟩

end B007

open LeanSVM Program in
theorem Program.liquidate_succeeds_on_unhealthy (out : AccountView) (P S T D H M B I : UInt64) (s : SvmState)
    (hsp : 24 ≤ s.stackSp.toNat)
    (hun : provesUnhealthy P.toNat S.toNat T.toNat D.toNat H.toNat M.toNat = true)
    (hH : H.toNat ≤ 10000) (hB : B.toNat ≤ 10000)
    (hx : P.toNat * (10000 - H.toNat) < 2 ^ 64) (hy : D.toNat * (10000 + M.toNat) < 2 ^ 64) :
    ∃ s', liquidate out P S T D H M B I s = .ok () s' := by
  first
    | exact B007.main ..
    | (apply B007.main <;> assumption)
    | (intros; apply B007.main <;> assumption)
    | (intros; apply B007.main <;> first | assumption | omega | simp_all)
