import ProtectedTransfer

open LeanSVM

private theorem extract_byte (s : SvmState) (a k : UInt64) (hk : k < 8) :
    ((s.readU64 a) >>> (k * 8)).toUInt8 = s.readU8 (a + k) := by
  have hkn : k.toNat < 8 := by
    have := UInt64.lt_iff_toNat_lt.mp hk; simpa using this
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
    rcases (by omega : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨
        k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7) with h|h|h|h|h|h|h|h
    · exact Or.inl (UInt64.toNat_inj.mp h)
    · exact Or.inr (Or.inl (UInt64.toNat_inj.mp h))
    · exact Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt64.toNat_inj.mp h)))))))
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    · unfold SvmState.readU64 SvmState.readU32 SvmState.readU8
      have e5 : a + 4 + 1 = a + 5 := by rw [UInt64.add_assoc]; rfl
      have e6 : a + 4 + 2 = a + 6 := by rw [UInt64.add_assoc]; rfl
      have e7 : a + 4 + 3 = a + 7 := by rw [UInt64.add_assoc]; rfl
      rw [e5, e6, e7]
      rw [← UInt8.toBitVec_inj]
      simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
        UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or,
        UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32]
      ext i hi
      have hicases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases hicases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

private theorem word_byte (s : SvmState) (a b k : UInt64) (h : s.readU64 a = s.readU64 b)
    (hk : k < 8) : s.readU8 (a + k) = s.readU8 (b + k) := by
  calc s.readU8 (a + k) = ((s.readU64 a) >>> (k * 8)).toUInt8 := (extract_byte s a k hk).symm
    _ = ((s.readU64 b) >>> (k * 8)).toUInt8 := by rw [h]
    _ = s.readU8 (b + k) := extract_byte s b k hk

private theorem rawLoadU8_ok {p : Ptr} {s s' : SvmState} {a : UInt8}
    (h : rawLoadU8 p s = .ok a s') : a = s.readU8 p ∧ s' = s := by
  unfold rawLoadU8 at h; cases h; exact ⟨rfl, rfl⟩

private theorem rawLoadU64_ok {p : Ptr} {s s' : SvmState} {a : UInt64}
    (h : rawLoadU64 p s = .ok a s') : a = s.readU64 p ∧ s' = s := by
  unfold rawLoadU64 at h; cases h; exact ⟨rfl, rfl⟩

private theorem nextCursor_state {acc : AccountView} {s s' : SvmState} {v : Ptr}
    (h : AccountView.nextCursor acc s = .ok v s') : s' = s := by
  unfold AccountView.nextCursor at h
  obtain ⟨dup, s1, h1, h2⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨-, rfl⟩ := rawLoadU8_ok h1
  by_cases hd : (dup == ABI.nonDupMarker) = true
  · simp only [hd, ite_true] at h2
    obtain ⟨dlen, s2, h3, h4⟩ := ProtectedTransfer.Verify.bind_ok h2
    obtain ⟨-, rfl⟩ := rawLoadU64_ok h3
    exact (ProtectedTransfer.Verify.pure_ok h4).2
  · have hdf : (dup == ABI.nonDupMarker) = false := by simpa using hd
    simp only [hdf, Bool.false_eq_true, ite_false] at h2
    exact (ProtectedTransfer.Verify.pure_ok h2).2

private theorem requireNonDup_state {acc : AccountView} {err : UInt64} {s s' : SvmState}
    (h : AccountView.requireNonDup acc err s = .ok () s') : s' = s := by
  unfold AccountView.requireNonDup at h
  obtain ⟨d, s1, h1, h2⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨-, rfl⟩ := rawLoadU8_ok h1
  exact (ProtectedTransfer.Verify.require_ok h2).2

private theorem isSigner_spec {acc : AccountView} {s s' : SvmState} {b : Bool}
    (h : AccountView.isSigner acc s = .ok b s') :
    s' = s ∧ b = (s.readU8 (acc + ABI.accIsSignerOffset) != 0) := by
  unfold AccountView.isSigner at h
  obtain ⟨d, s1, h1, h2⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨hd, rfl⟩ := rawLoadU8_ok h1
  obtain ⟨hb, hs⟩ := ProtectedTransfer.Verify.pure_ok h2
  exact ⟨hs, by rw [← hb, hd]⟩

private theorem isWritable_state {acc : AccountView} {s s' : SvmState} {b : Bool}
    (h : AccountView.isWritable acc s = .ok b s') : s' = s := by
  unfold AccountView.isWritable at h
  obtain ⟨d, s1, h1, h2⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨-, rfl⟩ := rawLoadU8_ok h1
  exact (ProtectedTransfer.Verify.pure_ok h2).2

private theorem dataLen_state {acc : AccountView} {s s' : SvmState} {v : UInt64}
    (h : AccountView.dataLen acc s = .ok v s') : s' = s :=
  (rawLoadU64_ok h).2

private theorem readDataU64_state {acc : AccountView} {off : UInt64} {s s' : SvmState}
    {v : UInt64} (h : AccountView.readDataU64 acc off s = .ok v s') : s' = s :=
  (rawLoadU64_ok h).2

private theorem lamports_state {acc : AccountView} {s s' : SvmState} {v : UInt64}
    (h : AccountView.lamports acc s = .ok v s') : s' = s :=
  (rawLoadU64_ok h).2

private theorem addr_add_sub (p k base : UInt64) (hbase : base ≤ k) :
    (p + base) + (k - base) = p + k := by
  rw [UInt64.add_assoc]
  congr 1
  apply UInt64.toNat_inj.mp
  have hle : base.toNat ≤ k.toNat := UInt64.le_iff_toNat_le.mp hbase
  have hlt : k.toNat < 2 ^ 64 := k.toNat_lt
  simp only [UInt64.toNat_add, UInt64.toNat_sub_of_le k base hbase]
  omega

private theorem pubkeyEq_spec {p q : Ptr} {s s' : SvmState} {b : Bool}
    (h : pubkeyEq p q s = .ok b s') :
    s' = s ∧ (b = true → ∀ k : UInt64, k < 32 → s.readU8 (p + k) = s.readU8 (q + k)) := by
  unfold pubkeyEq at h
  obtain ⟨a0, t1, g1, h2⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨ha0, ht1⟩ := rawLoadU64_ok g1
  rw [ht1] at h2
  obtain ⟨b0, t2, g2, h3⟩ := ProtectedTransfer.Verify.bind_ok h2
  obtain ⟨hb0, ht2⟩ := rawLoadU64_ok g2
  rw [ht2] at h3
  by_cases hne : (a0 != b0) = true
  · simp only [hne, ite_true] at h3
    obtain ⟨hb, hs⟩ := ProtectedTransfer.Verify.pure_ok h3
    exact ⟨hs, fun hbtrue => by rw [← hb] at hbtrue; cases hbtrue⟩
  · have hnef : (a0 != b0) = false := by simpa using hne
    simp only [hnef, Bool.false_eq_true, ite_false] at h3
    have hw0 : s.readU64 p = s.readU64 q := by
      rw [← ha0, ← hb0]; exact (by simpa using hnef : a0 = b0)
    obtain ⟨a1, t3, g3, h4⟩ := ProtectedTransfer.Verify.bind_ok h3
    obtain ⟨ha1, ht3⟩ := rawLoadU64_ok g3
    rw [ht3] at h4
    obtain ⟨b1, t4, g4, h5⟩ := ProtectedTransfer.Verify.bind_ok h4
    obtain ⟨hb1, ht4⟩ := rawLoadU64_ok g4
    rw [ht4] at h5
    by_cases hne : (a1 != b1) = true
    · simp only [hne, ite_true] at h5
      obtain ⟨hb, hs⟩ := ProtectedTransfer.Verify.pure_ok h5
      exact ⟨hs, fun hbtrue => by rw [← hb] at hbtrue; cases hbtrue⟩
    · have hnef : (a1 != b1) = false := by simpa using hne
      simp only [hnef, Bool.false_eq_true, ite_false] at h5
      have hw1 : s.readU64 (p + 8) = s.readU64 (q + 8) := by
        rw [← ha1, ← hb1]; exact (by simpa using hnef : a1 = b1)
      obtain ⟨a2, t5, g5, h6⟩ := ProtectedTransfer.Verify.bind_ok h5
      obtain ⟨ha2, ht5⟩ := rawLoadU64_ok g5
      rw [ht5] at h6
      obtain ⟨b2, t6, g6, h7⟩ := ProtectedTransfer.Verify.bind_ok h6
      obtain ⟨hb2, ht6⟩ := rawLoadU64_ok g6
      rw [ht6] at h7
      by_cases hne : (a2 != b2) = true
      · simp only [hne, ite_true] at h7
        obtain ⟨hb, hs⟩ := ProtectedTransfer.Verify.pure_ok h7
        exact ⟨hs, fun hbtrue => by rw [← hb] at hbtrue; cases hbtrue⟩
      · have hnef : (a2 != b2) = false := by simpa using hne
        simp only [hnef, Bool.false_eq_true, ite_false] at h7
        have hw2 : s.readU64 (p + 16) = s.readU64 (q + 16) := by
          rw [← ha2, ← hb2]; exact (by simpa using hnef : a2 = b2)
        obtain ⟨a3, t7, g7, h8⟩ := ProtectedTransfer.Verify.bind_ok h7
        obtain ⟨ha3, ht7⟩ := rawLoadU64_ok g7
        rw [ht7] at h8
        obtain ⟨b3, t8, g8, h9⟩ := ProtectedTransfer.Verify.bind_ok h8
        obtain ⟨hb3, ht8⟩ := rawLoadU64_ok g8
        rw [ht8] at h9
        obtain ⟨hb, hs⟩ := ProtectedTransfer.Verify.pure_ok h9
        refine ⟨hs, fun hbtrue k hk => ?_⟩
        have hw3 : s.readU64 (p + 24) = s.readU64 (q + 24) := by
          rw [← ha3, ← hb3]
          have heq : (a3 == b3) = true := by rw [hb]; exact hbtrue
          exact (by simpa using heq : a3 = b3)
        have hkn : k.toNat < 32 := by
          have := UInt64.lt_iff_toNat_lt.mp hk; simpa using this
        by_cases hk8 : k < 8
        · exact word_byte s p q k hw0 hk8
        · by_cases hk16 : k < 16
          · have hbase : (8 : UInt64) ≤ k := by
              apply UInt64.le_iff_toNat_le.mpr
              change 8 ≤ k.toNat
              have hnot : ¬ k.toNat < 8 :=
                fun hn => hk8 (UInt64.lt_iff_toNat_lt.mpr (by simpa using hn))
              omega
            have hlt : k - 8 < 8 := by
              apply UInt64.lt_iff_toNat_lt.mpr
              have h16 : k.toNat < 16 := by
                have := UInt64.lt_iff_toNat_lt.mp hk16; simpa using this
              simp only [UInt64.toNat_sub_of_le k 8 hbase]
              change k.toNat - 8 < 8
              omega
            have hbyte := word_byte s (p + 8) (q + 8) (k - 8) hw1 hlt
            rwa [addr_add_sub p k 8 hbase, addr_add_sub q k 8 hbase] at hbyte
          · by_cases hk24 : k < 24
            · have hbase : (16 : UInt64) ≤ k := by
                apply UInt64.le_iff_toNat_le.mpr
                change 16 ≤ k.toNat
                have hnot : ¬ k.toNat < 16 :=
                  fun hn => hk16 (UInt64.lt_iff_toNat_lt.mpr (by simpa using hn))
                omega
              have hlt : k - 16 < 8 := by
                apply UInt64.lt_iff_toNat_lt.mpr
                have h24 : k.toNat < 24 := by
                  have := UInt64.lt_iff_toNat_lt.mp hk24; simpa using this
                simp only [UInt64.toNat_sub_of_le k 16 hbase]
                change k.toNat - 16 < 8
                omega
              have hbyte := word_byte s (p + 16) (q + 16) (k - 16) hw2 hlt
              rwa [addr_add_sub p k 16 hbase, addr_add_sub q k 16 hbase] at hbyte
            · have hbase : (24 : UInt64) ≤ k := by
                apply UInt64.le_iff_toNat_le.mpr
                change 24 ≤ k.toNat
                have hnot : ¬ k.toNat < 24 :=
                  fun hn => hk24 (UInt64.lt_iff_toNat_lt.mpr (by simpa using hn))
                omega
              have hlt : k - 24 < 8 := by
                apply UInt64.lt_iff_toNat_lt.mpr
                simp only [UInt64.toNat_sub_of_le k 24 hbase]
                change k.toNat - 24 < 8
                omega
              have hbyte := word_byte s (p + 24) (q + 24) (k - 24) hw3 hlt
              rwa [addr_add_sub p k 24 hbase, addr_add_sub q k 24 hbase] at hbyte

open LeanSVM in
theorem ProtectedTransfer.cancel_ok_only_if_stored_sender_signed (sender progId : Ptr)
    (op : UInt8) (s s' : SvmState) (hop : op = opCancel ∨ op = opReclaim)
    (h : cancel sender progId op s = .ok () s') :
    s.readU8 (sender + ABI.accIsSignerOffset) ≠ 0 ∧
    ∃ vault : Ptr, AccountView.nextCursor sender s = .ok vault s ∧
      ∀ k : UInt64, k < 32 →
        s.readU8 (AccountView.dataPtr vault + offSender + k) =
          s.readU8 (AccountView.keyPtr sender + k) := by
  unfold ProtectedTransfer.cancel at h
  obtain ⟨vault, t1, hnext, h2⟩ := ProtectedTransfer.Verify.bind_ok h
  have ht1 : t1 = s := nextCursor_state hnext
  rw [ht1] at h2 hnext
  obtain ⟨_, t2, g2, h3⟩ := ProtectedTransfer.Verify.bind_ok h2
  have ht2 : t2 = s := requireNonDup_state g2
  rw [ht2] at h3
  obtain ⟨_, t3, hcheck, h4⟩ := ProtectedTransfer.Verify.bind_ok h3
  -- `checkVault` is private; this is its body, definitionally equal.
  have hcheck' : (do
      AccountView.requireNonDup vault
      SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
      SolanaM.require ((← AccountView.dataLen vault) == ProtectedTransfer.vSize)
        Err.invalidAccountData
      SolanaM.require ((← AccountView.readDataU64 vault ProtectedTransfer.offMagic) ==
        ProtectedTransfer.magic) Err.uninitializedAccount : SolanaM Unit) s = .ok () t3 :=
    hcheck
  have ht3 : t3 = s := by
    obtain ⟨_, u1, c1, c2⟩ := ProtectedTransfer.Verify.bind_ok hcheck'
    have hu1 : u1 = s := requireNonDup_state c1
    rw [hu1] at c2
    obtain ⟨w, u2, c3, c4⟩ := ProtectedTransfer.Verify.bind_ok c2
    have hu2 : u2 = s := isWritable_state c3
    rw [hu2] at c4
    obtain ⟨_, u3, c5, c6⟩ := ProtectedTransfer.Verify.bind_ok c4
    have hu3 : u3 = s := (ProtectedTransfer.Verify.require_ok c5).2
    rw [hu3] at c6
    obtain ⟨x, u4, c7, c8⟩ := ProtectedTransfer.Verify.bind_ok c6
    have hu4 : u4 = s := (pubkeyEq_spec c7).1
    rw [hu4] at c8
    obtain ⟨_, u5, c9, c10⟩ := ProtectedTransfer.Verify.bind_ok c8
    have hu5 : u5 = s := (ProtectedTransfer.Verify.require_ok c9).2
    rw [hu5] at c10
    obtain ⟨y, u6, c11, c12⟩ := ProtectedTransfer.Verify.bind_ok c10
    have hu6 : u6 = s := dataLen_state c11
    rw [hu6] at c12
    obtain ⟨_, u7, c13, c14⟩ := ProtectedTransfer.Verify.bind_ok c12
    have hu7 : u7 = s := (ProtectedTransfer.Verify.require_ok c13).2
    rw [hu7] at c14
    obtain ⟨z, u8, c15, c16⟩ := ProtectedTransfer.Verify.bind_ok c14
    have hu8 : u8 = s := readDataU64_state c15
    rw [hu8] at c16
    exact (ProtectedTransfer.Verify.require_ok c16).2
  rw [ht3] at h4
  obtain ⟨w, t4, g4, h5⟩ := ProtectedTransfer.Verify.bind_ok h4
  have ht4 : t4 = s := isWritable_state g4
  rw [ht4] at h5
  obtain ⟨_, t5, g5, h6⟩ := ProtectedTransfer.Verify.bind_ok h5
  have ht5 : t5 = s := (ProtectedTransfer.Verify.require_ok g5).2
  rw [ht5] at h6
  obtain ⟨isSender, t6, g6, h7⟩ := ProtectedTransfer.Verify.bind_ok h6
  obtain ⟨ht6, hbytes⟩ := pubkeyEq_spec g6
  rw [ht6] at h7
  obtain ⟨signed, t7, g7, hsettle⟩ := ProtectedTransfer.Verify.bind_ok h7
  obtain ⟨ht7, hsigned⟩ := isSigner_spec g7
  rw [ht7] at hsettle
  -- `settle` (and its private helpers `readUnixTime`/`credit`) inlined, definitionally.
  have hsettle' : (do
      let now ← (do
        let buf ← stackAlloc 40
        let rc ← getClock buf
        SolanaM.require (rc == 0) Err.unsupportedSysvar
        loadU64 buf 32 : SolanaM UInt64)
      let releaseAt ← AccountView.readDataU64 vault ProtectedTransfer.offRelAt
      let amount ← AccountView.readDataU64 vault ProtectedTransfer.offAmount
      let lam ← AccountView.lamports vault
      let (r, sd) ← ProtectedTransfer.payoutStep op (isSender && signed) now releaseAt amount lam
      AccountView.writeDataU64 vault ProtectedTransfer.offMagic 0
      AccountView.setLamports vault 0
      (do
        let bal ← AccountView.lamports sender
        let nb ← checkedAdd64 bal r
        AccountView.setLamports sender nb : SolanaM Unit)
      (do
        let bal ← AccountView.lamports sender
        let nb ← checkedAdd64 bal sd
        AccountView.setLamports sender nb : SolanaM Unit) : SolanaM Unit) s = .ok () s' :=
    hsettle
  obtain ⟨now, u1, d1, d2⟩ := ProtectedTransfer.Verify.bind_ok hsettle'
  obtain ⟨releaseAt, u2, d3, d4⟩ := ProtectedTransfer.Verify.bind_ok d2
  obtain ⟨amount, u3, d5, d6⟩ := ProtectedTransfer.Verify.bind_ok d4
  obtain ⟨lam, u4, d7, d8⟩ := ProtectedTransfer.Verify.bind_ok d6
  obtain ⟨⟨r, sd⟩, u5, hpayout, d9⟩ := ProtectedTransfer.Verify.bind_ok d8
  obtain ⟨-, -, hcase⟩ := ProtectedTransfer.Verify.payoutStep_ok hpayout
  have hok : (isSender && signed) = true := by
    rcases hcase with hc | hc | hc
    · exact hc.2.1
    · rcases hop with rfl | rfl
      · exact absurd hc.2.1 (by decide)
      · exact absurd hc.2.1 (by decide)
    · exact hc.2.2.2.1
  have his : isSender = true ∧ signed = true := by simpa using hok
  refine ⟨?_, vault, hnext, hbytes his.1⟩
  rw [hsigned] at his
  simpa using his.2
