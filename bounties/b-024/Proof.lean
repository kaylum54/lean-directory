import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  -- A writable data region is also a readable data region.
  have hrange :
      s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true := by
    unfold RegionTable.containsWritable at writable
    unfold RegionTable.containsRange
    rw [List.any_eq_true] at writable ⊢
    obtain ⟨r, hr, hcond⟩ := writable
    refine ⟨r, hr, ?_⟩
    simp only [Bool.and_eq_true] at hcond ⊢
    exact ⟨hcond.1.1, hcond.2⟩
  -- Same-address read-after-write at every width (the repo has no U16 lemma).
  have hread : ∀ (mem : Mem) (addr val : Nat),
      readByWidth (writeByWidth mem addr (val % 2 ^ (w.bytes * 8)) w) addr w =
        val % 2 ^ (w.bytes * 8) := by
    intro mem addr val
    cases w with
    | byte =>
      show readU8 (writeU8 mem addr (val % 2 ^ (1 * 8))) addr = val % 2 ^ (1 * 8)
      exact readU8_writeU8_same mem addr _ (Nat.mod_lt _ (by decide))
    | half =>
      show readU16 (writeU16 mem addr (val % 2 ^ (2 * 8))) addr = val % 2 ^ (2 * 8)
      unfold readU16
      show (writeU16 mem addr (val % 2 ^ 16)).read addr % 256 +
            (writeU16 mem addr (val % 2 ^ 16)).read (addr + 1) % 256 * 0x100 =
          val % 2 ^ 16
      rw [writeU16_read_at_0, writeU16_read_at_1]
      have h : val % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
      omega
    | word =>
      show readU32 (writeU32 mem addr (val % 2 ^ (4 * 8))) addr = val % 2 ^ (4 * 8)
      exact readU32_writeU32_same mem addr _ (Nat.mod_lt _ (by decide))
    | dword =>
      show readU64 (writeU64 mem addr (val % 2 ^ (8 * 8))) addr = val % 2 ^ (8 * 8)
      exact readU64_writeU64_same mem addr _ (Nat.mod_lt _ (by decide))
  -- The store takes its first branch by `writable`; registers/regions unchanged.
  have hstx : step (.stx w dst off src) s =
      { s with
        mem := writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w,
        pc := s.pc + 1 } := by
    simp only [step]
    rw [if_pos writable]
  rw [hstx]
  -- The load computes the same address (`sameAddr`) and passes `hrange`.
  have hldx : step (.ldx w dst' src' off')
        { s with
          mem := writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
            (s.regs.get src % 2 ^ (w.bytes * 8)) w,
          pc := s.pc + 1 } =
      { s with
        mem := writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w,
        pc := s.pc + 1 + 1,
        regs := s.regs.set dst'
          (readByWidth
            (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
              (s.regs.get src % 2 ^ (w.bytes * 8)) w)
            (effectiveAddr (s.regs.get dst) off) w) } := by
    simp only [step]
    rw [sameAddr, if_pos hrange]
  rw [hldx]
  show (s.regs.set dst'
      (readByWidth
        (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w)
        (effectiveAddr (s.regs.get dst) off) w)).get dst' =
    s.regs.get src % 2 ^ (w.bytes * 8)
  rw [RegFile.get_set_self _ _ _ notFp, hread]
