import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory

private theorem containsRange_of_containsWritable
    (rt : RegionTable) (addr len : Nat)
    (h : rt.containsWritable addr len = true) :
    rt.containsRange addr len = true := by
  unfold RegionTable.containsWritable at h
  unfold RegionTable.containsRange
  rw [List.any_eq_true] at h ⊢
  obtain ⟨r, hr, hcond⟩ := h
  refine ⟨r, hr, ?_⟩
  simp only [Bool.and_eq_true] at hcond ⊢
  exact ⟨hcond.1.1, hcond.2⟩

private theorem readU16_writeU16_same (mem : Mem) (addr val : Nat)
    (h : val < 2 ^ 16) :
    readU16 (writeU16 mem addr val) addr = val := by
  unfold readU16
  show (writeU16 mem addr val).read addr % 256 +
       (writeU16 mem addr val).read (addr + 1) % 256 * 0x100 = val
  rw [writeU16_read_at_0, writeU16_read_at_1]
  omega

private theorem readByWidth_writeByWidth_same (mem : Mem) (addr val : Nat)
    (w : Width) :
    readByWidth (writeByWidth mem addr (val % 2 ^ (w.bytes * 8)) w) addr w =
      val % 2 ^ (w.bytes * 8) := by
  cases w with
  | byte =>
    show readU8 (writeU8 mem addr (val % 2 ^ 8)) addr = val % 2 ^ 8
    exact readU8_writeU8_same mem addr _ (Nat.mod_lt _ (by decide))
  | half =>
    show readU16 (writeU16 mem addr (val % 2 ^ 16)) addr = val % 2 ^ 16
    exact readU16_writeU16_same mem addr _ (Nat.mod_lt _ (by decide))
  | word =>
    show readU32 (writeU32 mem addr (val % 2 ^ 32)) addr = val % 2 ^ 32
    exact readU32_writeU32_same mem addr _ (Nat.mod_lt _ (by decide))
  | dword =>
    show readU64 (writeU64 mem addr (val % 2 ^ 64)) addr = val % 2 ^ 64
    exact readU64_writeU64_same mem addr _ (Nat.mod_lt _ (by decide))

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  have hrange : s.regions.containsRange
      (effectiveAddr (s.regs.get dst) off) w.bytes = true :=
    containsRange_of_containsWritable _ _ _ writable
  have hstore : step (.stx w dst off src) s =
      { s with
        mem := writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w,
        pc := s.pc + 1 } := by
    unfold step
    dsimp only
    rw [if_pos writable]
  rw [hstore]
  have hload : step (.ldx w dst' src' off')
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
    unfold step
    dsimp only
    rw [sameAddr, if_pos hrange]
  rw [hload]
  dsimp only
  rw [RegFile.get_set_self _ _ _ notFp, readByWidth_writeByWidth_same]
