import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory

private theorem containsRange_of_containsWritable (rt : RegionTable)
    (addr len : Nat) (h : rt.containsWritable addr len = true) :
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
    (w : Width) (h : val < 2 ^ (w.bytes * 8)) :
    readByWidth (writeByWidth mem addr val w) addr w = val := by
  cases w with
  | byte =>
      exact readU8_writeU8_same mem addr val (by
        simp only [Width.bytes] at h; omega)
  | half =>
      exact readU16_writeU16_same mem addr val (by
        simp only [Width.bytes] at h; omega)
  | word =>
      exact readU32_writeU32_same mem addr val (by
        simp only [Width.bytes] at h; omega)
  | dword =>
      exact readU64_writeU64_same mem addr val (by
        simp only [Width.bytes] at h; omega)

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  have hrange := containsRange_of_containsWritable s.regions
    (effectiveAddr (s.regs.get dst) off) w.bytes writable
  have hpos : 0 < 2 ^ (w.bytes * 8) := by cases w <;> decide
  have hval : s.regs.get src % 2 ^ (w.bytes * 8) < 2 ^ (w.bytes * 8) :=
    Nat.mod_lt _ hpos
  have hmem := readByWidth_writeByWidth_same s.mem
    (effectiveAddr (s.regs.get dst) off)
    (s.regs.get src % 2 ^ (w.bytes * 8)) w hval
  simp only [step, writable, hrange, sameAddr, ↓reduceIte]
  rw [RegFile.get_set_self _ _ _ notFp]
  exact hmem
