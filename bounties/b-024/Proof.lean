import SVM.SBPF.Execute

private theorem containsRange_of_containsWritable
    (rt : SVM.SBPF.Memory.RegionTable) (addr len : Nat)
    (h : rt.containsWritable addr len = true) :
    rt.containsRange addr len = true := by
  unfold SVM.SBPF.Memory.RegionTable.containsWritable
    SVM.SBPF.Memory.RegionTable.containsRange at *
  obtain ⟨r, hr, hpr⟩ := List.any_eq_true.mp h
  apply List.any_eq_true.mpr
  refine ⟨r, hr, ?_⟩
  simp only [Bool.and_eq_true] at hpr ⊢
  exact ⟨hpr.1.1, hpr.2⟩

private theorem readByWidth_writeByWidth_same
    (mem : SVM.SBPF.Memory.Mem) (addr val : Nat) (w : SVM.SBPF.Width)
    (h : val < 2 ^ (w.bytes * 8)) :
    SVM.SBPF.Memory.readByWidth
        (SVM.SBPF.Memory.writeByWidth mem addr val w) addr w = val := by
  cases w with
  | byte =>
    exact SVM.SBPF.Memory.readU8_writeU8_same mem addr val (by simpa using h)
  | half =>
    show SVM.SBPF.Memory.readU16
        (SVM.SBPF.Memory.writeU16 mem addr val) addr = val
    unfold SVM.SBPF.Memory.readU16
    show (SVM.SBPF.Memory.writeU16 mem addr val).read addr % 256 +
        (SVM.SBPF.Memory.writeU16 mem addr val).read (addr + 1) % 256 * 0x100 =
      val
    rw [SVM.SBPF.Memory.writeU16_read_at_0,
      SVM.SBPF.Memory.writeU16_read_at_1]
    have h' : val < 2 ^ 16 := by simpa using h
    omega
  | word =>
    exact SVM.SBPF.Memory.readU32_writeU32_same mem addr val (by simpa using h)
  | dword =>
    exact SVM.SBPF.Memory.readU64_writeU64_same mem addr val (by simpa using h)

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  have hrange :
      s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true :=
    containsRange_of_containsWritable _ _ _ writable
  have hround :
      readByWidth
          (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
            (s.regs.get src % 2 ^ (w.bytes * 8)) w)
          (effectiveAddr (s.regs.get dst) off) w =
        s.regs.get src % 2 ^ (w.bytes * 8) :=
    readByWidth_writeByWidth_same _ _ _ _
      (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  have hregs :
      (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs =
        s.regs.set dst' (s.regs.get src % 2 ^ (w.bytes * 8)) := by
    simp only [step, writable, hrange, sameAddr, hround, ↓reduceIte]
  rw [hregs]
  exact RegFile.get_set_self _ _ _ notFp
