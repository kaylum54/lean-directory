import SVM.SBPF.Execute


open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)

    (dst src dst' src' : Reg) (off off' : Int)

    (notFp : dst' ≠ .r10)

    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)

    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :

    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =

      s.regs.get src % 2 ^ (w.bytes * 8) := by
  have hrange : s.regions.containsRange
      (effectiveAddr (s.regs.get dst) off) w.bytes = true := by
    unfold Memory.RegionTable.containsWritable at writable
    unfold Memory.RegionTable.containsRange
    obtain ⟨r, hr, h⟩ := List.any_eq_true.mp writable
    refine List.any_eq_true.mpr ⟨r, hr, ?_⟩
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1.1, h.2⟩
  have hround : ∀ (mem : Memory.Mem) (addr val : Nat),
      val < 2 ^ (w.bytes * 8) →
      readByWidth (writeByWidth mem addr val w) addr w = val := by
    intro mem addr val hv
    cases w with
    | byte =>
      exact Memory.readU8_writeU8_same mem addr val (by simpa using hv)
    | half =>
      show readU16 (writeU16 mem addr val) addr = val
      unfold readU16
      show (writeU16 mem addr val).read addr % 256 +
          (writeU16 mem addr val).read (addr + 1) % 256 * 0x100 = val
      rw [Memory.writeU16_read_at_0, Memory.writeU16_read_at_1]
      have hv' : val < 2 ^ 16 := by simpa using hv
      omega
    | word =>
      exact Memory.readU32_writeU32_same mem addr val (by simpa using hv)
    | dword =>
      exact Memory.readU64_writeU64_same mem addr val (by simpa using hv)
  have hpos : 0 < 2 ^ (w.bytes * 8) := Nat.pow_pos (by omega)
  have hval : s.regs.get src % 2 ^ (w.bytes * 8) < 2 ^ (w.bytes * 8) :=
    Nat.mod_lt _ hpos
  have hstx : step (.stx w dst off src) s =
      { s with
        mem := (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w),
        pc := s.pc + 1 } := by
    simp only [step, writable, ↓reduceIte]
  rw [hstx]
  simp only [step, sameAddr, hrange, ↓reduceIte]
  show (s.regs.set dst' _).get dst' = _
  rw [RegFile.get_set_self _ _ _ notFp]
  exact hround s.mem _ _ hval
