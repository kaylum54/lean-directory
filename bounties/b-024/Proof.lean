import SVM.SBPF.Execute

namespace SVM.SBPF.Memory

/-- A writable data region is also a readable one. -/
theorem RegionTable.containsRange_of_containsWritable (rt : RegionTable) (addr len : Nat)
    (h : rt.containsWritable addr len = true) : rt.containsRange addr len = true := by
  unfold RegionTable.containsWritable at h
  unfold RegionTable.containsRange
  rw [List.any_eq_true] at h ⊢
  obtain ⟨r, hr, hw⟩ := h
  exact ⟨r, hr, by simp only [Bool.and_eq_true] at hw; rw [hw.1.1, hw.2]; rfl⟩

/-- Reading back a U16 from the address it was just written to yields the original value. -/
theorem readU16_writeU16_same (mem : Mem) (addr val : Nat) (h : val < 2 ^ 16) :
    readU16 (writeU16 mem addr val) addr = val := by
  unfold readU16
  show (writeU16 mem addr val).read addr % 256 +
       (writeU16 mem addr val).read (addr + 1) % 256 * 0x100 = val
  rw [writeU16_read_at_0, writeU16_read_at_1]
  omega

/-- Reading back through `readByWidth` after a `writeByWidth` of the same width. -/
theorem readByWidth_writeByWidth_same (mem : Mem) (addr val : Nat) (w : SVM.SBPF.Width)
    (h : val < 2 ^ (w.bytes * 8)) :
    readByWidth (writeByWidth mem addr val w) addr w = val := by
  cases w
  · simpa [readByWidth, writeByWidth, SVM.SBPF.Width.bytes] using
      readU8_writeU8_same mem addr val (by simpa [SVM.SBPF.Width.bytes] using h)
  · simpa [readByWidth, writeByWidth, SVM.SBPF.Width.bytes] using
      readU16_writeU16_same mem addr val (by simpa [SVM.SBPF.Width.bytes] using h)
  · simpa [readByWidth, writeByWidth, SVM.SBPF.Width.bytes] using
      readU32_writeU32_same mem addr val (by simpa [SVM.SBPF.Width.bytes] using h)
  · simpa [readByWidth, writeByWidth, SVM.SBPF.Width.bytes] using
      readU64_writeU64_same mem addr val (by simpa [SVM.SBPF.Width.bytes] using h)

end SVM.SBPF.Memory

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
(dst src dst' src' : Reg) (off off' : Int)
(notFp : dst' ≠ .r10)
(writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
(sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
(step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
s.regs.get src % 2 ^ (w.bytes * 8) := by
  have hrange : s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true :=
    RegionTable.containsRange_of_containsWritable s.regions _ _ writable
  have hstx : step (.stx w dst off src) s =
      { s with mem := writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
                        (s.regs.get src % 2 ^ (w.bytes * 8)) w, pc := s.pc + 1 } := by
    simp only [step]
    rw [if_pos writable]
  rw [hstx]
  have hldx : step (.ldx w dst' src' off')
        { s with mem := writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
                          (s.regs.get src % 2 ^ (w.bytes * 8)) w, pc := s.pc + 1 } =
      { s with mem := writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
                          (s.regs.get src % 2 ^ (w.bytes * 8)) w,
               pc := s.pc + 1 + 1,
               regs := s.regs.set dst'
                 (readByWidth (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
                    (s.regs.get src % 2 ^ (w.bytes * 8)) w)
                    (effectiveAddr (s.regs.get src') off') w) } := by
    simp only [step]
    have hcond : s.regions.containsRange (effectiveAddr (s.regs.get src') off') w.bytes = true := by
      rw [sameAddr]; exact hrange
    rw [if_pos hcond]
  rw [hldx]
  show (s.regs.set dst' (readByWidth (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w) (effectiveAddr (s.regs.get src') off') w)).get dst' =
    s.regs.get src % 2 ^ (w.bytes * 8)
  rw [RegFile.get_set_self _ _ _ notFp, sameAddr]
  exact readByWidth_writeByWidth_same s.mem _ _ w (Nat.mod_lt _ (Nat.pow_pos (by decide)))
