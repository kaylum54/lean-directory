import SVM.SBPF.Execute

private theorem readU16_writeU16_same (mem : SVM.SBPF.Memory.Mem) (addr val : Nat)
    (h : val < 2 ^ 16) :
    SVM.SBPF.Memory.readU16 (SVM.SBPF.Memory.writeU16 mem addr val) addr = val := by
  unfold SVM.SBPF.Memory.readU16
  show (SVM.SBPF.Memory.writeU16 mem addr val).read addr % 256 +
       (SVM.SBPF.Memory.writeU16 mem addr val).read (addr + 1) % 256 * 0x100 = val
  rw [SVM.SBPF.Memory.writeU16_read_at_0, SVM.SBPF.Memory.writeU16_read_at_1]
  omega

private theorem readByWidth_writeByWidth_same (mem : SVM.SBPF.Memory.Mem) (addr val : Nat)
    (w : SVM.SBPF.Width) (h : val < 2 ^ (w.bytes * 8)) :
    SVM.SBPF.Memory.readByWidth (SVM.SBPF.Memory.writeByWidth mem addr val w) addr w = val := by
  cases w with
  | byte  => exact SVM.SBPF.Memory.readU8_writeU8_same mem addr val h
  | half  => exact readU16_writeU16_same mem addr val h
  | word  => exact SVM.SBPF.Memory.readU32_writeU32_same mem addr val h
  | dword => exact SVM.SBPF.Memory.readU64_writeU64_same mem addr val h

private theorem containsWritable_implies_containsRange (rt : SVM.SBPF.Memory.RegionTable)
    (addr len : Nat) (h : rt.containsWritable addr len = true) :
    rt.containsRange addr len = true := by
  unfold SVM.SBPF.Memory.RegionTable.containsWritable at h
  unfold SVM.SBPF.Memory.RegionTable.containsRange
  rw [List.any_eq_true] at h ⊢
  rcases h with ⟨r, hr, hcond⟩
  refine ⟨r, hr, ?_⟩
  simp only [Bool.and_eq_true] at hcond ⊢
  exact ⟨hcond.1.1, hcond.2⟩

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  have inRange : s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true :=
    containsWritable_implies_containsRange s.regions _ _ writable
  simp only [step, writable, ↓reduceIte, sameAddr, inRange]
  rw [RegFile.get_set_self s.regs dst' _ notFp]
  exact readByWidth_writeByWidth_same s.mem (effectiveAddr (s.regs.get dst) off)
    (s.regs.get src % 2 ^ (w.bytes * 8)) w (Nat.mod_lt _ (by cases w <;> decide))
