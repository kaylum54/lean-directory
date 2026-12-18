import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  have hread : ∀ (mem : Mem) (addr val : Nat), val < 2 ^ (w.bytes * 8) →
      readByWidth (writeByWidth mem addr val w) addr w = val := by
    cases w <;> intro mem addr val hv <;>
      simp only [readByWidth, writeByWidth, Width.bytes] at hv ⊢
    · exact readU8_writeU8_same mem addr val hv
    · unfold readU16
      rw [writeU16_read_at_0, writeU16_read_at_1]
      omega
    · exact readU32_writeU32_same mem addr val hv
    · exact readU64_writeU64_same mem addr val hv
  have hrange : s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true := by
    unfold RegionTable.containsWritable at writable
    unfold RegionTable.containsRange
    rw [List.any_eq_true] at writable ⊢
    rcases writable with ⟨r, hr, hrr⟩
    refine ⟨r, hr, ?_⟩
    simp only [Bool.and_eq_true] at hrr ⊢
    exact ⟨hrr.1.1, hrr.2⟩
  have hstx : step (.stx w dst off src) s =
      { s with mem := (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w), pc := s.pc + 1 } := by
    dsimp only [step]
    simp only [writable, ↓reduceIte]
  rw [hstx]
  dsimp only [step]
  simp only [sameAddr, hrange, ↓reduceIte]
  rw [RegFile.get_set_self _ _ _ notFp]
  exact hread s.mem _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
