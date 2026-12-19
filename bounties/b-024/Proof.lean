import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  have hstore : step (.stx w dst off src) s =
      { s with mem := writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
                        (s.regs.get src % 2 ^ (w.bytes * 8)) w, pc := s.pc + 1 } := by
    simp only [step, writable, if_true]
  rw [hstore]
  have hrange : s.regions.containsRange (effectiveAddr (s.regs.get src') off') w.bytes = true := by
    rw [sameAddr]
    have h := writable
    unfold RegionTable.containsWritable at h
    unfold RegionTable.containsRange
    rw [List.any_eq_true] at h ⊢
    obtain ⟨r, hr, hcond⟩ := h
    refine ⟨r, hr, ?_⟩
    have hc := hcond
    simp only [Bool.and_eq_true] at hc ⊢
    exact ⟨hc.1.1, hc.2⟩
  simp only [step, hrange, if_true]
  have hval : s.regs.get src % 2 ^ (w.bytes * 8) < 2 ^ (w.bytes * 8) :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  have hrt : ∀ (m : Mem) (a v : Nat), v < 2 ^ (w.bytes * 8) →
      readByWidth (writeByWidth m a v w) a w = v := by
    intro m a v hv
    cases w with
    | byte =>
      simp only [readByWidth, writeByWidth]
      exact readU8_writeU8_same m a v hv
    | half =>
      simp only [readByWidth, writeByWidth]
      unfold readU16
      show (writeU16 m a v).read a % 256 + (writeU16 m a v).read (a + 1) % 256 * 0x100 = v
      rw [writeU16_read_at_0, writeU16_read_at_1]
      have hv2 : v < 2 ^ 16 := by simpa [Width.bytes] using hv
      omega
    | word =>
      simp only [readByWidth, writeByWidth]
      exact readU32_writeU32_same m a v hv
    | dword =>
      simp only [readByWidth, writeByWidth]
      exact readU64_writeU64_same m a v hv
  rw [sameAddr, hrt s.mem _ _ hval]
  exact RegFile.get_set_self _ _ _ notFp
