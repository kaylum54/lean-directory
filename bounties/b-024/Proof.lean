import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  have readable : s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true := by
    obtain ⟨r, hr, h⟩ := List.any_eq_true.mp writable
    exact List.any_eq_true.mpr ⟨r, hr, by
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1.1, h.2⟩⟩
  simp only [step, writable, sameAddr, readable, if_true, RegFile.get_set_self _ _ _ notFp]
  have fits : s.regs.get src % 2 ^ (w.bytes * 8) < 2 ^ (w.bytes * 8) :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  generalize s.regs.get src % 2 ^ (w.bytes * 8) = v at fits ⊢
  generalize effectiveAddr (s.regs.get dst) off = addr
  cases w with
  | byte => exact readU8_writeU8_same _ _ _ fits
  | half =>
    change (writeU16 s.mem addr v).read addr % 256 +
      (writeU16 s.mem addr v).read (addr + 1) % 256 * 256 = v
    change v < 65536 at fits
    rw [writeU16_read_at_0, writeU16_read_at_1]
    omega
  | word => exact readU32_writeU32_same _ _ _ fits
  | dword => exact readU64_writeU64_same _ _ _ fits
