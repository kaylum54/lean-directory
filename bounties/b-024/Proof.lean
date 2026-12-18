import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  let addr := effectiveAddr (s.regs.get dst) off
  let value := s.regs.get src % 2 ^ (w.bytes * 8)
  have readable : s.regions.containsRange addr w.bytes = true := by
    simp only [RegionTable.containsWritable, List.any_eq_true, Bool.and_eq_true] at writable
    obtain ⟨region, member, ⟨data, _⟩, contains⟩ := writable
    unfold RegionTable.containsRange
    apply List.any_eq_true.mpr
    refine ⟨region, member, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨data, contains⟩
  have valueLt : value < 2 ^ (w.bytes * 8) := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have roundtrip : readByWidth (writeByWidth s.mem addr value w) addr w = value := by
    cases w with
    | byte => exact readU8_writeU8_same _ _ _ valueLt
    | half =>
      change readU16 (writeU16 s.mem addr value) addr = value
      change value < 65536 at valueLt
      change (writeU16 s.mem addr value).read addr % 256 +
        (writeU16 s.mem addr value).read (addr + 1) % 256 * 256 = value
      rw [writeU16_read_at_0, writeU16_read_at_1]
      omega
    | word => exact readU32_writeU32_same _ _ _ valueLt
    | dword => exact readU64_writeU64_same _ _ _ valueLt
  have stored : step (.stx w dst off src) s =
      { s with mem := writeByWidth s.mem addr value w, pc := s.pc + 1 } := by
    unfold step
    dsimp only
    rw [if_pos writable]
  rw [stored]
  have readable' : s.regions.containsRange (effectiveAddr (s.regs.get src') off') w.bytes = true :=
    by rw [sameAddr]; exact readable
  have loaded :
      step (.ldx w dst' src' off') { s with mem := writeByWidth s.mem addr value w, pc := s.pc + 1 } =
        { s with
          regs := s.regs.set dst' (readByWidth (writeByWidth s.mem addr value w) addr w)
          mem := writeByWidth s.mem addr value w
          pc := s.pc + 1 + 1 } := by
    unfold step
    dsimp only
    rw [if_pos readable', sameAddr]
  rw [loaded]
  exact (RegFile.get_set_self _ _ _ notFp).trans roundtrip
