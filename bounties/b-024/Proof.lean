import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  -- U16 same-address round trip: missing from Memory.lean (which only has U8/U32/U64),
  -- built the same way from the per-byte `writeU16_read_at_*` lemmas already there.
  have readU16_writeU16_same : ∀ (mem : Mem) (addr val : Nat), val < 2 ^ 16 →
      readU16 (writeU16 mem addr val) addr = val := by
    intro mem addr val h
    unfold readU16
    show (writeU16 mem addr val).read addr % 256 +
         (writeU16 mem addr val).read (addr + 1) % 256 * 0x100 = val
    rw [writeU16_read_at_0, writeU16_read_at_1]
    omega
  -- Width-generic same-address round trip, dispatching to the four per-width lemmas.
  have readByWidth_writeByWidth_same : ∀ (mem : Mem) (addr val : Nat) (w : Width),
      val < 2 ^ (w.bytes * 8) → readByWidth (writeByWidth mem addr val w) addr w = val := by
    intro mem addr val w h
    cases w with
    | byte  => exact readU8_writeU8_same mem addr val h
    | half  => exact readU16_writeU16_same mem addr val h
    | word  => exact readU32_writeU32_same mem addr val h
    | dword => exact readU64_writeU64_same mem addr val h
  -- A writable region is a (data) region, so it is also in range for a load.
  have containsWritable_imp_containsRange :
      ∀ (rt : Memory.RegionTable) (addr len : Nat), rt.containsWritable addr len = true →
        rt.containsRange addr len = true := by
    intro rt addr len h
    unfold RegionTable.containsWritable at h
    unfold RegionTable.containsRange
    rw [List.any_eq_true] at h ⊢
    obtain ⟨r, hr, hp⟩ := h
    refine ⟨r, hr, ?_⟩
    simp only [Bool.and_eq_true] at hp ⊢
    exact ⟨hp.1.1, hp.2⟩
  have hpow : (0 : Nat) < 2 ^ (w.bytes * 8) := Nat.pow_pos (by decide)
  have hval_lt : s.regs.get src % 2 ^ (w.bytes * 8) < 2 ^ (w.bytes * 8) := Nat.mod_lt _ hpow
  have hrange : s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true :=
    containsWritable_imp_containsRange s.regions _ _ writable
  -- The store step, resolved against `writable`, as one explicit record (so the
  -- later `simp [step]` on the load only ever unfolds one `step` call at a time).
  have hstore : step (.stx w dst off src) s =
      { s with mem := writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
                  (s.regs.get src % 2 ^ (w.bytes * 8)) w,
               pc := s.pc + 1 } := by
    simp only [step]
    rw [if_pos writable]
  rw [hstore]
  have hrange1 : s.regions.containsRange (effectiveAddr (s.regs.get src') off') w.bytes = true := by
    rw [sameAddr]; exact hrange
  simp only [step]
  rw [if_pos hrange1]
  rw [RegFile.get_set_self _ _ _ notFp, sameAddr]
  exact readByWidth_writeByWidth_same s.mem (effectiveAddr (s.regs.get dst) off)
    (s.regs.get src % 2 ^ (w.bytes * 8)) w hval_lt
