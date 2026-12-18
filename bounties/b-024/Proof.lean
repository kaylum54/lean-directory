import SVM.SBPF.Execute


open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  -- A writable data region is in particular a data region, so the load's
  -- `containsRange` check at the same address also passes.
  have hRange :
      s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true := by
    have key : ∀ l : List Memory.Region,
        l.any (fun r => r.isData && r.writable &&
          r.contains (effectiveAddr (s.regs.get dst) off) w.bytes) = true →
        l.any (fun r => r.isData &&
          r.contains (effectiveAddr (s.regs.get dst) off) w.bytes) = true := by
      intro l
      induction l with
      | nil => intro h; simp at h
      | cons r t ih =>
          intro h
          simp only [List.any_cons, Bool.or_eq_true] at h ⊢
          rcases h with h | h
          · left
            simp only [Bool.and_eq_true] at h ⊢
            exact ⟨h.1.1, h.2⟩
          · right
            exact ih h
    exact key _ writable
  -- The store passes its writable check, so it writes the truncated value.
  have hStore : step (.stx w dst off src) s =
      { s with
        mem := writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w,
        pc := s.pc + 1 } := by
    simp only [step, writable, if_true]
  -- The load then passes its range check at the same effective address
  -- (registers and regions are unchanged by the store) and reads that memory.
  have hLoad : step (.ldx w dst' src' off') (step (.stx w dst off src) s) =
      { s with
        mem := writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w,
        pc := s.pc + 1 + 1,
        regs := s.regs.set dst'
          (readByWidth
            (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
              (s.regs.get src % 2 ^ (w.bytes * 8)) w)
            (effectiveAddr (s.regs.get dst) off) w) } := by
    rw [hStore]
    simp only [step, sameAddr, hRange, if_true]
  rw [hLoad]
  show (s.regs.set dst'
      (readByWidth
        (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w)
        (effectiveAddr (s.regs.get dst) off) w)).get dst' =
    s.regs.get src % 2 ^ (w.bytes * 8)
  rw [RegFile.get_set_self _ _ _ notFp]
  -- Same-address round trip at each width; U16 has no repo lemma, so it is
  -- proved from the per-byte read lemmas.
  cases w with
  | byte =>
      exact Memory.readU8_writeU8_same _ _ _ (Nat.mod_lt _ (by decide))
  | half =>
      show readU16
          (writeU16 s.mem (effectiveAddr (s.regs.get dst) off)
            (s.regs.get src % 2 ^ (2 * 8)))
          (effectiveAddr (s.regs.get dst) off) =
        s.regs.get src % 2 ^ (2 * 8)
      unfold readU16
      show (writeU16 s.mem (effectiveAddr (s.regs.get dst) off)
              (s.regs.get src % 2 ^ (2 * 8))).read
            (effectiveAddr (s.regs.get dst) off) % 256 +
          (writeU16 s.mem (effectiveAddr (s.regs.get dst) off)
              (s.regs.get src % 2 ^ (2 * 8))).read
            (effectiveAddr (s.regs.get dst) off + 1) % 256 * 0x100 =
        s.regs.get src % 2 ^ (2 * 8)
      rw [Memory.writeU16_read_at_0, Memory.writeU16_read_at_1]
      have hV : s.regs.get src % 2 ^ (2 * 8) < 65536 :=
        Nat.mod_lt _ (by decide)
      omega
  | word =>
      exact Memory.readU32_writeU32_same _ _ _ (Nat.mod_lt _ (by decide))
  | dword =>
      exact Memory.readU64_writeU64_same _ _ _ (Nat.mod_lt _ (by decide))
