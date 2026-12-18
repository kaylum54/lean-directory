import SVM.SBPF.Execute

-- A range covered by a writable data region is a covered data range.
open SVM.SBPF SVM.SBPF.Memory in
private theorem containsWritable_imp_containsRange (rt : RegionTable) (addr len : Nat)
    (h : rt.containsWritable addr len = true) :
    rt.containsRange addr len = true := by
  unfold RegionTable.containsWritable RegionTable.containsRange at *
  rw [List.any_eq_true] at h ⊢
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, ?_⟩
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h.1.1, h.2⟩

-- Reading back at the same address after a write returns the value truncated to the width.
open SVM.SBPF SVM.SBPF.Memory in
private theorem readByWidth_writeByWidth_same (mem : Mem) (addr val : Nat) (w : Width) :
    readByWidth (writeByWidth mem addr val w) addr w = val % 2 ^ (w.bytes * 8) := by
  cases w with
  | byte =>
    unfold readByWidth writeByWidth readU8 Width.bytes
    show (writeU8 mem addr val).read addr % 256 = val % 2 ^ (1 * 8)
    rw [writeU8_read_at]
    omega
  | half =>
    unfold readByWidth writeByWidth readU16 Width.bytes
    show (writeU16 mem addr val).read addr % 256 +
         (writeU16 mem addr val).read (addr + 1) % 256 * 0x100 = val % 2 ^ (2 * 8)
    rw [writeU16_read_at_0, writeU16_read_at_1]
    omega
  | word =>
    unfold readByWidth writeByWidth readU32 Width.bytes
    show (writeU32 mem addr val).read addr % 256 +
         (writeU32 mem addr val).read (addr + 1) % 256 * 0x100 +
         (writeU32 mem addr val).read (addr + 2) % 256 * 0x10000 +
         (writeU32 mem addr val).read (addr + 3) % 256 * 0x1000000 =
           val % 2 ^ (4 * 8)
    rw [writeU32_read_at_0, writeU32_read_at_1, writeU32_read_at_2, writeU32_read_at_3]
    omega
  | dword =>
    unfold readByWidth writeByWidth readU64 Width.bytes
    show (writeU64 mem addr val).read addr % 256 +
         (writeU64 mem addr val).read (addr + 1) % 256 * 0x100 +
         (writeU64 mem addr val).read (addr + 2) % 256 * 0x10000 +
         (writeU64 mem addr val).read (addr + 3) % 256 * 0x1000000 +
         (writeU64 mem addr val).read (addr + 4) % 256 * 0x100000000 +
         (writeU64 mem addr val).read (addr + 5) % 256 * 0x10000000000 +
         (writeU64 mem addr val).read (addr + 6) % 256 * 0x1000000000000 +
         (writeU64 mem addr val).read (addr + 7) % 256 * 0x100000000000000 =
           val % 2 ^ (8 * 8)
    rw [writeU64_read_at_0, writeU64_read_at_1, writeU64_read_at_2, writeU64_read_at_3,
        writeU64_read_at_4, writeU64_read_at_5, writeU64_read_at_6, writeU64_read_at_7]
    omega

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  have hrng : s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true :=
    containsWritable_imp_containsRange s.regions _ _ writable
  have hs1raw : step (.stx w dst off src) s = { s with
      mem := writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
               (s.regs.get src % 2 ^ (w.bytes * 8)) w,
      pc := s.pc + 1 } := by
    unfold step
    dsimp only
    rw [if_pos writable]
  let s1 : State := step (.stx w dst off src) s
  have hs1 : s1 = { s with
      mem := writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
               (s.regs.get src % 2 ^ (w.bytes * 8)) w,
      pc := s.pc + 1 } := hs1raw
  have hregs1 : s1.regs = s.regs := by rw [hs1]
  have hregions1 : s1.regions = s.regions := by rw [hs1]
  have hmem1 : s1.mem = writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
      (s.regs.get src % 2 ^ (w.bytes * 8)) w := by rw [hs1]
  have haddr : effectiveAddr (s1.regs.get src') off' =
      effectiveAddr (s.regs.get dst) off := by
    rw [hregs1]; exact sameAddr
  have hrng1 : s1.regions.containsRange (effectiveAddr (s1.regs.get src') off') w.bytes = true := by
    rw [haddr, hregions1]; exact hrng
  have hldx : step (.ldx w dst' src' off') s1 =
      { s1 with regs := s1.regs.set dst' (readByWidth s1.mem (effectiveAddr (s1.regs.get src') off') w), pc := s1.pc + 1 } := by
    unfold step
    dsimp only
    rw [if_pos hrng1]
  rw [hldx]
  show (s1.regs.set dst' (readByWidth s1.mem (effectiveAddr (s1.regs.get src') off') w)).get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8)
  rw [RegFile.get_set_self s1.regs dst' _ notFp, haddr, hmem1,
      readByWidth_writeByWidth_same, Nat.mod_mod]
