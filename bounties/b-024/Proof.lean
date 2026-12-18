import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory

namespace StoreLoad

theorem half (m : Mem) (a v : Nat) (h : v < 2 ^ 16) :
    readU16 (writeU16 m a v) a = v := by
  simp [readU16, writeU16]
  omega

theorem roundtrip (m : Mem) (a v : Nat) (w : Width) (h : v < 2 ^ (w.bytes * 8)) :
    readByWidth (writeByWidth m a v w) a w = v := by
  cases w with
  | byte => exact readU8_writeU8_same _ _ _ h
  | half => exact half _ _ _ h
  | word => exact readU32_writeU32_same _ _ _ h
  | dword => exact readU64_writeU64_same _ _ _ h

end StoreLoad

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  have readable : s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true := by
    simp only [RegionTable.containsWritable, List.any_eq_true, Bool.and_eq_true] at writable
    obtain ⟨r,mem,⟨data,_⟩,covers⟩ := writable
    simp only [RegionTable.containsRange, List.any_eq_true, Bool.and_eq_true]
    exact ⟨r,mem,data,covers⟩
  simp only [step, writable, sameAddr, readable, if_true, RegFile.get_set_self _ _ _ notFp]
  exact StoreLoad.roundtrip _ _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2)))
