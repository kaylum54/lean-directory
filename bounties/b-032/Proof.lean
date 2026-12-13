import OrcaWhirlpoolMath

/-! Correctness of the Whirlpool price-to-tick conversion on its protocol domain. -/

open Aeneas Aeneas.Std Result ControlFlow orca_whirlpool_math
open orca_whirlpool_math.math
open orca_whirlpool_math.math.u256_math
open orca_whirlpool_math.math.tick_math

namespace B032

private def words (a b c d : Std.U64) : U256Muldiv :=
  ⟨Array.make 4#usize [a, b, c, d]⟩

private theorem loopMore (f : α → Result (ControlFlow α β)) (x y : α)
    (h : f x = ok (.cont y)) : loop f x = loop f y := by
  rw [loop.eq_1, h, bind_ok]

private theorem loopDone (f : α → Result (ControlFlow α β)) (x : α) (y : β)
    (h : f x = ok (.done y)) : loop f x = ok y := by
  rw [loop.eq_1, h, bind_ok]

private abbrev range (s e : Usize) : core.ops.range.Range Usize := ⟨s, e⟩
private abbrev next := core.iter.range.IteratorRange.next core.iter.range.StepUsize

private theorem nextLt (s e t : Usize) (h : s.val < e.val) (ht : s.val + 1 = t.val) :
    next (range s e) = ok (some s, range t e) := by
  have hmax : s.val + (1#usize).val ≤ UScalar.max .Usize := by
    have := e.hBounds
    rw [UScalar.max_USize_eq, Usize.max, Usize.numBits]
    change s.val + 1 ≤ _
    omega
  have ltEq : core.cmp.PartialOrdUsize.lt s e = ok true := by
    change ok (decide (s.val < e.val)) = _
    simp [h]
  simp only [next, core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, range, ltEq, bind_ok, ↓reduceIte,
    core.iter.range.UScalarStep.forward_checked, show core.clone.CloneUsize.clone s = ok s from rfl, hmax, ↓reduceDIte]
  have eqt : ∀ h, (UScalar.ofNatCore (s.val + (1#usize).val) h : Usize) = t :=
    fun _ => UScalar.eq_of_val_eq ht
  rw [eqt]

private theorem next0 : next (range 0#usize 3#usize) = ok (some 0#usize, range 1#usize 3#usize) :=
  nextLt _ _ _ (by decide) rfl
private theorem next1 : next (range 1#usize 3#usize) = ok (some 1#usize, range 2#usize 3#usize) :=
  nextLt _ _ _ (by decide) rfl
private theorem next2 : next (range 2#usize 3#usize) = ok (some 2#usize, range 3#usize 3#usize) :=
  nextLt _ _ _ (by decide) rfl
private theorem next3 : next (range 3#usize 3#usize) = ok (none, range 3#usize 3#usize) := by
  simp only [next, core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, range,
    show core.cmp.PartialOrdUsize.lt 3#usize 3#usize = ok false from rfl, bind_ok]
  rfl

private theorem copyWords (a b c d : Std.U64) :
    (words a b c d).copy = ok (words a b c d) := by
  simp only [Array.to_slice_mut, U256Muldiv.copy, lift, bind_ok, core.slice.Slice.copy_from_slice, uncurry,
    show (Array.repeat 4#usize 0#u64).to_slice.len =
      (words a b c d).items.to_slice.len from rfl, ↓reduceIte]
  rfl

private theorem incIndex (i j : Usize) (h : i.val + 1 = j.val) :
    i + 1#usize = ok j := by
  have h' := j.hBounds
  change UScalar.tryMk .Usize (i.val + 1) = _
  rw [h]
  simp only [UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, h', decide_true,
    ↓reduceDIte, Result.ofOption]
  rfl

private theorem three : NUM_WORDS - 1#usize = ok 3#usize := by
  unfold NUM_WORDS
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  change 3 % 2^UScalarTy.Usize.numBits = 3
  have h := (3#usize).hBounds
  change 3 < 2^UScalarTy.Usize.numBits at h
  exact Nat.mod_eq_of_lt h

private theorem index0 (a b c d : Std.U64) :
    Array.index_usize (words a b c d).items 0#usize = ok a := rfl
private theorem update0 (a b c d x : Std.U64) :
    Array.update (words a b c d).items 0#usize x = ok (words x b c d).items := rfl
private theorem index1 (a b c d : Std.U64) :
    Array.index_usize (words a b c d).items 1#usize = ok b := rfl
private theorem update1 (a b c d x : Std.U64) :
    Array.update (words a b c d).items 1#usize x = ok (words a x c d).items := rfl
private theorem index2 (a b c d : Std.U64) :
    Array.index_usize (words a b c d).items 2#usize = ok c := rfl
private theorem update2 (a b c d x : Std.U64) :
    Array.update (words a b c d).items 2#usize x = ok (words a b x d).items := rfl
private theorem index3 (a b c d : Std.U64) :
    Array.index_usize (words a b c d).items 3#usize = ok d := rfl
private theorem update3 (a b c d x : Std.U64) :
    Array.update (words a b c d).items 3#usize x = ok (words a b c x).items := rfl
private theorem inc0 : 0#usize + 1#usize = ok 1#usize := incIndex _ _ rfl
private theorem inc1 : 1#usize + 1#usize = ok 2#usize := incIndex _ _ rfl
private theorem inc2 : 2#usize + 1#usize = ok 3#usize := incIndex _ _ rfl

private theorem newZero : U256Muldiv.new 0#u128 0#u128 = ok (words 0#u64 0#u64 0#u64 0#u64) := by
  simp only [U256Muldiv.new, U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo,
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi, U64_MAX, lift, bind_ok,
    show (0#u128 >>> U64_RESOLUTION) = ok 0#u128 from by unfold U64_RESOLUTION; rfl]
  rfl

private def right32 (a : Std.U64) : Std.U64 := ⟨a.bv >>> 32⟩
private def left32 (a : Std.U64) : Std.U64 := ⟨a.bv <<< 32⟩
private def mix (a b : Std.U64) : Std.U64 := right32 a ||| left32 b

private theorem shr32 (a : Std.U64) : a >>> 32#u32 = ok (right32 a) := rfl
private theorem shl32 (a : Std.U64) : a <<< 32#u32 = ok (left32 a) := rfl
private theorem sub32 : U64_RESOLUTION - 32#u32 = ok 32#u32 := by unfold U64_RESOLUTION; rfl

private theorem wordShift (a b c d : Std.U64) :
    (words a b c d).shift_word_right = ok (words b c d 0#u64) := by
  simp only [U256Muldiv.shift_word_right, newZero, three, bind_ok, U256Muldiv.shift_word_right_loop]
  refine (loopMore _ _ (range 1#usize 3#usize, words b 0#u64 0#u64 0#u64) ?_).trans ?_
  · simp only [U256Muldiv.shift_word_right_loop.body, uncurry, next0, inc0, index1, update0, bind_ok]

  refine (loopMore _ _ (range 2#usize 3#usize, words b c 0#u64 0#u64) ?_).trans ?_
  · simp only [U256Muldiv.shift_word_right_loop.body, uncurry, next1, inc1, index2, update1, bind_ok]

  refine (loopMore _ _ (range 3#usize 3#usize, words b c d 0#u64) ?_).trans ?_
  · simp only [U256Muldiv.shift_word_right_loop.body, uncurry, next2, inc2, index3, update2, bind_ok]

  apply loopDone
  simp only [U256Muldiv.shift_word_right_loop.body, uncurry, next3, bind_ok]

private theorem bitShift (a b c d : Std.U64) :
    U256Muldiv.shift_right_loop1 (range 0#usize 3#usize) 32#u32 (words a b c d) = ok (words (mix a b) (mix b c) (mix c d) d) := by
  unfold U256Muldiv.shift_right_loop1
  refine (loopMore _ _ (range 1#usize 3#usize, words (mix a b) b c d) ?_).trans ?_
  · simp only [U256Muldiv.shift_right_loop1.body, uncurry, next0, inc0, index0, index1, shr32, shl32, sub32, lift, update0, bind_ok]
    rfl
  refine (loopMore _ _ (range 2#usize 3#usize, words (mix a b) (mix b c) c d) ?_).trans ?_
  · simp only [U256Muldiv.shift_right_loop1.body, uncurry, next1, inc1, index1, index2, shr32, shl32, sub32, lift, update1, bind_ok]
    rfl
  refine (loopMore _ _ (range 3#usize 3#usize, words (mix a b) (mix b c) (mix c d) d) ?_).trans ?_
  · simp only [U256Muldiv.shift_right_loop1.body, uncurry, next2, inc2, index2, index3, shr32, shl32, sub32, lift, update2, bind_ok]
    rfl
  apply loopDone
  simp only [U256Muldiv.shift_right_loop1.body, uncurry, next3, bind_ok]


private theorem shift96 (a b c d : Std.U64) :
    (words a b c d).shift_right 96#u32 =
      ok (words (mix b c) (mix c d) (right32 d) 0#u64) := by
  have block : U256Muldiv.shift_right_loop0 96#u32 (words a b c d) =
      ok (32#u32, words b c d 0#u64) := by
    unfold U256Muldiv.shift_right_loop0
    refine (loopMore _ _ (32#u32, words b c d 0#u64) ?_).trans ?_
    · simp only [U256Muldiv.shift_right_loop0.body, wordShift,
        show 96#u32 ≥ U64_RESOLUTION by unfold U64_RESOLUTION; decide,
        show 96#u32 - U64_RESOLUTION = ok 32#u32 by unfold U64_RESOLUTION; rfl,
        ↓reduceIte, bind_ok]
    · apply loopDone
      simp only [U256Muldiv.shift_right_loop0.body, show ¬32#u32 ≥ U64_RESOLUTION by unfold U64_RESOLUTION; decide, ↓reduceIte]
  have four : UScalar.cast .U32 NUM_WORDS = 4#u32 := by
    apply UScalar.eq_of_val_eq
    unfold NUM_WORDS
    change ((4#usize).bv.setWidth 32).toNat = 4
    rw [BitVec.toNat_setWidth]
    rfl
  have mz : mix d 0#u64 = right32 d := by
    apply UScalar.eq_of_val_eq
    change (d.bv >>> 32).toNat ||| 0 = _
    rw [Nat.or_zero]
    rfl
  simp only [U256Muldiv.shift_right, lift, four,
    show U64_RESOLUTION * 4#u32 = ok 256#u32 by unfold U64_RESOLUTION; rfl,
    show ¬96#u32 ≥ 256#u32 by decide, copyWords, block, uncurry,
    show (32#u32) ≠ 0#u32 by decide, three, bitShift, index3, shr32, update3,
    ↓reduceIte, bind_ok]
  rw [mz]
  rfl

private abbrev revRange (e : Usize) : core.iter.adapters.rev.Rev (core.ops.range.Range Usize) :=
  ⟨range 0#usize e⟩
private abbrev prev := core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize)

private theorem prev0 : prev (revRange 0#usize) = ok (none, revRange 0#usize) := by
  simp only [prev, revRange, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.StepUsize, core.iter.range.UScalarStep, range,
    show core.cmp.PartialOrdUsize.lt 0#usize 0#usize = ok false from rfl,
    core.iter.range.UScalarStep.backward_checked, bind_ok, uncurry, Bool.false_eq_true, ↓reduceIte]

private theorem prev1 : prev (revRange 1#usize) = ok (some 0#usize, revRange 0#usize) := by
  simp only [prev, revRange, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.StepUsize, core.iter.range.UScalarStep, range,
    show core.cmp.PartialOrdUsize.lt 0#usize 1#usize = ok true from rfl,
    core.iter.range.UScalarStep.backward_checked, bind_ok, uncurry, ↓reduceIte,
    show (1#usize).val ≤ (1#usize).val by decide, ↓reduceDIte]
  rfl
private theorem prev2 : prev (revRange 2#usize) = ok (some 1#usize, revRange 1#usize) := by
  simp only [prev, revRange, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.StepUsize, core.iter.range.UScalarStep, range,
    show core.cmp.PartialOrdUsize.lt 0#usize 2#usize = ok true from rfl,
    core.iter.range.UScalarStep.backward_checked, bind_ok, uncurry, ↓reduceIte,
    show (1#usize).val ≤ (2#usize).val by decide, ↓reduceDIte]
  rfl
private theorem prev3 : prev (revRange 3#usize) = ok (some 2#usize, revRange 2#usize) := by
  simp only [prev, revRange, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.StepUsize, core.iter.range.UScalarStep, range,
    show core.cmp.PartialOrdUsize.lt 0#usize 3#usize = ok true from rfl,
    core.iter.range.UScalarStep.backward_checked, bind_ok, uncurry, ↓reduceIte,
    show (1#usize).val ≤ (3#usize).val by decide, ↓reduceDIte]
  rfl
private theorem prev4 : prev (revRange 4#usize) = ok (some 3#usize, revRange 3#usize) := by
  simp only [prev, revRange, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.StepUsize, core.iter.range.UScalarStep, range,
    show core.cmp.PartialOrdUsize.lt 0#usize 4#usize = ok true from rfl,
    core.iter.range.UScalarStep.backward_checked, bind_ok, uncurry, ↓reduceIte,
    show (1#usize).val ≤ (4#usize).val by decide, ↓reduceDIte]
  rfl

private theorem countLow (a b : Std.U64) :
    (words a b 0#u64 0#u64).num_words =
      ok (if b != 0#u64 then 2#usize else if a != 0#u64 then 1#usize else 0#usize) := by
  have start : ((words a b 0#u64 0#u64).items.to_slice.len) = 4#usize := by
    apply UScalar.eq_of_val_eq
    rfl
  simp only [U256Muldiv.num_words, lift, bind_ok, start,
    core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, U256Muldiv.num_words_loop]
  refine (loopMore _ _ (revRange 3#usize) ?_).trans ?_
  · simp only [U256Muldiv.num_words_loop.body, prev4, uncurry, bind_ok, index3,
      show (0#u64 != 0#u64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  refine (loopMore _ _ (revRange 2#usize) ?_).trans ?_
  · simp only [U256Muldiv.num_words_loop.body, prev3, uncurry, bind_ok, index2,
      show (0#u64 != 0#u64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  by_cases hb : (b != 0#u64) = true
  · simp only [hb, ↓reduceIte]
    apply loopDone
    simp only [U256Muldiv.num_words_loop.body, prev2, uncurry, bind_ok, index1,
      hb, ↓reduceIte, inc1]
  · refine (loopMore _ _ (revRange 1#usize) ?_).trans ?_
    · simp only [U256Muldiv.num_words_loop.body, prev2, uncurry, bind_ok, index1, hb, Bool.false_eq_true, ↓reduceIte]
    by_cases ha : (a != 0#u64) = true
    · simp only [hb, ha, Bool.false_eq_true, ↓reduceIte]
      apply loopDone
      simp only [U256Muldiv.num_words_loop.body, prev1, uncurry, bind_ok, index0,
        ha, ↓reduceIte, inc0]
    · refine (loopMore _ _ (revRange 0#usize) ?_).trans ?_
      · simp only [U256Muldiv.num_words_loop.body, prev1, uncurry, bind_ok, index0, ha, Bool.false_eq_true, ↓reduceIte]
      simp only [hb, ha, Bool.false_eq_true, ↓reduceIte]
      apply loopDone
      simp only [U256Muldiv.num_words_loop.body, prev0, uncurry, bind_ok]

private def joinWords (hi lo : Std.U64) : Std.U128 :=
  ⟨((hi.bv.zeroExtend 128) <<< 64) ||| (lo.bv.zeroExtend 128)⟩

private theorem downcast (a b : Std.U64) :
    (words a b 0#u64 0#u64).try_into_u128 = ok (.Ok (joinWords b a)) := by
  have h : ¬ (if b != 0#u64 then 2#usize else if a != 0#u64 then 1#usize else 0#usize) > 2#usize := by
    split
    · decide
    · split <;> decide
  simp only [U256Muldiv.try_into_u128, countLow, bind_ok, h, ↓reduceIte,
    index1, index0, lift, show ∀ x : Std.U128, x <<< U64_RESOLUTION =
      ok (UScalar.mk (ty := .U128) (x.bv <<< 64)) from fun x => by unfold U64_RESOLUTION; rfl]
  rfl

private def u (n : Nat) : Std.U128 := ⟨BitVec.ofNat 128 n⟩
private def w (n : Nat) : Std.U64 := ⟨BitVec.ofNat 64 n⟩

private theorem uval (n : Nat) : (u n).val = n % ((18446744073709551616 : Nat)*(18446744073709551616 : Nat)) := rfl
private theorem wval (n : Nat) : (w n).val = n % (18446744073709551616 : Nat) := rfl

private theorem joinVal (a b : Std.U64) : (joinWords a b).val = a.val * (18446744073709551616 : Nat) + b.val := by
  have ha := U64.le_max a
  have hb := U64.le_max b
  change (((a.bv.setWidth 128) <<< 64) ||| b.bv.setWidth 128).toNat = _
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 128)]
  change ((a.val <<< 64) % ((18446744073709551616 : Nat)*(18446744073709551616 : Nat)) ||| b.val) = _
  have hs : a.val <<< 64 < (18446744073709551616 : Nat)*(18446744073709551616 : Nat) := by rw [Nat.shiftLeft_eq]; omega
  rw [Nat.mod_eq_of_lt hs, ← Nat.shiftLeft_add_eq_or_of_lt (i := 64) (by omega : b.val < 2^64),
    Nat.shiftLeft_eq]

private theorem mixVal (a b : Std.U64) :
    (mix a b).val = a.val / (4294967296 : Nat) + (b.val % (4294967296 : Nat)) * (4294967296 : Nat) := by
  have ha := U64.le_max a
  change ((a.bv >>> 32) ||| (b.bv <<< 32)).toNat = _
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  change a.val / (4294967296 : Nat) ||| b.val * (4294967296 : Nat) % (18446744073709551616 : Nat) = _
  have eq : b.val * (4294967296 : Nat) % (18446744073709551616 : Nat) = (b.val % (4294967296 : Nat)) <<< 32 := by
    rw [Nat.shiftLeft_eq]
    change b.val * (4294967296 : Nat) % ((4294967296 : Nat) * (4294967296 : Nat)) = b.val % (4294967296 : Nat) * (4294967296 : Nat)
    rw [Nat.mul_mod_mul_right]
  rw [eq, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (i := 32) (by omega : a.val / (4294967296 : Nat) < 2^32),
    Nat.shiftLeft_eq, Nat.add_comm]

private theorem uEq (x : Std.U128) : u x.val = x := by
  apply UScalar.eq_of_val_eq
  exact Nat.mod_eq_of_lt x.hBounds

private theorem wEq (x : Std.U64) : w x.val = x := by
  apply UScalar.eq_of_val_eq
  exact Nat.mod_eq_of_lt x.hBounds

open orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi

private theorem low128 (x : Std.U128) : lo_u128 x = ok (u (x.val % (18446744073709551616 : Nat))) := by
  simp only [lo_u128, U64_MAX, bind_ok]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  change (x.bv &&& _).toNat = _
  rw [BitVec.toNat_and]
  change x.val &&& (2^64 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, uval, Nat.mod_eq_of_lt (by omega : x.val % (18446744073709551616 : Nat) < (18446744073709551616 : Nat)*(18446744073709551616 : Nat))]

private theorem high128 (x : Std.U128) : hi_u128 x = ok (u (x.val / (18446744073709551616 : Nat))) := by
  unfold hi_u128 U64_RESOLUTION
  change ok (UScalar.mk (ty := .U128) (x.bv >>> 64)) = _
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  change (x.bv >>> 64).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, uval]
  change x.val / (18446744073709551616 : Nat) = _
  have := U128.le_max x
  omega

private theorem lowWord (x : Std.U128) : lo x = ok (w x.val) := by
  simp only [lo, U64_MAX, bind_ok, lift]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  change ((x.bv &&& _).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_and]
  change (x.val &&& (2^64 - 1)) % (18446744073709551616 : Nat) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, wval]
  omega

private theorem highWord (x : Std.U128) : hi x = ok (w (x.val / (18446744073709551616 : Nat))) := by
  unfold hi U64_RESOLUTION
  change Aeneas.Std.bind (ok (UScalar.mk (ty := .U128) (x.bv >>> 64))) _ = _
  rw [bind_ok]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  change ((x.bv >>> 64).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

private theorem hilo (x y : Std.U64) : hi_lo x y = ok (joinWords x y) := by
  simp only [hi_lo, lift, bind_ok, show ∀ z : Std.U128, z <<< U64_RESOLUTION =
    ok (UScalar.mk (ty := .U128) (z.bv <<< 64)) from fun z => by unfold U64_RESOLUTION; rfl]
  rfl

private theorem newJoined (h : Std.U128) (a b : Std.U64) :
    U256Muldiv.new h (joinWords b a) = ok (words a b (w h.val) (w (h.val / (18446744073709551616 : Nat)))) := by
  have ha := U64.le_max a
  have h1 : w (b.val * (18446744073709551616 : Nat) + a.val) = a := by
    apply UScalar.eq_of_val_eq
    rw [wval]
    omega
  have h2 : w ((b.val * (18446744073709551616 : Nat) + a.val) / (18446744073709551616 : Nat)) = b := by
    rw [show (b.val * (18446744073709551616 : Nat) + a.val) / (18446744073709551616 : Nat) = b.val by omega, wEq]
  simp only [U256Muldiv.new, highWord, lowWord, joinVal, h1, h2, bind_ok]
  rfl

private theorem mulFits (x y : Nat) (hx : x < (18446744073709551616 : Nat)*(18446744073709551616 : Nat)) (hy : y < (18446744073709551616 : Nat)*(18446744073709551616 : Nat))
    (hp : x*y < (18446744073709551616 : Nat)*(18446744073709551616 : Nat)) : (u x) * (u y) = ok (u (x*y)) := by
  change UScalar.tryMk .U128 ((u x).val * (u y).val) = _
  simp only [uval, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, UScalar.tryMk,
    UScalar.tryMkOpt, UScalar.check_bounds, show 2^UScalarTy.U128.numBits = (18446744073709551616 : Nat)*(18446744073709551616 : Nat) from rfl,
    hp, decide_true, ↓reduceDIte, Result.ofOption]
  apply congrArg ok
  exact UScalar.eq_of_val_eq (Nat.mod_eq_of_lt hp).symm

private theorem addFits (x y : Nat) (hx : x < (18446744073709551616 : Nat)*(18446744073709551616 : Nat)) (hy : y < (18446744073709551616 : Nat)*(18446744073709551616 : Nat))
    (hs : x+y < (18446744073709551616 : Nat)*(18446744073709551616 : Nat)) : (u x) + (u y) = ok (u (x+y)) := by
  change UScalar.tryMk .U128 ((u x).val + (u y).val) = _
  simp only [uval, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, UScalar.tryMk,
    UScalar.tryMkOpt, UScalar.check_bounds, show 2^UScalarTy.U128.numBits = (18446744073709551616 : Nat)*(18446744073709551616 : Nat) from rfl,
    hs, decide_true, ↓reduceDIte, Result.ofOption]
  apply congrArg ok
  exact UScalar.eq_of_val_eq (Nat.mod_eq_of_lt hs).symm

/-- The four output limbs reconstruct the full product, including both middle carries. -/
private theorem fullProduct (x y : Std.U128) :
    ∃ a b c d : Std.U64, mul_u256 x y = ok (words a b c d) ∧
      x.val*y.val = a.val + (18446744073709551616 : Nat)*(b.val + (18446744073709551616 : Nat)*(c.val + (18446744073709551616 : Nat)*d.val)) := by
  let xl := x.val % (18446744073709551616 : Nat)
  let xh := x.val / (18446744073709551616 : Nat)
  let yl := y.val % (18446744073709551616 : Nat)
  let yh := y.val / (18446744073709551616 : Nat)
  have xb := U128.le_max x
  have yb := U128.le_max y
  have hxl : xl ≤ (18446744073709551616 : Nat)-1 := by dsimp [xl]; omega
  have hxh : xh ≤ (18446744073709551616 : Nat)-1 := by dsimp [xh]; omega
  have hyl : yl ≤ (18446744073709551616 : Nat)-1 := by dsimp [yl]; omega
  have hyh : yh ≤ (18446744073709551616 : Nat)-1 := by dsimp [yh]; omega
  let ll := xl*yl
  let lh := xl*yh
  let hl := xh*yl
  let hh := xh*yh
  have bll : ll ≤ ((18446744073709551616 : Nat)-1)*((18446744073709551616 : Nat)-1) := Nat.mul_le_mul hxl hyl
  have blh : lh ≤ ((18446744073709551616 : Nat)-1)*((18446744073709551616 : Nat)-1) := Nat.mul_le_mul hxl hyh
  have bhl : hl ≤ ((18446744073709551616 : Nat)-1)*((18446744073709551616 : Nat)-1) := Nat.mul_le_mul hxh hyl
  have bhh : hh ≤ ((18446744073709551616 : Nat)-1)*((18446744073709551616 : Nat)-1) := Nat.mul_le_mul hxh hyh
  let mid := ll/(18446744073709551616 : Nat) + lh%(18446744073709551616 : Nat) + hl%(18446744073709551616 : Nat)
  let top := hh + mid/(18446744073709551616 : Nat) + lh/(18446744073709551616 : Nat) + hl/(18446744073709551616 : Nat)
  have bm : mid < 3*(18446744073709551616 : Nat) := by dsimp [mid]; omega
  have bt : top < (18446744073709551616 : Nat)*(18446744073709551616 : Nat) := by dsimp [top]; omega
  have mll : u xl * u yl = ok (u ll) := mulFits _ _ (by omega) (by omega) (by omega)
  have mlh : u xl * u yh = ok (u lh) := mulFits _ _ (by omega) (by omega) (by omega)
  have mhl : u xh * u yl = ok (u hl) := mulFits _ _ (by omega) (by omega) (by omega)
  have mhh : u xh * u yh = ok (u hh) := mulFits _ _ (by omega) (by omega) (by omega)
  have a1 := addFits (ll/(18446744073709551616 : Nat)) (lh%(18446744073709551616 : Nat)) (by omega) (by omega) (by omega)
  have a2 := addFits (ll/(18446744073709551616 : Nat) + lh%(18446744073709551616 : Nat)) (hl%(18446744073709551616 : Nat)) (by omega) (by omega) (by omega)
  have a3 := addFits hh (mid/(18446744073709551616 : Nat)) (by omega) (by omega) (by omega)
  have a4 := addFits (hh + mid/(18446744073709551616 : Nat)) (lh/(18446744073709551616 : Nat)) (by omega) (by omega) (by omega)
  have a5 := addFits (hh + mid/(18446744073709551616 : Nat) + lh/(18446744073709551616 : Nat)) (hl/(18446744073709551616 : Nat)) (by omega) (by omega) (by omega)
  have uv (n : Nat) (hn : n < (18446744073709551616 : Nat)*(18446744073709551616 : Nat)) : (u n).val = n := Nat.mod_eq_of_lt hn
  refine ⟨w ll, w mid, w top, w (top/(18446744073709551616 : Nat)), ?_, ?_⟩
  · simp only [mul_u256, low128, high128, bind_ok, lowWord, hilo, newJoined]
    rw [mll, bind_ok, mlh, bind_ok, mhl, bind_ok, uv ll (by omega), uv lh (by omega),
      a1, bind_ok, uv hl (by omega), a2, bind_ok, mhh, bind_ok, uv mid (by omega),
      a3, bind_ok, a4, bind_ok, a5, bind_ok, uv top bt]
  · have hx : x.val = xl + (18446744073709551616 : Nat)*xh := by dsimp [xl, xh]; omega
    have hy : y.val = yl + (18446744073709551616 : Nat)*yh := by dsimp [yl, yh]; omega
    have product : x.val*y.val = ll + (18446744073709551616 : Nat)*(lh + hl) + (18446744073709551616 : Nat)*(18446744073709551616 : Nat)*hh := by
      rw [hx, hy]
      dsimp only [ll, lh, hl, hh]
      ring
    rw [product]
    simp only [wval]
    dsimp only [top, mid] at bt ⊢
    omega

private theorem scaledProduct (x y : Std.U128) (h : x.val*y.val / 2^96 < (18446744073709551616 : Nat)*(18446744073709551616 : Nat)) :
    mul_shift_96 x y = ok (u (x.val*y.val / 2^96)) := by
  obtain ⟨a,b,c,d,hm,hv⟩ := fullProduct x y
  have ha := U64.le_max a
  have hb := U64.le_max b
  have hc := U64.le_max c
  have hd := U64.le_max d
  have hsmall : d.val < (4294967296 : Nat) := by omega
  have zero : right32 d = 0#u64 := by
    apply UScalar.eq_of_val_eq
    change (d.bv >>> 32).toNat = 0
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hsmall
  simp only [mul_shift_96, hm, shift96, bind_ok, zero, downcast, core.result.Result.unwrap]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  rw [joinVal, mixVal, mixVal, uval, Nat.mod_eq_of_lt h]
  omega

/- The factors are stored most significant first. The recursive call evaluates the
   lower bits first, so each division rounds at the same point as in the extraction. -/
private def ratio (q : Nat) : List Nat → Nat → Nat
  | [], _ => q
  | c :: cs, n =>
    let r := ratio q cs n
    if n.testBit cs.length then r*c/q else r

private structure Bounds where
  lo : Nat
  hi : Nat
  gap : Nat

private def bounds (up : Bool) (q : Nat) : List Nat → Bounds
  | [] => ⟨q, q, q⟩
  | c :: cs =>
    let b := bounds up q cs
    let l := b.lo*c/q
    let h := b.hi*c/q
    let cross := if up then l - b.hi else b.lo - h
    ⟨min b.lo l, max b.hi h, min cross (min b.gap (b.gap*c/q))⟩

private def Separated (up : Bool) (g a b : Nat) : Prop :=
  if up then a+g ≤ b else b+g ≤ a

private theorem scaleGap {a b g : Nat} (c q : Nat) (h : a + g ≤ b) :
    a*c/q + g*c/q ≤ b*c/q := by
  apply Nat.le_trans Nat.div_add_div_le_add_div
  apply Nat.div_le_div_right
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right c h

private theorem modBits (n k : Nat) :
    n % 2^(k+1) = n % 2^k + (if n.testBit k then 2^k else 0) := by
  rw [Nat.pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : n / 2^k % 2 = 1
  · simp [h]
  · have h0 : n / 2^k % 2 = 0 := by omega
    simp [h0]

private theorem ratioBounds (up : Bool) (q : Nat) (cs : List Nat) (n : Nat) :
    (bounds up q cs).lo ≤ ratio q cs n ∧ ratio q cs n ≤ (bounds up q cs).hi := by
  induction cs with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons c cs ih =>
    rcases ih with ⟨hl, hh⟩
    have h1 := Nat.div_le_div_right (c := q) (Nat.mul_le_mul_right c hl)
    have h2 := Nat.div_le_div_right (c := q) (Nat.mul_le_mul_right c hh)
    simp only [bounds, ratio]
    split <;> constructor <;> omega

private theorem weakenGap {up : Bool} {g d a b : Nat} (hg : g ≤ d)
    (h : Separated up d a b) : Separated up g a b := by
  cases up <;> simp only [Separated, Bool.false_eq_true, ↓reduceIte] at * <;> omega

private theorem scaledGap {up : Bool} {d a b : Nat} (c q : Nat)
    (h : Separated up d a b) : Separated up (d*c/q) (a*c/q) (b*c/q) := by
  cases up <;> exact scaleGap c q h

private theorem boundaryGap (up : Bool) {g a b lo hi lowScaled highScaled : Nat}
    (hg : 0 < g) (hc : g ≤ (if up then lowScaled - hi else lo - highScaled))
    (ha : lo ≤ a ∧ a ≤ hi) (hb : lowScaled ≤ b ∧ b ≤ highScaled) :
    Separated up g a b := by
  cases up <;> simp only [Separated, Bool.false_eq_true, ↓reduceIte] at * <;> omega

private theorem ratioGap (up : Bool) (q : Nat) (cs : List Nat)
    (good : 0 < (bounds up q cs).gap) (a b : Nat)
    (hab : a % 2^cs.length < b % 2^cs.length) :
    Separated up (bounds up q cs).gap (ratio q cs a) (ratio q cs b) := by
  induction cs generalizing a b with
  | nil => simp at hab; omega
  | cons c cs ih =>
    let s := bounds up q cs
    let cross := if up then s.lo*c/q - s.hi else s.lo - s.hi*c/q
    let g := min cross (min s.gap (s.gap*c/q))
    change 0 < g at good
    have hcross : g ≤ cross := Nat.min_le_left .. 
    have hg : g ≤ s.gap := le_trans (Nat.min_le_right ..) (Nat.min_le_left ..)
    have hgs : g ≤ s.gap*c/q := le_trans (Nat.min_le_right ..) (Nat.min_le_right ..)
    have ha := ratioBounds up q cs a
    have hb := ratioBounds up q cs b
    change s.lo ≤ _ ∧ _ ≤ s.hi at ha hb
    have hsl := Nat.div_le_div_right (c := q) (Nat.mul_le_mul_right c hb.1)
    have hsh := Nat.div_le_div_right (c := q) (Nat.mul_le_mul_right c hb.2)
    simp only [List.length_cons, modBits] at hab
    simp only [ratio]
    change Separated up g _ _
    cases ea : a.testBit cs.length <;> cases eb : b.testBit cs.length <;>
      simp only [ea, eb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hab ⊢
    · exact weakenGap hg (ih (lt_of_lt_of_le good hg) a b hab)
    · exact boundaryGap up good hcross ha ⟨hsl, hsh⟩
    · have := Nat.mod_lt b (by positivity : 0 < 2^cs.length)
      omega
    · exact weakenGap hgs (scaledGap c q (ih (lt_of_lt_of_le good hg) a b (by omega)))

private def flag (k : Std.I32) (i : Nat) : Bool :=
  (k &&& (⟨BitVec.ofNat 32 (2^i)⟩ : Std.I32)) != 0#i32

private theorem flagBit (k : Std.I32) {i : Nat} (hi : i < 32) :
    flag k i = k.bv.toNat.testBit i := by
  have cap : 2^i < 2^32 := Nat.pow_lt_pow_right (by decide) hi
  have masked : k.bv.toNat &&& 2^i = if k.bv.toNat.testBit i then 2^i else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases h : i = j
    · subst j
      cases e : k.bv.toNat.testBit i <;> simp
    · cases k.bv.toNat.testBit i <;> simp [h]
  have z : (k &&& (⟨BitVec.ofNat 32 (2^i)⟩ : Std.I32)) = 0#i32 ↔
      k.bv.toNat &&& 2^i = 0 := by
    change (IScalar.mk (ty := .I32) (k.bv &&& BitVec.ofNat 32 (2^i))) = IScalar.mk 0 ↔ _
    rw [IScalar.mk.injEq, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt cap]
    rfl
  apply Bool.eq_iff_iff.mpr
  simp only [flag, bne_iff_ne, ne_eq, z, masked]
  cases k.bv.toNat.testBit i <;> simp

private def operation (up : Bool) (x y : Std.U128) : Result Std.U128 :=
  if up then mul_shift_96 x y else do
    let p ← x*y
    p >>> 64#i32

private def run (up : Bool) (q : Nat) (k : Std.I32) : List Nat → Result Std.U128
  | [] => ok (u q)
  | c :: cs => do
    let r ← run up q k cs
    if flag k cs.length then
      if cs.isEmpty then ok (u c) else operation up r (u c)
    else ok r

private theorem shiftU (x : Std.U128) (s : Nat) (h : s < 128) :
    x.shiftRight s = ok (u (x.val / 2^s)) := by
  simp only [UScalar.shiftRight, UScalarTy.U128_numBits_eq, h, ↓reduceIte]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  change (x.bv >>> s).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, uval]
  have hx := U128.le_max x
  exact (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self ..) (by omega : x.val < (18446744073709551616 : Nat)*(18446744073709551616 : Nat)))).symm

private def precision (up : Bool) : Nat := if up then 2^96 else (18446744073709551616 : Nat)

private def cost (up : Bool) (r c : Nat) : Nat :=
  if up then r*c/2^96 else r*c

private theorem operationEq (up : Bool) (r c : Nat) (hr : r < (18446744073709551616 : Nat)*(18446744073709551616 : Nat))
    (hc : c < (18446744073709551616 : Nat)*(18446744073709551616 : Nat)) (h : cost up r c < (18446744073709551616 : Nat)*(18446744073709551616 : Nat)) :
    operation up (u r) (u c) = ok (u (r*c/precision up)) := by
  cases up
  · change r*c < (18446744073709551616 : Nat)*(18446744073709551616 : Nat) at h
    change Aeneas.Std.bind (u r * u c) _ = _
    rw [mulFits r c hr hc h, bind_ok]
    change (u (r*c)).shiftRight 64 = _
    rw [shiftU _ _ (by decide), uval, Nat.mod_eq_of_lt h]
    rfl
  · refine (scaledProduct _ _ ?_).trans ?_
    · rw [uval, uval, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hc]
      exact h
    · rw [uval, uval, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hc]
      rfl

private def Safe (up : Bool) (n : Nat) : List Nat → Prop
  | [] => True
  | c :: cs =>
    let r := ratio (precision up) cs n
    Safe up n cs ∧ c < (18446744073709551616 : Nat)*(18446744073709551616 : Nat) ∧ r < (18446744073709551616 : Nat)*(18446744073709551616 : Nat) ∧
      (n.testBit cs.length = true → cost up r c < (18446744073709551616 : Nat)*(18446744073709551616 : Nat))

private theorem runEq (up : Bool) (k : Std.I32) (cs : List Nat) (hl : cs.length ≤ 32)
    (h : Safe up k.bv.toNat cs) :
    run up (precision up) k cs = ok (u (ratio (precision up) cs k.bv.toNat)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨ht, hc, hr, hm⟩ := h
    have hi : cs.length < 32 := by simpa using hl
    simp only [run, ih (by omega) ht, bind_ok, flagBit k hi, ratio]
    split
    · rename_i hbit
      cases cs with
      | nil =>
        have hp : 0 < precision up := by cases up <;> decide
        simp [ratio, Nat.mul_div_cancel_left _ hp]
      | cons d ds => exact operationEq up _ c hr hc (hm hbit)
    · rfl

private def allSafe (up : Bool) : List Nat → Bool
  | [] => true
  | c :: cs =>
    let hi := (bounds up (precision up) cs).hi
    allSafe up cs && decide (c < (18446744073709551616 : Nat)*(18446744073709551616 : Nat) ∧ hi < (18446744073709551616 : Nat)*(18446744073709551616 : Nat) ∧ cost up hi c < (18446744073709551616 : Nat)*(18446744073709551616 : Nat))

private theorem safeFromBounds (up : Bool) (cs : List Nat) (h : allSafe up cs = true)
    (n : Nat) : Safe up n cs := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    simp only [allSafe, Bool.and_eq_true, decide_eq_true_eq] at h
    have hr := (ratioBounds up (precision up) cs n).2
    refine ⟨ih h.1, h.2.1, lt_of_le_of_lt hr h.2.2.1, fun _ => ?_⟩
    apply lt_of_le_of_lt _ h.2.2.2
    cases up
    · exact Nat.mul_le_mul_right c hr
    · exact Nat.div_le_div_right (Nat.mul_le_mul_right c hr)

private def positive : List Nat :=
  [ 38992368544603139932233054999993551,
    55581415166113811149459800483533,
    2098478828474011932436660412517,
    407748233172238350107850275304,
    179736315981702064433883588727,
    119332217159966728226237229890,
    97234110755111693312479820773,
    87770609709833776024991924138,
    83390072131320151908154831281,
    81282483887344747381513967011,
    80248749790819932309965073892,
    79736823300114093921829183326,
    79482085999252804386437311141,
    79355022692464371645785046466,
    79291567232598584799939703904,
    79259858533276714757314932305,
    79244008939048815603706035061,
    79236085330515764027303304731,
    79232123823359799118286999567 ]

private def negative : List Nat :=
  [ 37481735321082,
    26294789957452057,
    696457651847595233,
    3584323654723342297,
    8131365268884726200,
    12247334978882834399,
    15030750278693429944,
    16651378430235024244,
    17526086738831147013,
    17980523815641551639,
    18212142134806087854,
    18329067761203520168,
    18387811781193591352,
    18417254355718160513,
    18431993317065449817,
    18439367220385604838,
    18443055278223354162,
    18444899583751176498,
    18445821805675392311 ]

private theorem positiveCode (tick : Std.I32) : get_sqrt_price_positive_tick tick =
    Aeneas.Std.bind (run true (precision true) tick positive) (fun r => r >>> 32#i32) := by
  simp only [get_sqrt_price_positive_tick, positive, run, flag, operation, precision,
    lift, bind_ok, Aeneas.Std.bind_assoc, List.isEmpty, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem negativeCode (tick k : Std.I32) (hk : core.num.I32.abs tick = ok k) :
    get_sqrt_price_negative_tick tick = run false (precision false) k negative := by
  simp only [get_sqrt_price_negative_tick, hk, negative, run, flag, operation, precision,
    lift, bind_ok, Aeneas.Std.bind_assoc, List.isEmpty, Bool.false_eq_true, ↓reduceIte]
  rfl

private def rawPos := ratio (precision true) positive
private def rawNeg := ratio (precision false) negative

private theorem posGap {a b : Nat} (hab : a < b) (hb : b ≤ 443636) :
    rawPos a + (4294967296 : Nat) ≤ rawPos b := by
  have h := ratioGap true (precision true) positive (by decide) a b (by
    change a % 524288 < b % 524288
    omega)
  have hg : (4294967296 : Nat) ≤ (bounds true (precision true) positive).gap := by decide
  exact le_trans (Nat.add_le_add_left hg _) h

private theorem negGap {a b : Nat} (hab : a < b) (hb : b ≤ 443636) :
    rawNeg b < rawNeg a := by
  have hg : 0 < (bounds false (precision false) negative).gap := by decide
  have h := ratioGap false (precision false) negative hg a b (by
    change a % 524288 < b % 524288
    omega)
  change rawNeg b + _ ≤ rawNeg a at h
  omega

private theorem posFits (n : Nat) (hn : n ≤ 443636) : rawPos n < (18446744073709551616 : Nat)*(18446744073709551616 : Nat) := by
  have hmax : rawPos 443636 < (18446744073709551616 : Nat)*(18446744073709551616 : Nat) := by decide
  rcases lt_or_eq_of_le hn with h | rfl
  · have := posGap h (by decide)
    omega
  · exact hmax

private theorem safeConsTrue {c : Nat} {cs : List Nat} {n : Nat}
    (hs : Safe true n cs) (hc : c < (18446744073709551616 : Nat) * (18446744073709551616 : Nat))
    (hr0 : ratio (precision true) cs n < (18446744073709551616 : Nat) * (18446744073709551616 : Nat))
    (hfull : ratio (precision true) (c :: cs) n < (18446744073709551616 : Nat) * (18446744073709551616 : Nat)) :
    Safe true n (c :: cs) := by
  refine ⟨hs, hc, hr0, fun hb => ?_⟩
  simp only [ratio, hb, ↓reduceIte] at hfull
  exact hfull

private theorem posSafe (n : Nat) (hn : n ≤ 443636) : Safe true n positive := by
  have hTail : allSafe true positive.tail = true := by decide
  have hHead : positive.head! < (18446744073709551616 : Nat) * (18446744073709551616 : Nat) := by decide
  have hHi : (bounds true (precision true) positive.tail).hi < (18446744073709551616 : Nat) * (18446744073709551616 : Nat) := by decide
  exact safeConsTrue
    (safeFromBounds true positive.tail hTail n)
    hHead
    (lt_of_le_of_lt (ratioBounds true (precision true) positive.tail n).2 hHi)
    (posFits n hn)


private def price (t : Int) : Nat :=
  if 0 ≤ t then rawPos t.toNat / (4294967296 : Nat) else rawNeg t.natAbs

private theorem unsignedMagnitude (k : Std.I32) (h : 0 ≤ k.val) :
    k.bv.toNat = k.val.toNat := by
  have hb := k.bv.isLt
  change k.bv.toNat < 2^32 at hb
  change 0 ≤ k.bv.toInt at h
  change k.bv.toNat = k.bv.toInt.toNat
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  split at h <;> rename_i hc
  · rw [ite_eq_left hc]; rfl
  · omega

private theorem tryMk_of_check {ty : IScalarTy} {x : Int}
    (hc : IScalar.check_bounds ty x = true) :
    IScalar.tryMk ty x = ok (IScalar.ofIntCore x (of_decide_eq_true hc)) := by
  unfold IScalar.tryMk IScalar.tryMkOpt
  rw [dite_eq_left hc]
  rfl

private theorem absOk (t : Std.I32) (hn : t.val.natAbs ≤ 443636) :
    ∃ k : Std.I32, core.num.I32.abs t = ok k ∧ k.bv.toNat = t.val.natAbs := by
  have hc : IScalar.check_bounds .I32 (t.val.natAbs : Int) = true := by
    rw [IScalar.check_bounds, decide_eq_true_eq]
    have hpow : (2 : Int) ^ (IScalarTy.I32.numBits - 1) = 2147483648 := by
      norm_num [IScalarTy.numBits]
    rw [hpow]
    omega
  refine ⟨IScalar.ofIntCore (t.val.natAbs : Int) (of_decide_eq_true hc), tryMk_of_check hc, ?_⟩
  have hk : (IScalar.ofIntCore (t.val.natAbs : Int) (of_decide_eq_true hc)).val = (t.val.natAbs : Int) :=
    IScalar.ofInt_val_eq _
  rw [unsignedMagnitude _ (by omega), hk, Int.toNat_natCast]

private theorem evaluates (t : Std.I32) (hl : -443636 ≤ t.val) (hh : t.val ≤ 443636) :
    sqrt_price_from_tick_index t = ok (u (price t.val)) := by
  unfold sqrt_price_from_tick_index
  by_cases ht : 0 ≤ t.val
  · rw [ite_eq_left (show t ≥ 0#i32 from ht), positiveCode]
    have hk := unsignedMagnitude t ht
    have hn : t.bv.toNat ≤ 443636 := by omega
    rw [runEq _ _ _ (by decide) (posSafe _ hn), bind_ok]
    change (u (rawPos t.bv.toNat)).shiftRight 32 = _
    rw [shiftU _ _ (by decide), uval, Nat.mod_eq_of_lt (posFits _ hn), hk, price, ite_eq_left ht]
    rfl
  · rw [ite_eq_right (show ¬ t ≥ 0#i32 from ht)]
    have hn : t.val.natAbs ≤ 443636 := by omega
    obtain ⟨k, hk, hn'⟩ := absOk t hn
    rw [negativeCode t k hk, runEq _ _ _ (by decide) (safeFromBounds _ _ (by decide) _),
      hn', price, ite_eq_right ht]
    rfl

private theorem priceIncreasing (a b : Int) (ha : -443636 ≤ a) (hb : b ≤ 443636) (h : a < b) :
    price a < price b := by
  by_cases ha0 : 0 ≤ a
  · have hb0 : 0 ≤ b := by omega
    have gap := posGap (a := a.toNat) (b := b.toNat) (by omega) (by omega)
    simp only [price, ha0, hb0, ↓reduceIte]
    omega
  · by_cases hb0 : 0 ≤ b
    · have left := negGap (a := 0) (b := a.natAbs) (by omega) (by omega)
      have zero : rawNeg 0 = rawPos 0 / (4294967296 : Nat) := by decide
      have right : rawPos 0 / (4294967296 : Nat) ≤ rawPos b.toNat / (4294967296 : Nat) := by
        rcases Nat.eq_zero_or_pos b.toNat with h0 | hp
        · rw [h0]
        · have gap := posGap hp (by omega)
          exact Nat.div_le_div_right (le_trans (Nat.le_add_right _ _) gap)
      simp only [price, ha0, hb0, ↓reduceIte]
      exact lt_of_lt_of_le (zero ▸ left) right
    · simp only [price, ha0, hb0, ↓reduceIte]
      exact negGap (by omega) (by omega)

private theorem priceBounds (t : Int) (hl : -443636 ≤ t) (hh : t ≤ 443636) :
    MIN_SQRT_PRICE_X64.val ≤ price t ∧ price t ≤ MAX_SQRT_PRICE_X64.val := by
  have lo : price (-443636) = MIN_SQRT_PRICE_X64.val := by
    unfold MIN_SQRT_PRICE_X64
    decide
  have hi : price 443636 = MAX_SQRT_PRICE_X64.val := by
    unfold MAX_SQRT_PRICE_X64
    decide
  rw [← lo, ← hi]
  constructor
  · rcases lt_or_eq_of_le hl with h | rfl
    · exact (priceIncreasing _ _ (by decide) hh h).le
    · exact le_rfl
  · rcases lt_or_eq_of_le hh with h | rfl
    · exact (priceIncreasing _ _ hl (by decide) h).le
    · exact le_rfl

private theorem priceVal (t : Std.I32) (hl : -443636 ≤ t.val) (hh : t.val ≤ 443636) :
    (u (price t.val)).val = price t.val := by
  have h := (priceBounds _ hl hh).2
  have hmax : MAX_SQRT_PRICE_X64.val < (18446744073709551616 : Nat)*(18446744073709551616 : Nat) := by unfold MAX_SQRT_PRICE_X64; decide
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt h hmax)


/- The loop extracts the next binary digit of the logarithm by squaring
   its normalized mantissa and reading the high bit of the product. -/
private def digit (r : Nat) := (r*r) / 2^127
private def advance (r : Nat) := (r*r) / 2^(63 + digit r)
private def frac : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, r => digit r * 2^n + frac n (advance r)

private def normalize (p m : Nat) :=
  if 64 ≤ m then p / 2^(m-63) else p * 2^(63-m)

private def estimate (p : Nat) : Int :=
  let m := p.log2
  ((m - (64 : Int)) * 16384 + (frac 14 (normalize p m) : Int)) * 15609067321753075712

private def loCandidate (p : Nat) := (estimate p - 184467440737095516) / 2^64
private def hiCandidate (p : Nat) := (estimate p + 15793534762490258745) / 2^64

private abbrev Normal (r : Nat) := 2^63 ≤ r ∧ r < 2^64

private theorem digit_step {r : Nat} (hr : Normal r) :
    digit r ≤ 1 ∧ Normal (advance r) := by
  have hmin := Nat.mul_le_mul hr.1 hr.1
  have hmax := Nat.mul_lt_mul_of_lt_of_lt hr.2 hr.2
  change 2^63 * 2^63 ≤ r*r at hmin
  change r*r < 2^64 * 2^64 at hmax
  have hd : digit r ≤ 1 := by unfold digit; omega
  refine ⟨hd, ?_⟩
  rcases Nat.eq_zero_or_pos (digit r) with hz | hp
  · have := hz
    unfold digit at this
    unfold advance
    rw [hz]
    constructor <;> omega
  · have ho : digit r = 1 := by omega
    have := ho
    unfold digit at this
    unfold advance
    rw [ho]
    constructor <;> omega

private theorem frac_lt (n r : Nat) (hr : Normal r) : frac n r < 2^n := by
  induction n generalizing r with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    obtain ⟨hd, hn⟩ := digit_step hr
    have := ih _ hn
    simp only [frac, pow_succ]
    rcases Nat.eq_zero_or_pos (digit r) with h | h
    · simp [h]; omega
    · rw [show digit r = 1 by omega, one_mul]; omega

private theorem frac_mono (n a b : Nat) (ha : Normal a) (hb : Normal b) (hab : a ≤ b) :
    frac n a ≤ frac n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    have hs := Nat.mul_le_mul hab hab
    have hd : digit a ≤ digit b := Nat.div_le_div_right hs
    obtain ⟨_, ha'⟩ := digit_step ha
    obtain ⟨_, hb'⟩ := digit_step hb
    simp only [frac]
    rcases lt_or_eq_of_le hd with h | h
    · have hh := Nat.mul_le_mul_right (2^n) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at hh
      have := frac_lt n _ ha'
      omega
    · have hnext : advance a ≤ advance b := by
        unfold advance
        rw [h]
        exact Nat.div_le_div_right hs
      rw [h]
      exact Nat.add_le_add_left (ih _ _ ha' hb' hnext) _

private theorem normalizes (p : Nat) (hp : p ≠ 0) : Normal (normalize p p.log2) := by
  let m := p.log2
  have hlo : 2^m ≤ p := Nat.log2_self_le hp
  have hhi : p < 2^m * 2 := by simpa [m, pow_succ] using Nat.lt_log2_self (n := p)
  change Normal (normalize p m)
  unfold normalize
  split <;> rename_i hm
  · have h : 2^63 * 2^(m-63) = 2^m := by rw [← pow_add]; congr 1; omega
    refine ⟨(Nat.le_div_iff_mul_le (by positivity)).mpr (h ▸ hlo), ?_⟩
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    calc p < 2^m * 2 := hhi
         _ = _ := by rw [← h]; ring
  · have h : 2^m * 2^(63-m) = 2^63 := by rw [← pow_add]; congr 1; omega
    constructor
    · exact h ▸ Nat.mul_le_mul_right (2^(63-m)) hlo
    · calc p * 2^(63-m) < (2^m * 2) * 2^(63-m) := by gcongr
           _ = _ := by rw [mul_right_comm, h]; decide

private theorem estimate_mono {p q : Nat} (hp : 0 < p) (hpq : p ≤ q) :
    estimate p ≤ estimate q := by
  have h := Nat.log_mono_right (b := 2) hpq
  rw [← Nat.log2_eq_log_two, ← Nat.log2_eq_log_two] at h
  have hn := normalizes p (by omega)
  have hm := normalizes q (by omega)
  have hf := frac_lt 14 _ hn
  dsimp only [estimate]
  rcases lt_or_eq_of_le h with he | he
  · omega
  · have hr : normalize p p.log2 ≤ normalize q q.log2 := by
      rw [he]; unfold normalize; split
      · exact Nat.div_le_div_right hpq
      · exact Nat.mul_le_mul_right _ hpq
    have := frac_mono 14 _ _ hn hm hr
    omega

private theorem resultOfSpec {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ x, m = ok x ∧ P x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok _).mp h⟩
  | vis => simp at h
  | div => simp at h

private theorem signedRight (x : Std.I128) (s : Std.I32) (h0 : 0 ≤ s.val) (hs : s.val < 128) :
    ∃ y, x >>> s = ok y ∧ y.val = x.val / (2^(s.val.toNat) : Nat) := by
  obtain ⟨y, hy, hv, _⟩ := resultOfSpec (I128.ShiftRight_IScalar_spec x s h0 hs)
  exact ⟨y, hy, hv.trans (Int.shiftRight_eq_div_pow ..)⟩

private theorem cast128 {ty} (x : UScalar ty) (hx : x.val ≤ 2^64) :
    (UScalar.hcast .I128 x).val = x.val := by
  apply (WP.spec_ok _).mp (UScalar.hcast_inBounds_spec _ _ ?_)
  rw [IScalar.max]
  change (x.val : Int) ≤ 170141183460469231731687303715884105727
  omega

private theorem inverseLoop (n : Nat) (bit : Std.I128) (prec : Std.U32) (acc : Std.I128)
    (r : Std.U128) (hn : n ≤ 14) (hb : bit.val = (2^(n+49) : Nat))
    (hp : prec.val + n = 14) (ha : 0 ≤ acc.val)
    (hroom : acc.val + (2^(n+50) : Nat) ≤ (2: Int)^65) (hr : Normal r.val) :
    ∃ v, tick_index_from_sqrt_price_loop bit prec acc r = ok v ∧
      v.val = acc.val + (frac n r.val : Int) * 2^50 := by
  induction n generalizing bit prec acc r with
  | zero =>
    refine ⟨acc, ?_, by simp [frac]⟩
    unfold tick_index_from_sqrt_price_loop
    apply loopDone
    have hbit : bit > 0#i128 := by change 0 < bit.val; omega
    have hstop : ¬ prec < BIT_PRECISION := by unfold BIT_PRECISION; change ¬prec.val < 14; omega
    simp [tick_index_from_sqrt_price_loop.body, hbit, hstop]
  | succ n ih =>
    obtain ⟨hd, hr'⟩ := digit_step hr
    have hsquare := Nat.mul_lt_mul_of_lt_of_lt hr.2 hr.2
    obtain ⟨sq, hsq, vq⟩ := resultOfSpec (U128.mul_spec (x := r) (y := r) (by
      rw [U128.max_eq]; omega))
    let d := u (digit r.val)
    have hdig : sq >>> 127#u32 = ok d := by
      change sq.shiftRight 127 = _
      rw [shiftU _ _ (by decide), vq]; rfl
    have vd : d.val = digit r.val := Nat.mod_eq_of_lt (by omega)
    obtain ⟨s, hs, vs⟩ := resultOfSpec (U128.add_spec (x := 63#u128) (y := d) (by
      rw [U128.max_eq]; change 63 + d.val ≤ _; omega))
    change s.val = 63 + d.val at vs
    let rr := u (advance r.val)
    have hrr : sq >>> s = ok rr := by
      change sq.shiftRight s.val = _
      rw [shiftU _ _ (by omega), vq, vs, vd]; rfl
    have vr : rr.val = advance r.val := Nat.mod_eq_of_lt (by have := hr'.2; omega)
    let di := UScalar.hcast .I128 d
    have vdi : di.val = (digit r.val : Int) := (cast128 d (by omega)).trans (by rw [vd])
    have db : di.val = 0 ∨ di.val = 1 := by omega
    have hbnd : 2^(n+49+1) ≤ (2^64 : Nat) := Nat.pow_le_pow_right (by decide) (by omega)
    have hbx : bit.val = (2^(n+49) : Nat) * (2: Int) := by
      rw [hb, show n+1+49 = n+49+1 by omega, pow_succ]; push_cast; rfl
    have hbp : 0 < bit.val := by rw [hb]; positivity
    have hbl : bit.val ≤ (2:Int)^64 := by
      rw [hb, show n+1+49 = n+49+1 by omega]; exact_mod_cast hbnd
    have prod : 0 ≤ bit.val * di.val ∧ bit.val * di.val ≤ bit.val := by
      rcases db with h | h <;> rw [h] <;> simp [hbp.le]
    obtain ⟨inc, hinc, vi⟩ := resultOfSpec (I128.mul_spec (x := bit) (y := di)
      (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
    have roomNonneg : (0:Int) ≤ (2^(n+1+50) : Nat) := by exact_mod_cast Nat.zero_le _
    obtain ⟨acc', hacc, va⟩ := resultOfSpec (I128.add_spec (x := acc) (y := inc)
      (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
    obtain ⟨bit', hbit', vb⟩ := signedRight bit 1#i32 (by decide) (by decide)
    change bit'.val = bit.val / 2 at vb
    obtain ⟨prec', hprec, vp⟩ := resultOfSpec (U32.add_spec (x := prec) (y := 1#u32)
      (by rw [U32.max_eq]; change prec.val + 1 ≤ _; omega))
    change prec'.val = prec.val + 1 at vp
    have hb50 : bit.val = (2^(n+50) : Nat) := by rw [hb]
    have hrm : acc'.val + (2^(n+50) : Nat) ≤ (2:Int)^65 := by
      rw [show n+1+50 = n+50+1 by omega, pow_succ, Nat.cast_mul, Nat.cast_ofNat] at hroom
      omega
    obtain ⟨v, hv, vv⟩ := ih bit' prec' acc' rr (by omega) (by omega) (by omega)
      (by omega) hrm (vr ▸ hr')
    refine ⟨v, ?_, ?_⟩
    · unfold tick_index_from_sqrt_price_loop at hv ⊢
      rw [← hv]
      apply loopMore
      have hbit : bit > 0#i128 := hbp
      have hprec' : prec < BIT_PRECISION := by unfold BIT_PRECISION; change prec.val < 14; omega
      simp only [tick_index_from_sqrt_price_loop.body, hbit, hprec', ↓reduceIte, hsq, bind_ok,
        hdig, hs, hrr, lift, hinc, hacc, hbit', hprec, di]
    · rw [vv, va, vi, vdi, vr, hb50, frac, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
        pow_add]
      push_cast
      ring

private theorem initialMsb (p : Std.U128) (hp : 0 < p.val) :
    ∃ i m, 128#u32 - core.num.U128.leading_zeros p = ok i ∧
      i - 1#u32 = ok m ∧ m.val = p.val.log2 := by
  have hb : p.val < 2^128 := p.bv.isLt
  have hm := (Nat.log2_lt (by omega : p.val ≠ 0)).mpr hb
  have hz : p.bv ≠ 0 := by intro h; change 0 < p.bv.toNat at hp; simp [h] at hp
  have hv : (core.num.U128.leading_zeros p).val = 128 - p.val.log2 - 1 := by
    change (BitVec.ofNat 32 (Aeneas.Std.BitVec.leadingZeros p.bv)).toNat = _
    rw [Aeneas.Std.BitVec.leadingZeros, ite_eq_right hz, ← Nat.log2_eq_log_two]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨i, hi, vi, _⟩ := resultOfSpec (U32.sub_spec (x := 128#u32)
    (y := core.num.U128.leading_zeros p) (by change _ ≤ 128; omega))
  change i.val = 128 - _ at vi
  obtain ⟨m, he, ve, _⟩ := resultOfSpec (U32.sub_spec (x := i) (y := 1#u32)
    (by change 1 ≤ i.val; omega))
  change m.val = i.val - 1 at ve
  exact ⟨i,m,hi,he,by omega⟩

private theorem initialR (p : Std.U128) (m : Std.U32) (hp : 0 < p.val) (hm : m.val = p.val.log2) :
    (if m ≥ 64#u32 then do
      let s ← m - 63#u32
      Shared0U128.Insts.CoreOpsBitShrU32U128.shr p s
     else do
      let s ← 63#u32 - m
      Shared0U128.Insts.CoreOpsBitShlU32U128.shl p s) = ok (u (normalize p.val m.val)) := by
  have hb : p.val < 2^128 := p.bv.isLt
  have hm' := (Nat.log2_lt (by omega : p.val ≠ 0)).mpr hb
  by_cases h : 64 ≤ m.val
  · rw [ite_eq_left (show m ≥ 64#u32 from h)]
    obtain ⟨s, hs, vs, _⟩ := resultOfSpec (U32.sub_spec (x := m) (y := 63#u32)
      (by change 63 ≤ m.val; omega))
    change s.val = m.val - 63 at vs
    rw [hs, bind_ok]
    change p.shiftRight s.val = _
    rw [shiftU _ _ (by omega), vs, normalize, ite_eq_left h]
  · rw [ite_eq_right (show ¬m ≥ 64#u32 from h)]
    obtain ⟨s, hs, vs, _⟩ := resultOfSpec (U32.sub_spec (x := 63#u32) (y := m)
      (by change m.val ≤ 63; omega))
    change s.val = 63 - m.val at vs
    rw [hs, bind_ok]
    obtain ⟨v, hv, vv, _⟩ := resultOfSpec (U128.ShiftLeft_spec p s (by omega))
    rw [Shared0U128.Insts.CoreOpsBitShlU32U128.shl, hv]
    apply congrArg ok
    apply UScalar.eq_of_val_eq
    rw [vv, Nat.shiftLeft_eq, vs, normalize, ite_eq_right h]
    rw [U128.size, U128.numBits]
    rfl

private def tick (z : Int) : Std.I32 := ⟨BitVec.ofInt 32 z⟩

private theorem tickValue {z : Int} (hlo : -(2:Int)^31 ≤ z) (hhi : z < (2:Int)^31) :
    (tick z).val = z := IScalar.ofInt_val_eq ⟨hlo,hhi⟩

private theorem narrow (x : Std.I128) (hlo : -(2:Int)^31 ≤ x.val) (hhi : x.val < (2:Int)^31) :
    I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from x = ok (.Ok (tick x.val)) := by
  have hc : IScalar.check_bounds .I32 x.val = true := (IScalar.check_bounds_eq_inBounds ..).mpr ⟨hlo,hhi⟩
  unfold I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from IScalar.tryMkOpt
  rw [dite_eq_left hc]; rfl

private def chooseTick (p : Std.U128) (l h : Std.I32) : Result Std.I32 := do
  if l = h then ok l else
    let q ← sqrt_price_from_tick_index h
    if q ≤ p then ok h else ok l

private theorem inverseCode (p : Std.U128) (hp : 0 < p.val) :
    tick_index_from_sqrt_price p = chooseTick p (tick (loCandidate p.val)) (tick (hiCandidate p.val)) := by
  obtain ⟨i,m,hi,hm,vm⟩ := initialMsb p hp
  have hb : p.val < 2^128 := p.bv.isLt
  have hm' := (Nat.log2_lt (by omega : p.val ≠ 0)).mpr hb
  let c := UScalar.hcast .I128 m
  have vc : c.val = m.val := cast128 m (by omega)
  obtain ⟨e, he, ve⟩ := resultOfSpec (I128.sub_spec (x := c) (y := 64#i128)
    (by rw [I128.min_eq]; change _ ≤ c.val - 64; omega)
    (by rw [I128.max_eq]; change c.val - 64 ≤ _; omega))
  change e.val = c.val - 64 at ve
  obtain ⟨ip, hip, vip, _⟩ := resultOfSpec (I128.ShiftLeft_IScalar_spec e 32#i32 (by decide) (by decide))
  rw [I128.size, I128.numBits] at vip
  change ip.val = (e.val <<< 32).bmod (2^128) at vip
  rw [Int.shiftLeft_eq, Int.bmod_eq_of_le (by omega) (by omega)] at vip
  let r := u (normalize p.val m.val)
  have hn := normalizes p.val (by omega)
  rw [← vm] at hn
  have vr : r.val = normalize p.val m.val := Nat.mod_eq_of_lt (by have := hn.2; omega)
  obtain ⟨f,hf,vf⟩ := inverseLoop 14 9223372036854775808#i128 0#u32 0#i128 r
    (by decide) rfl rfl (by decide) (by decide) (vr ▸ hn)
  change f.val = 0 + (frac 14 r.val : Int) * 2^50 at vf
  have fb := frac_lt 14 r.val (vr ▸ hn)
  obtain ⟨fr,hfr,vfr⟩ := signedRight f 32#i32 (by decide) (by decide)
  change fr.val = f.val / 4294967296 at vfr
  obtain ⟨lg, hlg, vlg⟩ := resultOfSpec (I128.add_spec (x := ip) (y := fr)
    (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
  have vconst : LOG_B_2_X32.val = 59543866431248 := by unfold LOG_B_2_X32; rfl
  obtain ⟨b,hb',vb⟩ := resultOfSpec (I128.mul_spec (x := lg) (y := LOG_B_2_X32)
    (by rw [I128.min_eq, vconst]; omega) (by rw [I128.max_eq, vconst]; omega))
  rw [vconst] at vb
  have vbase : b.val = estimate p.val := by
    dsimp only [estimate]
    rw [← vm, ← vr]
    omega
  have vlow : LOG_B_P_ERR_MARGIN_LOWER_X64.val = 184467440737095516 := by
    unfold LOG_B_P_ERR_MARGIN_LOWER_X64; rfl
  have vhigh : LOG_B_P_ERR_MARGIN_UPPER_X64.val = 15793534762490258745 := by
    unfold LOG_B_P_ERR_MARGIN_UPPER_X64; rfl
  obtain ⟨a,ha,va⟩ := resultOfSpec (I128.sub_spec (x := b) (y := LOG_B_P_ERR_MARGIN_LOWER_X64)
    (by rw [I128.min_eq, vlow]; omega) (by rw [I128.max_eq, vlow]; omega))
  obtain ⟨d,hd,vd⟩ := resultOfSpec (I128.add_spec (x := b) (y := LOG_B_P_ERR_MARGIN_UPPER_X64)
    (by rw [I128.min_eq, vhigh]; omega) (by rw [I128.max_eq, vhigh]; omega))
  rw [vlow] at va
  rw [vhigh] at vd
  obtain ⟨l,hl,vl⟩ := signedRight a 64#i32 (by decide) (by decide)
  obtain ⟨h,hh,vh⟩ := signedRight d 64#i32 (by decide) (by decide)
  change l.val = a.val / 18446744073709551616 at vl
  change h.val = d.val / 18446744073709551616 at vh
  have nl := narrow l (by omega) (by omega)
  have nh := narrow h (by omega) (by omega)
  have el : l.val = loCandidate p.val := by rw [vl, va, vbase]; rfl
  have eh : h.val = hiCandidate p.val := by rw [vh, vd, vbase]; rfl
  have ir := initialR p m hp vm
  simp only [tick_index_from_sqrt_price, lift, hi, hm, he, hip, ir, hf, hfr, hlg,
    hb', ha, hl, nl, hd, hh, nh, core.result.Result.unwrap, el, eh, bind_ok, chooseTick, c, r]


private abbrev EndpointBounds :=
  ∀ z : Int, -443636 ≤ z → z ≤ 443636 →
    loCandidate (price z - 1) < z ∧ z ≤ hiCandidate (price z)

/- At price(z) the high candidate reaches z. One price unit earlier the low
   candidate is still below z. Monotonicity extends both bounds across each
   tick interval, and the forward comparison resolves adjacent candidates. -/
private theorem tickFloor (cert : EndpointBounds) (p : Std.U128)
    (hp : 4295048016 ≤ p.val) (hq : p.val ≤ 79226673515401279992447579055) :
    ∃ t : Std.I32, tick_index_from_sqrt_price p = ok t ∧
      -443636 ≤ t.val ∧ t.val ≤ 443636 ∧
      (∀ pt : Std.U128, sqrt_price_from_tick_index t = ok pt → pt.val ≤ p.val) ∧
      (t.val < 443636 → ∀ t_next : Std.I32, t_next.val = t.val + 1 →
        ∀ pnext : Std.U128, sqrt_price_from_tick_index t_next = ok pnext → p.val < pnext.val) := by
  let l := loCandidate p.val
  let h := hiCandidate p.val
  have emin := estimate_mono (by decide) hp
  have emax := estimate_mono (by omega) hq
  have chmin : hiCandidate 4295048016 = -443636 := by decide
  have chmax : hiCandidate 79226673515401279992447579055 = 443636 := by decide
  have hlo : -443636 ≤ h := by dsimp only [h, hiCandidate]; unfold hiCandidate at chmin; omega
  have hhi : h ≤ 443636 := by dsimp only [h, hiCandidate]; unfold hiCandidate at chmax; omega
  have adj : l ≤ h ∧ h ≤ l+1 := by dsimp only [l, h, loCandidate, hiCandidate]; omega
  have vlt : (tick l).val = l := tickValue (by omega) (by omega)
  have vht : (tick h).val = h := tickValue (by omega) (by omega)
  have minPrice : price (-443636) = 4295048016 := by decide
  have lower (hl : -443636 ≤ l) : price l ≤ p.val := by
    by_contra! hf
    have he := estimate_mono (by omega : 0 < p.val) (show p.val ≤ price l - 1 by omega)
    have hc := (cert l hl (by omega)).1
    have heq : l = (estimate p.val - 184467440737095516) / 2^64 := rfl
    dsimp only [loCandidate] at hc
    omega
  have upper (hh : h < 443636) : p.val < price (h+1) := by
    by_contra! hf
    have h0 := priceIncreasing (-443636) (h+1) (by decide) (by omega) (by omega)
    have he := estimate_mono (by omega : 0 < price (h+1)) hf
    have hc := (cert (h+1) (by omega) (by omega)).2
    unfold hiCandidate at hc
    have heq : h = (estimate p.val + 15793534762490258745) / 2^64 := rfl
    omega
  have code := inverseCode p (by omega)
  change tick_index_from_sqrt_price p = chooseTick p (tick l) (tick h) at code
  have finish (z : Int) (hz : -443636 ≤ z) (hz' : z ≤ 443636)
      (hzp : price z ≤ p.val) (hn : z < 443636 → p.val < price (z+1))
      (hc : tick_index_from_sqrt_price p = ok (tick z)) :
      ∃ t : Std.I32, tick_index_from_sqrt_price p = ok t ∧
        -443636 ≤ t.val ∧ t.val ≤ 443636 ∧
        (∀ pt : Std.U128, sqrt_price_from_tick_index t = ok pt → pt.val ≤ p.val) ∧
        (t.val < 443636 → ∀ t_next : Std.I32, t_next.val = t.val + 1 →
          ∀ pnext : Std.U128, sqrt_price_from_tick_index t_next = ok pnext → p.val < pnext.val) := by
    have vt : (tick z).val = z := tickValue (by omega) (by omega)
    refine ⟨tick z, hc, by omega, by omega, ?_, ?_⟩
    · intro pt hp'
      rw [evaluates _ (by omega) (by omega)] at hp'
      rw [← Result.ok_injective hp', priceVal _ (by omega) (by omega), vt]
      exact hzp
    · intro hs tn vn pn hpn
      rw [evaluates _ (by omega) (by omega)] at hpn
      rw [← Result.ok_injective hpn, priceVal _ (by omega) (by omega), vn, vt]
      exact hn (by omega)
  unfold chooseTick at code
  by_cases eq : l = h
  · rw [eq, ite_eq_left rfl] at code
    exact finish h hlo hhi (eq ▸ lower (by omega)) upper code
  · have neq : tick l ≠ tick h := fun e => eq (vlt.symm.trans ((congrArg IScalar.val e).trans vht))
    rw [ite_eq_right neq, evaluates _ (by omega) (by omega), bind_ok] at code
    have vv := priceVal (tick h) (by omega) (by omega)
    rw [vht] at vv
    by_cases hc : u (price (tick h).val) ≤ p
    · rw [ite_eq_left hc] at code
      change (u (price (tick h).val)).val ≤ p.val at hc
      rw [vht, vv] at hc
      exact finish h hlo hhi hc upper code
    · rw [ite_eq_right hc] at code
      change ¬(u (price (tick h).val)).val ≤ p.val at hc
      rw [vht, vv] at hc
      have hs : h = l+1 := by omega
      have hl : -443636 ≤ l := by
        by_contra! hbad
        have hh : h = -443636 := by omega
        rw [hh, minPrice] at hc
        omega
      exact finish l hl (by omega) (lower hl) (fun _ => by rw [← hs]; omega) code

/- Compare prices and logarithms in the same units. One unit multiplies a
   rational by 1 + 2⁻⁵⁰. The two integer slopes below are certified against
   the extracted factor tables by outward-rounded rational arithmetic. -/
private def unit : ℚ := 1125899906842625 / 1125899906842624
private def expo (e : Int) : ℚ := unit ^ e
private theorem unitGt : 1 < unit := by decide +kernel
private theorem expoPos (e : Int) : 0 < expo e := zpow_pos (lt_trans zero_lt_one unitGt) _
private theorem expoAdd (a b : Int) : expo (a+b) = expo a * expo b :=
  zpow_add₀ (lt_trans zero_lt_one unitGt).ne' ..
private theorem expoMono {a b : Int} : expo a ≤ expo b ↔ a ≤ b := zpow_le_zpow_iff_right₀ unitGt
private theorem expoPow (a : Int) (n : Nat) : (expo a)^n = expo (a*n) := by
  unfold expo
  rw [zpow_mul, zpow_natCast]

private abbrev Band (x : ℚ) (l h : Int) := expo l ≤ x ∧ x ≤ expo h

private theorem bandWiden {x l h l' h'} (b : Band x l h) (hl : l' ≤ l) (hh : h ≤ h') :
    Band x l' h' := ⟨(expoMono.mpr hl).trans b.1, b.2.trans (expoMono.mpr hh)⟩

private theorem bandMul {x y a b c d} (hx : Band x a b) (hy : Band y c d) :
    Band (x*y) (a+c) (b+d) := by
  rw [Band, expoAdd, expoAdd]
  exact ⟨mul_le_mul hx.1 hy.1 (expoPos _).le ((expoPos _).le.trans hx.1),
    mul_le_mul hx.2 hy.2 ((expoPos _).le.trans hy.1) (expoPos _).le⟩

private theorem bandPow {x l h} (hx : Band x l h) (n : Nat) :
    Band (x^n) (l*n) (h*n) := by
  rw [Band, ← expoPow, ← expoPow]
  exact ⟨pow_le_pow_left₀ (expoPos _).le hx.1 _, pow_le_pow_left₀ ((expoPos _).le.trans hx.1) hx.2 _⟩

private def mesh : ℚ := 2^128
private def down (x : ℚ) := max 1 (((x*mesh).floor : ℚ) / mesh)
private def up (x : ℚ) := ((x*mesh).ceil : ℚ) / mesh

private def enclosure : Nat → Nat → ℚ × ℚ
  | 0, _ => (1,1)
  | k+1, n =>
    let (l,h) := enclosure k (n/2)
    let f := if n%2 = 1 then unit else 1
    (down (l*l*f), up (h*h*f))

private theorem enclosureSpec (k n : Nat) (hn : n < 2^k) :
    1 ≤ (enclosure k n).1 ∧ (enclosure k n).1 ≤ unit^n ∧ unit^n ≤ (enclosure k n).2 := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by omega
    simp [this, enclosure]
  | succ k ih =>
    rw [pow_succ] at hn
    obtain ⟨hl,ha,hb⟩ := ih (n/2) (by omega)
    let f := if n%2 = 1 then unit else 1
    have hf : 0 ≤ f := by dsimp [f]; split <;> linarith [unitGt]
    have hu : unit^n = unit^(n/2) * unit^(n/2) * f := by
      rcases Nat.mod_two_eq_zero_or_one n with he | he
      · simp only [f, he, Nat.zero_ne_one, ↓reduceIte, mul_one, ← pow_add]
        congr 1; omega
      · simp only [f, he, ↓reduceIte, ← pow_add, ← pow_succ]
        congr 1; omega
    have hm : 0 < mesh := by decide
    change 1 ≤ down _ ∧ down _ ≤ _ ∧ _ ≤ up _
    refine ⟨le_max_left .., max_le (one_le_pow₀ unitGt.le) ?_, ?_⟩
    · apply (div_le_iff₀ hm).mpr
      apply (Rat.floor_le _).trans
      rw [hu]
      change (enclosure k (n/2)).1 * (enclosure k (n/2)).1 * f * mesh ≤ _
      gcongr; linarith
    · unfold up
      apply (le_div_iff₀ hm).mpr
      apply le_trans _ Rat.le_ceil
      rw [hu]
      change _ ≤ (enclosure k (n/2)).2 * (enclosure k (n/2)).2 * f * mesh
      have hpos := one_le_pow₀ unitGt.le (n := n/2)
      gcongr; linarith

private def checkBand (x : ℚ) (l h : Int) : Bool :=
  let box (e : Int) :=
    let (a,b) := enclosure 56 e.natAbs
    if e < 0 then (b⁻¹, a⁻¹) else (a,b)
  decide (l.natAbs < 2^56 ∧ h.natAbs < 2^56 ∧ (box l).2 ≤ x ∧ x ≤ (box h).1)

private theorem checkedBand {x l h} (hc : checkBand x l h = true) : Band x l h := by
  simp only [checkBand, decide_eq_true_eq] at hc
  obtain ⟨hl,hh,h1,h2⟩ := hc
  have boxSpec (e : Int) (he : e.natAbs < 2^56) :
      let (a,b) := enclosure 56 e.natAbs
      let v := if e < 0 then (b⁻¹, a⁻¹) else (a,b)
      v.1 ≤ expo e ∧ expo e ≤ v.2 := by
    obtain ⟨ha,lo,hi⟩ := enclosureSpec 56 e.natAbs he
    have hp : 0 < unit^e.natAbs := pow_pos (lt_trans zero_lt_one unitGt) _
    dsimp only
    split <;> rename_i hz
    · have eq : e = -(e.natAbs : Int) := by omega
      rw [show expo e = (unit^e.natAbs)⁻¹ by unfold expo; conv_lhs => rw [eq]; rw [zpow_neg, zpow_natCast]]
      exact ⟨(inv_le_inv₀ (hp.trans_le hi) hp).mpr hi,
        (inv_le_inv₀ hp (by linarith)).mpr lo⟩
    · have eq : e = (e.natAbs : Int) := by omega
      rw [show expo e = unit^e.natAbs by unfold expo; conv_lhs => rw [eq]; rw [zpow_natCast]]
      exact ⟨lo,hi⟩
  exact ⟨(boxSpec l hl).2.trans h1, h2.trans (boxSpec h hh).1⟩

private theorem twoBand : Band 2 (780414346020670 : Int) ((780414346020670 : Int)+1) := checkedBand (by decide +kernel)
private theorem oneBand : Band 1 0 0 := by simp [Band, expo]

private theorem roundedBand {x y : ℚ} {l h e : Int} (hx : Band x l h)
    (hxy : y ≤ x) (hyx : x ≤ y * expo e) : Band y (l-e) h := by
  refine ⟨(le_of_mul_le_mul_right ?_ (expoPos e)), hxy.trans hx.2⟩
  rw [← expoAdd, sub_add_cancel]
  exact hx.1.trans hyx

private theorem roundRatio (a b : Nat) (hb : 0 < b) (m : Nat) (hm : m ≤ a/b)
    (e : Int) (hu : 1 + 1/(m:ℚ) ≤ expo e) (hm0 : 0 < m) :
    ((a/b : Nat) : ℚ) ≤ (a:ℚ)/b ∧ (a:ℚ)/b ≤ ((a/b : Nat):ℚ)*expo e := by
  have hb' : (0:ℚ) < b := by exact_mod_cast hb
  have hlo := Nat.mul_div_le a b
  have hhi := Nat.lt_mul_div_succ a hb
  have hlo' : (b:ℚ) * ((a/b : Nat):ℚ) ≤ a := by exact_mod_cast hlo
  have hhi' : (a:ℚ) < (b:ℚ) * (((a/b : Nat):ℚ)+1) := by exact_mod_cast hhi
  refine ⟨(le_div_iff₀ hb').mpr (by linarith), ?_⟩
  have h1 : (a:ℚ)/b ≤ ((a/b : Nat):ℚ) + 1 := (div_le_iff₀ hb').mpr (by linarith)
  apply h1.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  have hm' : (0:ℚ) < m := by exact_mod_cast hm0
  have hv : (m:ℚ) ≤ ((a/b : Nat):ℚ) := by exact_mod_cast hm
  rw [mul_add, mul_one, ← mul_div_assoc, mul_one]
  have hle : (1:ℚ) ≤ ((a/b : Nat):ℚ)/m := (le_div_iff₀ hm').mpr (by simpa using hv)
  linarith

private theorem floorUnit : 1 + 1/(67108864:ℚ) ≤ expo 16777216 :=
  (checkedBand (x := 1 + 1/(67108864:ℚ)) (l := 0) (h := 16777216) (by decide +kernel)).2

private def coeff (upward : Bool) : Int := if upward then (56292180780 : Int) else -(56292180780 : Int)

private def tableOK (upward : Bool) (q : Nat) : List Nat → Bool
  | [] => true
  | c::cs => tableOK upward q cs &&
    decide (67108864 ≤ (bounds upward q (c::cs)).lo) &&
    checkBand ((c:ℚ)/q) (coeff upward * (2:Int)^cs.length - 1000)
      (coeff upward * (2:Int)^cs.length + 1000)

private theorem tablePositive : tableOK true (precision true) positive = true := by decide +kernel
private theorem tableNegative : tableOK false (precision false) negative = true := by decide +kernel

private theorem tableBand (upward : Bool) (q n : Nat) (hq : 0 < q) (cs : List Nat)
    (hc : tableOK upward q cs = true) :
    let t := coeff upward * (n % 2^cs.length : Nat)
    Band ((ratio q cs n : ℚ)/q) (t - (cs.length:Int)*16778216) (t + (cs.length:Int)*1000) := by
  induction cs with
  | nil =>
    simpa [ratio, Nat.cast_ne_zero.mpr hq.ne'] using oneBand
  | cons c cs ih =>
    simp only [tableOK, Bool.and_eq_true, decide_eq_true_eq] at hc
    have ih' := ih hc.1.1
    dsimp only at ih' ⊢
    rw [List.length_cons, modBits]
    by_cases bitOn : n.testBit cs.length
    · have mul := bandMul ih' (checkedBand hc.2)
      let a := ratio q cs n
      have hmin : 67108864 ≤ a*c/q := by
        have hl := (ratioBounds upward q (c::cs) n).1
        simpa [ratio, bitOn, a] using hc.1.2.trans hl
      obtain ⟨hl,hh⟩ := roundRatio (a*c) q hq 67108864 hmin 16777216 floorUnit (by decide)
      have hq' : (0:ℚ) < q := by exact_mod_cast hq
      have h1 : ((a*c/q : Nat):ℚ)/q ≤ (a:ℚ)/q*((c:ℚ)/q) := by
        rw [div_mul_div_comm, ← div_div, ← Nat.cast_mul]
        gcongr
      have h2 : (a:ℚ)/q*((c:ℚ)/q) ≤ ((a*c/q : Nat):ℚ)/q*expo 16777216 := by
        rw [div_mul_div_comm, ← div_div, ← Nat.cast_mul, div_mul_eq_mul_div]
        gcongr
      have hr := roundedBand mul h1 h2
      simp only [bitOn, ↓reduceIte, ratio, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at hr ⊢
      apply bandWiden hr <;> push_cast <;> ring_nf <;> rfl
    · simp only [ratio, bitOn, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.cast_add, Nat.cast_one]
      apply bandWiden ih' <;> omega

/- Each selected factor contributes at most 1000 exponent units of error.
   Each integer division loses at most 16777216 more, since the intermediate
   ratio is at least 2^26. The combined bound includes the final Q64 shift. -/
private theorem forwardBand (z : Int) (hlo : -443636 ≤ z) (hhi : z ≤ 443636) :
    Band (price z : ℚ) (64*(780414346020670 : Int) + (56292180780 : Int)*z - 336000000) (64*(780414346020670 : Int) + (56292180780 : Int)*z + 336000000) := by
  have hb := bandPow twoBand 64
  change Band (18446744073709551616:ℚ) _ _ at hb
  by_cases hz : 0 ≤ z
  · have ht := tableBand true (precision true) z.toNat (by decide) positive tablePositive
    change Band ((rawPos z.toNat : ℚ)/79228162514264337593543950336)
      ((56292180780 : Int) * (z.toNat % 524288 : Nat) - 19*16778216)
      ((56292180780 : Int) * (z.toNat % 524288 : Nat) + 19*1000) at ht
    have hm : (z.toNat % 524288 : Nat) = z.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hm, Int.toNat_of_nonneg hz] at ht
    have hh := bandMul hb ht
    have he (a : ℚ) : 18446744073709551616*(a/79228162514264337593543950336) = a/4294967296 := by ring
    rw [he] at hh
    have hp := (priceBounds z hlo hhi).1
    rw [price, ite_eq_left hz] at hp ⊢
    have hmin : MIN_SQRT_PRICE_X64.val = 4295048016 := by unfold MIN_SQRT_PRICE_X64; rfl
    rw [hmin] at hp
    obtain ⟨hl,hu⟩ := roundRatio (rawPos z.toNat) (4294967296 : Nat) (by decide) 67108864 (by omega)
      16777216 floorUnit (by decide)
    apply bandWiden (roundedBand hh hl hu) <;> omega
  · have ht := tableBand false (precision false) z.natAbs (by decide) negative tableNegative
    change Band ((rawNeg z.natAbs : ℚ)/18446744073709551616)
      (-(56292180780 : Int) * (z.natAbs % 524288 : Nat) - 19*16778216)
      (-(56292180780 : Int) * (z.natAbs % 524288 : Nat) + 19*1000) at ht
    have hm : z.natAbs % 524288 = z.natAbs := Nat.mod_eq_of_lt (by omega)
    rw [hm] at ht
    have hh := bandMul hb ht
    have he (a : ℚ) : 18446744073709551616*(a/18446744073709551616) = a := by ring
    rw [he] at hh
    rw [price, ite_eq_right hz]
    apply bandWiden hh <;> omega

/- In the logarithm loop each squaring loses less than one logarithmic unit
   to truncation. Accumulating those errors after powering avoids any appeal
   to floating-point logarithms. -/
private abbrev mant (r : Nat) : ℚ := (r:ℚ)/9223372036854775808

private theorem mantUnit : 1 + 1/(9223372036854775808:ℚ) ≤ expo 1 := by decide +kernel

private theorem raisedRound {x y : ℚ} {l h : Int} (n : Nat) (hb : Band (y^n) l h)
    (hy : 0 ≤ y) (hl : y ≤ x) (hu : x ≤ y * expo 1) : Band (x^n) l (h+n) := by
  refine ⟨hb.1.trans (pow_le_pow_left₀ hy hl _), ?_⟩
  have h := pow_le_pow_left₀ (hy.trans hl) hu n
  rw [mul_pow, expoPow, one_mul] at h
  rw [expoAdd]
  exact h.trans (mul_le_mul_of_nonneg_right hb.2 (expoPos _).le)

private theorem stepRound (r : Nat) (hr : Normal r) :
    let y := mant (advance r) * (2:ℚ)^digit r
    y ≤ (mant r)^2 ∧ (mant r)^2 ≤ y * expo 1 := by
  obtain ⟨_, hn⟩ := digit_step hr
  let s := 2^(63+digit r)
  have hs : 0 < s := by dsimp [s]; positivity
  have hmin : 9223372036854775808 ≤ r*r/s := hn.1
  obtain ⟨hl,hu⟩ := roundRatio (r*r) s hs 9223372036854775808 hmin 1 mantUnit (by decide)
  have vs : (s:ℚ) = 9223372036854775808 * (2:ℚ)^digit r := by
    dsimp only [s]; push_cast; rw [pow_add]; norm_num
  change ((advance r : ℚ)) ≤ (↑(r*r):ℚ)/s at hl
  change (↑(r*r):ℚ)/s ≤ (advance r:ℚ)*expo 1 at hu
  rw [Nat.cast_mul, vs] at hl hu
  have hd : (0:ℚ) < 9223372036854775808 * (2:ℚ)^digit r := by positivity
  have hl' := (le_div_iff₀ hd).mp hl
  have hu' := (div_le_iff₀ hd).mp hu
  dsimp only [mant]
  constructor <;> linarith

private theorem fracBand (n r : Nat) (hr : Normal r) :
    Band ((mant r)^(2^n)) ((780414346020670 : Int) * (frac n r : Int))
      ((780414346020670 : Int) * ((frac n r : Int) + 1) + 2*(2:Int)^n) := by
  induction n generalizing r with
  | zero =>
    simp only [frac, Nat.cast_zero, mul_zero, zero_add, mul_one, pow_zero, pow_one]
    have hl : (1:ℚ) ≤ mant r := by
      apply (le_div_iff₀ (by decide : (0:ℚ)<9223372036854775808)).mpr
      simpa using (show (9223372036854775808:ℚ) ≤ r by exact_mod_cast hr.1)
    have hh : mant r ≤ (2:ℚ) := by
      apply (div_le_iff₀ (by decide : (0:ℚ)<9223372036854775808)).mpr
      exact_mod_cast hr.2.le
    exact ⟨(oneBand.1.trans hl), hh.trans (twoBand.2.trans (expoMono.mpr (by decide)))⟩
  | succ n ih =>
    obtain ⟨hd,hn⟩ := digit_step hr
    let k := 2^n
    have ih' := ih _ hn
    have hd' := bandPow (bandPow twoBand (digit r)) k
    have hmul := bandMul ih' hd'
    rw [show (2:Nat)^n = k from rfl, ← mul_pow] at hmul
    obtain ⟨hl,hu⟩ := stepRound r hr
    have hy : 0 ≤ mant (advance r) * (2:ℚ)^digit r := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by decide)) (pow_nonneg (by decide) _)
    have h := raisedRound k hmul hy hl hu
    rw [← pow_mul] at h
    have hk : 2*k = 2^(n+1) := by dsimp only [k]; rw [pow_succ, mul_comm]
    rw [hk] at h
    refine bandWiden h ?_ ?_ <;> simp only [frac, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, pow_succ, k]
    · ring_nf; rfl
    · rcases Nat.eq_zero_or_pos (digit r) with he | he
      · rw [he]; push_cast; ring_nf; have := pow_nonneg (by decide : (0:Int) ≤ 2) n; omega
      · rw [show digit r = 1 by omega]; push_cast; ring_nf; omega

private theorem normRound (p : Nat) (hp : 0 < p) :
    let m := p.log2
    let y := mant (normalize p m) * (2:ℚ)^m
    y ≤ (p:ℚ) ∧ (p:ℚ) ≤ y * expo 1 := by
  let m := p.log2
  have hn := normalizes p (by omega)
  change Normal (normalize p m) at hn
  dsimp only
  change mant (normalize p m) * 2^m ≤ (p:ℚ) ∧ _
  by_cases hm : 64 ≤ m
  · let s := 2^(m-63)
    have hs : 0 < s := by dsimp [s]; positivity
    rw [normalize, ite_eq_left hm] at hn ⊢
    obtain ⟨hl,hu⟩ := roundRatio p s hs 9223372036854775808 hn.1 1 mantUnit (by decide)
    have vs : (2:ℚ)^m = 9223372036854775808 * (s:ℚ) := by
      dsimp only [s]; push_cast
      rw [show (9223372036854775808:ℚ) = 2^63 by norm_num, ← pow_add]
      congr 1; omega
    have hsp : (0:ℚ) < s := by exact_mod_cast hs
    have hl' := (le_div_iff₀ hsp).mp hl
    have hu' := (div_le_iff₀ hsp).mp hu
    change mant (p/s)*2^m ≤ (p:ℚ) ∧ (p:ℚ) ≤ mant (p/s)*2^m*expo 1
    rw [vs, mant]
    constructor <;> linarith
  · have he : mant (normalize p m) * (2:ℚ)^m = (p:ℚ) := by
      rw [normalize, ite_eq_right hm, mant]
      push_cast
      have hpow : (2:ℚ)^(63-m)*(2:ℚ)^m = 9223372036854775808 := by
        rw [← pow_add, show 63-m+m=63 by omega]; norm_num
      rw [div_mul_eq_mul_div, mul_assoc, hpow]; ring
    change _ ∧ (p:ℚ) ≤ mant (normalize p m)*2^m*expo 1
    rw [he]
    exact ⟨le_rfl, le_mul_of_one_le_right (by positivity) (by simpa [expo] using unitGt.le)⟩

private def bucket (p : Nat) : Int :=
  ((p.log2 : Int) - 64)*16384 + (frac 14 (normalize p p.log2) : Int)

private theorem logBand (p : Nat) (hp : 0 < p) (hb : p < 2^128) :
    Band ((p:ℚ)^16384) ((780414346020670 : Int)*(bucket p + 64*16384))
      ((780414346020670 : Int)*(bucket p + 64*16384 + 1) + 2200000) := by
  have hm := (Nat.log2_lt (by omega : p ≠ 0)).mpr hb
  have hn := normalizes p (by omega)
  have h1 := fracBand 14 _ hn
  have h2 := bandPow (bandPow twoBand p.log2) 16384
  have h := bandMul h1 h2
  change Band ((mant (normalize p p.log2))^16384 * ((2:ℚ)^p.log2)^16384) _ _ at h
  rw [← mul_pow] at h
  obtain ⟨hl,hu⟩ := normRound p hp
  have hy : 0 ≤ mant (normalize p p.log2) * (2:ℚ)^p.log2 := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by decide)) (pow_nonneg (by decide) _)
  apply bandWiden (raisedRound 16384 h hy hl hu) <;> dsimp only [bucket] <;> omega


private theorem endpointBounds : EndpointBounds := by
  intro z hmin hmax
  have hb := priceBounds z hmin hmax
  have lo : MIN_SQRT_PRICE_X64.val = 4295048016 := by unfold MIN_SQRT_PRICE_X64; rfl
  have hi : MAX_SQRT_PRICE_X64.val = 79226673515401279992447579055 := by unfold MAX_SQRT_PRICE_X64; rfl
  rw [lo, hi] at hb
  have forward := bandPow (forwardBand z hmin hmax) 16384
  have below := logBand (price z - 1) (by omega) (by omega)
  have atTick := logBand (price z) (by omega) (by omega)
  have hp : (((price z - 1 : Nat):ℚ))^16384 ≤ (price z : ℚ)^16384 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le (price z) 1) _
  have h1 := expoMono.mp (below.1.trans (hp.trans forward.2))
  have h2 := expoMono.mp (forward.1.trans atTick.2)
  norm_num only [Nat.cast_ofNat] at h1 h2
  constructor
  · change (bucket (price z - 1)*15609067321753075712 - 184467440737095516) / 18446744073709551616 < z
    apply (Int.ediv_lt_iff_lt_mul (by decide)).mpr
    linarith only [h1, hmin, hmax]
  · change z ≤ (bucket (price z)*15609067321753075712 + 15793534762490258745) / 18446744073709551616
    apply (Int.le_ediv_iff_mul_le (by decide)).mpr
    linarith only [h2, hmin, hmax]

end B032

open B032 in
theorem orca_whirlpool_math.math.tick_math.tick_index_from_sqrt_price_spec
    (p : Aeneas.Std.U128) (hlo : 4295048016 ≤ p.val) (hhi : p.val ≤ 79226673515401279992447579055) :
    ∃ t : Aeneas.Std.I32,
      orca_whirlpool_math.math.tick_math.tick_index_from_sqrt_price p = Aeneas.Std.Result.ok t ∧
      -443636 ≤ t.val ∧ t.val ≤ 443636 ∧
      (∃ q : Aeneas.Std.U128,
        orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t = Aeneas.Std.Result.ok q ∧
        q.val ≤ p.val) ∧
      ∀ (t' : Aeneas.Std.I32) (q' : Aeneas.Std.U128), t.val < t'.val → t'.val ≤ 443636 →
        orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t' = Aeneas.Std.Result.ok q' →
        p.val < q'.val := by
  obtain ⟨t, ht, hmin, hmax, hprice, hnext⟩ := tickFloor endpointBounds p hlo hhi
  have hq := evaluates t hmin hmax
  refine ⟨t, ht, hmin, hmax, ⟨_, hq, hprice _ hq⟩, ?_⟩
  intro t' q' hlt hmax' hq'
  let s := tick (t.val + 1)
  have hs : s.val = t.val + 1 := tickValue (by omega) (by omega)
  have hsmin : -443636 ≤ s.val := by omega
  have hsmax : s.val ≤ 443636 := by omega
  have hstep := hnext (by omega) s hs _ (evaluates s hsmin hsmax)
  rw [priceVal s hsmin hsmax] at hstep
  have hmin' : -443636 ≤ t'.val := by omega
  rw [evaluates t' hmin' hmax'] at hq'
  rw [← Result.ok_injective hq', priceVal t' hmin' hmax']
  rcases eq_or_lt_of_le (show s.val ≤ t'.val by omega) with heq | hstrict
  · exact heq ▸ hstep
  · exact hstep.trans (priceIncreasing _ _ hsmin hmax' hstrict)
