import OrcaWhirlpoolMath

open Aeneas Aeneas.Std Result ControlFlow orca_whirlpool_math
open orca_whirlpool_math.math.u256_math

namespace B030


/-- Little-endian (18446744073709551616 : Nat)-2^64 interpretation of the four limbs. -/
def toNat (x : math.u256_math.U256Muldiv) : Nat :=
  x.items.val[0]!.val + 2^64 * (x.items.val[1]!.val +
    2^64 * (x.items.val[2]!.val + 2^64 * x.items.val[3]!.val))

private def words (a b c d : Std.U64) : U256Muldiv :=
  ⟨Array.make 4#usize [a, b, c, d]⟩

private theorem loopMore (f : α → Result (ControlFlow α β)) (x y : α)
    (h : f x = ok (.cont y)) : loop f x = loop f y := by
  rw [loop.eq_1, h, bind_ok]

private theorem loopDone (f : α → Result (ControlFlow α β)) (x : α) (y : β)
    (h : f x = ok (.done y)) : loop f x = ok y := by
  rw [loop.eq_1, h, bind_ok]

private abbrev range (s e : Usize) : core.ops.range.Range Usize := ⟨s, e⟩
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

private abbrev revRange (e : Usize) : core.iter.adapters.rev.Rev (core.ops.range.Range Usize) :=
  ⟨range 0#usize e⟩
private abbrev prev := core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize)

private theorem prev0 : prev (revRange 0#usize) = ok (none, revRange 0#usize) := by
  simp only [prev, revRange, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.DoubleEndedIterator, core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.StepUsize, core.iter.range.UScalarStep, range,
    show core.cmp.PartialOrdUsize.lt 0#usize 0#usize = ok false from rfl,
    core.iter.range.UScalarStep.backward_checked, bind_ok, uncurry, Bool.false_eq_true, ↓reduceIte,
    show (1#usize).val ≤ (1#usize).val by decide, ↓reduceDIte]

private theorem prev1 : prev (revRange 1#usize) = ok (some 0#usize, revRange 0#usize) := by
  simp only [prev, revRange, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.DoubleEndedIterator, core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.StepUsize, core.iter.range.UScalarStep, range,
    show core.cmp.PartialOrdUsize.lt 0#usize 1#usize = ok true from rfl,
    core.iter.range.UScalarStep.backward_checked, bind_ok, uncurry, Bool.false_eq_true, ↓reduceIte,
    show (1#usize).val ≤ (1#usize).val by decide, ↓reduceDIte]
  rfl
private theorem prev2 : prev (revRange 2#usize) = ok (some 1#usize, revRange 1#usize) := by
  simp only [prev, revRange, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.DoubleEndedIterator, core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.StepUsize, core.iter.range.UScalarStep, range,
    show core.cmp.PartialOrdUsize.lt 0#usize 2#usize = ok true from rfl,
    core.iter.range.UScalarStep.backward_checked, bind_ok, uncurry, Bool.false_eq_true, ↓reduceIte,
    show (1#usize).val ≤ (2#usize).val by decide, ↓reduceDIte]
  rfl
private theorem prev3 : prev (revRange 3#usize) = ok (some 2#usize, revRange 2#usize) := by
  simp only [prev, revRange, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.DoubleEndedIterator, core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.StepUsize, core.iter.range.UScalarStep, range,
    show core.cmp.PartialOrdUsize.lt 0#usize 3#usize = ok true from rfl,
    core.iter.range.UScalarStep.backward_checked, bind_ok, uncurry, Bool.false_eq_true, ↓reduceIte,
    show (1#usize).val ≤ (3#usize).val by decide, ↓reduceDIte]
  rfl
private theorem prev4 : prev (revRange 4#usize) = ok (some 3#usize, revRange 3#usize) := by
  simp only [prev, revRange, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.DoubleEndedIterator, core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.StepUsize, core.iter.range.UScalarStep, range,
    show core.cmp.PartialOrdUsize.lt 0#usize 4#usize = ok true from rfl,
    core.iter.range.UScalarStep.backward_checked, bind_ok, uncurry, Bool.false_eq_true, ↓reduceIte,
    show (1#usize).val ≤ (4#usize).val by decide, ↓reduceDIte]
  rfl

private def joinWords (hi lo : Std.U64) : Std.U128 :=
  ⟨((hi.bv.zeroExtend 128) <<< 64) ||| (lo.bv.zeroExtend 128)⟩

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


private theorem words_cases (x : U256Muldiv) :
    ∃ a b c d, x = words a b c d := by
  obtain ⟨arr⟩ := x
  have h : arr.val.length = 4 := arr.property
  generalize he : arr.val = l at h
  obtain _ | ⟨a,l⟩ := l 
  · simp at h
  obtain _ | ⟨b,l⟩ := l 
  · simp at h
  obtain _ | ⟨c,l⟩ := l 
  · simp at h
  obtain _ | ⟨d,l⟩ := l 
  · simp at h
  obtain _ | ⟨e,l⟩ := l
  · exact ⟨a,b,c,d, congrArg U256Muldiv.mk ((Aeneas.Std.Array.eq_iff _ _).2 he)⟩
  · simp at h

private theorem toNat_words (a b c d : Std.U64) :
    toNat (words a b c d) = a.val + (18446744073709551616 : Nat)*(b.val + (18446744073709551616 : Nat)*(c.val + (18446744073709551616 : Nat)*d.val)) := rfl

private def lengthWords (a b c d : Std.U64) : Usize :=
  if d != 0#u64 then 4#usize else if c != 0#u64 then 3#usize else
  if b != 0#u64 then 2#usize else if a != 0#u64 then 1#usize else 0#usize

private theorem count (a b c d : Std.U64) :
    (words a b c d).num_words = ok (lengthWords a b c d) := by
  have start : ((words a b c d).items.to_slice.len) = 4#usize :=
    UScalar.eq_of_val_eq rfl
  simp only [U256Muldiv.num_words, lift, bind_ok, start,
    core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default,
    U256Muldiv.num_words_loop, lengthWords]
  by_cases hd : (d != 0#u64) = true
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    apply loopDone
    simp only [U256Muldiv.num_words_loop.body, prev4, uncurry, bind_ok, index3, hd, Bool.false_eq_true, ↓reduceIte, show 3#usize + 1#usize = ok 4#usize from incIndex _ _ rfl]
  · refine (loopMore _ _ (revRange 3#usize) ?_).trans ?_
    · simp only [U256Muldiv.num_words_loop.body, prev4, uncurry, bind_ok, index3, hd, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : (c != 0#u64) = true
    · simp only [hd, hc, Bool.false_eq_true, ↓reduceIte]
      apply loopDone
      simp only [U256Muldiv.num_words_loop.body, prev3, uncurry, bind_ok, index2, hc, Bool.false_eq_true, ↓reduceIte, show 2#usize + 1#usize = ok 3#usize from incIndex _ _ rfl]
    · refine (loopMore _ _ (revRange 2#usize) ?_).trans ?_
      · simp only [U256Muldiv.num_words_loop.body, prev3, uncurry, bind_ok, index2, hc, Bool.false_eq_true, ↓reduceIte]
      by_cases hb : (b != 0#u64) = true
      · simp only [hd, hc, hb, Bool.false_eq_true, ↓reduceIte]
        apply loopDone
        simp only [U256Muldiv.num_words_loop.body, prev2, uncurry, bind_ok, index1, hb, Bool.false_eq_true, ↓reduceIte, show 1#usize + 1#usize = ok 2#usize from incIndex _ _ rfl]
      · refine (loopMore _ _ (revRange 1#usize) ?_).trans ?_
        · simp only [U256Muldiv.num_words_loop.body, prev2, uncurry, bind_ok, index1, hb, Bool.false_eq_true, ↓reduceIte]
        by_cases ha : (a != 0#u64) = true
        · simp only [hd, hc, hb, ha, Bool.false_eq_true, ↓reduceIte]
          apply loopDone
          simp only [U256Muldiv.num_words_loop.body, prev1, uncurry, bind_ok, index0, ha, Bool.false_eq_true, ↓reduceIte, show 0#usize + 1#usize = ok 1#usize from incIndex _ _ rfl]
        · refine (loopMore _ _ (revRange 0#usize) ?_).trans ?_
          · simp only [U256Muldiv.num_words_loop.body, prev1, uncurry, bind_ok, index0, ha, Bool.false_eq_true, ↓reduceIte]
          simp only [hd, hc, hb, ha, Bool.false_eq_true, ↓reduceIte]
          apply loopDone
          simp only [U256Muldiv.num_words_loop.body, prev0, uncurry, bind_ok]

private theorem countLow (a b : Std.U64) :
    (words a b 0#u64 0#u64).num_words =
      ok (if b != 0#u64 then 2#usize else if a != 0#u64 then 1#usize else 0#usize) := by
  simp [count, lengthWords]
private theorem downcast (a b : Std.U64) :
    (words a b 0#u64 0#u64).try_into_u128 = ok (.Ok (joinWords b a)) := by
  have h : ¬ (if b != 0#u64 then 2#usize else if a != 0#u64 then 1#usize else 0#usize) > 2#usize := by
    split
    · decide
    · split <;> decide
  simp only [U256Muldiv.try_into_u128, countLow, bind_ok, h, Bool.false_eq_true, ↓reduceIte,
    index1, index0, lift, show ∀ x : Std.U128, x <<< U64_RESOLUTION =
      ok (UScalar.mk (ty := .U128) (x.bv <<< 64)) from fun x => by unfold U64_RESOLUTION; rfl]
  rfl



private theorem copy_eq (x : U256Muldiv) : x.copy = ok x := by
  obtain ⟨a,b,c,d,rfl⟩ := words_cases x
  exact copyWords ..

private def numLimbs (x : U256Muldiv) : Usize :=
  lengthWords x.items.val[0]! x.items.val[1]! x.items.val[2]! x.items.val[3]!

private theorem numLimbs_words (a b c d : Std.U64) :
    numLimbs (words a b c d) = lengthWords a b c d := rfl

private theorem count_eq (x : U256Muldiv) : x.num_words = ok (numLimbs x) := by
  obtain ⟨a,b,c,d,rfl⟩ := words_cases x
  exact count ..

private theorem zero_word {x : Std.U64} : x = 0#u64 ↔ x.val = 0 := by
  constructor
  · rintro rfl
    rfl
  · exact fun h => UScalar.eq_of_val_eq h

private theorem length_bounds (x : U256Muldiv) :
    let n := (numLimbs x).val
    n ≤ 4 ∧ toNat x < (18446744073709551616 : Nat)^n ∧ (0 < n → (18446744073709551616 : Nat)^(n-1) ≤ toNat x) := by
  obtain ⟨a,b,c,d,rfl⟩ := words_cases x
  have a' := U64.le_max a
  have b' := U64.le_max b
  have c' := U64.le_max c
  have d' := U64.le_max d
  simp only [toNat_words, numLimbs_words, lengthWords, bne_iff_ne, ne_eq, zero_word]
  repeat' split
  all_goals norm_num [show (4#usize).val = 4 from rfl,
    show (3#usize).val = 3 from rfl, show (2#usize).val = 2 from rfl,
    show (1#usize).val = 1 from rfl, show (0#usize).val = 0 from rfl]
  all_goals omega

private def zero := words 0#u64 0#u64 0#u64 0#u64
private theorem zero_val : toNat zero = 0 := rfl

theorem divisor_pos {a b q r : U256Muldiv} {flag : Bool}
    (h : a.div b flag = ok (q,r)) : 0 < toNat b := by
  have hb := length_bounds b
  by_contra! hz
  have hn : (numLimbs b).val = 0 := by
    by_contra! hn
    have hl := hb.2.2 (by omega)
    have hp : 0 < (18446744073709551616 : Nat)^((numLimbs b).val-1) := by positivity
    omega
  have hn' : numLimbs b = 0#usize := UScalar.eq_of_val_eq hn
  simp only [U256Muldiv.div, copy_eq, newZero, count_eq, bind_ok, hn', massert,
    not_true_eq_false, ↓reduceIte, bind_fail] at h
  exact fail_not_ok h

private def Correct (a b q r : U256Muldiv) (flag : Bool) : Prop :=
  toNat q = toNat a / toNat b ∧
    toNat r = (if flag then toNat a % toNat b else 0)

private theorem asserted {b : U256Muldiv} (hb : toNat b > 0) :
    massert (numLimbs b ≠ 0#usize) = ok () := by
  have hn : numLimbs b ≠ 0#usize := by
    intro h
    have hu := (length_bounds b).2.1
    rw [h] at hu
    change toNat b < 1 at hu
    omega
  simp [massert, hn]

private theorem short_dividend {a b q r : U256Muldiv} {flag : Bool}
    (hs : numLimbs a < numLimbs b) (h : a.div b flag = ok (q,r)) :
    Correct a b q r flag := by
  have hb := divisor_pos h
  have ha := (length_bounds a).2.1
  have hh : 0 < (numLimbs b).val := by change (numLimbs a).val < (numLimbs b).val at hs; omega
  have hv : toNat a < toNat b := ha.trans_le <|
    (Nat.pow_le_pow_right (by decide : 0 < (18446744073709551616 : Nat))
      (show (numLimbs a).val ≤ (numLimbs b).val-1 by
        change (numLimbs a).val < (numLimbs b).val at hs; omega)).trans ((length_bounds b).2.2 hh)
  simp only [U256Muldiv.div, copy_eq, newZero, count_eq, bind_ok, asserted hb, hs, ↓reduceIte] at h
  constructor
  · rw [Nat.div_eq_of_lt hv]
    split at h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl
    · cases flag <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h) <;> rfl
  · cases flag
    · split at h <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h) <;> rfl
    change toNat r = toNat a % toNat b
    rw [Nat.mod_eq_of_lt hv]
    split at h
    · rename_i hn
      rw [hn] at ha
      change toNat a < 1 at ha
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      change 0 = toNat a
      omega
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl

private theorem cast_small {x : U256Muldiv} (hx : (numLimbs x).val ≤ 2) :
    ∃ v, x.try_into_u128 = ok (.Ok v) ∧ v.val = toNat x := by
  obtain ⟨a,b,c,d,rfl⟩ := words_cases x
  have eqs : d = 0#u64 ∧ c = 0#u64 := by
    simp only [numLimbs_words, lengthWords, bne_iff_ne] at hx
    by_cases hd : d = 0#u64 <;> by_cases hc : c = 0#u64 <;> simp_all
  obtain ⟨rfl,rfl⟩ := eqs
  refine ⟨_, downcast a b, ?_⟩
  rw [joinVal, toNat_words]
  change b.val * (18446744073709551616 : Nat) + a.val = a.val + (18446744073709551616 : Nat)*(b.val + (18446744073709551616 : Nat)*(0+(18446744073709551616 : Nat)*0))
  omega

private def fromSmall (x : Std.U128) := words (w x.val) (w (x.val / (18446744073709551616 : Nat))) 0#u64 0#u64

private theorem new_small (x : Std.U128) : U256Muldiv.new 0#u128 x = ok (fromSmall x) := by
  simp only [U256Muldiv.new, lowWord, highWord, bind_ok]
  rfl

private theorem fromSmall_val (x : Std.U128) : toNat (fromSmall x) = x.val := by
  have := U128.le_max x
  rw [fromSmall, toNat_words, wval, wval]
  change _ + (18446744073709551616 : Nat) * (_ + (18446744073709551616 : Nat) * (0 + (18446744073709551616 : Nat) * 0)) = _
  omega

private theorem small_division {a b q r : U256Muldiv} {flag : Bool}
    (hs : (numLimbs a).val ≤ 2) (h : a.div b flag = ok (q,r)) :
    Correct a b q r flag := by
  by_cases hlt : numLimbs a < numLimbs b
  · exact short_dividend hlt h
  have hb := divisor_pos h
  have hbl : (numLimbs b).val ≤ (numLimbs a).val := Nat.le_of_not_gt hlt
  have hp : (numLimbs b).val ≠ 0 := by
    intro hz
    have hu := (length_bounds b).2.1
    rw [hz, pow_zero] at hu
    omega
  have haz : numLimbs a ≠ 0#usize := by
    intro heq
    rw [heq] at hbl
    change (numLimbs b).val ≤ 0 at hbl
    omega
  have ha3 : numLimbs a < 3#usize := Nat.lt_succ_of_le hs
  obtain ⟨v, hv, hva⟩ := cast_small hs
  obtain ⟨d, hd, hdb⟩ := cast_small (hbl.trans hs)
  obtain ⟨quot, hquot, hqv⟩ := UScalar.div_spec v (y := d) (by omega)
  let remn : Std.U128 := ⟨v.bv % d.bv⟩
  have hrem : v % d = ok remn := by
    change UScalar.rem v d = _
    simp [UScalar.rem, show d.val ≠ 0 by omega, remn]
  have hrv : remn.val = v.val % d.val := BitVec.toNat_umod ..
  simp only [U256Muldiv.div, copy_eq, newZero, count_eq, bind_ok, asserted hb, haz, hlt, ha3,
    ↓reduceIte, hv, hd, core.result.Result.unwrap, hquot] at h
  cases flag <;> simp only [Bool.false_eq_true, ↓reduceIte, hrem, bind_ok, new_small,
    Result.ok.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl,rfl⟩ := h
  · exact ⟨by rw [fromSmall_val, hqv, hva, hdb], rfl⟩
  · exact ⟨by rw [fromSmall_val, hqv, hva, hdb], by simp only [↓reduceIte, fromSmall_val, hrv, hva, hdb]⟩


private theorem idx_cases (j : Usize) (hj : j.val < 4) :
    j = 0#usize ∨ j = 1#usize ∨ j = 2#usize ∨ j = 3#usize := by
  have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
  rcases h with h | h | h | h
  · exact Or.inl (UScalar.eq_of_val_eq h)
  · exact Or.inr (.inl (UScalar.eq_of_val_eq h))
  · exact Or.inr (.inr (.inl (UScalar.eq_of_val_eq h)))
  · exact Or.inr (.inr (.inr (UScalar.eq_of_val_eq h)))

private def digit (x : U256Muldiv) (j : Usize) : Std.U64 := x.items.val[j.val]!

private theorem get_digit (x : U256Muldiv) (j : Usize) (hj : j.val < 4) :
    x.get_word j = ok (digit x j) := by
  obtain ⟨a,b,c,d,rfl⟩ := words_cases x
  rcases idx_cases j hj with rfl | rfl | rfl | rfl <;> rfl

private theorem castWord (wrd : Std.U64) : (UScalar.cast .U128 wrd).val = wrd.val :=
  BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 128) ..

private theorem get_wide (x : U256Muldiv) (j : Usize) (hj : j.val < 4) :
    x.get_word_u128 j = ok (UScalar.cast .U128 (digit x j)) := by
  have h := get_digit x j hj
  unfold U256Muldiv.get_word at h
  simp [U256Muldiv.get_word_u128, h]

private theorem digit_val (x : U256Muldiv) (j : Usize) (hj : j.val < 4) :
    (digit x j).val = toNat x / (18446744073709551616 : Nat)^j.val % (18446744073709551616 : Nat) := by
  obtain ⟨a,b,c,d,rfl⟩ := words_cases x
  have ha := U64.le_max a
  have hb := U64.le_max b
  have hc := U64.le_max c
  have hd := U64.le_max d
  rw [toNat_words]
  rcases idx_cases j hj with rfl | rfl | rfl | rfl
  · change a.val = _ / (18446744073709551616 : Nat)^0 % (18446744073709551616 : Nat)
    omega
  · change b.val = _ / (18446744073709551616 : Nat)^1 % (18446744073709551616 : Nat)
    omega
  · change c.val = _ / (18446744073709551616 : Nat)^2 % (18446744073709551616 : Nat)
    omega
  · change d.val = _ / (18446744073709551616 : Nat)^3 % (18446744073709551616 : Nat)
    omega

private theorem put_digit (x : U256Muldiv) (j : Usize) (hj : j.val < 4) (v : Std.U64) :
    ∃ y, x.update_word j v = ok y ∧
      toNat y + (digit x j).val * (18446744073709551616 : Nat)^j.val = toNat x + v.val * (18446744073709551616 : Nat)^j.val := by
  obtain ⟨a,b,c,d,rfl⟩ := words_cases x
  rcases idx_cases j hj with rfl | rfl | rfl | rfl
  · refine ⟨words v b c d, by simp only [U256Muldiv.update_word, update0, bind_ok], ?_⟩
    rw [toNat_words, toNat_words]
    change _ + a.val * (18446744073709551616 : Nat)^0 = _ + v.val * (18446744073709551616 : Nat)^0
    omega
  · refine ⟨words a v c d, by simp only [U256Muldiv.update_word, update1, bind_ok], ?_⟩
    rw [toNat_words, toNat_words]
    change _ + b.val * (18446744073709551616 : Nat)^1 = _ + v.val * (18446744073709551616 : Nat)^1
    omega
  · refine ⟨words a b v d, by simp only [U256Muldiv.update_word, update2, bind_ok], ?_⟩
    rw [toNat_words, toNat_words]
    change _ + c.val * (18446744073709551616 : Nat)^2 = _ + v.val * (18446744073709551616 : Nat)^2
    omega
  · refine ⟨words a b c v, by simp only [U256Muldiv.update_word, update3, bind_ok], ?_⟩
    rw [toNat_words, toNat_words]
    change _ + d.val * (18446744073709551616 : Nat)^3 = _ + v.val * (18446744073709551616 : Nat)^3
    omega

private theorem mulFits (x y : Nat) (hx : x < (18446744073709551616 : Nat)*(18446744073709551616 : Nat)) (hy : y < (18446744073709551616 : Nat)*(18446744073709551616 : Nat))
    (hp : x*y < (18446744073709551616 : Nat)*(18446744073709551616 : Nat)) : (u x) * (u y) = ok (u (x*y)) := by
  change UScalar.tryMk .U128 ((u x).val * (u y).val) = _
  simp only [uval, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, UScalar.tryMk,
    UScalar.tryMkOpt, UScalar.check_bounds, show 2^UScalarTy.U128.numBits = (18446744073709551616 : Nat)*(18446744073709551616 : Nat) from rfl,
    hp, decide_true, ↓reduceDIte, Result.ofOption]
  apply congrArg ok
  exact UScalar.eq_of_val_eq (Nat.mod_eq_of_lt hp).symm


private def singleIteration (a b quotient : U256Muldiv) (j : Usize) (k : Std.U128) :
    Result (U256Muldiv × Std.U128) := do
      let i ← lo k
      let v ← a.get_word j
      let d1 ← hi_lo i v
      let d2 ← b.get_word_u128 0#usize
      let q ← d1 / d2
      let p ← d2 * q
      let k1 ← d1 - p
      let w ← lo q
      let z ← quotient.update_word j w
      ok (z,k1)

private theorem single_step {a b quotient : U256Muldiv} {j : Usize} (hj : j.val < 4)
    (k : Std.U128) (hb : toNat b < (18446744073709551616 : Nat)) (hk : k.val < toNat b)
    (prevQ : (digit quotient j).val = 0) :
    let n := k.val * (18446744073709551616 : Nat) + (digit a j).val
    ∃ quo remn, singleIteration a b quotient j k = ok (quo,remn) ∧
      toNat quo = toNat quotient + (n / toNat b) * (18446744073709551616 : Nat)^j.val ∧ remn.val = n % toNat b := by
  dsimp only
  let v := digit a j
  let dv := UScalar.cast .U128 (digit b 0#usize)
  let n := joinWords (w k.val) v
  have hv := U64.le_max v
  have hnv : n.val = k.val * (18446744073709551616 : Nat) + v.val := by
    rw [joinVal, wval, Nat.mod_eq_of_lt (hk.trans hb)]
  have hdv : dv.val = toNat b := by
    rw [castWord, digit_val _ _ (by decide)]
    change _ / 1 % (18446744073709551616 : Nat) = _
    rw [Nat.div_one, Nat.mod_eq_of_lt hb]
  have hd : 0 < dv.val := by omega
  obtain ⟨z,hz,hzv⟩ := UScalar.div_spec n (y := dv) (by omega)
  have hprod : dv.val * z.val ≤ n.val := by
    rw [hzv, Nat.mul_comm]; exact Nat.div_mul_le_self .. 
  have hmul : dv * z = ok (u (dv.val*z.val)) := by
    have hn := U128.le_max n
    have h := mulFits _ _ dv.hBounds z.hBounds (by omega : dv.val*z.val < (18446744073709551616 : Nat)*(18446744073709551616 : Nat))
    rwa [uEq, uEq] at h
  let prod := u (dv.val*z.val)
  have hp : prod.val = dv.val*z.val := Nat.mod_eq_of_lt (hprod.trans_lt n.hBounds)
  have hsub : n - prod = ok (u (n.val - prod.val)) := by
    change UScalar.sub n prod = _
    simp [UScalar.sub, show ¬ n.val < prod.val by omega, u]
  have hzlt : z.val < (18446744073709551616 : Nat) := by
    rw [hzv, Nat.div_lt_iff_lt_mul hd, hnv, hdv]
    have hh := Nat.mul_le_mul_right (18446744073709551616 : Nat) (show k.val+1 ≤ toNat b by omega)
    rw [Nat.mul_comm (18446744073709551616 : Nat)]
    omega
  obtain ⟨quo,hu,huv⟩ := put_digit quotient j hj (w z.val)
  refine ⟨quo, u (n.val - prod.val), ?_, ?_, ?_⟩
  · unfold singleIteration
    change dv * z = ok prod at hmul
    dsimp only [dv,n,v] at hz hmul hsub
    simp only [lowWord, get_digit a j hj, get_wide b 0#usize (by decide), hilo, hz, hmul, hsub,
      hu, bind_ok]
    rfl
  · rw [prevQ, zero_mul, Nat.add_zero, wval, Nat.mod_eq_of_lt hzlt,
      hzv, hdv, hnv] at huv
    exact huv
  · have hn := U128.le_max n
    rw [uval, Nat.mod_eq_of_lt (by omega : n.val-prod.val < (18446744073709551616 : Nat)*(18446744073709551616 : Nat)), hp, hzv]
    have h := Nat.div_add_mod n.val dv.val
    rw [← hnv, ← hdv]
    omega


private theorem prev_succ {e : Usize} (he : e.val ≤ 4) (hp : 0 < e.val) :
    ∃ j : Usize, e.val = j.val + 1 ∧
      prev (revRange e) = ok (some j, revRange j) := by
  have hd : e.val = 1 ∨ e.val = 2 ∨ e.val = 3 ∨ e.val = 4 := by omega
  rcases hd with h | h | h | h
  · obtain rfl : e = 1#usize := UScalar.eq_of_val_eq h
    exact ⟨0#usize, rfl, prev1⟩
  · obtain rfl : e = 2#usize := UScalar.eq_of_val_eq h
    exact ⟨1#usize, rfl, prev2⟩
  · obtain rfl : e = 3#usize := UScalar.eq_of_val_eq h
    exact ⟨2#usize, rfl, prev3⟩
  · obtain rfl : e = 4#usize := UScalar.eq_of_val_eq h
    exact ⟨3#usize, rfl, prev4⟩

private theorem single_body (a b quotient : U256Muldiv) (e j : Usize) (k : Std.U128)
    (hp : prev (revRange e) = ok (some j, revRange j)) (y : U256Muldiv) (v : Std.U128)
    (h : singleIteration a b quotient j k = ok (y,v)) :
    U256Muldiv.div_loop0.body b a (revRange e) quotient k = ok (cont (revRange j,y,v)) := by
  simp only [U256Muldiv.div_loop0.body, hp, bind_ok, uncurry]
  have hh := congrArg (fun m => Aeneas.Std.bind m (fun z : U256Muldiv × Std.U128 =>
    ok (cont (revRange j,z.1,z.2) : ControlFlow _ (U256Muldiv × Std.U128)))) h
  simpa only [singleIteration, Aeneas.Std.bind_assoc, bind_ok] using hh

private theorem single_loop (e : Usize) (a b Q : U256Muldiv) (k : Std.U128) (qp : Nat)
    (he : e.val ≤ 4) (hb : toNat b < (18446744073709551616 : Nat)) (hk : k.val < toNat b)
    (hq : toNat Q = qp * (18446744073709551616 : Nat)^e.val) (ha : toNat a / (18446744073709551616 : Nat)^e.val = toNat b * qp + k.val) :
    ∃ q v, U256Muldiv.div_loop0 (revRange e) b a Q k = ok (q,v) ∧
      toNat a = toNat b * toNat q + v.val ∧ v.val < toNat b := by
  by_cases hz : e.val = 0
  · obtain rfl : e = 0#usize := UScalar.eq_of_val_eq hz
    refine ⟨Q,k,?_,?_,hk⟩
    · unfold U256Muldiv.div_loop0
      apply loopDone
      simp only [U256Muldiv.div_loop0.body, uncurry, prev0, bind_ok]
    · change toNat Q = qp*1 at hq
      change toNat a / 1 = _ at ha
      simpa [hq] using ha
  obtain ⟨j,hj,hprev⟩ := prev_succ he (by omega)
  have hj4 : j.val < 4 := by omega
  let B := (18446744073709551616 : Nat)^j.val
  have hB : 0 < B := by dsimp [B]; positivity
  have pw : (18446744073709551616 : Nat)^e.val = (18446744073709551616 : Nat) * B := by rw [hj, pow_succ]; exact Nat.mul_comm .. 
  have qdigit : (digit Q j).val = 0 := by
    rw [digit_val Q j hj4, hq, pw, ← Nat.mul_assoc, Nat.mul_div_cancel _ hB,
      Nat.mul_mod_left]
  obtain ⟨Y,K,hs,hy,hkv⟩ := single_step (a := a) (b := b) hj4 k hb hk qdigit
  let n := k.val*(18446744073709551616 : Nat) + (digit a j).val
  change K.val = n % toNat b at hkv
  let qp' := qp*(18446744073709551616 : Nat) + n/toNat b
  have qnext : toNat Y = qp' * B := by rw [hy, hq, pw]; dsimp [qp',n,B]; ring
  have anext : toNat a / B = toNat b * qp' + K.val := by
    have hv := Nat.div_add_mod (toNat a / B) (18446744073709551616 : Nat)
    have dv : toNat a / B / (18446744073709551616 : Nat) = toNat a / (18446744073709551616 : Nat)^e.val := by rw [Nat.div_div_eq_div_mul, pw, Nat.mul_comm (18446744073709551616 : Nat)]
    rw [dv, ha, ← digit_val a j hj4] at hv
    have hr := Nat.div_add_mod n (toNat b)
    rw [hkv]
    dsimp only [qp']
    rw [Nat.mul_add, Nat.add_assoc, hr]
    dsimp [n]
    linarith only [hv]
  obtain ⟨q,v,hloop,hval,hlt⟩ := single_loop j a b Y K qp' (by omega) hb
    (hkv ▸ Nat.mod_lt _ (by omega)) qnext anext
  refine ⟨q,v,?_,hval,hlt⟩
  unfold U256Muldiv.div_loop0 at hloop ⊢
  refine (loopMore _ _ (revRange j,Y,K) ?_).trans hloop
  exact single_body a b Q e j k hprev Y K hs
termination_by e.val

private theorem one_limb_division {a b q r : U256Muldiv} {flag : Bool}
    (hb1 : numLimbs b = 1#usize) (h : a.div b flag = ok (q,r)) : Correct a b q r flag := by
  by_cases small : (numLimbs a).val ≤ 2
  · exact small_division small h
  have hpos := divisor_pos h
  obtain ⟨hl,hu,_⟩ := length_bounds a
  have hbl := (length_bounds b).2.1
  rw [hb1] at hbl
  change toNat b < (18446744073709551616 : Nat) at hbl
  have hnz : numLimbs a ≠ 0#usize := by
    intro hz
    rw [hz] at small
    exact small (by decide)
  have hlt : ¬ numLimbs a < numLimbs b := by rw [hb1]; change ¬ (numLimbs a).val < 1; omega
  have h3 : ¬ numLimbs a < 3#usize := by change ¬ (numLimbs a).val < 3; omega
  obtain ⟨Q,K,hloop,hval,hk⟩ := single_loop (numLimbs a) a b zero 0#u128 0 hl hbl hpos
    (by simp [zero_val]) (by rw [Nat.div_eq_of_lt hu]; simp)
  have hq : toNat Q = toNat a / toNat b := by
    rw [hval, Nat.mul_add_div hpos, Nat.div_eq_of_lt hk, Nat.add_zero]
  have hr : K.val = toNat a % toNat b := by rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  change U256Muldiv.div_loop0 _ _ _ (words 0#u64 0#u64 0#u64 0#u64) _ = _ at hloop
  simp only [U256Muldiv.div, copy_eq, newZero, count_eq, bind_ok, asserted hpos, hnz, hlt, h3, show ¬ numLimbs a < 1#usize by rwa [hb1] at hlt, hb1, show massert (¬ 1#usize = 0#usize) = ok () from rfl,
    ↓reduceIte, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, hloop, uncurry] at h
  cases flag <;> simp only [Bool.false_eq_true, ↓reduceIte, new_small, bind_ok,
    Result.ok.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl,rfl⟩ := h
  · exact ⟨hq, rfl⟩
  · exact ⟨hq, (fromSmall_val K).trans hr⟩


private theorem bind_inv {m : Result α} {f : α → Result β} {z : β}
    (h : Aeneas.Std.bind m f = ok z) : ∃ v, m = ok v ∧ f v = ok z := by
  cases m <;> simp_all

private theorem add_val {ty} {x y z : UScalar ty} (h : x + y = ok z) :
    z.val = x.val + y.val := by
  have hh := UScalar.add_equiv x y
  rw [h, Result.match.ok] at hh
  exact hh.2.1

private theorem sub_val {ty} {x y z : UScalar ty} (h : x - y = ok z) :
    x.val = z.val + y.val := by
  have hh := UScalar.sub_equiv x y
  rw [h, Result.match.ok] at hh
  exact hh.2.1

private theorem mul_val {ty} {x y z : UScalar ty} (h : x * y = ok z) :
    z.val = x.val * y.val := by
  change UScalar.mul x y = ok z at h
  have hh := UScalar.mul_equiv x y
  rw [h, Result.match.ok] at hh
  exact hh.2.1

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


private theorem nextEq (e : Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize (range e e) =
      ok (none,range e e) := by
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, range,
    show core.cmp.PartialOrdUsize.lt e e = ok false from by
      change ok (decide (e.val < e.val)) = _; simp, bind_ok]
  rfl

private theorem keep_head (x y : U256Muldiv) (j end_ : Usize) (v : Std.U64)
    (hj : j.val < end_.val) (he : end_.val ≤ 4) (h : x.update_word j v = ok y) :
    toNat y / (18446744073709551616 : Nat)^end_.val = toNat x / (18446744073709551616 : Nat)^end_.val := by
  obtain ⟨a,b,c,d,rfl⟩ := words_cases x
  have ha := U64.le_max a
  have hb := U64.le_max b
  have hc := U64.le_max c
  have hd := U64.le_max d
  have hv := U64.le_max v
  rcases idx_cases j (by omega) with rfl | rfl | rfl | rfl
  · have hy : y = words v b c d := (Result.ok_injective (by simpa only [U256Muldiv.update_word, update0, bind_ok] using h)).symm
    rw [hy, toNat_words, toNat_words]
    change 0 < end_.val at hj
    have hn : end_.val = 1 ∨ end_.val = 2 ∨ end_.val = 3 ∨ end_.val = 4 := by omega
    rcases hn with h | h | h | h <;> rw [h] <;> omega
  · have hy : y = words a v c d := (Result.ok_injective (by simpa only [U256Muldiv.update_word, update1, bind_ok] using h)).symm
    rw [hy, toNat_words, toNat_words]
    change 1 < end_.val at hj
    have hn : end_.val = 1 ∨ end_.val = 2 ∨ end_.val = 3 ∨ end_.val = 4 := by omega
    rcases hn with h | h | h | h <;> rw [h] <;> omega
  · have hy : y = words a b v d := (Result.ok_injective (by simpa only [U256Muldiv.update_word, update2, bind_ok] using h)).symm
    rw [hy, toNat_words, toNat_words]
    change 2 < end_.val at hj
    have hn : end_.val = 1 ∨ end_.val = 2 ∨ end_.val = 3 ∨ end_.val = 4 := by omega
    rcases hn with h | h | h | h <;> rw [h] <;> omega
  · have hy : y = words a b c v := (Result.ok_injective (by simpa only [U256Muldiv.update_word, update3, bind_ok] using h)).symm
    rw [hy, toNat_words, toNat_words]
    change 3 < end_.val at hj
    have hn : end_.val = 1 ∨ end_.val = 2 ∨ end_.val = 3 ∨ end_.val = 4 := by omega
    rcases hn with h | h | h | h <;> rw [h] <;> omega

private theorem get_val {x : U256Muldiv} {i : Usize} {v : Std.U128} (hi : i.val < 4)
    (h : x.get_word_u128 i = ok v) : v.val = (digit x i).val := by
  rw [get_wide _ _ hi, Result.ok.injEq] at h
  subst v
  exact castWord ..

private theorem put_val {x y : U256Muldiv} {i : Usize} {v : Std.U64} (hi : i.val < 4)
    (h : x.update_word i v = ok y) :
    toNat y + (digit x i).val * (18446744073709551616 : Nat)^i.val = toNat x + v.val * (18446744073709551616 : Nat)^i.val := by
  obtain ⟨y',h',hv⟩ := put_digit x i hi v
  rw [h, Result.ok.injEq] at h'
  exact h' ▸ hv

private theorem shift64 (x : Std.U128) : x >>> U64_RESOLUTION = ok (u (x.val/(18446744073709551616 : Nat))) :=
  high128 x

private theorem shr64cast (x : Std.U128) :
    (UScalar.cast .U64 (u (x.val/(18446744073709551616 : Nat)))).val = x.val / (18446744073709551616 : Nat) := by
  have hx := U128.le_max x
  change ((BitVec.ofNat 128 (x.val/(18446744073709551616 : Nat))).setWidth 64).toNat = _
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem borrow_arith (p k z q : Nat) (hp : p + k ≤ q*(18446744073709551616 : Nat)) (hq : q < (18446744073709551616 : Nat))
    (hk : k ≤ q) (hz : z < (18446744073709551616 : Nat)) :
    let t := ((z + ((18446744073709551616 : Nat)*(18446744073709551616 : Nat)-k)) % ((18446744073709551616 : Nat)*(18446744073709551616 : Nat)) + ((18446744073709551616 : Nat)*(18446744073709551616 : Nat) - (p%(18446744073709551616 : Nat)))) % ((18446744073709551616 : Nat)*(18446744073709551616 : Nat))
    let c := (p/(18446744073709551616 : Nat) + ((18446744073709551616 : Nat) - t/(18446744073709551616 : Nat))) % (18446744073709551616 : Nat)
    t%(18446744073709551616 : Nat) + k + p = z + c*(18446744073709551616 : Nat) ∧ c ≤ q := by
  dsimp only
  omega


private abbrev Rng := core.ops.range.Range Usize

private theorem smallIndex (n : Nat) (hn : n ≤ 4) : ∃ i : Usize, i.val = n := by
  have hd : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0#usize,rfl⟩
  · exact ⟨1#usize,rfl⟩
  · exact ⟨2#usize,rfl⟩
  · exact ⟨3#usize,rfl⟩
  · exact ⟨4#usize,rfl⟩

private theorem iterateRange {σ τ : Type}
    (body : Rng → σ → Result (ControlFlow (Rng × σ) τ))
    (e : Usize) (he : e.val ≤ 4) (I : Usize → σ → Prop) (P : τ → Prop)
    (stop : ∀ s, I e s → ∀ t, body (range e e) s = ok (done t) → P t)
    (stopForm : ∀ s, ∃ t, body (range e e) s = ok (done t))
    (more : ∀ i s j, i.val < e.val → i.val+1 = j.val → I i s →
      ∀ c, body (range i e) s = ok c → ∃ s', c = cont (range j e,s') ∧ I j s')
    (i : Usize) (s : σ) (hi : i.val ≤ e.val) (inv : I i s)
    (t : τ) (h : loop (fun (r,v) => body r v) (range i e,s) = ok t) : P t := by
  rw [loop.eq_1] at h
  dsimp only [uncurry] at h
  obtain ⟨c,hc,h⟩ := bind_inv h
  by_cases hlt : i.val < e.val
  · obtain ⟨j,hj⟩ := smallIndex (i.val+1) (by omega)
    obtain ⟨s',rfl,hs⟩ := more i s j hlt hj.symm inv c hc
    exact iterateRange body e he I P stop stopForm more j s' (by omega) hs t h
  · obtain rfl : i = e := UScalar.eq_of_val_eq (by omega)
    obtain ⟨v,hv⟩ := stopForm s
    rw [hv, Result.ok.injEq] at hc
    subst c
    have h' := Result.ok_injective h
    exact h' ▸ stop s inv v hv
termination_by e.val - i.val

private theorem digit_split (d : U256Muldiv) (i j : Usize) (hi : i.val < 4)
    (hij : j.val = i.val+1) :
    toNat d % (18446744073709551616 : Nat)^j.val = toNat d % (18446744073709551616 : Nat)^i.val + (digit d i).val * (18446744073709551616 : Nat)^i.val := by
  rw [hij, pow_succ, digit_val d i hi, Nat.mod_mul, Nat.mul_comm ((18446744073709551616 : Nat)^i.val)]

private theorem sub_body {index i j e limit : Usize} {d x : U256Muldiv} {q k : Std.U128}
    (hi : i.val < e.val) (hj : i.val+1 = j.val) (hl : limit.val = index.val+e.val)
    (he : limit.val ≤ 4) (hq : q.val < (18446744073709551616 : Nat)) (hk : k.val ≤ q.val)
    {c} (hc : div_loop_loop1.body index d q (range i e) x k = ok c) :
    ∃ y v, c = cont (range j e,y,v) ∧ v.val ≤ q.val ∧
      toNat y + (k.val + q.val * (digit d i).val) * (18446744073709551616 : Nat)^(index.val+i.val) =
        toNat x + v.val * ((18446744073709551616 : Nat) * (18446744073709551616 : Nat)^(index.val+i.val)) ∧
      toNat y / (18446744073709551616 : Nat)^limit.val = toNat x / (18446744073709551616 : Nat)^limit.val := by
  simp only [div_loop_loop1.body, nextLt i e j hi hj, bind_ok, uncurry, lift, low128, lowWord,
    shift64] at hc
  obtain ⟨dw,hd,hc⟩ := bind_inv hc
  obtain ⟨p,hp,hc⟩ := bind_inv hc
  obtain ⟨pos,hpos,hc⟩ := bind_inv hc
  obtain ⟨xw,hx,hc⟩ := bind_inv hc
  obtain ⟨y,hy,hc⟩ := bind_inv hc
  have vp := add_val hpos
  have hi4 : i.val < 4 := by omega
  have hp4 : pos.val < 4 := by omega
  have vdw := get_val hi4 hd
  have vxw := get_val hp4 hx
  have vprod := mul_val hp
  let t := core.num.U128.wrapping_sub (core.num.U128.wrapping_sub xw k) (u (p.val % (18446744073709551616 : Nat)))
  let carry := core.num.U64.wrapping_sub (UScalar.cast .U64 (u (p.val/(18446744073709551616 : Nat))))
    (UScalar.cast .U64 (u (t.val/(18446744073709551616 : Nat))))
  let v := UScalar.cast .U128 carry
  refine ⟨y,v, (Result.ok_injective hc).symm, ?_, ?_, keep_head _ _ _ _ _ (by omega) he hy⟩
  all_goals
    have vh := U64.le_max (digit d i)
    have xh := U64.le_max (digit x pos)
    have hpk : p.val + k.val ≤ q.val * (18446744073709551616 : Nat) := by
      rw [vprod,vdw]
      nlinarith only [Nat.mul_le_mul_left q.val (by omega : (digit d i).val+1 ≤ (18446744073709551616 : Nat)), hk]
    have ar := borrow_arith p.val k.val xw.val q.val hpk hq hk (by omega)
    have ht : t.val = ((xw.val + ((18446744073709551616 : Nat)*(18446744073709551616 : Nat)-k.val))%((18446744073709551616 : Nat)*(18446744073709551616 : Nat)) +
        ((18446744073709551616 : Nat)*(18446744073709551616 : Nat) - p.val%(18446744073709551616 : Nat)))%((18446744073709551616 : Nat)*(18446744073709551616 : Nat)) := by
      dsimp only [t]
      simp only [core.num.U128.wrapping_sub_val_eq, uval, Nat.mod_eq_of_lt
        (by omega : p.val%(18446744073709551616 : Nat) < (18446744073709551616 : Nat)*(18446744073709551616 : Nat))]
      rw [UScalar.size_def]; rfl
    have vc : v.val = (p.val/(18446744073709551616 : Nat) + ((18446744073709551616 : Nat)-t.val/(18446744073709551616 : Nat)))%(18446744073709551616 : Nat) := by
      rw [castWord, core.num.U64.wrapping_sub_val_eq, shr64cast, shr64cast]
      rw [UScalar.size_def]; rfl
    dsimp only at ar
    rw [← ht, ← vc] at ar
  · exact ar.2
  · have hput := put_val hp4 hy
    change toNat y + _ * (18446744073709551616 : Nat)^pos.val = toNat x + (w t.val).val * (18446744073709551616 : Nat)^pos.val at hput
    rw [wval, vp] at hput
    rw [vxw,vprod,vdw] at ar
    have hz := congrArg (· * (18446744073709551616 : Nat)^(index.val+i.val)) ar.1
    linarith only [hput,hz]


private theorem subtract_loop {index e limit : Usize} {d a y : U256Muldiv} {q v : Std.U128}
    (hl : limit.val = index.val+e.val) (he : limit.val ≤ 4) (hq : q.val < (18446744073709551616 : Nat))
    (hd : toNat d < (18446744073709551616 : Nat)^e.val)
    (h : div_loop_loop1 (range 0#usize e) index a d q 0#u128 = ok (y,v)) :
    toNat y + q.val*toNat d*(18446744073709551616 : Nat)^index.val = toNat a + v.val*(18446744073709551616 : Nat)^limit.val ∧
      toNat y / (18446744073709551616 : Nat)^limit.val = toNat a / (18446744073709551616 : Nat)^limit.val ∧ v.val ≤ q.val := by
  let I (i : Usize) (s : U256Muldiv × Std.U128) :=
    s.2.val ≤ q.val ∧ toNat s.1 / (18446744073709551616 : Nat)^limit.val = toNat a / (18446744073709551616 : Nat)^limit.val ∧
    toNat s.1 + q.val*(toNat d % (18446744073709551616 : Nat)^i.val)*(18446744073709551616 : Nat)^index.val =
      toNat a + s.2.val * ((18446744073709551616 : Nat)^index.val * (18446744073709551616 : Nat)^i.val)
  let body := fun r (s : U256Muldiv × Std.U128) => div_loop_loop1.body index d q r s.1 s.2
  have endBody (s : U256Muldiv × Std.U128) : body (range e e) s = ok (done s) := by
    simp [body, div_loop_loop1.body, nextEq, uncurry]
  have H : I e (y,v) := by
    refine iterateRange body e (by omega) I (I e) ?_ (fun s => ⟨s,endBody s⟩) ?_ 0#usize (a,0#u128)
      (Nat.zero_le _) ?_ (y,v) h
    · intro s hs t ht
      rw [endBody, Result.ok.injEq, ControlFlow.done.injEq] at ht
      exact ht ▸ hs
    · intro i s j hi hj hs c hc
      obtain ⟨y',v',rfl,hv,hc',hh⟩ := sub_body hi hj hl he hq hs.1 hc
      refine ⟨(y',v'),rfl,hv,hh.trans hs.2.1,?_⟩
      have H := hs.2.2
      rw [digit_split d i j (by omega) hj.symm, ← hj, pow_succ]
      rw [pow_add] at hc'
      linarith only [hc',H]
    · change (0:Nat) ≤ _ ∧ _ = _ ∧ _ + _ * (_ % 1) * _ = _ + 0*_
      simp [Nat.mod_one]
  obtain ⟨hv,hh,hv'⟩ := H
  rw [Nat.mod_eq_of_lt hd, ← pow_add, ← hl] at hv'
  exact ⟨hv',hh,hv⟩

private theorem add_body {index i j e limit : Usize} {d x : U256Muldiv} {k t : Std.U128}
    (hi : i.val < e.val) (hj : i.val+1 = j.val) (hl : limit.val = index.val+e.val)
    (he : limit.val ≤ 4) (hk : k.val ≤ 1)
    {c} (hc : div_loop_loop2.body index d (range i e) x k t = ok c) :
    ∃ y v t', c = cont (range j e,y,v,t') ∧ v.val ≤ 1 ∧
      toNat y + v.val * ((18446744073709551616 : Nat) * (18446744073709551616 : Nat)^(index.val+i.val)) =
        toNat x + (k.val + (digit d i).val) * (18446744073709551616 : Nat)^(index.val+i.val) ∧
      toNat y / (18446744073709551616 : Nat)^limit.val = toNat x / (18446744073709551616 : Nat)^limit.val := by
  simp only [div_loop_loop2.body, nextLt i e j hi hj, bind_ok, uncurry, lift, lowWord, shift64] at hc
  obtain ⟨pos,hpos,hc⟩ := bind_inv hc
  obtain ⟨xw,hx,hc⟩ := bind_inv hc
  obtain ⟨dw,hd,hc⟩ := bind_inv hc
  obtain ⟨y,hy,hc⟩ := bind_inv hc
  have vp := add_val hpos
  have hi4 : i.val < 4 := by omega
  have hp4 : pos.val < 4 := by omega
  have vdw := get_val hi4 hd
  have vxw := get_val hp4 hx
  let z := core.num.U128.wrapping_add (core.num.U128.wrapping_add xw dw) k
  let v := u (z.val / (18446744073709551616 : Nat))
  have vh := U64.le_max (digit d i)
  have xh := U64.le_max (digit x pos)
  have zv : z.val = xw.val + dw.val + k.val := by
    dsimp only [z]
    simp only [core.num.U128.wrapping_add_val_eq, UScalar.size_def]
    change ((xw.val+dw.val)%((18446744073709551616 : Nat)*(18446744073709551616 : Nat))+k.val)%((18446744073709551616 : Nat)*(18446744073709551616 : Nat)) = _
    omega
  have cv : v.val = z.val / (18446744073709551616 : Nat) := by change (z.val/(18446744073709551616 : Nat))%((18446744073709551616 : Nat)*(18446744073709551616 : Nat)) = _; omega
  refine ⟨y,v,z,(Result.ok_injective hc).symm,by omega,?_,keep_head _ _ _ _ _ (by omega) he hy⟩
  have hput := put_val hp4 hy
  change toNat y + _ * (18446744073709551616 : Nat)^pos.val = toNat x + (w z.val).val * (18446744073709551616 : Nat)^pos.val at hput
  rw [wval, vp] at hput
  have hh := Nat.div_add_mod z.val (18446744073709551616 : Nat)
  rw [← cv] at hh
  have hz := congrArg (· * (18446744073709551616 : Nat)^(index.val+i.val)) hh
  rw [zv, vxw, vdw] at hz hput
  linarith only [hput,hz]

private theorem addback_loop {index e limit : Usize} {d a y : U256Muldiv} {t v : Std.U128}
    (hl : limit.val = index.val+e.val) (he : limit.val ≤ 4)
    (hd : toNat d < (18446744073709551616 : Nat)^e.val)
    (h : div_loop_loop2 (range 0#usize e) index a d 0#u128 t = ok (y,v)) :
    toNat y + v.val*(18446744073709551616 : Nat)^limit.val = toNat a + toNat d*(18446744073709551616 : Nat)^index.val ∧
      toNat y / (18446744073709551616 : Nat)^limit.val = toNat a / (18446744073709551616 : Nat)^limit.val ∧ v.val ≤ 1 := by
  let I (i : Usize) (s : U256Muldiv × Std.U128 × Std.U128) :=
    s.2.1.val ≤ 1 ∧ toNat s.1 / (18446744073709551616 : Nat)^limit.val = toNat a / (18446744073709551616 : Nat)^limit.val ∧
    toNat s.1 + s.2.1.val * ((18446744073709551616 : Nat)^index.val * (18446744073709551616 : Nat)^i.val) =
      toNat a + (toNat d % (18446744073709551616 : Nat)^i.val)*(18446744073709551616 : Nat)^index.val
  let body := fun r (s : U256Muldiv × Std.U128 × Std.U128) => div_loop_loop2.body index d r s.1 s.2.1 s.2.2
  have endBody (s : U256Muldiv × Std.U128 × Std.U128) : body (range e e) s = ok (done (s.1,s.2.1)) := by
    simp [body, div_loop_loop2.body, nextEq, uncurry]
  let P (s : U256Muldiv × Std.U128) := I e (s.1,s.2,t)
  have H : P (y,v) := by
    refine iterateRange body e (by omega) I P ?_ (fun s => ⟨_,endBody s⟩) ?_ 0#usize (a,0#u128,t)
      (Nat.zero_le _) ?_ (y,v) h
    · intro s hs out ht
      rw [endBody, Result.ok.injEq, ControlFlow.done.injEq] at ht
      exact ht ▸ hs
    · intro i s j hi hj hs c hc
      obtain ⟨y',v',t',rfl,hv,hc',hh⟩ := add_body hi hj hl he hs.1 hc
      refine ⟨(y',v',t'),rfl,hv,hh.trans hs.2.1,?_⟩
      have H := hs.2.2
      rw [digit_split d i j (by omega) hj.symm, ← hj, pow_succ]
      rw [pow_add] at hc'
      linarith only [hc',H]
    · change (0:Nat) ≤ 1 ∧ _ = _ ∧ _ + 0*_ = _ + (_ % 1)*_
      simp [Nat.mod_one]
  obtain ⟨hv,hh,hv'⟩ := H
  rw [Nat.mod_eq_of_lt hd, ← pow_add, ← hl] at hv'
  exact ⟨hv',hh,hv⟩


private def Enough (H c d e q : Nat) : Prop :=
  H*(18446744073709551616 : Nat)+c < (q+1)*(d*(18446744073709551616 : Nat)+e) ∨ (18446744073709551616 : Nat) ≤ q+1

private def Estimate (H c d e q : Nat) : Prop :=
  q < (18446744073709551616 : Nat) ∧ q*(d*(18446744073709551616 : Nat)+e) ≤ H*(18446744073709551616 : Nat)+c ∧ Enough H c d e q

private theorem high_test (x : Std.U128) :
    (w (x.val/(18446744073709551616 : Nat)) != 0#u64) = true ↔ (18446744073709551616 : Nat) ≤ x.val := by
  have hx := U128.le_max x
  rw [bne_iff_ne, ne_eq, zero_word, wval]
  omega

private theorem correction {d e q r cc pp z : Std.U128} {H c : Nat}
    (hb : d.val < (18446744073709551616 : Nat)) (he : e.val < (18446744073709551616 : Nat)) (hc : c < (18446744073709551616 : Nat)) (hH : H < (d.val+1)*(18446744073709551616 : Nat))
    (hqr : H = d.val*q.val + r.val) (hq : q.val ≤ (18446744073709551616 : Nat)+1)
    (hl : cc.val = r.val*(18446744073709551616 : Nat)+c) (hp : pp.val = q.val*e.val)
    (hu : Enough H c d.val e.val q.val)
    (h : div_loop_loop0 d q r e cc pp = ok z) :
    Estimate H c d.val e.val z.val := by
  unfold div_loop_loop0 at h
  rw [loop.eq_1] at h
  dsimp only [uncurry] at h
  obtain ⟨flow,hf,hrest⟩ := bind_inv h
  simp only [div_loop_loop0.body, highWord, lowWord, bind_ok, high_test] at hf
  by_cases need : (18446744073709551616 : Nat) ≤ q.val ∨ cc.val < pp.val
  · have stepBody : (do
        let q' ← q - 1#u128
        let r' ← r + d
        if (18446744073709551616 : Nat) ≤ r'.val then ok (done q') else
          let cc' ← hi_lo (w r'.val) (w cc.val)
          let pp' ← pp - e
          ok (cont (q',r',cc',pp'))) = ok flow := by
      by_cases hq' : (18446744073709551616 : Nat) ≤ q.val
      · simpa only [hq', ↓reduceIte, bind_ok] using hf
      · have hcmp : pp > cc := need.resolve_left hq'
        simpa only [hq', hcmp, ↓reduceIte, bind_ok] using hf
    obtain ⟨q',hsub,hs⟩ := bind_inv stepBody
    obtain ⟨r',hadd,hs⟩ := bind_inv hs
    have sub := sub_val hsub
    change q.val = q'.val + 1 at sub
    have add := add_val hadd
    have ident : H = d.val*q'.val+r'.val := by rw [hqr,sub,add]; ring
    have upper : Enough H c d.val e.val q'.val := by
      rcases need with hn | hn
      · exact Or.inr (by omega)
      · left
        change cc.val < pp.val at hn
        rw [hl,hp] at hn
        rw [← sub,hqr]; nlinarith only [hn]
    by_cases stop : (18446744073709551616 : Nat) ≤ r'.val
    · simp only [stop, ↓reduceIte, Result.ok.injEq] at hs
      subst flow
      have hz := Result.ok_injective hrest
      change q' = z at hz
      subst z
      have small : q'.val < (18446744073709551616 : Nat) := by
        by_contra! big
        have hm := Nat.mul_le_mul_left d.val big
        nlinarith only [ident,hH,hm,stop]
      refine ⟨small,?_,upper⟩
      have m := Nat.mul_le_mul (Nat.le_of_lt small) he.le
      rw [ident]
      nlinarith only [m,Nat.mul_le_mul_right (18446744073709551616 : Nat) stop, Nat.zero_le c]
    · simp only [stop, ↓reduceIte, hilo, bind_ok] at hs
      obtain ⟨p',hp',hs⟩ := bind_inv hs
      rw [Result.ok.injEq] at hs
      subst flow
      have pv := sub_val hp'
      have ppv : p'.val = q'.val*e.val := by rw [hp,sub] at pv; nlinarith only [pv]
      apply correction (cc := joinWords (w r'.val) (w cc.val)) (pp := p') (q := q') (r := r')
        hb he hc hH ident (by omega) _ ppv upper hrest
      rw [joinVal, wval, wval, Nat.mod_eq_of_lt (by omega : r'.val < (18446744073709551616 : Nat)), hl]
      omega
  · have hnq : ¬ (18446744073709551616 : Nat) ≤ q.val := fun hn => need (.inl hn)
    have hnp : ¬ pp > cc := fun hn => need (.inr hn)
    simp only [hnq,hnp,↓reduceIte,Result.ok.injEq] at hf
    subst flow
    have hz := Result.ok_injective hrest
    change q = z at hz
    subst z
    refine ⟨by omega,?_,hu⟩
    change ¬ cc.val < pp.val at hnp
    rw [hp,hl] at hnp
    rw [hqr]
    nlinarith only [hnp]
termination_by q.val

/-- The fifth limb holds the carry produced by normalization. -/
private def extended (x : U256Muldiv) (carry : Std.U64) :=
  toNat x + carry.val * (18446744073709551616 : Nat)^4

private theorem four_bound (x : U256Muldiv) : toNat x < (18446744073709551616 : Nat)^4 :=
  (length_bounds x).2.1.trans_le (Nat.pow_le_pow_right (by decide) (length_bounds x).1)

private theorem ext_digit (x : U256Muldiv) (k : Std.U64) (i : Usize) (hi : i.val < 4) :
    extended x k / (18446744073709551616 : Nat)^i.val % (18446744073709551616 : Nat) = (digit x i).val := by
  rw [digit_val _ _ hi, extended]
  rcases idx_cases i hi with rfl | rfl | rfl | rfl <;>
    simp only [show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl] <;> omega

private def headWord (x : U256Muldiv) (k : Std.U64) (l : Usize) :=
  if l = NUM_WORDS then k else digit x l

private theorem head_read (x : U256Muldiv) (k : Std.U64) (l : Usize) (hl : l.val ≤ 4) :
    (if l = NUM_WORDS then ok k else x.get_word l) = ok (headWord x k l) := by
  unfold headWord
  split
  · rfl
  · rename_i hn
    have h4 : l.val ≠ 4 := fun eq => hn (UScalar.eq_of_val_eq (by simpa [NUM_WORDS] using eq))
    exact get_digit _ _ (by omega)

private theorem head_value (x : U256Muldiv) (k : Std.U64) (l : Usize) (hl : l.val ≤ 4)
    (hx : extended x k < (18446744073709551616 : Nat)^l.val * (18446744073709551616 : Nat)) :
    (headWord x k l).val = extended x k / (18446744073709551616 : Nat)^l.val := by
  unfold headWord
  split
  · rename_i eq
    subst l
    unfold NUM_WORDS
    have := four_bound x
    change k.val = (toNat x + k.val*(18446744073709551616 : Nat)^4) / (18446744073709551616 : Nat)^4
    omega
  · rename_i hn
    have h4 : l.val ≠ 4 := fun eq => hn (UScalar.eq_of_val_eq (by simpa [NUM_WORDS] using eq))
    rw [← ext_digit x k l (by omega), Nat.mod_eq_of_lt]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by simpa [Nat.mul_comm] using hx)

private theorem ext_put {x y : U256Muldiv} {k k' v : Std.U64} {l : Usize}
    (hl : l.val ≤ 4)
    (h : (if l = NUM_WORDS then ok (x,v) else do
      let z ← x.update_word l v
      ok (z,k)) = ok (y,k')) :
    extended y k' + (headWord x k l).val * (18446744073709551616 : Nat)^l.val =
      extended x k + v.val * (18446744073709551616 : Nat)^l.val := by
  unfold headWord
  split at h
  · rename_i he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    simp [he, NUM_WORDS, extended, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  · rename_i hn
    have h4 : l.val ≠ 4 := fun eq => hn (UScalar.eq_of_val_eq (by simpa [NUM_WORDS] using eq))
    obtain ⟨z,hz,hh⟩ := bind_inv h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective hh)
    have eq := put_val (by omega : l.val < 4) hz
    simp only [hn, ↓reduceIte, extended]
    linarith only [eq]

private theorem ext_div_same {x y : U256Muldiv} (k : Std.U64) {l : Usize} (hl : l.val ≤ 4)
    (h : toNat x / (18446744073709551616 : Nat)^l.val = toNat y / (18446744073709551616 : Nat)^l.val) :
    extended x k / (18446744073709551616 : Nat)^l.val = extended y k / (18446744073709551616 : Nat)^l.val := by
  have eq : 4 = (4-l.val) + l.val := by omega
  unfold extended
  conv_lhs => lhs; rhs; rhs; rw [eq, pow_add]
  conv_rhs => lhs; rhs; rhs; rw [eq, pow_add]
  simp only [← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity : 0 < (18446744073709551616 : Nat)^l.val), h]

private theorem get_small {x : U256Muldiv} {l : Usize} {v : Std.U128}
    (h : x.get_word_u128 l = ok v) : l.val < 4 := by
  by_contra! hn
  have hn' : x.items.val.length ≤ l.val := by rw [x.items.property]; exact hn
  have hn'' : x.items[l]? = none := List.getElem?_eq_none hn'
  simp [U256Muldiv.get_word_u128, Array.index_usize, hn''] at h

private theorem prefix_bounds (x p : Nat) (hp : 0 < p) :
    x/p*p ≤ x ∧ x < (x/p+1)*p :=
  ⟨Nat.div_mul_le_self .., (Nat.div_lt_iff_lt_mul hp).1 (Nat.lt_succ_self _)⟩

/-- After testing two divisor limbs the trial digit is exact or one too large. -/
private theorem estimate_bounds {X D S T q : Nat} (hs : 0 < S) (ht : 0 < T)
    (hn : (18446744073709551616 : Nat) ≤ D/T) (hx : X < D*S*(18446744073709551616 : Nat))
    (he : Estimate (X/(S*T)/(18446744073709551616 : Nat)) (X/(S*T)%(18446744073709551616 : Nat)) (D/T/(18446744073709551616 : Nat)) (D/T%(18446744073709551616 : Nat)) q) :
    q < (18446744073709551616 : Nat) ∧ X < (q+1)*(D*S) ∧ q*(D*S) ≤ X + D*S := by
  obtain ⟨hq,low,up⟩ := he
  have A := Nat.div_add_mod (X/(S*T)) (18446744073709551616 : Nat)
  have B := Nat.div_add_mod (D/T) (18446744073709551616 : Nat)
  rw [Nat.mul_comm] at A B
  rw [A,B] at low
  unfold Enough at up
  rw [A,B] at up
  obtain ⟨xl,xu⟩ := prefix_bounds X (S*T) (by positivity)
  obtain ⟨dl,du⟩ := prefix_bounds D T ht
  have ds := Nat.mul_le_mul_right S dl
  constructor
  · exact hq
  constructor
  · rcases up with u | u
    · have v := Nat.mul_le_mul_right (S*T) (show X/(S*T)+1 ≤ (q+1)*(D/T) by omega)
      have z := Nat.mul_le_mul_left (q+1) ds
      linarith only [xu,v,z]
    · exact hx.trans_le (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (D*S) u)
  · have v := Nat.mul_le_mul_right (S*T) low
    have z := Nat.mul_le_mul_left (q*S) du.le
    have r := Nat.mul_le_mul_right (T*S) (show q ≤ D/T by omega)
    linarith only [xl,v,z,r,ds]

private theorem initial_estimate {X D S T : Nat} (hs : 0 < S) (ht : 0 < T)
    (hx : X < D*S*(18446744073709551616 : Nat)) (hn : (18446744073709551616 : Nat) ≤ 2*(D/T/(18446744073709551616 : Nat))) :
    let H := X/(S*T)/(18446744073709551616 : Nat)
    let d := D/T/(18446744073709551616 : Nat)
    H < (d+1)*(18446744073709551616 : Nat) ∧ H/d ≤ (18446744073709551616 : Nat)+1 ∧ Enough H (X/(S*T)%(18446744073709551616 : Nat)) d (D/T%(18446744073709551616 : Nat)) (H/d) := by
  dsimp only
  let d := D/T/(18446744073709551616 : Nat)
  let H := X/(S*T)/(18446744073709551616 : Nat)
  have hd : 0 < d := by dsimp [d]; omega
  have db := (prefix_bounds D (T*(18446744073709551616 : Nat)) (by positivity)).2
  rw [← Nat.div_div_eq_div_mul] at db
  have hH : H < (d+1)*(18446744073709551616 : Nat) := by
    apply (Nat.div_lt_iff_lt_mul (by decide)).2
    apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    have z := Nat.mul_le_mul_right (S*(18446744073709551616 : Nat)) db.le
    dsimp [d]
    linarith only [hx,z]
  refine ⟨hH, ?_, Or.inl ?_⟩
  · change H/d ≤ (18446744073709551616 : Nat)+1
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hd).2
    change (18446744073709551616 : Nat) ≤ 2*d at hn
    linarith only [hn,hH]
  · have up := (prefix_bounds H d hd).2
    have z := Nat.mul_le_mul_right (18446744073709551616 : Nat) (show H+1 ≤ (H/d+1)*d by omega)
    have c := Nat.mod_lt (X/(S*T)) (by decide : 0 < (18446744073709551616 : Nat))
    have v := Nat.zero_le ((H/d+1)*(D/T%(18446744073709551616 : Nat)))
    change H*(18446744073709551616 : Nat)+_ < (H/d+1)*(d*(18446744073709551616 : Nat)+_)
    linarith only [z,c,v]

/-- Estimate one quotient digit from three dividend limbs and two divisor limbs. -/
private def trial (l n : Usize) (a : U256Muldiv) (k : Std.U64) (b : U256Muldiv) : Result Std.U128 := do
  let top ← if l = NUM_WORDS then ok k else a.get_word l
  let l1 ← l - 1#usize
  let mid ← a.get_word l1
  let H ← hi_lo top mid
  let n1 ← n - 1#usize
  let d ← b.get_word_u128 n1
  let q ← H / d
  let prod ← d * q
  let r ← H - prod
  let l2 ← l - 2#usize
  let c ← a.get_word l2
  let n2 ← n - 2#usize
  let e ← b.get_word_u128 n2
  let rwrd ← lo r
  let cc ← hi_lo rwrd c
  let pp ← lift (core.num.U128.wrapping_mul q e)
  div_loop_loop0 d q r e cc pp

private theorem trial_spec {l n j : Usize} {a b : U256Muldiv} {k : Std.U64} {z : Std.U128}
    (hl : l.val = j.val+n.val) (h4 : l.val ≤ 4)
    (hd : toNat b < (18446744073709551616 : Nat)^n.val) (hnorm : (18446744073709551616 : Nat) ≤ 2*(toNat b/(18446744073709551616 : Nat)^(n.val-1)))
    (hx : extended a k < toNat b*(18446744073709551616 : Nat)^j.val*(18446744073709551616 : Nat))
    (h : trial l n a k b = ok z) :
    z.val < (18446744073709551616 : Nat) ∧ extended a k < (z.val+1)*(toNat b*(18446744073709551616 : Nat)^j.val) ∧
      z.val*(toNat b*(18446744073709551616 : Nat)^j.val) ≤ extended a k + toNat b*(18446744073709551616 : Nat)^j.val := by
  simp only [trial, head_read a k l h4, bind_ok] at h
  obtain ⟨l1,hl1,h⟩ := bind_inv h
  have vl1 := sub_val hl1
  change l.val = l1.val+1 at vl1
  simp only [get_digit a l1 (by omega), hilo, bind_ok] at h
  obtain ⟨n1,hn1,h⟩ := bind_inv h
  have vn1 := sub_val hn1
  change n.val = n1.val+1 at vn1
  let d := UScalar.cast .U128 (digit b n1)
  let H := joinWords (headWord a k l) (digit a l1)
  rw [get_wide b n1 (by omega), bind_ok] at h
  obtain ⟨q,hq,h⟩ := bind_inv h
  obtain ⟨p,hp,h⟩ := bind_inv h
  obtain ⟨r,hr,h⟩ := bind_inv h
  obtain ⟨l2,hl2,h⟩ := bind_inv h
  have vl2 := sub_val hl2
  change l.val = l2.val+2 at vl2
  rw [get_digit a l2 (by omega), bind_ok] at h
  obtain ⟨n2,hn2,h⟩ := bind_inv h
  have vn2 := sub_val hn2
  change n.val = n2.val+2 at vn2
  let e := UScalar.cast .U128 (digit b n2)
  simp only [get_wide b n2 (by omega), lowWord, hilo, lift, bind_ok] at h
  let X := extended a k
  let D := toNat b
  let S := (18446744073709551616 : Nat)^j.val
  let T := (18446744073709551616 : Nat)^n2.val
  have pl : S*T = (18446744073709551616 : Nat)^l2.val := by rw [← pow_add, show j.val+n2.val=l2.val by omega]
  have pn : T*(18446744073709551616 : Nat) = (18446744073709551616 : Nat)^n1.val := by rw [← pow_succ, show n2.val+1=n1.val by omega]
  have pm : (18446744073709551616 : Nat)^l2.val*(18446744073709551616 : Nat) = (18446744073709551616 : Nat)^l1.val := by rw [← pow_succ, show l2.val+1=l1.val by omega]
  have hhi : X < (18446744073709551616 : Nat)^l.val*(18446744073709551616 : Nat) := by
    have hh := Nat.mul_le_mul_right (S*(18446744073709551616 : Nat)) hd.le
    rw [hl, pow_add]
    dsimp [S,X] at *
    linarith only [hh,hx]
  have vd : d.val = D/T/(18446744073709551616 : Nat) := by
    rw [castWord, digit_val _ _ (by omega), Nat.div_div_eq_div_mul, pn, Nat.mod_eq_of_lt]
    apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    simpa [vn1,pow_succ,Nat.mul_comm] using hd
  have ve : e.val = D/T%(18446744073709551616 : Nat) := by rw [castWord, digit_val _ _ (by omega)]
  have vc : (digit a l2).val = X/(S*T)%(18446744073709551616 : Nat) := by rw [pl, ← ext_digit _ k _ (by omega)]
  have vH : H.val = X/(S*T)/(18446744073709551616 : Nat) := by
    rw [pl,Nat.div_div_eq_div_mul,pm,joinVal,head_value _ _ _ h4 hhi, ← ext_digit _ k _ (by omega)]
    have eq := Nat.div_add_mod (X/(18446744073709551616 : Nat)^l1.val) (18446744073709551616 : Nat)
    rw [Nat.div_div_eq_div_mul, ← pow_succ, ← vl1, Nat.mul_comm] at eq
    exact eq
  have norm : (18446744073709551616 : Nat) ≤ 2*(D/T/(18446744073709551616 : Nat)) := by
    rw [Nat.div_div_eq_div_mul,pn]
    simpa [vn1] using hnorm
  have dpos : 0 < d.val := by omega
  obtain ⟨q',hq',vq'⟩ := UScalar.div_spec H (y := d) (by omega)
  have eq : q' = q := Result.ok_injective (hq'.symm.trans hq)
  subst q'
  have id₁ := mul_val hp
  have id₂ := sub_val hr
  change p.val = d.val*q.val at id₁
  change H.val = r.val+p.val at id₂
  have vr : r.val = H.val%d.val := by
    have eq := Nat.div_add_mod H.val d.val
    rw [← vq'] at eq
    omega
  have bd : d.val < (18446744073709551616 : Nat) := by rw [castWord]; exact (digit b n1).hBounds
  have be : e.val < (18446744073709551616 : Nat) := by rw [castWord]; exact (digit b n2).hBounds
  have bc := (digit a l2).hBounds
  have br := Nat.mod_lt H.val dpos
  obtain ⟨upper,qb,enough⟩ := initial_estimate (X := X) (D := D) (S := S) (T := T) (by positivity) (by positivity) hx norm
  simp only [← vH,← vd,← vq',← vc,← ve] at upper qb enough
  have pp : (core.num.U128.wrapping_mul q e).val = q.val*e.val := by
    rw [core.num.U128.wrapping_mul_val_eq]
    apply Nat.mod_eq_of_lt
    have tmp := Nat.mul_le_mul qb (show e.val ≤ (18446744073709551616 : Nat)-1 by omega)
    rw [UScalar.size_def]
    change q.val*e.val < (18446744073709551616 : Nat)*(18446744073709551616 : Nat)
    omega
  have est := correction bd be (by exact bc) upper (by omega : H.val = d.val*q.val+r.val)
    qb (by rw [joinVal,wval,Nat.mod_eq_of_lt (by omega : r.val < (18446744073709551616 : Nat))]) pp enough h
  apply estimate_bounds (X := X) (D := D) (S := S) (T := T) (by positivity) (by positivity) _ hx
  · rwa [← vH,← vc,← vd,← ve]
  · have eq := Nat.div_add_mod (D/T) (18446744073709551616 : Nat)
    rw [← vd] at eq
    omega

/-- The suffix of the extracted step following quotient estimation. -/
private def finishStep (index num_divisor_words i : Usize) (dividend : U256Muldiv)
    (dividend_carry_space : Std.U64) (divisor quotient : U256Muldiv) (qhat1 : Std.U128) :
    Result ((U256Muldiv × U256Muldiv) × Std.U64) := do
  let (dividend1, k) ←
    div_loop_loop1
      (core.ops.range.Range.mk 0#usize num_divisor_words) index dividend divisor
      qhat1 0#u128
  let d_head ←
    if i = NUM_WORDS
    then ok (UScalar.cast .U128 dividend_carry_space)
    else
      do
      let i8 ← index + num_divisor_words
      U256Muldiv.get_word_u128 dividend1 i8
  let t ← lift (core.num.U128.wrapping_sub d_head k)
  let (dividend2, dividend_carry_space1) ←
    if i = NUM_WORDS
    then
      do
      let dividend_carry_space2 ←
        lo t
      ok (dividend1, dividend_carry_space2)
    else
      do
      let i8 ← index + num_divisor_words
      let i9 ← lo t
      let dividend3 ← U256Muldiv.update_word dividend1 i8 i9
      ok (dividend3, dividend_carry_space)
  if k > d_head
  then
    let qhat2 ← qhat1 - 1#u128
    let (dividend3, k1) ←
      div_loop_loop2
        (core.ops.range.Range.mk 0#usize num_divisor_words) index dividend2
        divisor 0#u128 t
    let i8 ← index + num_divisor_words
    let i9 ← U256Muldiv.get_word_u128 dividend3 i8
    let i10 ← lift (core.num.U128.wrapping_add i9 k1)
    let new_carry ← lo i10
    let (dividend4, dividend_carry_space2) ←
      if i = NUM_WORDS
      then ok (dividend3, new_carry)
      else
        do
        let i11 ← U256Muldiv.get_word_u128 dividend3 i8
        let i12 ← lift (core.num.U128.wrapping_add i11 k1)
        let i13 ← lo i12
        let dividend5 ←
          U256Muldiv.update_word dividend3 i8 i13
        ok (dividend5, dividend_carry_space1)
    let i11 ← lo qhat2
    let quotient1 ← U256Muldiv.update_word quotient index i11
    ok ((quotient1, dividend4), dividend_carry_space2)
  else
    let i8 ← lo qhat1
    let quotient1 ← U256Muldiv.update_word quotient index i8
    ok ((quotient1, dividend2), dividend_carry_space1)

private theorem finish_spec {j n l : Usize} {a b Q R Q' : U256Muldiv} {k k' : Std.U64} {z : Std.U128}
    (hi : j+n = ok l) (h4 : l.val ≤ 4) (hn : 2 ≤ n.val)
    (hd : toNat b < (18446744073709551616 : Nat)^n.val) (hx : extended a k < toNat b*(18446744073709551616 : Nat)^j.val*(18446744073709551616 : Nat))
    (hz : z.val < (18446744073709551616 : Nat)) (upper : extended a k < (z.val+1)*(toNat b*(18446744073709551616 : Nat)^j.val))
    (lower : z.val*(toNat b*(18446744073709551616 : Nat)^j.val) ≤ extended a k + toNat b*(18446744073709551616 : Nat)^j.val)
    (hQ : (digit Q j).val = 0)
    (h : finishStep j n l a k b Q z = ok ((Q',R),k')) :
    ∃ digitQ, toNat Q' = toNat Q + digitQ*(18446744073709551616 : Nat)^j.val ∧
      extended R k' + digitQ*(toNat b*(18446744073709551616 : Nat)^j.val) = extended a k ∧
      extended R k' < toNat b*(18446744073709551616 : Nat)^j.val := by
  have hl := add_val hi
  have hj : j.val < 4 := by omega
  let W := (18446744073709551616 : Nat)^l.val
  let M := toNat b*(18446744073709551616 : Nat)^j.val
  let X := extended a k
  have wp : 0 < W := by dsimp [W]; positivity
  have mw : M < W := by
    dsimp [M,W]; rw [hl,pow_add,Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left hd (by positivity)
  have headBound : X < W*(18446744073709551616 : Nat) := hx.trans_le (Nat.mul_le_mul_right _ mw.le)
  change ∃ d, toNat Q' = toNat Q + d*(18446744073709551616 : Nat)^j.val ∧ extended R k' + d*M = X ∧ extended R k' < M
  change X < (z.val+1)*M at upper
  change z.val*M ≤ X+M at lower
  unfold finishStep at h
  obtain ⟨⟨y,v⟩,hsub,h⟩ := bind_inv h
  obtain ⟨sub,unchanged,hv⟩ := subtract_loop hl h4 hz hd hsub
  let Y := extended y k
  have yh : Y/W = X/W := ext_div_same k h4 unchanged
  have decomp : Y + z.val*M = X+v.val*W := by
    dsimp [X,Y,extended,M,W]; linarith only [sub]
  have ylt : Y < W*(18446744073709551616 : Nat) := by
    rw [Nat.mul_comm W]
    apply (Nat.div_lt_iff_lt_mul wp).1
    rw [yh]
    exact (Nat.div_lt_iff_lt_mul wp).2 (by simpa [Nat.mul_comm] using headBound)
  let head := headWord y k l
  have vh : head.val = X/W := (head_value _ _ _ h4 ylt).trans yh
  -- Subtraction preserves the head until the borrow is applied.
  have yh' : Y = head.val*W + Y%W := by
    rw [vh,← yh,Nat.mul_comm (Y/W),Nat.div_add_mod]
  have ymod := Nat.mod_lt Y wp
  have headGet : (if l = NUM_WORDS then ok (UScalar.cast .U128 k) else
      y.get_word_u128 l) = ok (UScalar.cast .U128 head) := by
    dsimp [head,headWord]
    split
    · rfl
    · rename_i hh
      have ne : l.val ≠ 4 := fun eq => hh (UScalar.eq_of_val_eq (by simpa [NUM_WORDS] using eq))
      exact get_wide _ _ (by omega)
  simp only [uncurry,hi,bind_ok] at h
  rw [headGet,bind_ok] at h
  simp only [lift,lowWord,bind_ok] at h
  let t := core.num.U128.wrapping_sub (UScalar.cast .U128 head) v
  obtain ⟨⟨y2,k2⟩,hput,h⟩ := bind_inv h
  have put := ext_put h4 hput
  change extended y2 k2 + head.val*W = Y + (w t.val).val*W at put
  have tw : (w t.val).val = (head.val + ((18446744073709551616 : Nat)*(18446744073709551616 : Nat)-v.val))%(18446744073709551616 : Nat) := by
    rw [wval,core.num.U128.wrapping_sub_val_eq,castWord,UScalar.size_def]
    change ((head.val+((18446744073709551616 : Nat)*(18446744073709551616 : Nat)-v.val))%((18446744073709551616 : Nat)*(18446744073709551616 : Nat)))%(18446744073709551616 : Nat) = _
    omega
  have headLt := head.hBounds
  have vv : (UScalar.cast .U128 head).val = head.val := castWord _
  by_cases neg : (UScalar.cast .U128 head) < v
  · simp only [uncurry,neg,↓reduceIte] at h
    have ng : head.val < v.val := by change (UScalar.cast .U128 head).val < v.val at neg; omega
    -- A trial digit at most one too large can underflow by only one head unit.
    have diff : v.val = head.val+1 := by
      by_contra! bad
      have tmp := Nat.mul_le_mul_right W (show head.val+2 ≤ v.val by omega)
      linarith only [tmp,lower,decomp,yh',ymod,mw]
    have tm : (w t.val).val = (18446744073709551616 : Nat)-1 := by rw [tw]; omega
    have v2 : extended y2 k2 = ((18446744073709551616 : Nat)-1)*W + Y%W := by rw [tm] at put; linarith only [put,yh']
    obtain ⟨z',hz',h⟩ := bind_inv h
    have zd := sub_val hz'
    change z.val = z'.val+1 at zd
    obtain ⟨⟨y3,v3⟩,hb,h⟩ := bind_inv h
    obtain ⟨ab,ah,av⟩ := addback_loop hl h4 hd hb
    obtain ⟨u3,hu3,h⟩ := bind_inv h
    have hl4 := get_small hu3
    have ne : l ≠ NUM_WORDS := by intro eq; rw [eq, NUM_WORDS] at hl4; exact (by decide : ¬(4#usize).val < 4) hl4
    simp only [uncurry,ne,↓reduceIte,hu3,bind_ok,lift,lowWord,Aeneas.Std.bind_assoc] at h
    obtain ⟨y4,hy4,h⟩ := bind_inv h
    obtain ⟨qout,hqo,h⟩ := bind_inv h
    obtain ⟨ep,ek⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨eqQ,eqR⟩ := Prod.mk.inj ep
    subst Q' R k'
    let Y3 := extended y3 k2
    have ah' : Y3/W = (18446744073709551616 : Nat)-1 := by
      rw [ext_div_same k2 h4 ah,v2,Nat.mul_comm ((18446744073709551616 : Nat)-1),Nat.mul_add_div wp,Nat.div_eq_of_lt ymod,Nat.add_zero]
    have bound3 : Y3 < W*(18446744073709551616 : Nat) := by
      rw [Nat.mul_comm W]; exact (Nat.div_lt_iff_lt_mul wp).1 (by rw [ah']; decide)
    have uval3 : u3.val = (18446744073709551616 : Nat)-1 := by
      have hhead := head_value y3 k2 l h4 bound3
      simp only [headWord,ne,↓reduceIte] at hhead
      exact (get_val hl4 hu3).trans (hhead.trans ah')
    have sum3 : Y3 + v3.val*W = extended y2 k2+M := by
      dsimp [Y3,extended,M,W]; linarith only [ab]
    have c1 : v3.val = 1 := by
      by_contra! bad
      have cz : v3.val = 0 := by omega
      rw [cz,zero_mul,Nat.add_zero,v2] at sum3
      rw [diff] at decomp
      linarith only [bound3,sum3,lower,decomp,yh']
    have wz : (w (core.num.U128.wrapping_add u3 v3).val).val = 0 := by
      rw [wval,core.num.U128.wrapping_add_val_eq,UScalar.size_def,uval3,c1]; rfl
    have put3 := put_val hl4 hy4
    rw [← get_val hl4 hu3,uval3,wz,zero_mul,Nat.add_zero] at put3
    have fin : extended y4 k2 + ((18446744073709551616 : Nat)-1)*W = Y3 := by
      dsimp [Y3,extended,W]; linarith only [put3]
    have qput := put_val hj hqo
    rw [hQ,zero_mul,Nat.add_zero,wval,Nat.mod_eq_of_lt (by omega : z'.val < (18446744073709551616 : Nat))] at qput
    refine ⟨z'.val,qput,?_,?_⟩
    · rw [diff,zd] at decomp
      rw [c1,one_mul,v2] at sum3
      linarith only [fin,sum3,decomp,yh']
    · rw [diff] at decomp
      rw [c1,one_mul,v2] at sum3
      linarith only [fin,sum3,ymod]
  · simp only [uncurry,neg,↓reduceIte] at h
    have ng : v.val ≤ head.val := by change ¬ (UScalar.cast .U128 head).val < v.val at neg; omega
    have eq : v.val = head.val := by
      by_contra! bad
      have tmp := Nat.mul_le_mul_right W (show v.val+1 ≤ head.val by omega)
      linarith only [tmp,upper,decomp,yh',mw,Nat.zero_le (Y%W)]
    have tm : (w t.val).val = 0 := by rw [tw,eq]; omega
    obtain ⟨qout,hqo,h⟩ := bind_inv h
    cases Result.ok_injective h
    have qput := put_val hj hqo
    rw [hQ,zero_mul,Nat.add_zero,wval,Nat.mod_eq_of_lt hz] at qput
    rw [tm,zero_mul,Nat.add_zero] at put
    rw [eq] at decomp
    refine ⟨z.val,qput,?_,?_⟩ <;> linarith only [put,decomp,upper]

private theorem div_step {j n : Usize} {a b Q R Q' : U256Muldiv} {k k' : Std.U64}
    (hl : j.val+n.val ≤ 4) (hn : 2 ≤ n.val)
    (hd : toNat b < (18446744073709551616 : Nat)^n.val) (hnorm : (18446744073709551616 : Nat) ≤ 2*(toNat b/(18446744073709551616 : Nat)^(n.val-1)))
    (hx : extended a k < toNat b*(18446744073709551616 : Nat)^j.val*(18446744073709551616 : Nat)) (hQ : (digit Q j).val = 0)
    (h : div_loop j n a k b Q = ok ((Q',R),k')) :
    ∃ d, toNat Q' = toNat Q + d*(18446744073709551616 : Nat)^j.val ∧
      extended R k' + d*(toNat b*(18446744073709551616 : Nat)^j.val) = extended a k ∧
      extended R k' < toNat b*(18446744073709551616 : Nat)^j.val := by
  have run : (do
      let l ← j+n
      let z ← trial l n a k b
      finishStep j n l a k b Q z) = ok ((Q',R),k') := by
    simpa only [div_loop,trial,finishStep,Aeneas.Std.bind_assoc] using h
  obtain ⟨l,hi,run⟩ := bind_inv run
  obtain ⟨z,hz,run⟩ := bind_inv run
  have hv := add_val hi
  have h4 : l.val ≤ 4 := by omega
  obtain ⟨sz,upper,lower⟩ := trial_spec hv h4 hd hnorm hx hz
  exact finish_spec hi h4 hn hd hx sz upper lower hQ run

/-- The residual dividend plus the accumulated quotient times the divisor is invariant. -/
private theorem multi_loop {n : Usize} {b : U256Muldiv}
    (hn : 2 ≤ n.val) (hd : toNat b < (18446744073709551616 : Nat)^n.val) (hnorm : (18446744073709551616 : Nat) ≤ 2*(toNat b/(18446744073709551616 : Nat)^(n.val-1)))
    (e : Usize) (a Q : U256Muldiv) (k : Std.U64) (qp : Nat)
    (he : e.val+n.val ≤ 5) (hx : extended a k < toNat b*(18446744073709551616 : Nat)^e.val)
    (hq : toNat Q = qp*(18446744073709551616 : Nat)^e.val) {R Q' : U256Muldiv}
    (h : U256Muldiv.div_loop1 (revRange e) b a Q n k = ok (R,Q')) :
    toNat R + toNat b*toNat Q' = extended a k + toNat b*toNat Q ∧ toNat R < toNat b := by
  unfold U256Muldiv.div_loop1 at h
  rw [loop.eq_1] at h
  dsimp only [uncurry] at h
  by_cases hz : e.val = 0
  · obtain rfl : e = 0#usize := UScalar.eq_of_val_eq hz
    simp only [U256Muldiv.div_loop1.body,prev0,bind_ok,uncurry,Result.ok.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    change extended a k < toNat b*1 at hx
    have := four_bound b
    have kv : k.val = 0 := by unfold extended at hx; omega
    simp_all [extended]
  · obtain ⟨j,hj,hp⟩ := prev_succ (by omega : e.val ≤ 4) (by omega : 0 < e.val)
    simp only [U256Muldiv.div_loop1.body,hp,bind_ok,uncurry,Aeneas.Std.bind_assoc] at h
    obtain ⟨⟨⟨q1,a1⟩,k1⟩,hstep,rest⟩ := bind_inv h
    rw [hj,pow_succ] at hx hq
    have q0 : (digit Q j).val = 0 := by
      rw [digit_val _ _ (by omega),hq,Nat.mul_comm ((18446744073709551616 : Nat)^j.val),← Nat.mul_assoc,
        Nat.mul_div_cancel _ (by positivity),Nat.mul_mod_left]
    obtain ⟨d,vq,vr,lt⟩ := div_step (by omega) hn hd hnorm (by simpa [Nat.mul_assoc] using hx) q0 hstep
    have qnext : toNat q1 = (qp*(18446744073709551616 : Nat)+d)*(18446744073709551616 : Nat)^j.val := by rw [vq,hq]; ring
    obtain ⟨eq,lt'⟩ := multi_loop hn hd hnorm j a1 q1 k1 (qp*(18446744073709551616 : Nat)+d) (by omega) lt qnext rest
    exact ⟨by rw [vq] at eq; linarith only [eq,vr], lt'⟩
termination_by e.val


private def shL (x : Std.U64) (s : Nat) : Std.U64 := ⟨x.bv <<< s⟩
private def shR (x : Std.U64) (s : Nat) : Std.U64 := ⟨x.bv >>> s⟩
private def mixL (x y : Std.U64) (s t : Nat) := shL x s ||| shR y t
private def mixR (x y : Std.U64) (s t : Nat) := shR x s ||| shL y t

private theorem shl_ok (x : Std.U64) (s : Std.U32) (hs : s.val < 64) : x <<< s = ok (shL x s.val) := by
  change x.shiftLeft s.val = _
  simp [UScalar.shiftLeft, hs, shL]

private theorem shr_ok (x : Std.U64) (s : Std.U32) (hs : s.val < 64) : x >>> s = ok (shR x s.val) := by
  change x.shiftRight s.val = _
  simp [UScalar.shiftRight, hs, shR]

private def complement (s : Std.U32) : Std.U32 := ⟨BitVec.ofNat 32 (64-s.val)⟩
private theorem complement_val (s : Std.U32) : (complement s).val = 64-s.val := by
  change (64-s.val)%2^32 = _; omega

private theorem complement_ok (s : Std.U32) (hs : s.val < 64) :
    U64_RESOLUTION - s = ok (complement s) := by
  unfold U64_RESOLUTION
  change UScalar.sub 64#u32 s = _
  simp only [UScalar.sub, show ¬ (64#u32).val < s.val from Nat.not_lt_of_ge hs.le, ↓reduceIte]
  rfl

private abbrev revOne (e : Usize) : core.iter.adapters.rev.Rev (core.ops.range.Range Usize) :=
  ⟨range 1#usize e⟩
private theorem prevOne1 : prev (revOne 1#usize) = ok (none, revOne 1#usize) := by
  simp only [prev, revOne, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.DoubleEndedIterator, core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.StepUsize, core.iter.range.UScalarStep, range,
    show core.cmp.PartialOrdUsize.lt 1#usize 1#usize = ok false from rfl,
    core.iter.range.UScalarStep.backward_checked, bind_ok, uncurry, Bool.false_eq_true, ↓reduceIte,
    show (1#usize).val ≤ (1#usize).val by decide, ↓reduceDIte]
private theorem prevOne2 : prev (revOne 2#usize) = ok (some 1#usize, revOne 1#usize) := by
  simp only [prev, revOne, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.DoubleEndedIterator, core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.StepUsize, core.iter.range.UScalarStep, range,
    show core.cmp.PartialOrdUsize.lt 1#usize 2#usize = ok true from rfl,
    core.iter.range.UScalarStep.backward_checked, bind_ok, uncurry, Bool.false_eq_true, ↓reduceIte,
    show (1#usize).val ≤ (2#usize).val by decide, ↓reduceDIte]
  rfl
private theorem prevOne3 : prev (revOne 3#usize) = ok (some 2#usize, revOne 2#usize) := by
  simp only [prev, revOne, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.DoubleEndedIterator, core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.StepUsize, core.iter.range.UScalarStep, range,
    show core.cmp.PartialOrdUsize.lt 1#usize 3#usize = ok true from rfl,
    core.iter.range.UScalarStep.backward_checked, bind_ok, uncurry, Bool.false_eq_true, ↓reduceIte,
    show (1#usize).val ≤ (3#usize).val by decide, ↓reduceDIte]
  rfl
private theorem prevOne4 : prev (revOne 4#usize) = ok (some 3#usize, revOne 3#usize) := by
  simp only [prev, revOne, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.DoubleEndedIterator, core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.StepUsize, core.iter.range.UScalarStep, range,
    show core.cmp.PartialOrdUsize.lt 1#usize 4#usize = ok true from rfl,
    core.iter.range.UScalarStep.backward_checked, bind_ok, uncurry, Bool.false_eq_true, ↓reduceIte,
    show (1#usize).val ≤ (4#usize).val by decide, ↓reduceDIte]
  rfl
private theorem wordsMinusOne : NUM_WORDS - 1#usize = ok 3#usize := by
  unfold NUM_WORDS
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  change 3 % 2^UScalarTy.Usize.numBits = 3
  have h := (3#usize).hBounds
  change 3 < 2^UScalarTy.Usize.numBits at h
  exact Nat.mod_eq_of_lt h


private theorem wordCount32 : UScalar.cast .U32 NUM_WORDS = 4#u32 := by
  apply UScalar.eq_of_val_eq
  unfold NUM_WORDS
  change ((4#usize).bv.setWidth 32).toNat = 4
  rw [BitVec.toNat_setWidth]; rfl

private theorem decrement (i j : Usize) (h : i.val = j.val+1) : i - 1#usize = ok j := by
  change UScalar.sub i 1#usize = _
  simp only [UScalar.sub, show ¬ i.val < (1#usize).val by change ¬ i.val < 1; omega, ↓reduceIte]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  change (i.val-1)%2^UScalarTy.Usize.numBits = j.val
  rw [h,Nat.add_sub_cancel,Nat.mod_eq_of_lt j.hBounds]

private theorem leftWords (a b c d : Std.U64) (s : Std.U32) (hp : 0 < s.val) (hs : s.val < 64) :
    (words a b c d).shift_left s = ok (words (shL a s.val) (mixL b a s.val (64-s.val)) (mixL c b s.val (64-s.val)) (mixL d c s.val (64-s.val))) := by
  have hc : (complement s).val < 64 := by rw [complement_val]; omega
  have run0 : U256Muldiv.shift_left_loop0 s (words a b c d) = ok (s,words a b c d) := by
    unfold U256Muldiv.shift_left_loop0
    apply loopDone
    simp only [U256Muldiv.shift_left_loop0.body, show ¬ s ≥ U64_RESOLUTION by unfold U64_RESOLUTION; exact Nat.not_le_of_gt hs, ↓reduceIte]
  have run1 : U256Muldiv.shift_left_loop1 (revOne 4#usize) s (words a b c d) = ok (words a (mixL b a s.val (64-s.val)) (mixL c b s.val (64-s.val)) (mixL d c s.val (64-s.val))) := by
    unfold U256Muldiv.shift_left_loop1
    refine (loopMore _ _ (revOne 3#usize,(words a b c (mixL d c s.val (64-s.val)))) ?_).trans ?_
    · simp only [U256Muldiv.shift_left_loop1.body, uncurry, prevOne4, decrement 3#usize 2#usize rfl,
        index3, index2, shl_ok _ _ hs, shr_ok _ _ hc, complement_ok _ hs, complement_val, lift, update3, mixL, bind_ok]
    refine (loopMore _ _ (revOne 2#usize,(words a b (mixL c b s.val (64-s.val)) (mixL d c s.val (64-s.val)))) ?_).trans ?_
    · simp only [U256Muldiv.shift_left_loop1.body, uncurry, prevOne3, decrement 2#usize 1#usize rfl,
        index2, index1, shl_ok _ _ hs, shr_ok _ _ hc, complement_ok _ hs, complement_val, lift, update2, mixL, bind_ok]
    refine (loopMore _ _ (revOne 1#usize,(words a (mixL b a s.val (64-s.val)) (mixL c b s.val (64-s.val)) (mixL d c s.val (64-s.val)))) ?_).trans ?_
    · simp only [U256Muldiv.shift_left_loop1.body, uncurry, prevOne2, decrement 1#usize 0#usize rfl,
        index1, index0, shl_ok _ _ hs, shr_ok _ _ hc, complement_ok _ hs, complement_val, lift, update1, mixL, bind_ok]
    apply loopDone
    simp only [U256Muldiv.shift_left_loop1.body,uncurry,prevOne1,bind_ok]
  have nz : s ≠ 0#u32 := by intro eq; rw [eq] at hp; exact (by decide : ¬ 0 < (0#u32).val) hp
  simp only [U256Muldiv.shift_left,lift,wordCount32,
    show U64_RESOLUTION * 4#u32 = ok 256#u32 by unfold U64_RESOLUTION; rfl,
    show ¬ s ≥ 256#u32 by change ¬ 256 ≤ s.val; omega, copyWords,run0,uncurry,nz,↓reduceIte,
    wordsMinusOne,core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default,show UScalar.cast .U32 4#usize = 4#u32 by simpa [NUM_WORDS] using wordCount32,
    show 4#usize - 1#usize = ok 3#usize by simpa [NUM_WORDS] using wordsMinusOne, NUM_WORDS,run1,index0,
    shl_ok _ _ hs,update0,bind_ok]

private theorem rightWords (a b c d : Std.U64) (s : Std.U32) (hp : 0 < s.val) (hs : s.val < 64) :
    (words a b c d).shift_right s = ok (words (mixR a b s.val (64-s.val)) (mixR b c s.val (64-s.val)) (mixR c d s.val (64-s.val)) (shR d s.val)) := by
  have hc : (complement s).val < 64 := by rw [complement_val]; omega
  have run0 : U256Muldiv.shift_right_loop0 s (words a b c d) = ok (s,words a b c d) := by
    unfold U256Muldiv.shift_right_loop0
    apply loopDone
    simp only [U256Muldiv.shift_right_loop0.body, show ¬ s ≥ U64_RESOLUTION by unfold U64_RESOLUTION; exact Nat.not_le_of_gt hs, ↓reduceIte]
  have run1 : U256Muldiv.shift_right_loop1 (range 0#usize 3#usize) s (words a b c d) = ok (words (mixR a b s.val (64-s.val)) (mixR b c s.val (64-s.val)) (mixR c d s.val (64-s.val)) d) := by
    unfold U256Muldiv.shift_right_loop1
    refine (loopMore _ _ (range 1#usize 3#usize,(words (mixR a b s.val (64-s.val)) b c d)) ?_).trans ?_
    · simp only [U256Muldiv.shift_right_loop1.body, uncurry, nextLt 0#usize 3#usize 1#usize (by decide) rfl,
        inc0, index0, index1, shl_ok _ _ hc, shr_ok _ _ hs, complement_ok _ hs, complement_val, lift, update0, mixR, bind_ok]
    refine (loopMore _ _ (range 2#usize 3#usize,(words (mixR a b s.val (64-s.val)) (mixR b c s.val (64-s.val)) c d)) ?_).trans ?_
    · simp only [U256Muldiv.shift_right_loop1.body, uncurry, nextLt 1#usize 3#usize 2#usize (by decide) rfl,
        inc1, index1, index2, shl_ok _ _ hc, shr_ok _ _ hs, complement_ok _ hs, complement_val, lift, update1, mixR, bind_ok]
    refine (loopMore _ _ (range 3#usize 3#usize,(words (mixR a b s.val (64-s.val)) (mixR b c s.val (64-s.val)) (mixR c d s.val (64-s.val)) d)) ?_).trans ?_
    · simp only [U256Muldiv.shift_right_loop1.body, uncurry, nextLt 2#usize 3#usize 3#usize (by decide) rfl,
        inc2, index2, index3, shl_ok _ _ hc, shr_ok _ _ hs, complement_ok _ hs, complement_val, lift, update2, mixR, bind_ok]
    apply loopDone
    simp only [U256Muldiv.shift_right_loop1.body,uncurry,nextEq,bind_ok]
  have nz : s ≠ 0#u32 := by intro eq; rw [eq] at hp; exact (by decide : ¬ 0 < (0#u32).val) hp
  simp only [U256Muldiv.shift_right,lift,wordCount32,
    show U64_RESOLUTION * 4#u32 = ok 256#u32 by unfold U64_RESOLUTION; rfl,
    show ¬ s ≥ 256#u32 by change ¬ 256 ≤ s.val; omega, copyWords,run0,uncurry,nz,↓reduceIte,
    wordsMinusOne,core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default,show UScalar.cast .U32 4#usize = 4#u32 by simpa [NUM_WORDS] using wordCount32,
    show 4#usize - 1#usize = ok 3#usize by simpa [NUM_WORDS] using wordsMinusOne, NUM_WORDS,run1,index3,
    shr_ok _ _ hs,update3,bind_ok]

private theorem leftZero (x : U256Muldiv) : x.shift_left 0#u32 = ok x := by
  have run : U256Muldiv.shift_left_loop0 0#u32 x = ok (0#u32,x) := by
    unfold U256Muldiv.shift_left_loop0
    apply loopDone
    simp only [U256Muldiv.shift_left_loop0.body,show ¬ 0#u32 ≥ U64_RESOLUTION by unfold U64_RESOLUTION; decide,↓reduceIte]
  simp only [U256Muldiv.shift_left, lift,wordCount32,show U64_RESOLUTION * 4#u32 = ok 256#u32 by unfold U64_RESOLUTION; rfl,
    show ¬ 0#u32 ≥ 256#u32 by decide, copy_eq,run,uncurry,↓reduceIte,bind_ok]

private theorem rightZero (x : U256Muldiv) : x.shift_right 0#u32 = ok x := by
  have run : U256Muldiv.shift_right_loop0 0#u32 x = ok (0#u32,x) := by
    unfold U256Muldiv.shift_right_loop0
    apply loopDone
    simp only [U256Muldiv.shift_right_loop0.body,show ¬ 0#u32 ≥ U64_RESOLUTION by unfold U64_RESOLUTION; decide,↓reduceIte]
  simp only [U256Muldiv.shift_right, lift,wordCount32,show U64_RESOLUTION * 4#u32 = ok 256#u32 by unfold U64_RESOLUTION; rfl,
    show ¬ 0#u32 ≥ 256#u32 by decide, copy_eq,run,uncurry,↓reduceIte,bind_ok]

private theorem shR_val (x : Std.U64) (t : Nat) : (shR x t).val = x.val/2^t := by
  change (x.bv >>> t).toNat = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl

private theorem mix_val (x y : Std.U64) (s t : Nat) (hst : s+t=64) :
    (mixL x y s t).val = x.val%2^t*2^s + y.val/2^t := by
  have p : 2^t*2^s = (18446744073709551616 : Nat) := by rw [← pow_add,show t+s=64 by omega]; rfl
  have bnd : y.val/2^t < 2^s := (Nat.div_lt_iff_lt_mul (by positivity)).2
    (by rw [Nat.mul_comm,p]; exact y.hBounds)
  change ((x.bv <<< s) ||| (y.bv >>> t)).toNat = _
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  change (x.val*2^s % (18446744073709551616 : Nat) ||| y.val/2^t) = _
  rw [← p,Nat.mul_mod_mul_right,← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt bnd,Nat.shiftLeft_eq]

private theorem mixR_val (x y : Std.U64) (s t : Nat) (hst : s+t=64) :
    (mixR x y s t).val = y.val%2^s*2^t + x.val/2^s := by
  have eq : mixR x y s t = mixL y x t s := by
    apply UScalar.eq_of_val_eq
    change (_ ||| _ : BitVec 64).toNat = (_ ||| _ : BitVec 64).toNat
    rw [BitVec.or_comm]
  rw [eq,mix_val _ _ _ _ (by omega)]

private theorem left_digit (x y : Std.U64) (s t : Nat) (hst : s+t=64) :
    (mixL x y s t).val + x.val/2^t*(18446744073709551616 : Nat) = x.val*2^s + y.val/2^t := by
  rw [mix_val x y s t hst]
  have p : (18446744073709551616 : Nat) = 2^s*2^t := by rw [← pow_add,hst]; rfl
  have eq := congrArg (· * 2^s) (Nat.div_add_mod x.val (2^t))
  rw [p]
  linarith only [eq]

private theorem right_digit (x y : Std.U64) (s t : Nat) (hst : s+t=64) :
    (mixR x y s t).val*2^s + x.val%2^s = x.val + y.val%2^s*(18446744073709551616 : Nat) := by
  rw [mixR_val x y s t hst]
  have p : (18446744073709551616 : Nat) = 2^s*2^t := by rw [← pow_add,hst]; rfl
  rw [p]
  linarith only [Nat.div_add_mod x.val (2^s)]

private theorem left_value {x y : U256Muldiv} {s : Std.U32}
    (hs : s.val < 64) (h : x.shift_left s = ok y) :
    toNat y + (digit x 3#usize).val/2^(64-s.val)*(18446744073709551616 : Nat)^4 = toNat x*2^s.val := by
  by_cases hz : s.val = 0
  · obtain rfl : s = 0#u32 := UScalar.eq_of_val_eq hz
    rw [leftZero,Result.ok.injEq] at h
    subst y
    have eq := Nat.div_eq_of_lt (digit x 3#usize).hBounds
    change toNat x + _ / (18446744073709551616 : Nat) * (18446744073709551616 : Nat)^4 = toNat x*1
    simp [show (digit x 3#usize).val / (18446744073709551616 : Nat) = 0 from eq]
  obtain ⟨a,b,c,d,rfl⟩ := words_cases x
  rw [leftWords _ _ _ _ _ (by omega) hs,Result.ok.injEq] at h
  subst y
  let t := 64-s.val
  have st : s.val+t=64 := by dsimp [t]; omega
  have eq0 := left_digit a 0#u64 _ _ st
  have m0 : mixL a 0#u64 s.val t = shL a s.val := by
    apply UScalar.eq_of_val_eq
    change ((_ ||| (0#64 >>> t)) : BitVec 64).toNat = _
    rw [BitVec.toNat_or,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; change (_ ||| 0/_) = _; rw [Nat.zero_div,Nat.or_zero]; rfl
  rw [m0,show (0#u64).val/2^t = 0 by change 0/_=_; simp,Nat.add_zero] at eq0
  rw [toNat_words,toNat_words]
  change _ + d.val/2^t*(18446744073709551616 : Nat)^4 = _
  linarith only [eq0,left_digit b a _ _ st,left_digit c b _ _ st,left_digit d c _ _ st]

private theorem right_value {x y : U256Muldiv} {s : Std.U32}
    (hs : s.val < 64) (h : x.shift_right s = ok y) :
    toNat y = toNat x/2^s.val := by
  by_cases hz : s.val = 0
  · obtain rfl : s = 0#u32 := UScalar.eq_of_val_eq hz
    rw [rightZero,Result.ok.injEq] at h
    subst y; exact (Nat.div_one _).symm
  obtain ⟨a,b,c,d,rfl⟩ := words_cases x
  rw [rightWords _ _ _ _ _ (by omega) hs,Result.ok.injEq] at h
  subst y
  let t := 64-s.val
  have st : s.val+t=64 := by dsimp [t]; omega
  apply Eq.symm
  apply Nat.div_eq_of_lt_le
  all_goals
    rw [toNat_words,toNat_words,shR_val]
    have eq := Nat.div_add_mod d.val (2^s.val)
    have ha := Nat.mod_lt a.val (by positivity : 0 < 2^s.val)
    linarith only [eq,right_digit a b _ _ st,right_digit b c _ _ st,
      right_digit c d _ _ st,ha,Nat.zero_le (a.val%2^s.val)]

private theorem leading (x : Std.U64) (hx : 0 < x.val) :
    let s := (core.num.U64.leading_zeros x).val
    s < 64 ∧ (18446744073709551616 : Nat) ≤ 2*(x.val*2^s) ∧ (x.val+1)*2^s ≤ (18446744073709551616 : Nat) := by
  let m := Nat.log 2 x.val
  have hm : m < 64 := Nat.log_lt_of_lt_pow (by omega) x.hBounds
  have nz : x.bv ≠ 0 := by intro eq; change 0 < x.bv.toNat at hx; rw [eq] at hx; contradiction
  have vl : (core.num.U64.leading_zeros x).val = 63-m := by
    change (Aeneas.Std.BitVec.leadingZeros x.bv)%2^32 = _
    rw [Aeneas.Std.BitVec.leadingZeros,ite_eq_right nz]
    change (64-m-1)%2^32 = _
    omega
  dsimp only
  rw [vl]
  have low := Nat.mul_le_mul_right (2^(63-m)) (Nat.pow_log_le_self 2 (by omega : x.val ≠ 0))
  have high := Nat.mul_le_mul_right (2^(63-m)) (Nat.lt_pow_succ_log_self (by decide : 1<2) x.val)
  change 2^m*2^(63-m) ≤ _ at low
  change _ ≤ 2^(m+1)*2^(63-m) at high
  rw [← pow_add, show m+(63-m)=63 by omega] at low
  rw [← pow_add, show m+1+(63-m)=64 by omega] at high
  exact ⟨by omega,by omega,high⟩

private theorem top_digit (x : U256Muldiv) (i : Usize) (hi : (numLimbs x).val = i.val+1) :
    (digit x i).val = toNat x/(18446744073709551616 : Nat)^i.val ∧ 0 < (digit x i).val := by
  obtain ⟨h4,hu,hl⟩ := length_bounds x
  rw [hi,pow_succ] at hu
  have eq : (digit x i).val = toNat x/(18446744073709551616 : Nat)^i.val := by
    rw [digit_val _ _ (by omega),Nat.mod_eq_of_lt]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by simpa [Nat.mul_comm] using hu)
  refine ⟨eq,?_⟩
  rw [eq]
  apply Nat.div_pos _ (by positivity)
  simpa [hi] using hl (by omega)

private theorem scaled_divisor {b b' : U256Muldiv} {i : Usize}
    (hi : (numLimbs b).val = i.val+1) {s : Std.U32}
    (hs : s = core.num.U64.leading_zeros (digit b i))
    (h : b.shift_left s = ok b') :
    toNat b' = toNat b*2^s.val ∧ toNat b' < (18446744073709551616 : Nat)^(numLimbs b).val ∧
      (18446744073709551616 : Nat) ≤ 2*(toNat b'/(18446744073709551616 : Nat)^((numLimbs b).val-1)) := by
  obtain ⟨eq,nz⟩ := top_digit b i hi
  obtain ⟨ss,lo,up⟩ := leading (digit b i) nz
  rw [← hs] at ss lo up
  have p : 0 < 2^s.val := by positivity
  have bound : toNat b*2^s.val < (18446744073709551616 : Nat)^(numLimbs b).val := by
    have v := (prefix_bounds (toNat b) ((18446744073709551616 : Nat)^i.val) (by positivity)).2
    rw [← eq] at v
    have a := Nat.mul_lt_mul_of_pos_right v p
    have c := Nat.mul_le_mul_right ((18446744073709551616 : Nat)^i.val) up
    rw [hi,pow_succ]
    linarith only [a,c]
  have val' := left_value ss h
  have h4 := (length_bounds b).1
  have lim := Nat.pow_le_pow_right (by decide : 0 < (18446744073709551616 : Nat)) h4
  have carry : (digit b 3#usize).val/2^(64-s.val) = 0 := by omega
  rw [carry,zero_mul,Nat.add_zero] at val'
  refine ⟨val',val' ▸ bound,?_⟩
  rw [hi,Nat.add_sub_cancel,val']
  have z := Nat.mul_le_mul_right (2^s.val) (Nat.div_mul_le_self (toNat b) ((18446744073709551616 : Nat)^i.val))
  have z' : (digit b i).val * 2^s.val ≤ toNat b*2^s.val/(18446744073709551616 : Nat)^i.val := by
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    rw [eq]; linarith only [z]
  omega

private def initialCarry (a : U256Muldiv) (i : Usize) (s : Std.U32) : Result (U256Muldiv × Std.U64) :=
  if numLimbs a = NUM_WORDS then
    if core.num.U64.leading_zeros (digit a i) < s then do
      let x ← Array.index_usize a.items i
      let t ← U64_RESOLUTION - s
      let k ← x >>> t
      ok (a,k)
    else ok (a,0#u64)
  else ok (a,0#u64)

private theorem carry_value {a out : U256Muldiv} {i : Usize} {s : Std.U32} {k : Std.U64}
    (hi : (numLimbs a).val = i.val+1) (hs : s.val < 64) (h : initialCarry a i s = ok (out,k)) :
    out = a ∧ k.val = (digit a 3#usize).val/2^(64-s.val) := by
  unfold initialCarry at h
  split at h
  · rename_i full
    have vi : i = 3#usize := by apply UScalar.eq_of_val_eq; rw [full,NUM_WORDS] at hi; change 4 = _ at hi; change _ = 3; omega
    subst i
    have ld := leading _ (top_digit a _ hi).2
    split at h
    · rename_i lt
      change (core.num.U64.leading_zeros _).val < s.val at lt
      have hc : (complement s).val < 64 := by rw [complement_val]; omega
      have get := get_digit a 3#usize (by decide)
      unfold U256Muldiv.get_word at get
      simp only [get,complement_ok s hs,shr_ok _ _ hc,bind_ok,Result.ok.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨rfl,by rw [shR_val,complement_val]⟩
    · rename_i ge
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have le : s.val ≤ (core.num.U64.leading_zeros (digit a 3#usize)).val := Nat.le_of_not_gt ge
      have z := Nat.mul_le_mul_left ((digit a 3#usize).val+1) (Nat.pow_le_pow_right (by decide : 0<2) le)
      have p : 2^(64-s.val)*2^s.val = (18446744073709551616 : Nat) := by rw [← pow_add,show 64-s.val+s.val=64 by omega]; rfl
      have lt : (digit a 3#usize).val < 2^(64-s.val) := by
        apply Nat.lt_of_mul_lt_mul_right (a := 2^s.val)
        rw [p]
        have up := ld.2.2
        have pos : 0 < 2^s.val := by positivity
        linarith only [z,up,pos]
      exact ⟨rfl,(Nat.div_eq_of_lt lt).symm⟩
  · rename_i short
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have h4 := (length_bounds a).1
    have ne : (numLimbs a).val ≠ 4 := fun eq => short (UScalar.eq_of_val_eq (by simpa [NUM_WORDS] using eq))
    have bound := (length_bounds a).2.1.trans_le (Nat.pow_le_pow_right (by decide : 0 < (18446744073709551616 : Nat))
      (show (numLimbs a).val ≤ 3 by omega))
    rw [digit_val _ _ (by decide)]
    change a = a ∧ 0 = (toNat a/(18446744073709551616 : Nat)^3%(18446744073709551616 : Nat))/_
    simp [Nat.div_eq_of_lt bound]

private theorem long_division {a b q r : U256Muldiv} {flag : Bool}
    (large : 3 ≤ (numLimbs a).val) (multi : 2 ≤ (numLimbs b).val)
    (ordered : (numLimbs b).val ≤ (numLimbs a).val)
    (h : a.div b flag = ok (q,r)) : Correct a b q r flag := by
  have hb := divisor_pos h
  have anz : numLimbs a ≠ 0#usize := by intro eq; rw [eq] at large; contradiction
  have bne : numLimbs b ≠ 1#usize := by intro eq; rw [eq] at multi; contradiction
  have ge : ¬ numLimbs a < numLimbs b := Nat.not_lt_of_ge ordered
  have ge3 : ¬ numLimbs a < 3#usize := Nat.not_lt_of_ge large
  simp only [U256Muldiv.div,copy_eq,newZero,count_eq,asserted hb,anz,bne,ge,ge3,↓reduceIte,
    bind_ok,lift] at h
  obtain ⟨bi,hbi,h⟩ := bind_inv h
  have vb := sub_val hbi
  change (numLimbs b).val = bi.val+1 at vb
  have boundB := (length_bounds b).1
  rw [get_digit b bi (by omega),bind_ok] at h
  obtain ⟨ai,hai,h⟩ := bind_inv h
  have va := sub_val hai
  change (numLimbs a).val = ai.val+1 at va
  have boundA := (length_bounds a).1
  rw [get_digit a ai (by omega),bind_ok] at h
  let s := core.num.U64.leading_zeros (digit b bi)
  have ss : s.val < 64 := (leading _ (top_digit b bi vb).2).1
  obtain ⟨⟨a0,k⟩,hc,h⟩ := bind_inv h
  obtain ⟨rfl,hk⟩ := carry_value (s := s) va ss hc
  obtain ⟨a',ha',h⟩ := bind_inv h
  obtain ⟨b',hb',h⟩ := bind_inv h
  have xa := left_value ss ha'
  have ex : extended a' k = toNat a0 * 2^s.val := by rw [extended,hk]; exact xa
  obtain ⟨db,du,dn⟩ := scaled_divisor vb (s := s) rfl hb'
  obtain ⟨diff,hdiff,h⟩ := bind_inv h
  obtain ⟨e,he,h⟩ := bind_inv h
  have vd := sub_val hdiff
  have ve := add_val he
  change e.val = diff.val+1 at ve
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default,bind_ok] at h
  obtain ⟨⟨R,Q⟩,hrun,h⟩ := bind_inv h
  have scaled_lt : extended a' k < toNat b' * (18446744073709551616 : Nat)^e.val := by
    have low := (length_bounds b).2.2 (by omega)
    have v := Nat.mul_le_mul_right ((18446744073709551616 : Nat)^e.val) low
    rw [← pow_add,show (numLimbs b).val-1+e.val = (numLimbs a0).val by omega] at v
    have z := Nat.mul_lt_mul_of_pos_right ((length_bounds a0).2.1.trans_le v)
      (by positivity : 0 < 2^s.val)
    rw [ex,db]
    linarith only [z]
  obtain ⟨eq,lt⟩ := multi_loop multi du dn e a' zero k 0 (by omega) scaled_lt
    (by simp [zero_val]) hrun
  rw [zero_val,Nat.mul_zero,Nat.add_zero,ex,db] at eq
  rw [db] at lt
  have sp : 0 < 2^s.val := by positivity
  have quot : toNat Q = toNat a0 / toNat b := by
    symm
    apply Nat.div_eq_of_lt_le
    · apply Nat.le_of_mul_le_mul_right (c := 2^s.val) _ sp
      linarith only [eq,Nat.zero_le (toNat R)]
    · apply Nat.lt_of_mul_lt_mul_right (a := 2^s.val)
      linarith only [eq,lt]
  have remn : toNat R / 2^s.val = toNat a0 % toNat b := by
    have v := congrArg (· * 2^s.val) (Nat.div_add_mod (toNat a0) (toNat b))
    rw [← quot] at v
    have z : toNat R = (toNat a0 % toNat b)*2^s.val := by linarith only [eq,v]
    rw [z,Nat.mul_div_cancel _ sp]
  cases flag
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨quot, rfl⟩
  · obtain ⟨r',hr',h⟩ := bind_inv h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨quot, (right_value ss hr').trans remn⟩

private theorem div_values (a b q r : U256Muldiv) (return_remainder : Bool)
    (h : U256Muldiv.div a b return_remainder = ok (q,r)) :
    Correct a b q r return_remainder := by
  by_cases short : numLimbs a < numLimbs b
  · exact short_dividend short h
  by_cases small : (numLimbs a).val ≤ 2
  · exact small_division small h
  by_cases one : numLimbs b = 1#usize
  · exact one_limb_division one h
  have ne : (numLimbs b).val ≠ 1 := fun eq => one (UScalar.eq_of_val_eq eq)
  have pos := divisor_pos h
  have bound := (length_bounds b).2.1
  have nz : (numLimbs b).val ≠ 0 := by intro eq; rw [eq,pow_zero] at bound; omega
  exact long_division (by omega) (by omega) (Nat.le_of_not_gt short) h

private theorem foldr_eq_toNat (x : U256Muldiv) :
    x.items.val.foldr (fun (w : Aeneas.Std.U64) (acc : Nat) => w.val + 2 ^ 64 * acc) 0 =
      toNat x := by
  obtain ⟨a,b,c,d,rfl⟩ := words_cases x
  change a.val + (18446744073709551616 : Nat) * (b.val + (18446744073709551616 : Nat) * (c.val + (18446744073709551616 : Nat) * (d.val + (18446744073709551616 : Nat) * 0))) =
    a.val + (18446744073709551616 : Nat) * (b.val + (18446744073709551616 : Nat) * (c.val + (18446744073709551616 : Nat) * d.val))
  simp

end B030

theorem orca_whirlpool_math.math.u256_math.U256Muldiv.div_ok_spec
    (n d q r : orca_whirlpool_math.math.u256_math.U256Muldiv) (return_remainder : Bool)
    (h : orca_whirlpool_math.math.u256_math.U256Muldiv.div n d return_remainder =
      Aeneas.Std.Result.ok (q, r)) :
    let v : orca_whirlpool_math.math.u256_math.U256Muldiv → Nat :=
      fun x => x.items.val.foldr (fun (w : Aeneas.Std.U64) (acc : Nat) => w.val + 2 ^ 64 * acc) 0
    v q = v n / v d ∧ v r = (if return_remainder then v n % v d else 0) := by
  simp only [B030.foldr_eq_toNat]
  exact B030.div_values n d q r return_remainder h
