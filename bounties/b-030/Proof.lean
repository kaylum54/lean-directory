import OrcaWhirlpoolMath

-- Arithmetic
namespace OrcaPrep

/-- Append one high-to-low limb to the processed prefix in single-word long division.
    The new quotient digit fits in one limb and the subtracted product leaves the exact remainder. -/
theorem divLimb (base d processed q r limb : Nat)
    (hd : 0 < d) (hr : r < d) (hl : limb < base) (inv : processed = q * d + r) :
    let n := r * base + limb
    n / d < base ∧ n - d * (n / d) = n % d ∧ n % d < d ∧
      processed * base + limb = (q * base + n / d) * d + n % d := by
  dsimp only
  have hlt : r * base + limb < d * base := calc
    r * base + limb < r * base + base := Nat.add_lt_add_left hl _
    _ = (r + 1) * base := (Nat.succ_mul r base).symm
    _ ≤ d * base := Nat.mul_le_mul_right base hr
  refine ⟨(Nat.div_lt_iff_lt_mul hd).2 (by rwa [Nat.mul_comm base d]), Nat.mod_eq_sub_mul_div.symm,
    Nat.mod_lt _ hd, ?_⟩
  rw [inv, Nat.add_mul, Nat.add_mul, Nat.mul_right_comm q d base, Nat.add_assoc, Nat.add_assoc]
  apply congrArg (fun x : Nat => q * base * d + x)
  rw [Nat.add_comm (_ / _ * _) _, Nat.mul_comm (_ / _) d, Nat.mod_add_div]

end OrcaPrep

-- OrcaBridge
open Aeneas Aeneas.Std orca_whirlpool_math

namespace OrcaPrep

theorem hiLoValue (hi lo : U64) :
    ∃ word : U128, math.u256_math.hi_lo hi lo = .ok word ∧
      word.val = hi.val * 2 ^ 64 + lo.val := by
  unfold math.u256_math.hi_lo math.u256_math.U64_RESOLUTION
  let w : U128 := ⟨(hi.bv.setWidth 128 <<< 64) ||| lo.bv.setWidth 128⟩
  refine ⟨w, ?_, ?_⟩
  · simp only [lift, bind_ok]
    change (do
      let n ← UScalar.shiftLeft (UScalar.cast .U128 hi) 64
      Result.ok (n ||| UScalar.cast .U128 lo)) = .ok w
    simp only [UScalar.shiftLeft, show 64 < UScalarTy.U128.numBits by decide, ↓reduceIte]
    apply (bind_ok _ _).trans
    rfl
  change (((hi.bv.setWidth 128 <<< 64) ||| lo.bv.setWidth 128) : BitVec 128).toNat = _
  rw [← BitVec.setWidth_append_eq_shiftLeft_setWidth_or (b := hi.bv) (b' := lo.bv)]
  change (hi.bv ++ lo.bv).toNat = _
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (b := lo.bv.toNat) (i := 64) lo.bv.isLt]
  rw [Nat.shiftLeft_eq]
  rfl

end OrcaPrep

-- SingleWord
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math

namespace OrcaPrep

private theorem bindSuccess {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := bind_ok x f

private theorem successfulResult {α : Type} {m : Result α} {p : α → Prop}
    (h : WP.spec m p) : ∃ v, m = .ok v ∧ p v := by
  cases e : m.match with
  | ok v =>
    have eq := Result.match.isOk.mp e
    exact ⟨v, eq, (WP.spec_ok ..).mp (eq ▸ h)⟩
  | div => simp [Result.match.isDiv.mp e, WP.spec_div] at h
  | vis eff k => simp [Result.match.isVis.mp e, WP.spec_vis] at h

theorem lowWord (x : U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo x = .ok (UScalar.cast .U64 x) := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo math.u256_math.U64_MAX
  simp only [lift, bind_ok]
  apply congrArg Result.ok
  apply (UScalar.eq_equiv_bv_eq ..).2
  change (x.bv &&& _).setWidth 64 = x.bv.setWidth 64
  rw [BitVec.setWidth_and]
  exact BitVec.and_allOnes

/-- The continuation writes exactly one quotient limb and carries the Euclidean remainder.
    The dividend and the previous quotient array are arbitrary. -/
theorem singleWordContinue (divisor dividend quotient : U256Muldiv)
    (it nextIt : core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
    (j : Usize) (k : U128) (hj : j.val < 4)
    (hnext : core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) it =
        .ok (some j, nextIt))
    (hk : k.val < divisor.items.val[0]!.val) :
    let d := divisor.items.val[0]!.val
    let n := k.val * 2 ^ 64 + dividend.items.val[j.val]!.val
    ∃ (digit : U64) (remn : U128),
      U256Muldiv.div_loop0.body divisor dividend it quotient k =
        .ok (.cont (nextIt, ⟨quotient.items.set j digit⟩, remn)) ∧
      digit.val = n / d ∧ remn.val = n % d ∧ remn.val < d := by
  dsimp only
  have valid (v : U256Muldiv) : v.items.val.length = 4 := v.items.property
  obtain ⟨limb, read, lv⟩ := successfulResult (Array.index_usize_spec dividend.items j
    (by change j.val < dividend.items.val.length; rwa [valid]))
  obtain ⟨dw, readD, dv⟩ := successfulResult (Array.index_usize_spec divisor.items 0#usize
    (by change 0 < divisor.items.val.length; rw [valid]; decide))
  have limbId : dividend.items.val[j.val]! = limb := by rw [lv, getElem!_pos]
  have denId : divisor.items.val[0]! = dw := by rw [dv, getElem!_pos]; rfl
  rw [denId] at hk ⊢
  rw [limbId]
  have smallK : k.val < 2^64 := Nat.lt_trans hk dw.bv.isLt
  obtain ⟨joined, joinEq, joinVal⟩ := hiLoValue (UScalar.cast .U64 k) limb
  rw [UScalar.cast_val_eq, show UScalarTy.U64.numBits = 64 by rfl, Nat.mod_eq_of_lt smallK] at joinVal
  let den := UScalar.cast .U128 dw
  have denVal : den.val = dw.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    exact Nat.lt_trans dw.bv.isLt (by decide)
  have pos : 0 < dw.val := Nat.zero_lt_of_lt hk
  obtain ⟨q, divide, qv⟩ := UScalar.div_spec joined (y := den) (by rw [denVal]; omega)
  change q.val = joined.val / den.val at qv
  have fits : den.val * q.val ≤ joined.val := by
    rw [qv, Nat.mul_comm]
    exact Nat.div_mul_le_self ..
  obtain ⟨prod, mulEq, pv⟩ := successfulResult
    (UScalar.mul_spec (x := den) (y := q) (Nat.le_trans fits (by simpa [U128.max_eq] using U128.le_max joined)))
  obtain ⟨remn, subEq, rv, _⟩ := successfulResult
    (UScalar.sub_spec (x := joined) (y := prod) (by simpa [pv] using fits))
  have qBound : q.val < 2^64 := by
    rw [qv, denVal, joinVal]
    exact (divLimb (2^64) dw.val k.val 0 k.val limb.val pos hk limb.bv.isLt (by simp)).1
  let digit := UScalar.cast .U64 q
  obtain ⟨arr, writeEq, av⟩ := successfulResult (Array.update_spec quotient.items j digit
    (by change j.val < quotient.items.val.length; rwa [valid]))
  refine ⟨digit, remn, ?_, ?_, ?_, ?_⟩
  · subst arr
    simp only [U256Muldiv.div_loop0.body, hnext, bind_ok]
    change (do
      let low ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo k
      let w ← U256Muldiv.get_word dividend j
      let n ← hi_lo low w
      let d ← U256Muldiv.get_word_u128 divisor 0#usize
      let q ← n / d
      let p ← d * q
      let rem ← n - p
      let lo ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo q
      let arr ← U256Muldiv.update_word quotient j lo
      Result.ok (ControlFlow.cont (nextIt, arr, rem))) = _
    dsimp only [den] at divide mulEq
    dsimp only [digit] at writeEq ⊢
    simp only [bindSuccess, bind_ok, lowWord, U256Muldiv.get_word,
      read, joinEq, U256Muldiv.get_word_u128, readD, U256Muldiv.update_word,
      divide, mulEq, subEq, writeEq]
  · rw [UScalar.cast_val_eq, show UScalarTy.U64.numBits = 64 by rfl, Nat.mod_eq_of_lt qBound, qv, denVal, joinVal]
  · rw [rv, pv, qv, ← Nat.mod_eq_sub_mul_div, denVal, joinVal]
  · rw [rv, pv, qv, ← Nat.mod_eq_sub_mul_div, denVal]
    exact Nat.mod_lt _ pos

end OrcaPrep

-- FourWords
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math
namespace OrcaPrep
def downFrom (hi : Usize) : core.iter.adapters.rev.Rev (core.ops.range.Range Usize) :=
  ⟨⟨0#usize, hi⟩⟩
abbrev rangeNext := core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize)

theorem predecessor (hi j : Usize) (h : hi.val = j.val + 1) :
    rangeNext (downFrom hi) = .ok (some j, downFrom j) := by
  have ltEq : core.iter.range.StepUsize.partialOrdInst.lt 0#usize hi = .ok true := by
    change Result.ok (decide ((0#usize).val < hi.val)) = _
    simp [h]
  have backEq : core.iter.range.Step.backward_checked core.iter.range.StepUsize hi 1#usize = .ok (some j) := by
    change core.iter.range.UScalarStep.backward_checked hi 1#usize = _
    unfold core.iter.range.UScalarStep.backward_checked
    have one : (1#usize).val ≤ hi.val := by simp [h]
    simp only [one, ↓reduceDIte]
    congr 2
    apply UScalar.eq_of_val_eq
    simp [h, UScalar.ofNatCore_val_eq]
  unfold rangeNext downFrom core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  simp only [
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, ltEq, bind_ok,
    ↓reduceIte]
  rw [backEq, bind_ok]
  apply (bind_ok _ _).trans
  rfl

theorem exhausted : rangeNext (downFrom 0#usize) = .ok (none, downFrom 0#usize) := by
  have hl : core.iter.range.StepUsize.partialOrdInst.lt 0#usize 0#usize = .ok false := by
    change Result.ok (decide ((0#usize).val < (0#usize).val)) = _
    simp
  unfold rangeNext downFrom core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  simp only [
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, hl, bind_ok, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem advance (divisor dividend quotient : U256Muldiv)
    (hi j : Usize) (k : U128) (hj : j.val < 4) (hs : hi.val = j.val + 1)
    (hk : k.val < divisor.items.val[0]!.val) (p q : Nat)
    (inv : p = q * divisor.items.val[0]!.val + k.val) :
    ∃ (digit : U64) (r : U128),
      U256Muldiv.div_loop0 (downFrom hi) divisor dividend quotient k =
        U256Muldiv.div_loop0 (downFrom j) divisor dividend ⟨quotient.items.set j digit⟩ r ∧
      r.val < divisor.items.val[0]!.val ∧
      p * 2^64 + dividend.items.val[j.val]!.val =
        (q * 2^64 + digit.val) * divisor.items.val[0]!.val + r.val := by
  obtain ⟨digit, r, step, dv, rv, bound⟩ := singleWordContinue divisor dividend quotient
    _ _ j k hj (predecessor hi j hs) hk
  refine ⟨digit, r, ?_, bound, ?_⟩
  · unfold U256Muldiv.div_loop0
    rw [loop.eq_def]
    change Std.bind (U256Muldiv.div_loop0.body divisor dividend (downFrom hi) quotient k) _ = _
    rw [step, bind_ok]
  · rw [dv, rv]
    exact (divLimb (2^64) _ p q _ _ (Nat.zero_lt_of_lt hk) hk
      (dividend.items.val[j.val]!).bv.isLt inv).2.2.2

theorem finish (d n q : U256Muldiv) (k : U128) :
    U256Muldiv.div_loop0 (downFrom 0#usize) d n q k = .ok (q, k) := by
  unfold U256Muldiv.div_loop0
  rw [loop.eq_def]
  change Std.bind (U256Muldiv.div_loop0.body d n (downFrom 0#usize) q k) _ = _
  have doneEq : U256Muldiv.div_loop0.body d n (downFrom 0#usize) q k = .ok (.done (q,k)) := by
    unfold U256Muldiv.div_loop0.body
    have e := exhausted
    unfold rangeNext at e
    rw [e, bind_ok]
    rfl
  rw [doneEq, bind_ok]

def wordsValue (v : U256Muldiv) : Nat :=
  ((v.items.val[3]!.val * 2^64 + v.items.val[2]!.val) * 2^64 +
    v.items.val[1]!.val) * 2^64 + v.items.val[0]!.val

private theorem writesValue (initial : U256Muldiv) (a b c d : U64) :
    wordsValue ⟨((((initial.items.set 3#usize a).set 2#usize b).set 1#usize c).set 0#usize d)⟩ =
      ((a.val * 2^64 + b.val) * 2^64 + c.val) * 2^64 + d.val := by
  unfold wordsValue
  have hlen : initial.items.val.length = 4 := initial.items.property
  simp only [Aeneas.Std.Array.set_val_eq]
  simp [hlen]

/-- Four descending limbs, starting with zero carry. No assumption is needed on
    the initial quotient buffer. The divisor is the value of its low limb. -/
theorem singleWordDivision (divisor dividend initial : U256Muldiv)
    (hd : 0 < divisor.items.val[0]!.val) :
    ∃ (q : U256Muldiv) (r : U128),
      U256Muldiv.div_loop0 (downFrom 4#usize) divisor dividend initial 0#u128 = .ok (q,r) ∧
      wordsValue q = wordsValue dividend / divisor.items.val[0]!.val ∧
      r.val = wordsValue dividend % divisor.items.val[0]!.val := by
  obtain ⟨w3, r3, e3, h3, v3⟩ := advance divisor dividend initial 4#usize 3#usize 0#u128
    (by simp) (by simp) (by simpa using hd) 0 0 (by simp)
  obtain ⟨w2, r2, e2, h2, v2⟩ := advance divisor dividend _ 3#usize 2#usize r3
    (by simp) (by simp) h3 _ _ v3
  obtain ⟨w1, r1, e1, h1, v1⟩ := advance divisor dividend _ 2#usize 1#usize r2
    (by simp) (by simp) h2 _ _ v2
  obtain ⟨w0, r0, e0, h0, v0⟩ := advance divisor dividend _ 1#usize 0#usize r1
    (by simp) (by simp) h1 _ _ v1
  let q : U256Muldiv := ⟨((((initial.items.set 3#usize w3).set 2#usize w2).set 1#usize w1).set 0#usize w0)⟩
  refine ⟨q, r0, ?_, ?_⟩
  · rw [e3, e2, e1, e0, finish]
  · have decomp : wordsValue dividend = wordsValue q * divisor.items.val[0]!.val + r0.val := by
      rw [show wordsValue q = _ from writesValue initial w3 w2 w1 w0]
      simpa [wordsValue] using v0
    rw [decomp, Nat.mul_comm (wordsValue q)]
    constructor
    · rw [Nat.mul_add_div hd, Nat.div_eq_of_lt h0, Nat.add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h0]

end OrcaPrep

-- WordDispatch
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math

namespace OrcaPrep

theorem threeWordDivision (divisor dividend initial : U256Muldiv)
    (hd : 0 < divisor.items.val[0]!.val) (hn : dividend.items.val[3]!.val = 0)
    (hq : initial.items.val[3]!.val = 0) :
    ∃ (q : U256Muldiv) (r : U128),
      U256Muldiv.div_loop0 (downFrom 3#usize) divisor dividend initial 0#u128 = .ok (q,r) ∧
      wordsValue q = wordsValue dividend / divisor.items.val[0]!.val ∧
      r.val = wordsValue dividend % divisor.items.val[0]!.val := by
  obtain ⟨w2, r2, e2, h2, v2⟩ := advance divisor dividend initial 3#usize 2#usize 0#u128
    (by simp) (by simp) (by simpa using hd) 0 0 (by simp)
  obtain ⟨w1, r1, e1, h1, v1⟩ := advance divisor dividend _ 2#usize 1#usize r2
    (by simp) (by simp) h2 _ _ v2
  obtain ⟨w0, r0, e0, h0, v0⟩ := advance divisor dividend _ 1#usize 0#usize r1
    (by simp) (by simp) h1 _ _ v1
  let q : U256Muldiv := ⟨((initial.items.set 2#usize w2).set 1#usize w1).set 0#usize w0⟩
  refine ⟨q, r0, ?_, ?_⟩
  · rw [e2, e1, e0, finish]
  · have size : initial.items.val.length = 4 := initial.items.property
    have qv : wordsValue q = (w2.val * 2^64 + w1.val) * 2^64 + w0.val := by
      unfold wordsValue q
      simp only [Aeneas.Std.Array.set_val_eq]
      simp [size] at hq ⊢
      simp [hq]
    have inv : wordsValue dividend = wordsValue q * divisor.items.val[0]!.val + r0.val := by
      rw [qv]
      unfold wordsValue
      rw [hn]
      simpa using v0
    rw [inv, Nat.mul_comm (wordsValue q)]
    exact ⟨by rw [Nat.mul_add_div hd, Nat.div_eq_of_lt h0, Nat.add_zero],
      by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h0]⟩

theorem copyExact (v : U256Muldiv) : v.copy = .ok v := by
  let blank := Aeneas.Std.Array.repeat 4#usize 0#u64
  have same : blank.to_slice.len = v.items.to_slice.len := by
    apply UScalar.eq_of_val_eq
    simp [Aeneas.Std.Array.to_slice, blank]
  have recover : blank.from_slice v.items.to_slice = v.items := by
    apply Aeneas.Std.Array.eq_iff .. |>.2
    rw [Aeneas.Std.Array.from_slice_val]
    · simp [Aeneas.Std.Array.to_slice]
    · simp [Aeneas.Std.Array.to_slice]
  unfold U256Muldiv.copy
  simp only [lift, Aeneas.Std.Array.to_slice_mut, bind_ok]
  change Std.bind (core.slice.Slice.copy_from_slice _ blank.to_slice v.items.to_slice) _ = _
  simp only [core.slice.Slice.copy_from_slice, same, ↓reduceIte, bind_ok]
  change Result.ok (U256Muldiv.mk (blank.from_slice v.items.to_slice)) = _
  rw [recover]

def packed (k : U128) : U256Muldiv :=
  ⟨Aeneas.Std.Array.make 4#usize [UScalar.cast .U64 k,
    UScalar.cast .U64 (⟨k.bv.ushiftRight 64⟩ : U128), 0#u64, 0#u64]⟩

theorem packExact (k : U128) : U256Muldiv.new 0#u128 k = .ok (packed k) := by
  have high (x : U128) : U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi x =
      .ok (UScalar.cast .U64 (⟨x.bv.ushiftRight 64⟩ : U128)) := by
    unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi math.u256_math.U64_RESOLUTION
    change Std.bind (UScalar.shiftRight x 64) _ = _
    simp only [UScalar.shiftRight, show 64 < UScalarTy.U128.numBits by decide, ↓reduceIte, bind_ok]
  unfold U256Muldiv.new
  simp only [lowWord, high, bind_ok]
  rfl

theorem packedValue (k : U128) : wordsValue (packed k) = k.val := by
  simp only [wordsValue, packed, Aeneas.Std.Array.make_val]
  simp
  change (k.bv.toNat >>> 64) % 2^64 * 2^64 + k.bv.toNat % 2^64 = _
  rw [Nat.shiftRight_eq_div_pow]
  have bound : k.bv.toNat / 2^64 < 2^64 := (Nat.div_lt_iff_lt_mul (by decide)).2 k.bv.isLt
  rw [Nat.mod_eq_of_lt bound, Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  rfl


private theorem scanStep (v : U256Muldiv) (hi j : Usize)
    (succEq : hi.val = j.val + 1) (hj : j.val < 4) :
    U256Muldiv.num_words_loop (downFrom hi) v.items =
      if v.items.val[j.val]! != 0#u64 then .ok hi
      else U256Muldiv.num_words_loop (downFrom j) v.items := by
  have idx : v.items.index_usize j = .ok v.items.val[j.val]! := by
    have h : j.val < v.items.val.length := by rw [v.items.property]; exact hj
    unfold Aeneas.Std.Array.index_usize
    rw [Aeneas.Std.Array.getElem?_Usize_eq]
    rw [List.getElem?_eq_getElem h, getElem!_pos]
  have inc : j + 1#usize = Result.ok hi := by
    have bound : j.val + (1#usize).val ≤ UScalar.max .Usize := by scalar_tac
    have spec := UScalar.add_spec (x := j) (y := 1#usize) bound
    cases eq : (j + 1#usize : Result Usize).match with
    | ok w =>
      have ew := Result.match.isOk.mp eq
      rw [ew, WP.spec_ok] at spec
      rw [ew]
      congr 1
      apply UScalar.eq_of_val_eq
      simpa [succEq] using spec
    | div => simp [Result.match.isDiv.mp eq, WP.spec_div] at spec
    | vis e k => simp [Result.match.isVis.mp eq, WP.spec_vis] at spec
  have nx := predecessor hi j succEq
  unfold rangeNext at nx
  unfold U256Muldiv.num_words_loop
  rw [loop.eq_def]
  by_cases nz : (v.items.val[j.val]! != 0#u64) = true
  · have stop : U256Muldiv.num_words_loop.body v.items (downFrom hi) = .ok (.done hi) := by
      unfold U256Muldiv.num_words_loop.body
      rw [nx, bind_ok]
      change Std.bind (v.items.index_usize j) _ = _
      rw [idx, bind_ok, ite_eq_left nz, inc, bind_ok]
    rw [stop, bind_ok, ite_eq_left nz]
  · have cont : U256Muldiv.num_words_loop.body v.items (downFrom hi) = .ok (.cont (downFrom j)) := by
      unfold U256Muldiv.num_words_loop.body
      rw [nx, bind_ok]
      change Std.bind (v.items.index_usize j) _ = _
      rw [idx, bind_ok, ite_eq_right nz]
    rw [cont, bind_ok, ite_eq_right nz]

private theorem scanStart (v : U256Muldiv) :
    v.num_words = U256Muldiv.num_words_loop (downFrom 4#usize) v.items := by
  have l : v.items.to_slice.len = 4#usize := by
    apply UScalar.eq_of_val_eq
    simp [Aeneas.Std.Array.to_slice]
  unfold U256Muldiv.num_words
  simp only [lift, bind_ok, l]
  apply (bind_ok _ _).trans
  rfl

private theorem scanEmpty (v : U256Muldiv) :
    U256Muldiv.num_words_loop (downFrom 0#usize) v.items = .ok 0#usize := by
  unfold U256Muldiv.num_words_loop
  rw [loop.eq_def]
  have nx := exhausted
  unfold rangeNext at nx
  have doneEq : U256Muldiv.num_words_loop.body v.items (downFrom 0#usize) = .ok (.done 0#usize) := by
    unfold U256Muldiv.num_words_loop.body
    rw [nx, bind_ok]
    rfl
  rw [doneEq, bind_ok]

theorem wordCount (v : U256Muldiv) :
    v.num_words = .ok (if v.items.val[3]! != 0#u64 then 4#usize
      else if v.items.val[2]! != 0#u64 then 3#usize
      else if v.items.val[1]! != 0#u64 then 2#usize
      else if v.items.val[0]! != 0#u64 then 1#usize else 0#usize) := by
  rw [scanStart, scanStep v 4#usize 3#usize (by simp) (by simp),
    scanStep v 3#usize 2#usize (by simp) (by simp), scanStep v 2#usize 1#usize (by simp) (by simp),
    scanStep v 1#usize 0#usize (by simp) (by simp), scanEmpty]
  simp only [show (3#usize).val = 3 by simp, show (2#usize).val = 2 by simp,
    show (1#usize).val = 1 by simp, show (0#usize).val = 0 by simp, apply_ite Result.ok]

private theorem divideAt (n d : U256Muldiv) (count : Usize) (flag : Bool)
    (counts : n.num_words = .ok count) (countD : d.num_words = .ok 1#usize)
    (h : count = 3#usize ∨ count = 4#usize) :
    n.div d flag = Std.bind (U256Muldiv.div_loop0 (downFrom count) d n (packed 0#u128) 0#u128)
      (fun qr => if flag then Result.ok (qr.1, packed qr.2) else Result.ok (qr.1, packed 0#u128)) := by
  have nz : count ≠ 0#usize := by rcases h with rfl | rfl <;> decide
  have lt1 : ¬count < 1#usize := by rcases h with rfl | rfl <;> decide
  have lt3 : ¬count < 3#usize := by rcases h with rfl | rfl <;> decide
  have nonzero : ¬ (1#usize = 0#usize) := by decide
  unfold U256Muldiv.div
  simp only [copyExact, packExact, bind_ok, counts, countD, massert, nonzero, ↓reduceIte,
    nz, lt1, lt3, not_false_eq_true, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default]
  apply congrArg (Std.bind _)
  funext qr
  rcases qr with ⟨q,r⟩
  cases flag
  · rfl
  · simp

private theorem packageResult (flag : Bool) (m : Result (U256Muldiv × U256Muldiv))
    (q : U256Muldiv) (k : U128) (n d : Nat)
    (ret : m = (if flag then Result.ok (q, packed k) else Result.ok (q, packed 0#u128)))
    (qv : wordsValue q = n / d) (kv : k.val = n % d) :
    ∃ u v, m = .ok (u,v) ∧ wordsValue u = n/d ∧ wordsValue v = (if flag then n%d else 0) := by
  cases flag with
  | false => exact ⟨q, packed 0#u128, ret, qv, packedValue _⟩
  | true => exact ⟨q, packed k, ret, qv, (packedValue k).trans kv⟩

/-- Public Orca division for a three- or four-word dividend and a nonzero
    single-word divisor. With remainder disabled Orca returns a zero second 256-bit value. -/
theorem publicSingleWordDivision (n d : U256Muldiv) (flag : Bool)
    (large : n.items.val[2]! ≠ 0#u64 ∨ n.items.val[3]! ≠ 0#u64)
    (positive : 0 < d.items.val[0]!.val)
    (d1 : d.items.val[1]! = 0#u64) (d2 : d.items.val[2]! = 0#u64)
    (d3 : d.items.val[3]! = 0#u64) :
    ∃ q r, n.div d flag = .ok (q,r) ∧ wordsValue q = wordsValue n / wordsValue d ∧
      wordsValue r = (if flag then wordsValue n % wordsValue d else 0) := by
  have low : d.items.val[0]! ≠ 0#u64 := by
    intro h
    rw [h] at positive
    exact (Nat.lt_irrefl 0 positive)
  have countD : d.num_words = .ok 1#usize := by
    rw [wordCount]
    simp only [bne_iff_ne, ne_eq, d3, d2, d1, not_true_eq_false, low, not_false_eq_true, ↓reduceIte]
  have valueD : wordsValue d = d.items.val[0]!.val := by
    unfold wordsValue
    rw [d3, d2, d1]
    simp
  let count := if n.items.val[3]! = 0#u64 then 3#usize else 4#usize
  have counts : n.num_words = .ok count := by
    rw [wordCount]
    by_cases z : n.items.val[3]! = 0#u64
    · have nz : n.items.val[2]! ≠ 0#u64 := large.resolve_right (fun ne => ne z)
      simp only [count, bne_iff_ne, ne_eq, z, nz, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    · simp only [count, bne_iff_ne, ne_eq, z, not_false_eq_true, ↓reduceIte]
  have casesCount : count = 3#usize ∨ count = 4#usize := by unfold count; split <;> simp
  have run : ∃ q k, U256Muldiv.div_loop0 (downFrom count) d n (packed 0#u128) 0#u128 = .ok (q,k) ∧
      wordsValue q = wordsValue n / d.items.val[0]!.val ∧ k.val = wordsValue n % d.items.val[0]!.val := by
    unfold count
    split
    next z =>
      apply threeWordDivision _ _ _ positive
      · rw [z]; rfl
      · simp [packed]
    next => exact singleWordDivision _ _ _ positive
  obtain ⟨q,k,loopEq,qv,kv⟩ := run
  have ret := divideAt n d count flag counts countD casesCount
  rw [loopEq, bind_ok] at ret
  have quotientValue : wordsValue q = wordsValue n / wordsValue d := by rw [valueD]; exact qv
  have remValue : k.val = wordsValue n % wordsValue d := by rw [valueD]; exact kv
  exact packageResult flag (n.div d flag) q k (wordsValue n) (wordsValue d) ret quotientValue remValue

end OrcaPrep

-- SmallDivision
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math

namespace OrcaPrep

/-- Number of base-2^64 words needed by a natural in the U256 range. -/
def width256 (n : Nat) : Usize :=
  if n = 0 then 0#usize else if n < 2^64 then 1#usize else if n < 2^128 then 2#usize
  else if n < 2^192 then 3#usize else 4#usize

private theorem tagLimbs (a b c d : U64) :
    (if a != 0#u64 then 4#usize else if b != 0#u64 then 3#usize
      else if c != 0#u64 then 2#usize else if d != 0#u64 then 1#usize else 0#usize) =
      width256 (((a.val * 2^64 + b.val) * 2^64 + c.val) * 2^64 + d.val) := by
  have zero (x : U64) : (x != 0#u64) = true ↔ x.val ≠ 0 := by
    rw [bne_iff_ne]
    exact not_congr ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
  have := U64.le_max a
  have := U64.le_max b
  have := U64.le_max c
  have := U64.le_max d
  simp only [zero, width256]
  split_ifs <;> first | rfl | omega

theorem numWordsValue (x : U256Muldiv) : x.num_words = .ok (width256 (wordsValue x)) := by
  rw [wordCount]
  exact congrArg Result.ok (tagLimbs ..)

private theorem limbAt (x : U256Muldiv) (i : Usize) (h : i.val < 4) :
    x.items.index_usize i = .ok x.items.val[i.val]! := by
  have bound : i.val < x.items.val.length := by rw [x.items.property]; exact h
  unfold Aeneas.Std.Array.index_usize
  rw [Aeneas.Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem bound, getElem!_pos]

private theorem widthSmall {n : Nat} (h : n < 2^128) :
    ¬width256 n > 2#usize := by
  unfold width256
  split_ifs <;> decide

theorem toU128Exact (x : U256Muldiv) (small : wordsValue x < 2^128) :
    ∃ w, x.try_into_u128 = .ok (.Ok w) ∧ w.val = wordsValue x := by
  let hi := x.items.val[1]!
  let lo := x.items.val[0]!
  obtain ⟨w, joined, wv⟩ := hiLoValue hi lo
  have shift (h : U64) : UScalar.cast .U128 h <<< math.u256_math.U64_RESOLUTION =
      Result.ok (⟨(h.bv.setWidth 128) <<< 64⟩ : U128) := by
    unfold math.u256_math.U64_RESOLUTION
    change UScalar.shiftLeft (UScalar.cast .U128 h) 64 = _
    simp only [UScalar.shiftLeft, show 64 < UScalarTy.U128.numBits by decide, ↓reduceIte]
    rfl
  have eq : x.try_into_u128 = .ok (.Ok w) := by
    unfold U256Muldiv.try_into_u128
    rw [numWordsValue, bind_ok, ite_eq_right (widthSmall small)]
    simp only [limbAt x 1#usize (by simp), limbAt x 0#usize (by simp), lift, bind_ok, shift]
    unfold hi_lo at joined
    simp only [lift, bind_ok, shift, Result.ok.injEq] at joined
    rw [← joined]
    rfl
  refine ⟨w, eq, ?_⟩
  have fit (a b c d : Nat)
      (bound : ((a * 2^64 + b) * 2^64 + c) * 2^64 + d < 2^128) :
      c * 2^64 + d = ((a * 2^64 + b) * 2^64 + c) * 2^64 + d := by omega
  exact wv.trans (fit _ _ _ _ small)

private theorem widthPositive {n : Nat} (h : 0 < n) : width256 n ≠ 0#usize := by
  unfold width256
  rw [ite_eq_right (Nat.ne_of_gt h)]
  split_ifs <;> decide

private theorem valueLtOfWidthLt {n d : Nat} (lt : width256 n < width256 d) : n < d := by
  change (width256 n).val < (width256 d).val at lt
  unfold width256 at lt
  split_ifs at lt <;> simp at lt <;> omega

def DivisionExact (n d : U256Muldiv) (flag : Bool) : Prop :=
  ∃ q r, n.div d flag = .ok (q,r) ∧ wordsValue q = wordsValue n / wordsValue d ∧
    wordsValue r = (if flag then wordsValue n % wordsValue d else 0)

private theorem dispatchZero (n d : U256Muldiv) (flag : Bool) (hn : wordsValue n = 0)
    (hd : 0 < wordsValue d) : n.div d flag = .ok (packed 0#u128, packed 0#u128) := by
  have cn : n.num_words = .ok 0#usize := by rw [numWordsValue, hn]; rfl
  unfold U256Muldiv.div
  simp only [copyExact, packExact, bind_ok, cn, numWordsValue d, massert, widthPositive hd,
    not_false_eq_true, ↓reduceIte]

theorem publicZeroDividend (n d : U256Muldiv) (flag : Bool)
    (hn : wordsValue n = 0) (hd : 0 < wordsValue d) : DivisionExact n d flag := by
  refine ⟨_, _, dispatchZero n d flag hn hd, ?_, ?_⟩
  · rw [packedValue, hn, Nat.zero_div]; rfl
  · rw [packedValue, hn, Nat.zero_mod]; cases flag <;> rfl

private theorem dispatchShorter (n d : U256Muldiv) (flag : Bool)
    (nz : 0 < wordsValue n) (hd : 0 < wordsValue d)
    (shorter : width256 (wordsValue n) < width256 (wordsValue d)) :
    n.div d flag = .ok (packed 0#u128, if flag then n else packed 0#u128) := by
  unfold U256Muldiv.div
  simp only [copyExact, packExact, bind_ok, numWordsValue, massert, widthPositive hd,
    widthPositive nz, shorter, not_false_eq_true, ↓reduceIte]
  cases flag <;> rfl

theorem publicShorterDividend (n d : U256Muldiv) (flag : Bool) (hd : 0 < wordsValue d)
    (shorter : width256 (wordsValue n) < width256 (wordsValue d)) : DivisionExact n d flag := by
  by_cases z : wordsValue n = 0
  · exact publicZeroDividend n d flag z hd
  have lt := valueLtOfWidthLt shorter
  refine ⟨_, _, dispatchShorter n d flag (Nat.pos_of_ne_zero z) hd shorter, ?_, ?_⟩
  · rw [packedValue, Nat.div_eq_of_lt lt]; rfl
  · rw [Nat.mod_eq_of_lt lt]
    cases flag with
    | false => exact packedValue (0#u128)
    | true => rfl

private theorem remExact (x y : U128) (nz : y.val ≠ 0) :
    ∃ r : U128, (x % y : Result U128) = Result.ok r ∧ r.val = x.val % y.val := by
  refine ⟨⟨x.bv % y.bv⟩, ?_, ?_⟩
  · change UScalar.rem x y = _
    simp [UScalar.rem, nz]
  · change (x.bv % y.bv).toNat = _
    rw [BitVec.toNat_umod]
    rfl

private theorem runU128 (n d : U256Muldiv) (flag : Bool) (nz : 0 < wordsValue n)
    (positive : 0 < wordsValue d) (sameOrWider : ¬width256 (wordsValue n) < width256 (wordsValue d))
    (small : wordsValue n < 2^128) (x y q r : U128)
    (xn : n.try_into_u128 = .ok (.Ok x)) (yd : d.try_into_u128 = .ok (.Ok y))
    (quot : (x / y : Result U128) = Result.ok q) (remn : (x % y : Result U128) = Result.ok r) :
    n.div d flag = .ok (packed q, if flag then packed r else packed 0#u128) := by
  have smallWidth : width256 (wordsValue n) < 3#usize := by
    unfold width256
    split_ifs <;> decide
  unfold U256Muldiv.div
  simp only [copyExact, packExact, bind_ok, numWordsValue, massert, widthPositive positive,
    widthPositive nz, not_false_eq_true, sameOrWider, smallWidth, ↓reduceIte, xn, yd,
    core.result.Result.unwrap, quot]
  cases flag <;> simp only [remn, bind_ok, ↓reduceIte, Bool.false_eq_true]

private theorem valuesOfPacked (flag : Bool) (m : Result (U256Muldiv × U256Muldiv))
    (q r : U128) (n d : Nat)
    (ret : m = .ok (packed q, if flag then packed r else packed 0#u128))
    (qv : q.val = n/d) (rv : r.val = n%d) :
    ∃ u v, m = .ok (u,v) ∧ wordsValue u = n/d ∧ wordsValue v = (if flag then n%d else 0) := by
  cases flag with
  | false => exact ⟨_, _, ret, (packedValue q).trans qv, packedValue (0#u128)⟩
  | true => exact ⟨_, _, ret, (packedValue q).trans qv, (packedValue r).trans rv⟩

private theorem dispatchU128 (n d : U256Muldiv) (flag : Bool) (nz : 0 < wordsValue n)
    (positive : 0 < wordsValue d) (sameOrWider : ¬width256 (wordsValue n) < width256 (wordsValue d))
    (small : wordsValue n < 2^128) (smallD : wordsValue d < 2^128) : DivisionExact n d flag := by
  obtain ⟨x, xn, xv⟩ := toU128Exact n small
  obtain ⟨y, yd, yv⟩ := toU128Exact d smallD
  have ynz : y.val ≠ 0 := by rw [yv]; exact Nat.ne_of_gt positive
  obtain ⟨q, quot, qv⟩ := UScalar.div_spec x ynz
  obtain ⟨r, remn, rv⟩ := remExact x y ynz
  exact valuesOfPacked flag (n.div d flag) q r (wordsValue n) (wordsValue d)
    (runU128 n d flag nz positive sameOrWider small x y q r xn yd quot remn)
    (qv.trans (by rw [xv, yv])) (rv.trans (by rw [xv, yv]))

/-- Every dividend that fits in two limbs, against any positive U256 divisor. -/
theorem publicSmallDivision (n d : U256Muldiv) (flag : Bool)
    (small : wordsValue n < 2^128) (positive : 0 < wordsValue d) : DivisionExact n d flag := by
  by_cases z : wordsValue n = 0
  · exact publicZeroDividend n d flag z positive
  by_cases lt : width256 (wordsValue n) < width256 (wordsValue d)
  · exact publicShorterDividend n d flag positive lt
  apply dispatchU128 n d flag (Nat.pos_of_ne_zero z) positive lt small
  by_contra! large
  apply lt
  unfold width256
  split_ifs <;> first | decide | omega

private theorem oneLimbParts (d : U256Muldiv) (hd : 0 < wordsValue d) (small : wordsValue d < 2^64) :
    0 < d.items.val[0]!.val ∧ d.items.val[1]! = 0#u64 ∧
      d.items.val[2]! = 0#u64 ∧ d.items.val[3]! = 0#u64 := by
  have parts (a b c w : Nat) (lo : 0 < ((a * 2^64 + b) * 2^64 + c) * 2^64 + w)
      (hi : ((a * 2^64 + b) * 2^64 + c) * 2^64 + w < 2^64) :
      0 < w ∧ c = 0 ∧ b = 0 ∧ a = 0 := by omega
  obtain ⟨pos, c, b, a⟩ := parts _ _ _ _ hd small
  exact ⟨pos, UScalar.eq_of_val_eq c, UScalar.eq_of_val_eq b, UScalar.eq_of_val_eq a⟩

/-- The positive-divisor cases covered without normalized multi-word division. -/
theorem publicSimpleDivision (n d : U256Muldiv) (flag : Bool) (hd : 0 < wordsValue d)
    (covered : wordsValue n < 2^128 ∨ width256 (wordsValue n) < width256 (wordsValue d) ∨
      wordsValue d < 2^64) : DivisionExact n d flag := by
  by_cases h : wordsValue n < 2^128
  · exact publicSmallDivision n d flag h hd
  rcases covered.resolve_left h with short | single
  · exact publicShorterDividend n d flag hd short
  obtain ⟨pos, d1, d2, d3⟩ := oneLimbParts d hd single
  apply publicSingleWordDivision n d flag _ pos d1 d2 d3
  by_contra! zeros
  obtain ⟨c,b⟩ := zeros
  have lo := U64.le_max (n.items.val[0]!)
  have hi := U64.le_max (n.items.val[1]!)
  unfold wordsValue at h
  rw [c,b] at h
  change ¬(((0 * 2^64 + 0) * 2^64 + _) * 2^64 + _ < 2^128) at h
  omega

theorem publicZeroDivisor (n d : U256Muldiv) (flag : Bool) (hz : wordsValue d = 0) :
    n.div d flag = .fail .assertionFailure := by
  have cd : d.num_words = .ok 0#usize := by rw [numWordsValue, hz]; rfl
  unfold U256Muldiv.div
  simp only [copyExact, packExact, bind_ok, numWordsValue n, cd, massert, not_true_eq_false,
    ↓reduceIte, bind_fail]

end OrcaPrep

-- Multiword
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math

namespace OrcaPrep.Multiword

abbrev B : Nat := 2^64
abbrev Range := core.ops.range.Range Usize

private theorem multiwordReturns {α : Type} {m : Result α} {p : α → Prop}
    (h : WP.spec m p) : ∃ v, m = .ok v ∧ p v := by
  cases e : m.match with
  | ok v =>
    have ok := Result.match.isOk.mp e
    exact ⟨v, ok, (WP.spec_ok ..).mp (ok ▸ h)⟩
  | div => simp [Result.match.isDiv.mp e, WP.spec_div] at h
  | vis eff k => simp [Result.match.isVis.mp e, WP.spec_vis] at h

private theorem readWord (v : U256Muldiv) (i : Usize) (h : i.val < 4) :
    v.get_word_u128 i = .ok (UScalar.cast .U128 v.items.val[i.val]!) := by
  have bound : i.val < v.items.val.length := by rw [v.items.property]; exact h
  unfold U256Muldiv.get_word_u128 Aeneas.Std.Array.index_usize
  rw [Aeneas.Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem bound, getElem!_pos, bind_ok]

private theorem writeWord (v : U256Muldiv) (i : Usize) (w : U64) (h : i.val < 4) :
    v.update_word i w = .ok ⟨v.items.set i w⟩ := by
  have bound : i.val < v.items.val.length := by rw [v.items.property]; exact h
  unfold U256Muldiv.update_word Aeneas.Std.Array.update
  rw [Aeneas.Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem bound, bind_ok]
  rfl

/-- Everything outside the half-open interval agrees limb for limb. -/
def frame (before after : U256Muldiv) (first stop : Nat) : Prop :=
  ∀ pos, pos < first ∨ stop ≤ pos → after.items.val[pos]! = before.items.val[pos]!

private theorem writeFrame (v : U256Muldiv) (i : Usize) (w : U64) :
    frame v ⟨v.items.set i w⟩ i.val (i.val+1) := by
  intro pos outside
  have ne : i.val ≠ pos := by omega
  simp only [Aeneas.Std.Array.set_val_eq]
  simp only [List.getElem!_eq_getElem?_getD]
  rw [List.getElem?_set_ne ne]

private theorem joinFrame {a b c : U256Muldiv} {first stop : Nat}
    (h : first < stop) (single : frame a b first (first+1)) (rest : frame b c (first+1) stop) :
    frame a c first stop := by
  intro pos outside
  exact (rest pos (by omega)).trans (single pos (by omega))

private theorem writeValue (v : U256Muldiv) (i : Usize) (w : U64) (h : i.val < 4) :
    wordsValue ⟨v.items.set i w⟩ + B^i.val * v.items.val[i.val]!.val =
      wordsValue v + B^i.val * w.val := by
  have size : v.items.val.length = 4 := v.items.property
  unfold wordsValue
  simp only [Aeneas.Std.Array.set_val_eq]
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases cases with hi | hi | hi | hi <;> simp [hi, size, B] <;> omega

private theorem wideVal (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  exact Nat.lt_trans x.bv.isLt (by decide)

private def upper (x : U128) : U128 := ⟨x.bv.ushiftRight 64⟩

private theorem shiftUpper (x : U128) : x >>> math.u256_math.U64_RESOLUTION = Result.ok (upper x) := by
  unfold math.u256_math.U64_RESOLUTION
  change UScalar.shiftRight x 64 = _
  simp only [UScalar.shiftRight, show 64 < UScalarTy.U128.numBits by decide, ↓reduceIte]
  rfl

private theorem upperVal (x : U128) : (upper x).val = x.val / B := by
  change (x.bv.toNat >>> 64) = _
  rw [Nat.shiftRight_eq_div_pow]
  rfl

private theorem widenAdd (x y : U64) (k : U128) (hk : k.val ≤ 1) :
    (core.num.U128.wrapping_add
      (core.num.U128.wrapping_add (UScalar.cast .U128 x) (UScalar.cast .U128 y)) k).val =
      x.val + y.val + k.val := by
  simp only [core.num.U128.wrapping_add_val_eq, wideVal]
  have hx := U64.le_max x
  have hy := U64.le_max y
  rw [show UScalar.size .U128 = 2^128 by simp [UScalar.size_def],
    Nat.mod_eq_of_lt (show x.val + y.val < 2^128 by omega), Nat.mod_eq_of_lt (by omega)]

private theorem addStep (index : Usize) (v d : U256Muldiv) (it : Range) (k t : U128)
    (limit : index.val + it.end.val ≤ 4) (active : it.start.val < it.end.val) (hk : k.val ≤ 1) :
    ∃ (it' : Range) (v' : U256Muldiv) (k' t' : U128),
      div_loop_loop2.body index d it v k t = .ok (.cont (it',v',k',t')) ∧
      it'.start.val = it.start.val + 1 ∧ it'.end = it.end ∧ k'.val ≤ 1 ∧
      frame v v' (index.val+it.start.val) (index.val+it.start.val+1) ∧
      wordsValue v' + B^(index.val + it.start.val) * (B*k'.val) =
        wordsValue v + B^(index.val + it.start.val) * (d.items.val[it.start.val]!.val + k.val) := by
  obtain ⟨⟨opt,it'⟩, next, ho, hs, he⟩ := multiwordReturns (core.iter.range.IteratorRange.next_Usize_some_spec it active)
  subst opt
  obtain ⟨j, add, jv⟩ := multiwordReturns (UScalar.add_spec (x := index) (y := it.start) (by scalar_tac))
  have hj : j.val < 4 := by omega
  have hi : it.start.val < 4 := by omega
  let x := v.items.val[j.val]!
  let y := d.items.val[it.start.val]!
  let s := core.num.U128.wrapping_add
    (core.num.U128.wrapping_add (UScalar.cast .U128 x) (UScalar.cast .U128 y)) k
  let digit := UScalar.cast .U64 s
  have sv : s.val = x.val + y.val + k.val := widenAdd x y k hk
  refine ⟨it', ⟨v.items.set j digit⟩, upper s, s, ?_, hs, he, ?_, ?_, ?_⟩
  · unfold div_loop_loop2.body
    rw [next, bind_ok]
    change Std.bind (index + it.start) _ = _
    simp only [add, bind_ok, readWord v j hj, readWord d it.start hi, lift, lowWord, shiftUpper,
      writeWord _ j _ hj]
    rfl
  · rw [upperVal, sv]
    have := U64.le_max x
    have := U64.le_max y
    dsimp only [B]
    omega
  · rw [← jv]; apply writeFrame
  · rw [← jv]
    have split : digit.val + B * (upper s).val = x.val + (y.val + k.val) := by
      rw [upperVal, UScalar.cast_val_eq, show UScalarTy.U64.numBits = 64 by rfl,
        Nat.mod_add_div, sv, Nat.add_assoc]
    have changeVal := writeValue v j digit hj
    change wordsValue _ + B ^ j.val * (B * (upper s).val) = wordsValue v + B ^ j.val * (y.val + k.val)
    change wordsValue _ + B ^ j.val * x.val = _ at changeVal
    have sum := congrArg (fun n => B^j.val * n) split
    simp only [Nat.mul_add] at sum ⊢
    omega

/-- Numerical value of the lowest n words, in little-endian order. -/
def prefixValue (v : U256Muldiv) : Nat → Nat
  | 0 => 0
  | n+1 => prefixValue v n + B^n * v.items.val[n]!.val

private theorem addRange (index : Usize) (d v : U256Muldiv) (it : Range) (k t : U128)
    (limit : index.val + it.end.val ≤ 4) (order : it.start.val ≤ it.end.val)
    (hk : k.val ≤ 1) :
    ∃ (out : U256Muldiv) (carry : U128),
      div_loop_loop2 it index v d k t = .ok (out,carry) ∧ carry.val ≤ 1 ∧
      frame v out (index.val+it.start.val) (index.val+it.end.val) ∧
      wordsValue out + B^(index.val + it.end.val) * carry.val + B^index.val * prefixValue d it.start.val =
        wordsValue v + B^(index.val + it.start.val) * k.val + B^index.val * prefixValue d it.end.val := by
  by_cases active : it.start.val < it.end.val
  · obtain ⟨it',v',k',t',step,hs,he,hk',oneFrame,value⟩ := addStep index v d it k t limit active hk
    obtain ⟨out,carry,run,small,restFrame,inv⟩ := addRange index d v' it' k' t' (he ▸ limit)
      (by rw [hs,he]; omega) hk'
    refine ⟨out,carry,?_,small,?_,?_⟩
    · unfold div_loop_loop2
      rw [loop.eq_def]
      change Std.bind (div_loop_loop2.body index d it v k t) _ = _
      rw [step,bind_ok]
      exact run
    · rw [he,hs,← Nat.add_assoc] at restFrame
      exact joinFrame (by omega) oneFrame restFrame
    · rw [he,hs,prefixValue] at inv
      simp only [Nat.pow_add, Nat.pow_succ] at inv value ⊢
      ring_nf at inv value ⊢
      omega
  · obtain ⟨⟨opt,it'⟩,nx,ho,hi⟩ := multiwordReturns (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    subst opt it'
    have doneEq : div_loop_loop2.body index d it v k t = .ok (.done (v,k)) := by
      unfold div_loop_loop2.body
      rw [nx,bind_ok]
      rfl
    refine ⟨v,k,?_,hk,fun _ _ => rfl,?_⟩
    · unfold div_loop_loop2
      rw [loop.eq_def]
      change Std.bind (div_loop_loop2.body index d it v k t) _ = _
      rw [doneEq,bind_ok]
    · rw [show it.start.val = it.end.val by omega]
termination_by it.end.val - it.start.val
decreasing_by rw [he,hs]; omega

/-- On the range used by div_loop the translated add-back loop adds exactly the
    shifted divisor prefix; its one-bit carry accounts for the part outside the window. -/
theorem addBackExact (index len : Usize) (d v : U256Muldiv) (t : U128)
    (bounds : index.val + len.val ≤ 4) :
    ∃ (out : U256Muldiv) (carry : U128),
      div_loop_loop2 ⟨0#usize,len⟩ index v d 0#u128 t = .ok (out,carry) ∧
      carry.val ≤ 1 ∧ frame v out index.val (index.val+len.val) ∧ wordsValue out + B^(index.val + len.val) * carry.val =
        wordsValue v + B^index.val * prefixValue d len.val := by
  obtain ⟨out,c,run,hc,fr,eq⟩ := addRange index d v ⟨0#usize,len⟩ 0#u128 t bounds (by simp) (by simp)
  exact ⟨out,c,run,hc,by simpa using fr,by simpa [prefixValue] using eq⟩

private theorem borrowArithmetic (q p k x : Nat) (hq : q < B) (hx : x < B)
    (hk : k ≤ q) (hp : p + k ≤ B*q) :
    let t := ((x + (B^2 - k)) % (B^2) + (B^2 - p % B)) % (B^2)
    let c := (p / B % B + (B - t / B % B)) % B
    c ≤ q ∧ x + B*c = p + k + t % B := by
  dsimp only
  dsimp [B] at *
  omega

private def lowMask (p : U128) : U128 := p &&& UScalar.cast .U128 core.num.U64.MAX

private theorem maskVal (p : U128) : (lowMask p).val = p.val % B := by
  change (p.bv &&& _).toNat = _
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod p.val 64

private def multiwordDiff (x : U64) (k p : U128) : U128 :=
  core.num.U128.wrapping_sub (core.num.U128.wrapping_sub (UScalar.cast .U128 x) k) (lowMask p)

private def borrow (p t : U128) : U64 :=
  core.num.U64.wrapping_sub (UScalar.cast .U64 (upper p)) (UScalar.cast .U64 (upper t))

private theorem subtractStep (index : Usize) (d v : U256Muldiv) (it : Range) (k q : U128)
    (limit : index.val + it.end.val ≤ 4) (active : it.start.val < it.end.val)
    (hq : q.val < B) (hk : k.val ≤ q.val) :
    ∃ (it' : Range) (v' : U256Muldiv) (k' : U128),
      div_loop_loop1.body index d q it v k = .ok (.cont (it',v',k')) ∧
      it'.start.val = it.start.val + 1 ∧ it'.end = it.end ∧ k'.val ≤ q.val ∧
      frame v v' (index.val+it.start.val) (index.val+it.start.val+1) ∧
      wordsValue v + B^(index.val + it.start.val) * (B*k'.val) =
        wordsValue v' + B^(index.val + it.start.val) * (q.val*d.items.val[it.start.val]!.val + k.val) := by
  obtain ⟨⟨opt,it'⟩, nx, ho, hs, he⟩ := multiwordReturns (core.iter.range.IteratorRange.next_Usize_some_spec it active)
  subst opt
  obtain ⟨j, add, jv⟩ := multiwordReturns (UScalar.add_spec (x := index) (y := it.start) (by scalar_tac))
  have hj : j.val < 4 := by omega
  have hi : it.start.val < 4 := by omega
  let x := v.items.val[j.val]!
  let y := d.items.val[it.start.val]!
  have cap : q.val*y.val + k.val ≤ B*q.val := calc
    q.val*y.val + k.val ≤ q.val*(y.val + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ q.val*B := Nat.mul_le_mul_left _ y.bv.isLt
    _ = _ := Nat.mul_comm ..
  have fit : q.val*(UScalar.cast .U128 y).val ≤ UScalar.max .U128 := by
    rw [wideVal, UScalar.max_UScalarTy_U128_eq, U128.max_eq]
    dsimp [B] at *
    omega
  obtain ⟨p, prod, pv⟩ := multiwordReturns (UScalar.mul_spec fit)
  rw [wideVal] at pv
  let t := multiwordDiff x k p
  let w := UScalar.cast .U64 t
  let c := borrow p t
  have u128 : UScalar.size .U128 = B^2 := by simp [UScalar.size_def, B]
  have u64 : UScalar.size .U64 = B := by simp [UScalar.size_def, B]
  have tv : t.val = ((x.val + (B^2 - k.val)) % (B^2) + (B^2 - p.val % B)) % (B^2) := by
    simp only [t, multiwordDiff, core.num.U128.wrapping_sub_val_eq, wideVal, maskVal, u128]
  have cv : c.val = (p.val/B % B + (B - t.val/B % B)) % B := by
    simp only [c, borrow, core.num.U64.wrapping_sub_val_eq, UScalar.cast_val_eq, upperVal, u64]
    rfl
  have wv : w.val = t.val % B := UScalar.cast_val_eq ..
  have facts := borrowArithmetic q.val p.val k.val x.val hq x.bv.isLt hk (pv ▸ cap)
  dsimp only at facts
  rw [← tv, ← cv, ← wv] at facts
  refine ⟨it', ⟨v.items.set j w⟩, UScalar.cast .U128 c, ?_, hs, he, ?_, ?_, ?_⟩
  · have mask (z : U128) : U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 z = .ok (lowMask z) := by
      unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 math.u256_math.U64_MAX
      exact bind_ok _ _
    unfold div_loop_loop1.body
    rw [nx, bind_ok]
    change Std.bind (d.get_word_u128 it.start) _ = _
    dsimp only [y] at prod
    simp only [readWord d it.start hi, bind_ok, prod, add, readWord v j hj, lift, mask, lowWord,
      writeWord _ j _ hj, shiftUpper]
    rfl
  · rw [wideVal]; exact facts.1
  · rw [← jv]; apply writeFrame
  · rw [wideVal, ← jv]
    have changeVal := writeValue v j w hj
    change wordsValue _ + B ^ j.val * x.val = _ at changeVal
    have sum := congrArg (fun n => B^j.val * n) facts.2
    simp only [Nat.mul_add, pv] at sum ⊢
    dsimp only [y] at sum
    omega

private theorem subRange (index : Usize) (d v : U256Muldiv) (it : Range) (k q : U128)
    (limit : index.val + it.end.val ≤ 4) (order : it.start.val ≤ it.end.val)
    (hq : q.val < B) (hk : k.val ≤ q.val) :
    ∃ (out : U256Muldiv) (carry : U128),
      div_loop_loop1 it index v d q k = .ok (out,carry) ∧ carry.val ≤ q.val ∧
      frame v out (index.val+it.start.val) (index.val+it.end.val) ∧
      wordsValue v + B^(index.val + it.end.val) * carry.val + B^index.val * q.val * prefixValue d it.start.val =
        wordsValue out + B^(index.val + it.start.val) * k.val + B^index.val * q.val * prefixValue d it.end.val := by
  by_cases active : it.start.val < it.end.val
  · obtain ⟨it',v',k',step,hs,he,hk',oneFrame,value⟩ := subtractStep index d v it k q limit active hq hk
    obtain ⟨out,carry,run,small,restFrame,inv⟩ := subRange index d v' it' k' q (he ▸ limit)
      (by rw [hs,he]; omega) hq hk'
    refine ⟨out,carry,?_,small,?_,?_⟩
    · unfold div_loop_loop1
      rw [loop.eq_def]
      change Std.bind (div_loop_loop1.body index d q it v k) _ = _
      rw [step,bind_ok]
      exact run
    · rw [he,hs,← Nat.add_assoc] at restFrame
      exact joinFrame (by omega) oneFrame restFrame
    · rw [he,hs,prefixValue] at inv
      simp only [Nat.pow_add, Nat.pow_succ] at inv value ⊢
      ring_nf at inv value ⊢
      omega
  · obtain ⟨⟨opt,it'⟩,nx,ho,hi⟩ := multiwordReturns (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    subst opt it'
    have doneEq : div_loop_loop1.body index d q it v k = .ok (.done (v,k)) := by
      unfold div_loop_loop1.body
      rw [nx,bind_ok]
      rfl
    refine ⟨v,k,?_,hk,fun _ _ => rfl,?_⟩
    · unfold div_loop_loop1
      rw [loop.eq_def]
      change Std.bind (div_loop_loop1.body index d q it v k) _ = _
      rw [doneEq,bind_ok]
    · rw [show it.start.val = it.end.val by omega]
termination_by it.end.val - it.start.val
decreasing_by rw [he,hs]; omega

/-- The translated multiply/subtract loop removes the shifted product of the trial
    digit and the divisor prefix. The outgoing borrow is bounded by the trial digit. -/
theorem multiplySubtractExact (index len : Usize) (d v : U256Muldiv) (q : U128)
    (bounds : index.val + len.val ≤ 4) (hq : q.val < B) :
    ∃ (out : U256Muldiv) (carry : U128),
      div_loop_loop1 ⟨0#usize,len⟩ index v d q 0#u128 = .ok (out,carry) ∧ carry.val ≤ q.val ∧
      frame v out index.val (index.val+len.val) ∧
      wordsValue v + B^(index.val + len.val)*carry.val =
        wordsValue out + B^index.val * q.val * prefixValue d len.val := by
  obtain ⟨out,c,run,hc,fr,eq⟩ := subRange index d v ⟨0#usize,len⟩ 0#u128 q bounds (by simp) hq (by simp)
  exact ⟨out,c,run,hc,by simpa using fr,by simpa [prefixValue] using eq⟩

private theorem highWord (x : U128) : U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi x =
    .ok (UScalar.cast .U64 (upper x)) := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi
  rw [shiftUpper, bind_ok]

private theorem highTest (x : U128) : (UScalar.cast .U64 (upper x) != 0#u64) = true ↔ B ≤ x.val := by
  rw [bne_iff_ne]
  have ez : UScalar.cast .U64 (upper x) = 0#u64 ↔ (upper x).val % B = 0 := by
    constructor
    · intro h
      have eq := congrArg (fun w : U64 => w.val) h
      exact (UScalar.cast_val_eq ..).symm.trans eq
    · intro h
      exact UScalar.eq_of_val_eq ((UScalar.cast_val_eq ..).trans h)
  apply (not_congr ez).trans
  rw [upperVal]
  have bound := x.bv.isLt
  change x.val < 2^128 at bound
  dsimp [B]
  omega

/-- Once a trial digit satisfies both comparisons, it is the quotient of the
    three-word numerator by the two-word divisor prefix, given the upper bracket. -/
private theorem prefixQuotient (q hi lo r w : Nat) (upperBound :
    (q*hi+r)*B+w < (q+1)*(hi*B+lo)) (lowerBound : q*lo ≤ r*B+w) :
    ((q*hi+r)*B+w) / (hi*B+lo) = q := by
  apply Nat.div_eq_of_lt_le _ upperBound
  calc
    q*(hi*B+lo) = q*hi*B+q*lo := by ring
    _ ≤ q*hi*B+(r*B+w) := Nat.add_le_add_left lowerBound _
    _ = _ := by ring

private def correctionBody (d lo q r c p : U128) :
    Result (ControlFlow (U128 × U128 × U128 × U128) U128) := do
  let q' ← q - 1#u128
  let r' ← r + d
  let h ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi r'
  if h != 0#u64 then Result.ok (.done q') else do
    let lowR ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo r'
    let lowC ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo c
    let c' ← hi_lo lowR lowC
    let p' ← p - lo
    Result.ok (.cont (q',r',c',p'))

private theorem chooseCorrection (d lo q r c p : U128) :
    div_loop_loop0.body d lo q r c p =
      if B ≤ q.val ∨ c.val < p.val then correctionBody d lo q r c p else .ok (.done q) := by
  unfold div_loop_loop0.body
  rw [highWord, bind_ok]
  by_cases large : B ≤ q.val
  · rw [ite_eq_left ((highTest q).2 large), ite_eq_left (Or.inl large)]
    rfl
  · rw [ite_eq_right (fun h => large ((highTest q).1 h))]
    by_cases bad : c.val < p.val
    · rw [ite_eq_left (show p > c from bad), ite_eq_left (Or.inr bad)]
      rfl
    · rw [ite_eq_right (show ¬ p > c from bad), ite_eq_right (not_or_intro large bad)]

private theorem digitTooBig (q d r w lo : Nat) (bad : r*B+w < q*lo) :
    (q*d+r)*B+w < q*(d*B+lo) := by
  calc
    _ = q*d*B + (r*B+w) := by ring
    _ < q*d*B + q*lo := Nat.add_lt_add_left bad _
    _ = _ := by ring

private theorem posFactor {n a b : Nat} (h : n < a*b) : 0 < a := by
  by_cases z : a = 0
  · rw [z,Nat.zero_mul] at h; omega
  · omega

private theorem cappedAt {n q d lo r w : Nat} (nv : n = (q*d+r)*B+w)
    (hq : q < B) (roof : B-1 ≤ q ∨ n < (q+1)*(d*B+lo)) (lower : q*lo ≤ r*B+w)
    (den : 0 < d*B+lo) : q = min (B-1) (n/(d*B+lo)) := by
  subst n
  apply Nat.le_antisymm
  · apply Nat.le_min.mpr
    refine ⟨by omega, ?_⟩
    apply (Nat.le_div_iff_mul_le den).2
    calc
      q*(d*B+lo) = q*d*B+q*lo := by ring
      _ ≤ q*d*B+(r*B+w) := Nat.add_le_add_left lower _
      _ = _ := by ring
  · rcases roof with sat | strict
    · exact Nat.le_trans (Nat.min_le_left ..) sat
    · exact Nat.le_trans (Nat.min_le_right ..) (Nat.le_of_eq (prefixQuotient q d lo r w strict lower))

private theorem overUnsaturated {q r d lo w : Nat} (hr : B ≤ r) (hl : lo < B)
    (h : (q*d+r)*B+w < B*(d*B+lo+1)) : q < B := by
  by_contra! hq
  have qd := Nat.mul_le_mul_right d hq
  have whole := Nat.mul_le_mul_right B (Nat.add_le_add qd hr)
  have tail := Nat.mul_le_mul_left B (show lo+1 ≤ B by omega)
  ring_nf at whole h tail
  omega

private theorem correctDigits (d lo q r c p : U128) (n w : Nat)
    (hd : d.val < B) (hl : lo.val < B) (hw : w < B) (hr : r.val < B) (cap : q.val ≤ B+1)
    (nv : n = (q.val*d.val+r.val)*B+w)
    (cv : c.val = r.val*B+w) (pv : p.val = q.val*lo.val)
    (roof : B-1 ≤ q.val ∨ n < (q.val+1)*(d.val*B+lo.val)) (window : n < B*(d.val*B+lo.val+1))
    (den : 0 < d.val*B+lo.val) :
    ∃ z, div_loop_loop0 d q r lo c p = .ok z ∧ z.val < B ∧ z.val = min (B-1) (n/(d.val*B+lo.val)) := by
  by_cases need : B ≤ q.val ∨ c.val < p.val
  · have bracket : B ≤ q.val ∨ n < q.val*(d.val*B+lo.val) := by
      rcases need with large | bad
      · exact Or.inl large
      · rw [cv,pv] at bad
        rw [nv]; exact Or.inr (digitTooBig _ _ _ _ _ bad)
    have pos : 0 < q.val := bracket.elim (fun h => Nat.lt_of_lt_of_le (by decide : 0 < B) h) posFactor
    obtain ⟨u, ue, uv, _⟩ := multiwordReturns (UScalar.sub_spec (x := q) (y := 1#u128) (show 1 ≤ q.val from pos))
    change u.val = q.val - 1 at uv
    have qu : q.val = u.val + 1 := by omega
    have rcap : r.val + d.val ≤ UScalar.max .U128 := by
      rw [UScalar.max_UScalarTy_U128_eq, U128.max_eq]
      dsimp [B] at *
      omega
    obtain ⟨v, ve, vv⟩ := multiwordReturns (UScalar.add_spec rcap)
    have nextN : n = (u.val*d.val+v.val)*B+w := by rw [nv, qu, vv, Nat.succ_mul]; ring
    have newRoof : B-1 ≤ u.val ∨ n < (u.val+1)*(d.val*B+lo.val) := by
      rcases bracket with large | bad
      · exact Or.inl (by omega)
      · exact Or.inr (by rw [← qu]; exact bad)
    have unroll : div_loop_loop0 d q r lo c p =
      Std.bind (correctionBody d lo q r c p) (fun flow => match flow with
        | .done z => .ok z | .cont (q',r',c',p') => div_loop_loop0 d q' r' lo c' p') := by
      unfold div_loop_loop0
      rw [loop.eq_def]
      change Std.bind (div_loop_loop0.body d lo q r c p) _ = _
      rw [chooseCorrection, ite_eq_left need]
      apply congrArg (Std.bind _)
      funext flow
      cases flow with
      | done => rfl
      | cont v => rcases v with ⟨_,_,_,_⟩; rfl
    rw [unroll]
    by_cases over : B ≤ v.val
    · have endEq : correctionBody d lo q r c p = .ok (.done u) := by
        unfold correctionBody
        simp only [ue,ve,highWord,show (UScalar.cast .U64 (upper v) != 0#u64) = true from (highTest v).2 over,
          ↓reduceIte, bind_ok]
      rw [endEq,bind_ok]
      have bound : u.val*lo.val ≤ v.val*B+w := calc
        u.val*lo.val ≤ B*lo.val := Nat.mul_le_mul_right _ (by omega)
        _ ≤ B*B := Nat.mul_le_mul_left _ (by omega)
        _ ≤ v.val*B+w := Nat.le_trans (Nat.mul_le_mul_right B over) (Nat.le_add_right _ _)
      have lt : u.val < B := overUnsaturated over hl (by rwa [← nextN])
      exact ⟨u,rfl,lt,cappedAt nextN lt newRoof bound den⟩
    · have vlt : v.val < B := by omega
      have subOK : lo.val ≤ p.val := by rw [pv,qu,Nat.succ_mul]; omega
      obtain ⟨p', sub, pval, _⟩ := multiwordReturns (UScalar.sub_spec subOK)
      have pval' : p'.val = u.val*lo.val := by rw [pval,pv,qu,Nat.succ_mul]; omega
      obtain ⟨c', joinEq, joinVal⟩ := hiLoValue (UScalar.cast .U64 v) (UScalar.cast .U64 c)
      have cval : c'.val = v.val*B+w := by
        rw [joinVal,UScalar.cast_val_eq,UScalar.cast_val_eq]
        change v.val % B * B + c.val % B = _
        rw [Nat.mod_eq_of_lt vlt,cv,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hw]
      have stage : correctionBody d lo q r c p = .ok (.cont (u,v,c',p')) := by
        unfold correctionBody
        simp only [ue,ve,highWord,ite_eq_right (fun h => over ((highTest v).1 h)),lowWord,
          joinEq,sub,bind_ok]
      rw [stage,bind_ok]
      exact correctDigits d lo u v c' p' n w hd hl hw vlt (by omega) nextN cval pval' newRoof window den
  · have eq : div_loop_loop0 d q r lo c p = .ok q := by
      unfold div_loop_loop0
      rw [loop.eq_def]
      change Std.bind (div_loop_loop0.body d lo q r c p) _ = _
      rw [chooseCorrection,ite_eq_right need,bind_ok]
    have lower : q.val*lo.val ≤ r.val*B+w := by rw [← cv,← pv]; exact Nat.le_of_not_gt (fun h => need (Or.inr h))
    have lt : q.val < B := Nat.lt_of_not_ge (fun h => need (Or.inl h))
    exact ⟨q,eq,lt,cappedAt nv lt roof lower den⟩
termination_by q.val
decreasing_by omega

/-- Initial trial and refinement on the translated scalar operations. The two-word
    head is bounded by B*d + lo, including equality (saturation). -/
theorem refineNormalizedTrial (head : U128) (d lo w : U64)
    (norm : B ≤ 2*d.val) (window : head.val ≤ B*d.val + lo.val) :
    ∃ (q p r c z : U128),
      head / UScalar.cast .U128 d = Result.ok q ∧
      UScalar.cast .U128 d * q = Result.ok p ∧ head - p = Result.ok r ∧
      r.val = head.val % d.val ∧
      hi_lo (UScalar.cast .U64 r) w = .ok c ∧
      div_loop_loop0 (UScalar.cast .U128 d) q r (UScalar.cast .U128 lo) c
        (core.num.U128.wrapping_mul q (UScalar.cast .U128 lo)) = .ok z ∧
      z.val < B ∧ z.val = min (B-1) ((head.val*B+w.val)/(d.val*B+lo.val)) := by
  have dpos : 0 < d.val := by dsimp [B] at norm; omega
  obtain ⟨q,qe,qv⟩ := UScalar.div_spec head (y := UScalar.cast .U128 d) (by rw [wideVal]; omega)
  rw [wideVal] at qv
  have bound : (UScalar.cast .U128 d).val*q.val ≤ head.val := by rw [wideVal,qv,Nat.mul_comm]; exact Nat.div_mul_le_self ..
  obtain ⟨p,prod,pv⟩ := multiwordReturns (UScalar.mul_spec (x := UScalar.cast .U128 d) (y := q)
    (Nat.le_trans bound (by simpa [U128.max_eq] using U128.le_max head)))
  obtain ⟨r,sub,rv,_⟩ := multiwordReturns (UScalar.sub_spec (x := head) (y := p) (by rwa [pv]))
  have rem : r.val = head.val % d.val := by rw [rv,pv,wideVal,qv,Nat.mod_eq_sub_mul_div]
  have small : r.val < B := Nat.lt_trans (rem ▸ Nat.mod_lt _ dpos) d.bv.isLt
  have cap : q.val ≤ B+1 := by
    have lt : head.val < (B+2)*d.val := calc
      _ ≤ B*d.val+lo.val := window
      _ < B*d.val+(2*d.val) := Nat.add_lt_add_left (Nat.lt_of_lt_of_le lo.bv.isLt norm) _
      _ = _ := (Nat.add_mul ..).symm
    rw [qv]
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul dpos).2 lt)
  obtain ⟨c,joinEq,cv⟩ := hiLoValue (UScalar.cast .U64 r) w
  rw [UScalar.cast_val_eq, show UScalarTy.U64.numBits = 64 by rfl, Nat.mod_eq_of_lt small] at cv
  let cmp := core.num.U128.wrapping_mul q (UScalar.cast .U128 lo)
  have cmpv : cmp.val = q.val*lo.val := by
    have prodLt : q.val*lo.val < B^2 := calc
      _ ≤ (B+1)*(B-1) := Nat.mul_le_mul cap (Nat.le_pred_of_lt lo.bv.isLt)
      _ < _ := by decide
    simp only [cmp,core.num.U128.wrapping_mul_val_eq,wideVal]
    rw [show UScalar.size .U128 = B^2 by simp [UScalar.size_def,B],Nat.mod_eq_of_lt prodLt]
  have hval : head.val = q.val*d.val+r.val := by rw [qv,rem,Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have roof : head.val*B+w.val < (q.val+1)*(d.val*B+lo.val) := calc
    _ < (head.val+1)*B := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left w.bv.isLt _
    _ ≤ ((q.val+1)*d.val)*B := Nat.mul_le_mul_right _ (by rw [Nat.succ_mul,hval]; have := Nat.mod_lt head.val dpos; omega)
    _ ≤ _ := by rw [Nat.mul_assoc,Nat.mul_add]; omega
  have capN : head.val*B+w.val < B*(d.val*B+lo.val+1) := calc
    _ < (head.val+1)*B := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left w.bv.isLt _
    _ ≤ (B*d.val+lo.val+1)*B := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  obtain ⟨z,done,sz,zv⟩ := correctDigits (UScalar.cast .U128 d) (UScalar.cast .U128 lo) q r c cmp
    (head.val*B+w.val) w.val (wideVal d ▸ d.bv.isLt) (wideVal lo ▸ lo.bv.isLt) w.bv.isLt small cap
    (by rw [wideVal,← hval]) cv (by rwa [wideVal]) (Or.inr (by rwa [wideVal,wideVal]))
    (by rwa [wideVal,wideVal]) (by rw [wideVal,wideVal]; exact Nat.lt_of_lt_of_le (Nat.mul_pos dpos (by decide : 0 < B)) (Nat.le_add_right ..))
  exact ⟨q,p,r,c,z,qe,prod,sub,rem,joinEq,done,sz,by simpa only [wideVal] using zv⟩

/-- Restoring omitted low words changes a capped prefix estimate by at most one.
    M is the place value of the omitted suffix. -/
theorem trialBracket (prefixN prefixD tailN tailD M : Nat)
    (mpos : 0 < M) (dsize : B ≤ prefixD) (tn : tailN < M) (td : tailD < M)
    (window : prefixN*M+tailN < B*(prefixD*M+tailD)) :
    let q := min (B-1) (prefixN/prefixD)
    let exactDigit := (prefixN*M+tailN)/(prefixD*M+tailD)
    exactDigit ≤ q ∧ q ≤ exactDigit+1 := by
  let d := prefixD*M+tailD
  let n := prefixN*M+tailN
  let q := min (B-1) (prefixN/prefixD)
  have dp : 0 < prefixD := Nat.lt_of_lt_of_le (by decide : 0 < B) dsize
  have pos : 0 < d := Nat.lt_of_lt_of_le (Nat.mul_pos dp mpos) (Nat.le_add_right ..)
  have hcap : n/d < B := (Nat.div_lt_iff_lt_mul pos).2 window
  have htop : n < (prefixN/prefixD+1)*d := calc
    n < (prefixN+1)*M := by unfold n; rw [Nat.succ_mul]; omega
    _ ≤ ((prefixN/prefixD+1)*prefixD)*M := Nat.mul_le_mul_right _ (by rw [Nat.mul_comm _ prefixD]; exact Nat.lt_mul_div_succ _ dp)
    _ ≤ _ := by unfold d; rw [Nat.mul_assoc,Nat.mul_add]; exact Nat.le_add_right ..
  have floorUpper : n/d < prefixN/prefixD+1 := (Nat.div_lt_iff_lt_mul pos).2 htop
  change n/d ≤ q ∧ q ≤ n/d+1
  refine ⟨Nat.le_min.mpr ⟨by omega,by omega⟩,?_⟩
  by_cases z : q = 0
  · rw [z]; exact Nat.zero_le _
  have qp : q-1+1 = q := Nat.sub_add_cancel (Nat.pos_of_ne_zero z)
  have qB : q-1 ≤ prefixD := by
    have : q ≤ B-1 := Nat.min_le_left ..
    omega
  have tail : (q-1)*tailD ≤ prefixD*M := Nat.mul_le_mul qB (Nat.le_of_lt td)
  have top : q*prefixD ≤ prefixN :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right ..)) (Nat.div_mul_le_self ..)
  have fit : (q-1)*d ≤ n := calc
    (q-1)*d = (q-1)*(prefixD*M)+(q-1)*tailD := Nat.mul_add ..
    _ ≤ (q-1)*(prefixD*M)+prefixD*M := Nat.add_le_add_left tail _
    _ = q*prefixD*M := by rw [← Nat.succ_mul]; change (q-1+1)*(prefixD*M) = _; rw [qp,Nat.mul_assoc]
    _ ≤ prefixN*M+tailN := Nat.le_trans (Nat.mul_le_mul_right _ top) (Nat.le_add_right ..)
  have lower : q-1 ≤ n/d := (Nat.le_div_iff_mul_le pos).2 fit
  exact qp ▸ (Nat.add_le_add_right lower 1)

/-- For a bracketed trial, a borrow is exactly the decision to decrement the trial.
    This specifies the quotient and remainder expected after correction. -/
theorem correctedDigit (n d trial : Nat) (hd : 0 < d)
    (bounds : n/d ≤ trial ∧ trial ≤ n/d+1) :
    let q := if n < trial*d then trial-1 else trial
    q = n/d ∧ n-q*d = n%d := by
  let q := if n < trial*d then trial-1 else trial
  have exactQ : q = n/d := by
    unfold q
    split
    next h =>
      have strict : n/d < trial := (Nat.div_lt_iff_lt_mul hd).2 h
      exact (show ∀ a b : Nat, a < b → b ≤ a+1 → b-1 = a by omega) _ _ strict bounds.2
    next h =>
      have lo : trial ≤ n/d := (Nat.le_div_iff_mul_le hd).2 (Nat.le_of_not_gt h)
      exact Nat.le_antisymm lo bounds.1
  refine ⟨exactQ,?_⟩
  change n-q*d = _
  rw [exactQ,Nat.mul_comm,Nat.mod_eq_sub_mul_div]

end OrcaPrep.Multiword

-- NormalizedTrial
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math

namespace OrcaPrep.Multiword

private theorem windowHeadBound (head w vs M tn td : Nat) (tail : td < M)
    (win : (head*B+w)*M+tn < B*(vs*M+td)) : head ≤ vs := by
  by_contra! over
  have below : B*(vs*M+td) ≤ ((head*B+w)*M+tn) := calc
    _ ≤ B*(vs*M+M) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_of_lt tail) _)
    _ = ((vs+1)*B)*M := by ring
    _ ≤ (head*B)*M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ over)
    _ ≤ (head*B+w)*M+tn := Nat.le_trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) (Nat.le_add_right ..)
  omega

/-- For a normalized full division window, the actual estimator returns either
    the true quotient digit or its successor. The low tails may be arbitrary. -/
theorem machineTrialBracket (head : U128) (d lo w : U64) (M nt dt : Nat)
    (mp : 0 < M) (ntLt : nt < M) (dtLt : dt < M) (normalized : B ≤ 2*d.val)
    (window : (head.val*B+w.val)*M+nt < B*((d.val*B+lo.val)*M+dt)) :
    ∃ (q p r c z : U128),
      head / UScalar.cast .U128 d = Result.ok q ∧
      UScalar.cast .U128 d * q = Result.ok p ∧ head - p = Result.ok r ∧
      hi_lo (UScalar.cast .U64 r) w = .ok c ∧
      div_loop_loop0 (UScalar.cast .U128 d) q r (UScalar.cast .U128 lo) c
        (core.num.U128.wrapping_mul q (UScalar.cast .U128 lo)) = .ok z ∧
      z.val < B ∧
      let exactDigit := ((head.val*B+w.val)*M+nt)/((d.val*B+lo.val)*M+dt)
      exactDigit ≤ z.val ∧ z.val ≤ exactDigit+1 := by
  have cap : head.val ≤ B*d.val+lo.val := by
    rw [Nat.mul_comm B d.val]
    exact windowHeadBound _ _ _ _ _ _ dtLt window
  obtain ⟨q,p,r,c,z,hq,hp,hr,_,hc,hz,sz,estimate⟩ := refineNormalizedTrial head d lo w normalized cap
  have dp : 0 < d.val := by dsimp [B] at normalized; omega
  have ds : B ≤ d.val*B+lo.val := calc
    B = 1*B := (Nat.one_mul B).symm
    _ ≤ d.val*B := Nat.mul_le_mul_right _ dp
    _ ≤ _ := Nat.le_add_right ..
  refine ⟨q,p,r,c,z,hq,hp,hr,hc,hz,sz,?_⟩
  dsimp only
  rw [estimate]
  exact trialBracket _ _ _ _ _ mp ds ntLt dtLt window

end OrcaPrep.Multiword

-- NormalizedOrbit
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math

namespace OrcaPrep.Multiword

def extendedValue (r : U256Muldiv) (carry : U64) : Nat := wordsValue r + B^4*carry.val

private theorem bindWitness {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : Std.bind m f = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases e : m.match with
  | ok a =>
    have eq := Result.match.isOk.mp e
    exact ⟨a,eq,by rwa [eq,bind_ok] at h⟩
  | div => simp [Result.match.isDiv.mp e,bind_div] at h
  | vis eff k => simp [Result.match.isVis.mp e,bind_vis] at h

private theorem finishOuter (d v q : U256Muldiv) (len : Usize) (c : U64) :
    U256Muldiv.div_loop1 (downFrom 0#usize) d v q len c = .ok (v,q) := by
  have e := exhausted
  unfold rangeNext at e
  have body : U256Muldiv.div_loop1.body d len (downFrom 0#usize) v q c = .ok (.done (v,q)) := by
    unfold U256Muldiv.div_loop1.body
    rw [e,bind_ok]
    rfl
  unfold U256Muldiv.div_loop1
  rw [loop.eq_def]
  change Std.bind (U256Muldiv.div_loop1.body d len (downFrom 0#usize) v q c) _ = _
  rw [body,bind_ok]

private theorem nextOuter (d v q : U256Muldiv) (len hi j : Usize) (c : U64)
    (succEq : hi.val = j.val+1) :
    U256Muldiv.div_loop1 (downFrom hi) d v q len c =
      Std.bind (div_loop j len v c d q) (fun ((q',v'),c') =>
        U256Muldiv.div_loop1 (downFrom j) d v' q' len c') := by
  have nx := predecessor hi j succEq
  unfold rangeNext at nx
  unfold U256Muldiv.div_loop1
  rw [loop.eq_def]
  change Std.bind (U256Muldiv.div_loop1.body d len (downFrom hi) v q c) _ = _
  unfold U256Muldiv.div_loop1.body
  rw [nx,bind_ok]
  change Std.bind (Std.bind (div_loop j len v c d q) _) _ = _
  rw [Std.bind_assoc]
  apply congrArg (Std.bind _)
  funext s
  rcases s with ⟨⟨a,b⟩,c'⟩
  exact bind_ok _ _

/-- Local contract still to be discharged for the translated head-word updates.
    The window's Euclidean quotient is the digit, scaled by its word position in the buffer. -/
def DigitContract (d : U256Muldiv) (len : Usize) : Prop :=
  ∀ (j : Usize) (v q : U256Muldiv) (c : U64) (q' v' : U256Muldiv) (c' : U64),
    j.val + len.val ≤ 4 →
    extendedValue v c < B^(j.val+1)*wordsValue d →
    B^(j.val+1) ∣ wordsValue q →
    div_loop j len v c d q = .ok ((q',v'),c') →
    let unit := B^j.val*wordsValue d
    extendedValue v' c' = extendedValue v c % unit ∧
      wordsValue q' = wordsValue q + B^j.val*(extendedValue v c / unit)

private theorem valueBound (v : U256Muldiv) : wordsValue v < B^4 := by
  have := U64.le_max v.items.val[0]!
  have := U64.le_max v.items.val[1]!
  have := U64.le_max v.items.val[2]!
  have := U64.le_max v.items.val[3]!
  dsimp only [wordsValue,B]
  omega

private theorem combine (r q s Q P D n : Nat) (inv : r+D*q = n) (pos : 0 < P*D)
    (remn : s = r%(P*D)) (quot : Q = q+P*(r/(P*D))) :
    s+D*Q = n ∧ s < P*D := by
  refine ⟨?_,remn ▸ Nat.mod_lt _ pos⟩
  rw [← inv,remn,quot,Nat.mul_add]
  have eq := Nat.mod_add_div r (P*D)
  calc
    _ = (r%(P*D)+(P*D)*(r/(P*D)))+D*q := by ring
    _ = _ := by rw [eq]

/-- Correctness on return of the actual reverse outer loop, parameterized by a single-digit contract. -/
theorem outerFromDigit (d : U256Muldiv) (len : Usize) (hd : 0 < wordsValue d)
    (step : DigitContract d len) (hi : Usize) (v q : U256Muldiv) (c : U64) (n : Nat)
    (space : hi.val+len.val ≤ 5) (inv : extendedValue v c + wordsValue d*wordsValue q = n)
    (bound : extendedValue v c < B^hi.val*wordsValue d)
    (aligned : B^hi.val ∣ wordsValue q)
    (lastR lastQ : U256Muldiv) (run : U256Muldiv.div_loop1 (downFrom hi) d v q len c = .ok (lastR,lastQ)) :
    wordsValue lastQ = n/wordsValue d ∧ wordsValue lastR = n%wordsValue d := by
  by_cases z : hi.val = 0
  · have ze : hi = 0#usize := UScalar.eq_of_val_eq z
    subst hi
    rw [finishOuter, Result.ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    have small : extendedValue v c < wordsValue d := by simpa using bound
    have noCarry : c.val = 0 := by
      have cap := valueBound d
      by_contra! pos
      have mult := Nat.mul_le_mul_left (B^4) (show 1 ≤ c.val by omega)
      unfold extendedValue at small
      omega
    have rv : extendedValue v c = wordsValue v := by simp [extendedValue,noCarry]
    rw [← inv, Nat.add_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt small, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt small, rv]
    exact ⟨rfl,rfl⟩
  · let j := Usize.ofNatCore (hi.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) hi.hBounds)
    have jv : j.val = hi.val-1 := Usize.ofNatCore_val_eq _
    have dec : hi.val = j.val+1 := by omega
    rw [nextOuter _ _ _ _ _ j _ dec] at run
    obtain ⟨⟨⟨q',v'⟩,c'⟩,one,rest⟩ := bindWitness run
    have room : j.val + len.val ≤ 4 := by omega
    have b' : extendedValue v c < B^(j.val+1)*wordsValue d := dec ▸ bound
    have align : B^(j.val+1) ∣ wordsValue q := dec ▸ aligned
    obtain ⟨remn,quot⟩ := step j v q c q' v' c' room b' align one
    have alignNext : B^j.val ∣ wordsValue q' := by
      rw [quot]
      apply Nat.dvd_add
      · exact Nat.dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_right ..) align
      · exact Nat.dvd_mul_right ..
    have pos := Nat.mul_pos (Nat.pow_pos (by decide : 0 < B) (n := j.val)) hd
    obtain ⟨inv',small⟩ := combine _ _ _ _ _ _ _ inv pos remn quot
    exact outerFromDigit d len hd step j v' q' c' n (by omega) inv' small alignNext lastR lastQ rest
termination_by hi.val
decreasing_by simp only [Usize.ofNatCore_val_eq]; omega

end OrcaPrep.Multiword

-- WindowCorrection
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math

namespace OrcaPrep.Multiword

/-- The upper word and the borrow suffice to test the sign of the full trial subtraction. -/
theorem borrowTest (S h x y k trial D : Nat) (hy : y < S)
    (sub : x+S*k = y+trial*D) : k > h ↔ h*S+x < trial*D := by
  constructor
  · intro over
    have room : h*S+y < S*k := calc
      _ < h*S+S := Nat.add_lt_add_left hy _
      _ = (h+1)*S := (Nat.succ_mul h S).symm
      _ ≤ k*S := Nat.mul_le_mul_right _ over
      _ = _ := Nat.mul_comm ..
    omega
  · intro lt
    by_contra! small
    have : S*k ≤ h*S := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ small
    omega

/-- Contract for the head-word correction. Once the true digit is bracketed,
    a successful restoration always leaves a zero head. In the borrow case the
    add-back carries exactly one into that head. -/
theorem correctedWindow (S h x y k trial D : Nat) (hy : y < S) (ds : D ≤ S) (dp : 0 < D)
    (sub : x+S*k = y+trial*D)
    (bracket : (h*S+x)/D ≤ trial ∧ trial ≤ (h*S+x)/D+1) :
    if k > h then
      k = h+1 ∧ trial-1 = (h*S+x)/D ∧ (y+D)/S = 1 ∧ (y+D)%S = (h*S+x)%D
    else h = k ∧ trial = (h*S+x)/D ∧ y = (h*S+x)%D := by
  have sign := borrowTest S h x y k trial D hy sub
  have corr := correctedDigit (h*S+x) D trial dp bracket
  have exactSplit := Nat.mod_add_div (h*S+x) D
  rw [Nat.mul_comm D] at exactSplit
  have small := Nat.mod_lt (h*S+x) dp
  have sp : 0 < S := Nat.lt_of_lt_of_le dp ds
  split
  next borrow =>
    have lt := sign.mp borrow
    simp only [ite_eq_left lt] at corr
    have pos := (Nat.div_lt_iff_lt_mul dp).2 lt
    have dec : trial = (h*S+x)/D+1 := by omega
    have eq : S*k + (h*S+x)%D = h*S+y+D := by
      rw [dec,Nat.succ_mul] at sub
      omega
    have inc : k = h+1 := by
      by_contra! ne
      have two : h+2 ≤ k := by omega
      have big := Nat.mul_le_mul_right S two
      rw [Nat.add_mul,Nat.mul_comm k S] at big
      omega
    rw [inc,Nat.mul_succ,Nat.mul_comm S h] at eq
    have sum : y+D = (h*S+x)%D + S*1 := by omega
    rw [sum,Nat.add_mul_div_left _ _ sp,Nat.div_eq_of_lt (Nat.lt_of_lt_of_le small ds),Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small ds)]
    exact ⟨inc,corr.1,rfl,rfl⟩
  next noBorrow =>
    have lt : ¬h*S+x < trial*D := fun h => noBorrow (sign.mpr h)
    simp only [ite_eq_right lt] at corr
    rw [← corr.1] at exactSplit
    have same : h = k := by
      by_contra! ne
      have less : k+1 ≤ h := by omega
      have big := Nat.mul_le_mul_right S less
      rw [Nat.succ_mul,Nat.mul_comm k S] at big
      omega
    rw [← same,Nat.mul_comm S h] at sub
    exact ⟨same,corr.1,by omega⟩

end OrcaPrep.Multiword

-- WindowLayout
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math

namespace OrcaPrep.Multiword

private theorem splitFour (v : U256Muldiv) :
    wordsValue v = ((v.items.val[3]!.val*B + v.items.val[2]!.val)*B + v.items.val[1]!.val)*B + v.items.val[0]!.val := rfl

private theorem highSame {v u : U256Muldiv} {i stop : Nat} (limit : stop ≤ 4) (fr : frame v u i stop) :
    wordsValue v / B^stop = wordsValue u / B^stop := by
  have hi (p : Nat) (h : stop ≤ p) : u.items.val[p]!.val = v.items.val[p]!.val :=
    congrArg UScalar.val (fr p (.inr h))
  have bv (a : U256Muldiv) (j : Nat) : a.items.val[j]!.val < B := (a.items.val[j]!).bv.isLt
  have hv0 := bv v 0; have hv1 := bv v 1; have hv2 := bv v 2; have hv3 := bv v 3
  have hu0 := bv u 0; have hu1 := bv u 1; have hu2 := bv u 2; have hu3 := bv u 3
  obtain h | h | h | h | h : stop=0 ∨ stop=1 ∨ stop=2 ∨ stop=3 ∨ stop=4 := by omega
  all_goals
    subst stop
    simp only [splitFour]
    try rw [hi 3 (by decide)]
    try rw [hi 2 (by decide)]
    try rw [hi 1 (by decide)]
    try rw [hi 0 (by decide)]
  all_goals dsimp [B] at *; omega

private theorem lowSame {v u : U256Muldiv} {i stop : Nat} (limit : i ≤ 4) (fr : frame v u i stop) :
    wordsValue v % B^i = wordsValue u % B^i := by
  have low (p : Nat) (h : p < i) : u.items.val[p]!.val = v.items.val[p]!.val :=
    congrArg UScalar.val (fr p (.inl h))
  obtain h | h | h | h | h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  all_goals
    subst i
    simp only [splitFour]
    try rw [low 0 (by decide)]
    try rw [low 1 (by decide)]
    try rw [low 2 (by decide)]
    try rw [low 3 (by decide)]
  all_goals dsimp [B] at *; omega

/-- Value of the len-word window beginning at position i. -/
def windowValue (v : U256Muldiv) (i len : Nat) := wordsValue v / B^i % B^len

private theorem isolateSub (v u : U256Muldiv) (i len digitProduct borrow : Nat)
    (space : i+len ≤ 4) (fr : frame v u i (i+len))
    (eq : wordsValue v + B^(i+len)*borrow = wordsValue u + B^i*digitProduct) :
    windowValue v i len + B^len*borrow = windowValue u i len + digitProduct := by
  have low := lowSame (by omega : i ≤ 4) fr
  have high := highSame space fr
  unfold windowValue
  obtain h | h | h | h | h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  all_goals
    subst i
    obtain h | h | h | h | h : len=0 ∨ len=1 ∨ len=2 ∨ len=3 ∨ len=4 := by omega
  all_goals subst len; dsimp [B] at *; omega

/-- A subtract-loop borrow has precisely the sign required by quotient correction.
    h is the leading word above the window and can also be the separate carry word. -/
theorem subtractWindowSign (i len : Usize) (d v : U256Muldiv) (q : U128) (h : Nat)
    (space : i.val+len.val ≤ 4) (small : q.val < B) :
    ∃ u k, div_loop_loop1 ⟨0#usize,len⟩ i v d q 0#u128 = .ok (u,k) ∧
      frame v u i.val (i.val+len.val) ∧
      (h < k.val ↔ h*B^len.val+windowValue v i.val len.val < q.val*prefixValue d len.val) := by
  obtain ⟨u,k,run,_,fr,eq⟩ := multiplySubtractExact i len d v q space small
  have sub := isolateSub v u i.val len.val (q.val*prefixValue d len.val) k.val space fr
    (by simpa only [Nat.mul_assoc] using eq)
  have bound : windowValue u i.val len.val < B^len.val := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < B))
  exact ⟨u,k,run,fr,borrowTest _ _ _ _ _ _ _ bound sub⟩

private theorem addInWindow (i len : Usize) (d v : U256Muldiv) (t : U128) (space : i.val+len.val ≤ 4) :
    ∃ u k, div_loop_loop2 ⟨0#usize,len⟩ i v d 0#u128 t = .ok (u,k) ∧
      frame v u i.val (i.val+len.val) ∧
      windowValue u i.val len.val + B^len.val*k.val = windowValue v i.val len.val + prefixValue d len.val := by
  obtain ⟨u,k,run,_,fr,eq⟩ := addBackExact i len d v t space
  exact ⟨u,k,run,fr,isolateSub u v _ _ _ _ space (fun p h => (fr p h).symm) eq⟩

/-- End-to-end window correction on the extracted multiply/subtract and add-back
    loops. A head write between the loops may alter words outside the window. -/
theorem correctedMachineWindow (i len : Usize) (d v : U256Muldiv) (q : U128) (head : Nat)
    (space : i.val+len.val ≤ 4) (small : q.val < B)
    (ds : prefixValue d len.val ≤ B^len.val) (dp : 0 < prefixValue d len.val)
    (bracket : let n := head*B^len.val+windowValue v i.val len.val
               n/prefixValue d len.val ≤ q.val ∧ q.val ≤ n/prefixValue d len.val+1) :
    ∃ u k, div_loop_loop1 ⟨0#usize,len⟩ i v d q 0#u128 = .ok (u,k) ∧
      frame v u i.val (i.val+len.val) ∧
      let n := head*B^len.val+windowValue v i.val len.val
      let D := prefixValue d len.val
      if head < k.val then
        k.val = head+1 ∧ q.val-1 = n/D ∧
        ∀ (staged : U256Muldiv) (t : U128), windowValue staged i.val len.val = windowValue u i.val len.val →
          ∃ restored c, div_loop_loop2 ⟨0#usize,len⟩ i staged d 0#u128 t = .ok (restored,c) ∧
            c.val = 1 ∧ windowValue restored i.val len.val = n%D ∧ frame staged restored i.val (i.val+len.val)
      else head = k.val ∧ q.val = n/D ∧ windowValue u i.val len.val = n%D := by
  obtain ⟨u,k,run,_,fr,eq⟩ := multiplySubtractExact i len d v q space small
  have sub := isolateSub v u i.val len.val (q.val*prefixValue d len.val) k.val space fr
    (by simpa only [Nat.mul_assoc] using eq)
  have winLt (a : U256Muldiv) : windowValue a i.val len.val < B^len.val := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < B))
  have corr := correctedWindow _ head _ _ _ _ _ (winLt u) ds dp sub bracket
  refine ⟨u,k,run,fr,?_⟩
  dsimp only
  split
  next borrow =>
    rw [ite_eq_left borrow] at corr
    refine ⟨corr.1,corr.2.1,?_⟩
    intro staged t hs
    obtain ⟨out,c,add,frameOut,plus⟩ := addInWindow i len d staged t space
    rw [hs] at plus
    have hcarry := corr.2.2.1
    have hrem := corr.2.2.2
    rw [← plus,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < B)),
      Nat.div_eq_of_lt (winLt out),Nat.zero_add] at hcarry
    rw [← plus,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (winLt out)] at hrem
    exact ⟨out,c,add,hcarry,hrem,frameOut⟩
  next keep => rwa [ite_eq_right keep] at corr

end OrcaPrep.Multiword

-- DigitLayout
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math

namespace OrcaPrep.Multiword

def headWord (v : U256Muldiv) (c : U64) (p : Nat) : U64 :=
  if p = 4 then c else v.items.val[p]!

private theorem extendedDigit (v : U256Muldiv) (c : U64) (p : Nat) (hp : p ≤ 4) :
    (headWord v c p).val = extendedValue v c / B^p % B := by
  have bound (i : Nat) : v.items.val[i]!.val < B := (v.items.val[i]!).bv.isLt
  have h0 := bound 0; have h1 := bound 1; have h2 := bound 2; have h3 := bound 3
  have hc : c.val < B := c.bv.isLt
  obtain h | h | h | h | h : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 := by omega
  all_goals subst p; simp only [headWord,extendedValue,wordsValue]; dsimp [B] at *; omega

private theorem splitLeading (x i len : Nat) (space : i+len ≤ 4) (len2 : 2 ≤ len)
    (bound : x < B^(i+len+1)) :
    x / B^i =
      (((x / B^(i+len) % B)*B + (x / B^(i+len-1) % B))*B + (x / B^(i+len-2) % B)) *
      B^(len-2) + (x / B^i) % B^(len-2) := by
  obtain h | h | h : len=2 ∨ len=3 ∨ len=4 := by omega
  all_goals subst len; obtain h | h | h : i=0 ∨ i=1 ∨ i=2 := by omega
  all_goals subst i; dsimp [B] at *; omega

private theorem splitDivisor (x len : Nat) (space : len ≤ 4) (len2 : 2 ≤ len)
    (bound : x < B^len) :
    x = ((x / B^(len-1) % B)*B + x / B^(len-2) % B)*B^(len-2) + x % B^(len-2) := by
  obtain h | h | h : len=2 ∨ len=3 ∨ len=4 := by omega
  all_goals subst len; dsimp [B] at *; omega

/-- The three dividend words and two divisor words read by div_loop are the actual
    leading words of the current scaled window, including position four. -/
theorem extractedWindow (v d : U256Muldiv) (carry : U64) (i len : Nat)
    (space : i+len ≤ 4) (len2 : 2 ≤ len) (ds : wordsValue d < B^len)
    (bound : extendedValue v carry < B^(i+1)*wordsValue d) :
    let e := extendedValue v carry
    let M := B^(len-2)
    e/B^i = (((headWord v carry (i+len)).val*B + v.items.val[i+len-1]!.val)*B +
      v.items.val[i+len-2]!.val)*M + (e/B^i)%M ∧
    wordsValue d = (d.items.val[len-1]!.val*B+d.items.val[len-2]!.val)*M + wordsValue d%M := by
  have full : extendedValue v carry < B^(i+len+1) := calc
    _ < B^(i+1)*wordsValue d := bound
    _ ≤ B^(i+1)*B^len := Nat.mul_le_mul_left _ (Nat.le_of_lt ds)
    _ = _ := by rw [← Nat.pow_add]; congr 1; omega
  have ordinary (a : U256Muldiv) (c : U64) (p : Nat) (h : p < 4) :
      a.items.val[p]!.val = extendedValue a c / B^p % B := by
    have eq := extendedDigit a c p (Nat.le_of_lt h)
    rwa [headWord,ite_eq_right (Nat.ne_of_lt h)] at eq
  constructor
  · rw [extendedDigit v carry _ space,ordinary v carry (i+len-1) (by omega),ordinary v carry (i+len-2) (by omega)]
    exact splitLeading _ _ _ space len2 full
  · have digit (p : Nat) (h : p < 4) : d.items.val[p]!.val = wordsValue d / B^p % B := by
      simpa only [extendedValue,show (0#u64).val = 0 by rfl,Nat.mul_zero,Nat.add_zero] using ordinary d 0#u64 p h
    rw [digit (len-1) (by omega), digit (len-2) (by omega)]
    exact splitDivisor _ _ (by omega) len2 ds

theorem sliceValue (v : U256Muldiv) (c : U64) (i len : Nat)
    (space : i+len ≤ 4) (bound : extendedValue v c < B^(i+len+1)) :
    extendedValue v c / B^i =
      (headWord v c (i+len)).val * B^len + windowValue v i len := by
  rw [extendedDigit v c _ space]
  unfold windowValue extendedValue
  unfold extendedValue at bound
  have hv : wordsValue v < B^4 := by
    have := U64.le_max v.items.val[3]!; have := U64.le_max v.items.val[2]!
    have := U64.le_max v.items.val[1]!; have := U64.le_max v.items.val[0]!
    dsimp only [wordsValue,B]; omega
  obtain h | h | h | h | h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  all_goals subst i; obtain h | h | h | h | h : len=0 ∨ len=1 ∨ len=2 ∨ len=3 ∨ len=4 := by omega
  all_goals subst len; dsimp [B] at *; omega

theorem fullPrefix (v : U256Muldiv) (len : Nat) (l : 2 ≤ len) (h : len ≤ 4)
    (bound : wordsValue v < B^len) : prefixValue v len = wordsValue v := by
  obtain hl | hl | hl : len=2 ∨ len=3 ∨ len=4 := by omega
  all_goals subst len; dsimp only [prefixValue,wordsValue,B] at *; omega

end OrcaPrep.Multiword

-- DigitStep
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math

namespace OrcaPrep.Multiword

/-- The two halves below are definitionally matched to the pinned translation by splitDigit. -/
def readTrial (index num_divisor_words : Usize) (dividend : U256Muldiv)
    (dividend_carry_space : U64) (divisor : U256Muldiv) : Result (Usize × U128) := do
  let i ← index + num_divisor_words
  let div_hi ←
    if i = math.u256_math.NUM_WORDS
    then Result.ok dividend_carry_space
    else math.u256_math.U256Muldiv.get_word dividend i
  let i1 ← i - 1#usize
  let i2 ← math.u256_math.U256Muldiv.get_word dividend i1
  let d0 ← math.u256_math.hi_lo div_hi i2
  let i3 ← num_divisor_words - 1#usize
  let d1 ← math.u256_math.U256Muldiv.get_word_u128 divisor i3
  let qhat ← d0 / d1
  let i4 ← d1 * qhat
  let rhat ← d0 - i4
  let i5 ← i - 2#usize
  let d0_2 ← math.u256_math.U256Muldiv.get_word dividend i5
  let i6 ← num_divisor_words - 2#usize
  let d1_2 ← math.u256_math.U256Muldiv.get_word_u128 divisor i6
  let i7 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo rhat
  let cmp1 ← math.u256_math.hi_lo i7 d0_2
  let cmp2 ← lift (core.num.U128.wrapping_mul qhat d1_2)
  let qhat1 ← math.u256_math.div_loop_loop0 d1 qhat rhat d1_2 cmp1 cmp2
  Result.ok (i,qhat1)

def applyTrial (i index num_divisor_words : Usize) (dividend : U256Muldiv)
    (dividend_carry_space : U64) (divisor quotient : U256Muldiv) (qhat1 : U128) :
    Result ((U256Muldiv × U256Muldiv) × U64) := do
  let (dividend1, k) ←
    math.u256_math.div_loop_loop1
      ⟨0#usize,num_divisor_words⟩ index dividend divisor
      qhat1 0#u128
  let d_head ←
    if i = math.u256_math.NUM_WORDS
    then Result.ok (UScalar.cast .U128 dividend_carry_space)
    else
      do
      let i8 ← index + num_divisor_words
      math.u256_math.U256Muldiv.get_word_u128 dividend1 i8
  let t ← lift (core.num.U128.wrapping_sub d_head k)
  let (dividend2, dividend_carry_space1) ←
    if i = math.u256_math.NUM_WORDS
    then
      do
      let dividend_carry_space2 ←
        U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo t
      Result.ok (dividend1, dividend_carry_space2)
    else
      do
      let i8 ← index + num_divisor_words
      let i9 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo t
      let dividend3 ← math.u256_math.U256Muldiv.update_word dividend1 i8 i9
      Result.ok (dividend3, dividend_carry_space)
  if k > d_head
  then
    let qhat2 ← qhat1 - 1#u128
    let (dividend3, k1) ←
      math.u256_math.div_loop_loop2
        ⟨0#usize,num_divisor_words⟩ index dividend2
        divisor 0#u128 t
    let i8 ← index + num_divisor_words
    let i9 ← math.u256_math.U256Muldiv.get_word_u128 dividend3 i8
    let i10 ← lift (core.num.U128.wrapping_add i9 k1)
    let new_carry ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo i10
    let (dividend4, dividend_carry_space2) ←
      if i = math.u256_math.NUM_WORDS
      then Result.ok (dividend3, new_carry)
      else
        do
        let i11 ← math.u256_math.U256Muldiv.get_word_u128 dividend3 i8
        let i12 ← lift (core.num.U128.wrapping_add i11 k1)
        let i13 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo i12
        let dividend5 ←
          math.u256_math.U256Muldiv.update_word dividend3 i8 i13
        Result.ok (dividend5, dividend_carry_space1)
    let i11 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo qhat2
    let quotient1 ← math.u256_math.U256Muldiv.update_word quotient index i11
    Result.ok ((quotient1, dividend4), dividend_carry_space2)
  else
    let i8 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo qhat1
    let quotient1 ← math.u256_math.U256Muldiv.update_word quotient index i8
    Result.ok ((quotient1, dividend2), dividend_carry_space1)

theorem splitDigit (index len : Usize) (v : U256Muldiv) (carry : U64) (d q : U256Muldiv) :
    div_loop index len v carry d q = Std.bind (readTrial index len v carry d)
      (fun (i,z) => applyTrial i index len v carry d q z) := by
  unfold div_loop readTrial
  simp only [Std.bind_assoc,bind_ok]
  rfl

private theorem digitStepReturns {α : Type} {m : Result α} {p : α → Prop}
    (h : WP.spec m p) : ∃ v, m = .ok v ∧ p v := by
  cases e : m.match with
  | ok v =>
    have ok := Result.match.isOk.mp e
    exact ⟨v, ok, (WP.spec_ok ..).mp (ok ▸ h)⟩
  | div => simp [Result.match.isDiv.mp e, WP.spec_div] at h
  | vis eff k => simp [Result.match.isVis.mp e, WP.spec_vis] at h

private theorem read64 (v : U256Muldiv) (i : Usize) (h : i.val < 4) :
    v.get_word i = .ok v.items.val[i.val]! := by
  have valid : i.val < v.items.val.length := by rw [v.items.property]; exact h
  unfold U256Muldiv.get_word Aeneas.Std.Array.index_usize
  rw [Aeneas.Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem valid, getElem!_pos]

private theorem digitStepRead128 (v : U256Muldiv) (i : Usize) (h : i.val < 4) :
    v.get_word_u128 i = .ok (UScalar.cast .U128 v.items.val[i.val]!) := by
  unfold U256Muldiv.get_word_u128
  have r := read64 v i h
  unfold U256Muldiv.get_word at r
  rw [r,bind_ok]

theorem readTrialExact (j len : Usize) (d v : U256Muldiv) (carry : U64)
    (space : j.val+len.val ≤ 4) (len2 : 2 ≤ len.val) (ds : wordsValue d < B^len.val)
    (norm : B ≤ 2*d.items.val[len.val-1]!.val)
    (bound : extendedValue v carry < B^(j.val+1)*wordsValue d) :
    ∃ i z, readTrial j len v carry d = .ok (i,z) ∧ i.val = j.val+len.val ∧ z.val < B ∧
      let trueDigit := (extendedValue v carry / B^j.val)/wordsValue d
      trueDigit ≤ z.val ∧ z.val ≤ trueDigit+1 := by
  obtain ⟨i,add,iv⟩ := digitStepReturns (UScalar.add_spec (x := j) (y := len) (by scalar_tac))
  obtain ⟨a,ae,av,_⟩ := digitStepReturns (UScalar.sub_spec (x := i) (y := 1#usize) (by change 1 ≤ i.val; omega))
  obtain ⟨b,be,bv,_⟩ := digitStepReturns (UScalar.sub_spec (x := i) (y := 2#usize) (by change 2 ≤ i.val; omega))
  obtain ⟨c,ce,cv,_⟩ := digitStepReturns (UScalar.sub_spec (x := len) (y := 1#usize) (by change 1 ≤ len.val; omega))
  obtain ⟨e,ee,ev,_⟩ := digitStepReturns (UScalar.sub_spec (x := len) (y := 2#usize) (by change 2 ≤ len.val; omega))
  change a.val = i.val-1 at av
  change b.val = i.val-2 at bv
  change c.val = len.val-1 at cv
  change e.val = len.val-2 at ev
  have top : (if i = NUM_WORDS then Result.ok carry else v.get_word i) = .ok (headWord v carry i.val) := by
    have test : i = NUM_WORDS ↔ i.val = 4 :=
      ⟨fun h => h ▸ (show NUM_WORDS.val = 4 by unfold NUM_WORDS; simp),fun h => UScalar.eq_of_val_eq (by simpa [NUM_WORDS] using h)⟩
    unfold headWord
    by_cases h : i = NUM_WORDS
    · rw [ite_eq_left h,ite_eq_left (test.mp h)]
    · have hv : i.val ≠ 4 := fun e => h (test.mpr e)
      rw [ite_eq_right h,ite_eq_right hv]
      exact read64 v i (by omega)
  obtain ⟨head,join,hv⟩ := hiLoValue (headWord v carry i.val) v.items.val[a.val]!
  let M := B^(len.val-2)
  let N := extendedValue v carry / B^j.val
  let D := wordsValue d
  have layout := extractedWindow v d carry j.val len.val space len2 ds bound
  obtain ⟨hN,hD⟩ := layout
  have headEq : N = (head.val*B+v.items.val[b.val]!.val)*M+N%M := by
    dsimp only [M,N]
    rw [hv,iv,av,iv,bv,iv]
    exact hN
  have denEq : D = (d.items.val[c.val]!.val*B+d.items.val[e.val]!.val)*M+D%M := by
    rw [cv,ev]; exact hD
  have hM : 0 < M := Nat.pow_pos (by decide : 0 < B)
  have win : N < B*D := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < B))).2 (by
    rw [Nat.pow_succ] at bound; simpa only [D,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bound)
  have ht := machineTrialBracket head d.items.val[c.val]! d.items.val[e.val]! v.items.val[b.val]!
    M (N%M) (D%M) hM (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) (cv ▸ norm)
    (by rw [←headEq,←denEq]; exact win)
  obtain ⟨q,p,r,cmp,z,qe,pe,re,cmpEq,estimate,sz,hz⟩ := ht
  refine ⟨i,z,?_,iv,sz,?_⟩
  · unfold readTrial
    simp only [add,bind_ok,top,ae,read64 v a (by omega),join,ce,digitStepRead128 d c (by omega),
      qe,pe,re,be,read64 v b (by omega),ee,digitStepRead128 d e (by omega),lowWord,cmpEq,lift,estimate]
  · dsimp only at hz ⊢
    rwa [←headEq,←denEq] at hz

end OrcaPrep.Multiword

-- DigitReduction
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math

namespace OrcaPrep.Multiword

/-- Remaining local obligation after reading the digit from normalized words. -/
def TrialWriteContract (d : U256Muldiv) (len : Usize) : Prop :=
  ∀ (j i : Usize) (v q : U256Muldiv) (c : U64) (z : U128)
    (q' v' : U256Muldiv) (c' : U64),
    i.val = j.val+len.val → i.val ≤ 4 →
    extendedValue v c < B^(j.val+1)*wordsValue d →
    B^(j.val+1) ∣ wordsValue q → z.val < B →
    let unit := B^j.val*wordsValue d
    let t := extendedValue v c / unit
    t ≤ z.val → z.val ≤ t+1 → applyTrial i j len v c d q z = .ok ((q',v'),c') →
    extendedValue v' c' = extendedValue v c % unit ∧
      wordsValue q' = wordsValue q + B^j.val*t

theorem digitFromWrite (d : U256Muldiv) (len : Usize) (l : 2 ≤ len.val)
    (small : wordsValue d < B^len.val) (norm : B ≤ 2*d.items.val[len.val-1]!.val)
    (write : TrialWriteContract d len) : DigitContract d len := by
  intro j v q c q' v' c' room bound align run
  obtain ⟨i,z,read,idx,word,lo,hi⟩ := readTrialExact j len d v c room l small norm bound
  rw [splitDigit,read,bind_ok] at run
  rw [Nat.div_div_eq_div_mul] at lo hi
  exact write j i v q c z q' v' c' idx (by omega) bound align word lo hi run

end OrcaPrep.Multiword

-- DigitWindow
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math

namespace OrcaPrep.Multiword

/-- On the actual inputs to a digit step, the estimate, subtraction and possible
    add-back produce the Euclidean digit and the new unscaled window. -/
theorem actualWindow (j len : Usize) (d v : U256Muldiv) (c : U64)
    (room : j.val+len.val ≤ 4) (len2 : 2 ≤ len.val)
    (ds : wordsValue d < B^len.val) (norm : B ≤ 2*d.items.val[len.val-1]!.val)
    (bound : extendedValue v c < B^(j.val+1)*wordsValue d) :
    let n := extendedValue v c / B^j.val
    let D := wordsValue d
    ∃ i z u k, readTrial j len v c d = .ok (i,z) ∧ i.val = j.val+len.val ∧
      div_loop_loop1 ⟨0#usize,len⟩ j v d z 0#u128 = .ok (u,k) ∧
      frame v u j.val i.val ∧
      let h := (headWord v c i.val).val
      if h < k.val then
        k.val = h+1 ∧ z.val-1 = n/D ∧
        ∀ (s : U256Muldiv) (t : U128), windowValue s j.val len.val = windowValue u j.val len.val →
          ∃ w carry, div_loop_loop2 ⟨0#usize,len⟩ j s d 0#u128 t = .ok (w,carry) ∧
            carry.val = 1 ∧ windowValue w j.val len.val = n%D ∧ frame s w j.val i.val
      else h = k.val ∧ z.val = n/D ∧ windowValue u j.val len.val = n%D := by
  have full : extendedValue v c < B^(j.val+len.val+1) := calc
    _ < B^(j.val+1)*wordsValue d := bound
    _ ≤ B^(j.val+1)*B^len.val := Nat.mul_le_mul_left _ ds.le
    _ = _ := by rw [← Nat.pow_add]; congr 1; omega
  have split := sliceValue v c j.val len.val room full
  have pf := fullPrefix d len.val len2 (by omega) ds
  have pos : 0 < wordsValue d := by
    by_contra! bad
    have z : wordsValue d = 0 := by omega
    simp [z] at bound
  obtain ⟨i,z,rd,idx,word,lo,hi⟩ := readTrialExact j len d v c room len2 ds norm bound
  obtain ⟨u,k,sub,fr,cor⟩ := correctedMachineWindow j len d v z
    (headWord v c (j.val+len.val)).val room word (pf ▸ ds.le) (pf ▸ pos)
    (by dsimp only; rw [←split,pf]; exact ⟨lo,hi⟩)
  refine ⟨i,z,u,k,rd,idx,sub,idx.symm ▸ fr,?_⟩
  simpa only [idx,pf,←split] using cor

end OrcaPrep.Multiword

-- WordStores
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math

namespace OrcaPrep.Multiword

/-- Net change to the four-word integer from a successful translated write. -/
theorem storedValue (v u : U256Muldiv) (j : Usize) (w : U64) (space : j.val < 4)
    (run : v.update_word j w = .ok u) :
    wordsValue u + B^j.val*v.items.val[j.val]!.val = wordsValue v + B^j.val*w.val := by
  have size : v.items.val.length = 4 := v.items.property
  have h : j.val < v.items.val.length := by omega
  unfold U256Muldiv.update_word Aeneas.Std.Array.update at run
  rw [Aeneas.Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem h, bind_ok] at run
  change Result.ok (⟨v.items.set j w⟩ : U256Muldiv) = .ok u at run
  obtain rfl := Result.ok_injective run
  unfold wordsValue
  simp only [Aeneas.Std.Array.set_val_eq]
  obtain e | e | e | e : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
  all_goals simp [e,size,B]; omega

/-- Reverse traversal writes each quotient digit into a word that was zero. -/
theorem quotientStore (v u : U256Muldiv) (j : Usize) (w : U64) (space : j.val < 4)
    (align : B^(j.val+1) ∣ wordsValue v) (run : v.update_word j w = .ok u) :
    wordsValue u = wordsValue v + B^j.val*w.val := by
  have val := storedValue v u j w space run
  have byte (p : Nat) : v.items.val[p]!.val < B := (v.items.val[p]!).bv.isLt
  have h0 := byte 0; have h1 := byte 1; have h2 := byte 2; have h3 := byte 3
  have zero : v.items.val[j.val]!.val = 0 := by
    obtain ⟨n,hn⟩ := align
    obtain e | e | e | e : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
    all_goals rw [e] at hn ⊢; dsimp [wordsValue,B] at hn h0 h1 h2 h3; omega
  simpa only [zero,Nat.mul_zero,Nat.add_zero] using val

/-- The head of the last window lies in a separate carry register. Both write
    paths obey the same numerical update, including a change from B-1 to 0. -/
theorem headStore (v u : U256Muldiv) (c c' w : U64) (i : Usize) (room : i.val ≤ 4)
    (out : (if i.val=4 then Result.ok (v,w) else
      Std.bind (v.update_word i w) (fun a => Result.ok (a,c))) = .ok (u,c')) :
    extendedValue u c' + B^i.val*(headWord v c i.val).val = extendedValue v c + B^i.val*w.val := by
  by_cases e : i.val = 4
  · simp [e] at out
    obtain ⟨rfl,rfl⟩ := out
    simp only [extendedValue, headWord,e,ite_true]
    omega
  · simp only [e,ite_false] at out
    have size : i.val < v.items.val.length := by rw [v.items.property]; change i.val < 4; omega
    have wr : v.update_word i w = .ok ⟨v.items.set i w⟩ := by
      unfold U256Muldiv.update_word Aeneas.Std.Array.update
      rw [Aeneas.Std.Array.getElem?_Usize_eq,List.getElem?_eq_getElem size,bind_ok]
      rfl
    rw [wr,bind_ok,Result.ok.injEq,Prod.mk.injEq] at out
    obtain ⟨rfl,rfl⟩ := out
    have val := storedValue _ _ _ _ (by omega : i.val < 4) wr
    simp only [extendedValue,headWord,e,ite_false]
    omega

end OrcaPrep.Multiword

-- DigitKeep
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math

namespace OrcaPrep.Multiword


namespace DigitIO

theorem read128 (v : U256Muldiv) (i : Usize) (h : i.val < 4) :
    v.get_word_u128 i = .ok (UScalar.cast .U128 v.items.val[i.val]!) := by
  have ok : i.val < v.items.val.length := by rw [v.items.property]; exact h
  unfold U256Muldiv.get_word_u128 Aeneas.Std.Array.index_usize
  rw [Aeneas.Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem ok, getElem!_pos, bind_ok]

theorem castWide (w : U64) : (UScalar.cast .U128 w).val = w.val := by
  rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]
  exact Nat.lt_trans w.bv.isLt (by decide)

theorem sumOk (j l i : Usize) (h : i.val = j.val+l.val) : (j+l : Result Usize) = Result.ok i := by
  have h' := UScalar.add_spec (x := j) (y := l) (by rw [←h]; scalar_tac)
  cases e : (j+l : Result Usize).match with
  | ok w =>
    have ok := Result.match.isOk.mp e
    have wv := (WP.spec_ok ..).mp (ok ▸ h')
    exact ok.trans (congrArg Result.ok (UScalar.eq_of_val_eq (wv.trans h.symm)))
  | div => simp [Result.match.isDiv.mp e, WP.spec_div] at h'
  | vis eff cont => simp [Result.match.isVis.mp e, WP.spec_vis] at h'

theorem putWord (v : U256Muldiv) (i : Usize) (w : U64) (h : i.val < 4) :
    v.update_word i w = .ok ⟨v.items.set i w⟩ := by
  have ok : i.val < v.items.val.length := by rw [v.items.property]; exact h
  unfold U256Muldiv.update_word Aeneas.Std.Array.update
  rw [Aeneas.Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem ok, bind_ok]; rfl

end DigitIO

open DigitIO

theorem keepStores (j len i : Usize) (d v u q q' v' : U256Muldiv) (c c' : U64) (z k : U128)
    (idx : i.val = j.val+len.val) (room : i.val ≤ 4) (inside : j.val < 4)
    (word : z.val < B) (align : B^(j.val+1) ∣ wordsValue q)
    (sub : div_loop_loop1 ⟨0#usize,len⟩ j v d z 0#u128 = .ok (u,k))
    (fr : frame v u j.val i.val) (keep : (headWord v c i.val).val = k.val)
    (out : applyTrial i j len v c d q z = .ok ((q',v'),c')) :
    extendedValue v' c' + B^i.val*k.val = extendedValue u c ∧
    wordsValue q' = wordsValue q+B^j.val*z.val := by
  have add := sumOk j len i idx
  have qw := putWord q j (UScalar.cast .U64 z) inside
  have qval := quotientStore _ _ _ _ inside align qw
  have zv : (UScalar.cast .U64 z).val = z.val := Nat.mod_eq_of_lt word
  rw [zv] at qval
  have same : (headWord u c i.val) = headWord v c i.val := by
    unfold headWord; split <;> first | rfl | exact fr i.val (.inr (Nat.le_refl _))
  have heq : UScalar.cast .U128 (headWord u c i.val) = k :=
    UScalar.eq_of_val_eq (by rw [castWide,same,keep])
  have wrap : core.num.U128.wrapping_sub k k = 0#u128 := by
    apply UScalar.eq_of_val_eq
    change (core.num.U128.wrapping_sub k k).val = 0
    rw [core.num.U128.wrapping_sub_val_eq]
    have le : k.val ≤ UScalar.size .U128 := by scalar_tac
    rw [Nat.add_sub_of_le le,Nat.mod_self]
  have no : ¬ k > k := by change ¬ k.val < k.val; omega
  have test : i = NUM_WORDS ↔ i.val = 4 :=
    ⟨fun e => e ▸ (show NUM_WORDS.val = 4 by unfold NUM_WORDS; simp),
      fun h => UScalar.eq_of_val_eq (by simpa [NUM_WORDS] using h)⟩
  unfold applyTrial at out
  by_cases e : i.val = 4
  · have ce : UScalar.cast .U128 c = k := by simpa only [headWord,e,ite_true] using heq
    simp only [sub,bind_ok,ite_eq_left (test.mpr e),ce,lift,lowWord,qw] at out
    change (if k > k then _ else Result.ok ((_,u),UScalar.cast .U64 (core.num.U128.wrapping_sub k k))) = _ at out
    rw [ite_eq_right no,wrap,Result.ok.injEq,Prod.mk.injEq,Prod.mk.injEq] at out
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := out
    have kv : k.val = c.val := by rw [←ce,castWide]
    exact ⟨by simp [extendedValue,e,kv],qval⟩
  · have lt : i.val < 4 := by omega
    have ne : i ≠ NUM_WORDS := fun h => e (test.mp h)
    have ce : UScalar.cast .U128 u.items.val[i.val]! = k := by simpa only [headWord,ite_eq_right e] using heq
    have uw := putWord u i (UScalar.cast .U64 (0#u128)) lt
    simp only [sub,bind_ok,ite_eq_right ne,add,lift,lowWord,qw] at out
    change Std.bind (u.get_word_u128 i) _ = _ at out
    rw [read128 u i lt,bind_ok,ce,wrap] at out
    simp only [uw,bind_ok] at out
    change (if k > k then _ else Result.ok ((_,_),c)) = _ at out
    rw [ite_eq_right no,Result.ok.injEq,Prod.mk.injEq,Prod.mk.injEq] at out
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := out
    have val := storedValue _ _ _ _ lt uw
    have zero : (UScalar.cast .U64 (0#u128)).val = 0 := by decide
    have kv : k.val = u.items.val[i.val]!.val := by rw [←ce,castWide]
    rw [zero,Nat.mul_zero,Nat.add_zero,←kv] at val
    exact ⟨by unfold extendedValue; omega,qval⟩

/-- A complete translated digit step, through both output stores, when its
    trial subtraction does not borrow from beyond the head. -/
theorem digitKeepExact (j len i : Usize) (d v u q q' v' : U256Muldiv) (c c' : U64) (z k : U128)
    (room : j.val+len.val ≤ 4) (len2 : 2 ≤ len.val) (ds : wordsValue d < B^len.val)
    (norm : B ≤ 2*d.items.val[len.val-1]!.val)
    (bound : extendedValue v c < B^(j.val+1)*wordsValue d)
    (align : B^(j.val+1) ∣ wordsValue q)
    (rd : readTrial j len v c d = .ok (i,z))
    (sub : div_loop_loop1 ⟨0#usize,len⟩ j v d z 0#u128 = .ok (u,k))
    (keep : ¬ (headWord v c i.val).val < k.val)
    (out : div_loop j len v c d q = .ok ((q',v'),c')) :
    let unit := B^j.val*wordsValue d
    extendedValue v' c' = extendedValue v c % unit ∧
      wordsValue q' = wordsValue q+B^j.val*(extendedValue v c/unit) := by
  obtain ⟨i₁,z₁,u₁,k₁,rd₁,idx,sub₁,fr,cor⟩ := actualWindow j len d v c room len2 ds norm bound
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (rd₁.symm.trans rd))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (sub₁.symm.trans sub))
  dsimp only at cor
  rw [ite_eq_right keep] at cor
  obtain ⟨hhead,digit,_⟩ := cor
  rw [Nat.div_div_eq_div_mul] at digit
  have pos : 0 < B^j.val*wordsValue d := by
    apply Nat.mul_pos (Nat.pow_pos (by decide : 0 < B))
    by_contra! bad
    have hz : wordsValue d = 0 := by omega
    simp [hz] at bound
  have word : extendedValue v c / (B^j.val*wordsValue d) < B := (Nat.div_lt_iff_lt_mul pos).2 (show extendedValue v c < B*(B^j.val*wordsValue d) by
    rw [Nat.pow_succ] at bound; simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bound)
  rw [splitDigit,rd,bind_ok] at out
  obtain ⟨store,quot⟩ := keepStores j len _ d v _ q q' v' c c' _ _ idx (by omega) (by omega)
    (digit ▸ word) align sub fr hhead out
  obtain ⟨a,b,run,_,_,eq⟩ := multiplySubtractExact j len d v z₁ room (digit ▸ word)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans sub))
  rw [fullPrefix d len.val len2 (by omega) ds,←idx] at eq
  have invariant : extendedValue v' c' + (B^j.val*wordsValue d)*z₁.val = extendedValue v c := by
    unfold extendedValue at store ⊢
    rw [show (B^j.val*wordsValue d)*z₁.val = B^j.val*z₁.val*wordsValue d by ring]
    omega
  rw [digit] at invariant quot
  have euclid := Nat.mod_add_div (extendedValue v c) (B^j.val*wordsValue d)
  exact ⟨by omega,quot⟩

end OrcaPrep.Multiword

-- DigitBorrow
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math

namespace OrcaPrep.Multiword
open DigitIO

private theorem headWindow (u s : U256Muldiv) (j len i : Nat) (old new : Nat)
    (idx : i=j+len) (room : i ≤ 4)
    (eq : wordsValue s + B^i*old = wordsValue u + B^i*new) :
    windowValue s j len = windowValue u j len := by
  unfold windowValue
  subst i
  obtain h | h | h | h | h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  all_goals subst j; obtain h | h | h | h | h : len=0 ∨ len=1 ∨ len=2 ∨ len=3 ∨ len=4 := by omega
  all_goals subst len; dsimp [B] at *; omega

private theorem setAtHead (u : U256Muldiv) (i : Usize) (w : U64) (room : i.val < 4) :
    (u.items.set i w).val[i.val]! = w := by
  have size : i.val < u.items.val.length := by rw [u.items.property]; exact room
  simp [Aeneas.Std.Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_self size]

private theorem wrappedLow (head k : U128) (eq : k.val=head.val+1) :
    (UScalar.cast .U64 (core.num.U128.wrapping_sub head k)).val = B-1 := by
  rw [UScalar.cast_val_eq,core.num.U128.wrapping_sub_val_eq]
  have le : k.val ≤ UScalar.size .U128 := by scalar_tac
  have sz : UScalar.size .U128 = B*B := by simp [UScalar.size_def,B]
  rw [sz] at le ⊢
  change (_ % (B*B)) % B = B-1
  dsimp [B] at *; omega

private theorem wrappedFinal (head add : U128) (hv : head.val = B-1) (av : add.val = 1) :
    (UScalar.cast .U64 (core.num.U128.wrapping_add head add)).val = 0 := by
  rw [UScalar.cast_val_eq,core.num.U128.wrapping_add_val_eq,hv,av]
  have sz : UScalar.size .U128 = B*B := by simp [UScalar.size_def,B]
  rw [sz]; decide

private theorem noHighRead (v : U256Muldiv) (i : Usize) (h : i.val = 4) :
    v.get_word_u128 i = .fail Error.arrayOutOfBounds := by
  have size : v.items.val.length ≤ i.val := by rw [v.items.property,h]; decide
  unfold U256Muldiv.get_word_u128 Aeneas.Std.Array.index_usize
  rw [Aeneas.Std.Array.getElem?_Usize_eq,List.getElem?_eq_none size]
  exact bind_fail _ _

theorem digitBorrowExact (j len i : Usize) (d v u q q' v' : U256Muldiv) (c c' : U64) (z k : U128)
    (room : j.val+len.val ≤ 4) (len2 : 2 ≤ len.val) (ds : wordsValue d < B^len.val)
    (norm : B ≤ 2*d.items.val[len.val-1]!.val)
    (bound : extendedValue v c < B^(j.val+1)*wordsValue d)
    (align : B^(j.val+1) ∣ wordsValue q)
    (rd : readTrial j len v c d = .ok (i,z))
    (sub : div_loop_loop1 ⟨0#usize,len⟩ j v d z 0#u128 = .ok (u,k))
    (borrow : (headWord v c i.val).val < k.val)
    (out : div_loop j len v c d q = .ok ((q',v'),c')) :
    let unit := B^j.val*wordsValue d
    extendedValue v' c' = extendedValue v c % unit ∧
      wordsValue q' = wordsValue q+B^j.val*(extendedValue v c/unit) := by
  obtain ⟨i₁,z₁,u₁,k₁,rd₁,idx,sub₁,fr,cor⟩ := actualWindow j len d v c room len2 ds norm bound
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (rd.symm.trans rd₁))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (sub.symm.trans sub₁))
  dsimp only at cor
  rw [ite_eq_left borrow] at cor
  obtain ⟨kh,digit,back⟩ := cor
  rw [Nat.div_div_eq_div_mul] at digit
  obtain ⟨_,_,rd',_,word,_,_⟩ := readTrialExact j len d v c room len2 ds norm bound
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (rd.symm.trans rd'))
  obtain ⟨a,b,run,le,_,subEq⟩ := multiplySubtractExact j len d v z room word
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (sub.symm.trans run))
  rw [fullPrefix d len.val len2 (by omega) ds,←idx] at subEq
  have zpos : 1 ≤ z.val := by omega
  have minusSpec := UScalar.sub_spec (x := z) (y := 1#u128) (by exact zpos)
  obtain ⟨m,minus,mval⟩ : ∃ m, (z-1#u128 : Result U128) = .ok m ∧ m.val = z.val-1 := by
    cases e : (z-1#u128 : Result U128).match with
    | ok m =>
      have ok := Result.match.isOk.mp e
      exact ⟨m,ok,((WP.spec_ok ..).mp (ok ▸ minusSpec)).1⟩
    | div => simp [Result.match.isDiv.mp e,WP.spec_div] at minusSpec
    | vis eff cont => simp [Result.match.isVis.mp e,WP.spec_vis] at minusSpec
  have add := sumOk j len i idx
  have hsame : headWord u c i.val = headWord v c i.val := by
    unfold headWord; split <;> first | rfl | exact fr i.val (.inr (Nat.le_refl _))
  rw [splitDigit,rd,bind_ok] at out
  unfold applyTrial at out
  have test : i = NUM_WORDS ↔ i.val = 4 :=
    ⟨fun e => e ▸ (show NUM_WORDS.val = 4 by unfold NUM_WORDS; simp),
      fun h => UScalar.eq_of_val_eq (by simpa [NUM_WORDS] using h)⟩
  by_cases edge : i.val = 4
  · let head := UScalar.cast .U128 c
    let t := core.num.U128.wrapping_sub head k
    have yes : k > head := by change head.val < k.val; simpa only [head,castWide,headWord,edge,ite_true] using borrow
    obtain ⟨w,b,ar,_,_,_⟩ := addBackExact j len d u t room
    simp only [sub,bind_ok,ite_eq_left (test.mpr edge),lift,lowWord,add] at out
    change (if k > head then _ else _) = Result.ok ((q',v'),c') at out
    rw [ite_eq_left yes,minus,bind_ok,ar,bind_ok] at out
    change Std.bind (w.get_word_u128 i) _ = _ at out
    rw [noHighRead w i edge,bind_fail] at out
    simp at out
  · have lt : i.val < 4 := by omega
    have ne : i ≠ NUM_WORDS := fun e => edge (test.mp e)
    let head := UScalar.cast .U128 u.items.val[i.val]!
    let t := core.num.U128.wrapping_sub head k
    let w := UScalar.cast .U64 t
    let s : U256Muldiv := ⟨u.items.set i w⟩
    have hv : head.val = (headWord v c i.val).val := by
      rw [←hsame,headWord,ite_eq_right edge]; exact castWide _
    have yes : k > head := by change head.val < k.val; omega
    have stag : u.update_word i w = .ok s := putWord u i w lt
    have stEq := storedValue _ _ _ _ lt stag
    have win := headWindow u s j.val len.val i.val _ _ idx lt.le stEq
    obtain ⟨restored,carry,ar,one,_,af⟩ := back s t win
    have wl : w.val = B-1 := wrappedLow head k (by omega)
    have orig : s.items.val[i.val]! = w := setAtHead _ _ _ lt
    have still := af i.val (.inr (Nat.le_refl _))
    let high := UScalar.cast .U128 restored.items.val[i.val]!
    let final := UScalar.cast .U64 (core.num.U128.wrapping_add high carry)
    have highval : high.val = B-1 := by
      change (UScalar.cast .U128 _).val = _
      rw [castWide,still,orig,wl]
    have zero : final.val = 0 := wrappedFinal high carry highval one
    have finalWr := putWord restored i final lt
    have qWr := putWord q j (UScalar.cast .U64 m) (by omega)
    have qv := quotientStore _ _ _ _ (by omega) align qWr
    have mv : (UScalar.cast .U64 m).val = m.val := Nat.mod_eq_of_lt (by omega : m.val < B)
    simp only [sub,bind_ok,ite_eq_right ne,add,lowWord,lift] at out
    change Std.bind (u.get_word_u128 i) _ = _ at out
    rw [read128 u i lt,bind_ok] at out
    change Std.bind (Std.bind (u.update_word i w) _) _ = _ at out
    rw [stag,bind_ok,bind_ok] at out
    change (if k > head then _ else _) = Result.ok ((q',v'),c') at out
    rw [ite_eq_left yes,minus,bind_ok,ar,bind_ok] at out
    change Std.bind (restored.get_word_u128 i) _ = _ at out
    rw [read128 restored i lt,bind_ok] at out
    simp only [bind_ok] at out
    change Std.bind (Std.bind (restored.update_word i final) _) _ = _ at out
    rw [finalWr,bind_ok,bind_ok] at out
    change Std.bind (q.update_word j (UScalar.cast .U64 m)) _ = _ at out
    rw [qWr,bind_ok,Result.ok.injEq,Prod.mk.injEq,Prod.mk.injEq] at out
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := out
    obtain ⟨aa,bb,ar',_,_,addEq⟩ := addBackExact j len d s t room
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (ar.symm.trans ar'))
    rw [fullPrefix d len.val len2 (by omega) ds,←idx,one,Nat.mul_one] at addEq
    have endEq := storedValue _ _ _ _ lt finalWr
    rw [zero,Nat.mul_zero,Nat.add_zero,still,orig] at endEq
    have kh' : k.val = u.items.val[i.val]!.val+1 := by rw [kh,←hv]; exact congrArg (·+1) (castWide _)
    rw [kh',Nat.mul_add,Nat.mul_one] at subEq
    have zsplit : z.val = m.val+1 := by omega
    rw [zsplit,Nat.mul_add,Nat.mul_one,Nat.add_mul] at subEq
    have invariant : extendedValue ⟨restored.items.set i final⟩ c +
        (B^j.val*wordsValue d)*m.val = extendedValue v c := by
      rw [show (B^j.val*wordsValue d)*m.val = B^j.val*m.val*wordsValue d by ring]
      unfold extendedValue; omega
    have dm := mval.trans digit
    rw [dm] at invariant
    rw [mv,dm] at qv
    have euclid := Nat.mod_add_div (extendedValue v c) (B^j.val*wordsValue d)
    exact ⟨by omega,qv⟩

end OrcaPrep.Multiword

-- NormalizedDivision
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math

namespace OrcaPrep.Multiword

/-- The actual translated digit step preserves both Euclidean register invariants
    on every successful return, with no hypothesis about the digit correction. -/
theorem normalizedDigit (d : U256Muldiv) (len : Usize) (len2 : 2 ≤ len.val)
    (ds : wordsValue d < B^len.val) (norm : B ≤ 2*d.items.val[len.val-1]!.val) :
    DigitContract d len := by
  intro j v q c q' v' c' room bound aligned out
  obtain ⟨i,z,u,k,read,_,sub,_⟩ := actualWindow j len d v c room len2 ds norm bound
  by_cases b : (headWord v c i.val).val < k.val
  · exact digitBorrowExact j len i d v u q q' v' c c' z k room len2 ds norm bound aligned read sub b out
  · exact digitKeepExact j len i d v u q q' v' c c' z k room len2 ds norm bound aligned read sub b out

/-- Exact quotient and remainder on return of the normalized multiword loop of
    Orca. The hypotheses describe the incoming registers and normalized divisor. -/
theorem normalizedDivision (d : U256Muldiv) (len hi : Usize) (v q : U256Muldiv)
    (c : U64) (n : Nat) (rOut qOut : U256Muldiv)
    (len2 : 2 ≤ len.val) (ds : wordsValue d < B^len.val)
    (norm : B ≤ 2*d.items.val[len.val-1]!.val)
    (space : hi.val+len.val ≤ 5) (inv : extendedValue v c+wordsValue d*wordsValue q=n)
    (bound : extendedValue v c < B^hi.val*wordsValue d) (align : B^hi.val ∣ wordsValue q)
    (out : U256Muldiv.div_loop1 (downFrom hi) d v q len c = .ok (rOut,qOut)) :
    wordsValue qOut=n/wordsValue d ∧ wordsValue rOut=n%wordsValue d := by
  have pos : 0 < wordsValue d := by
    by_contra! bad
    have z : wordsValue d = 0 := by omega
    simp [z] at bound
  exact outerFromDigit d len pos (normalizedDigit d len len2 ds norm)
    hi v q c n space inv bound align rOut qOut out

end OrcaPrep.Multiword

-- DivisionScaling
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math

namespace OrcaPrep.Multiword

/-- Convert normalized loop outputs back to their original scale. The register
    equations here are exactly the obligations of the wrapper's bit shifts. -/
theorem divisionAtScale (n d p : Nat) (hp : 0<p) (dn v q : U256Muldiv)
    (len hi : Usize) (c : U64) (rOut qOut : U256Muldiv) (len2 : 2 ≤ len.val)
    (ds : wordsValue dn < B^len.val) (norm : B ≤ 2*dn.items.val[len.val-1]!.val)
    (space : hi.val+len.val ≤ 5) (range : n < B^hi.val*d)
    (vscale : extendedValue v c = p*n) (dscale : wordsValue dn = p*d)
    (zero : wordsValue q = 0)
    (out : U256Muldiv.div_loop1 (downFrom hi) dn v q len c = .ok (rOut,qOut)) :
    wordsValue qOut = n/d ∧ wordsValue rOut/p = n%d := by
  have bound : extendedValue v c < B^hi.val*wordsValue dn := by
    rw [vscale,dscale,Nat.mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left range hp
  obtain ⟨quot,remn⟩ := normalizedDivision dn len hi v q c (p*n) rOut qOut len2 ds norm space
    (by simp [zero,vscale]) bound (by simp [zero]) out
  rw [dscale,Nat.mul_div_mul_left _ _ hp] at quot
  rw [dscale,Nat.mul_mod_mul_left] at remn
  exact ⟨quot,by rw [remn,Nat.mul_div_cancel_left _ hp]⟩

end OrcaPrep.Multiword

-- ShiftWord
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math
namespace OrcaPrep.Shifts
open Multiword

theorem success {α : Type} {m : Result α} {p : α → Prop} (spec : WP.spec m p) :
    ∃ x, m = .ok x ∧ p x := by
  cases e : m.match with
  | ok x =>
    have h := Result.match.isOk.mp e
    exact ⟨x,h,(WP.spec_ok ..).mp (h ▸ spec)⟩
  | div => simp [Result.match.isDiv.mp e,WP.spec_div] at spec
  | vis eff k => simp [Result.match.isVis.mp e,WP.spec_vis] at spec

theorem diff {ty} (x y z : UScalar ty) (xy : y.val ≤ x.val) (eq : z.val=x.val-y.val) :
    (x-y : Result (UScalar ty)) = .ok z := by
  obtain ⟨w,h,hv,_⟩ := success (UScalar.sub_spec (x := x) (y := y) xy)
  exact h.trans (congrArg Result.ok (UScalar.eq_of_val_eq (hv.trans eq.symm)))

abbrev lhs (w : U64) (n : Nat) : U64 := ⟨w.bv <<< n⟩
abbrev rhs (w : U64) (n : Nat) : U64 := ⟨w.bv >>> n⟩

theorem leftOK (x : U64) (s : U32) (h : s.val < 64) :
    (x <<< s : Result U64) = .ok (lhs x s.val) := by
  change UScalar.shiftLeft x s.val = _
  unfold UScalar.shiftLeft
  simp only [show UScalarTy.U64.numBits = 64 by decide,h,ite_true]; rfl

theorem rightOK (x : U64) (s : U32) (h : s.val < 64) :
    (x >>> s : Result U64) = .ok (rhs x s.val) := by
  change UScalar.shiftRight x s.val = _
  unfold UScalar.shiftRight
  simp only [show UScalarTy.U64.numBits = 64 by decide,h,ite_true]; rfl

theorem rightVal (x : U64) (s : Nat) : (rhs x s).val = x.val/2^s := by
  change x.val >>> s = _
  rw [Nat.shiftRight_eq_div_pow]

theorem joinVal (x y : U64) (s : Nat) (lt : s ≤ 64) :
    (lhs x s ||| rhs y (64-s)).val = 2^s*(x.val % 2^(64-s)) + y.val/2^(64-s) := by
  have split : 2^s * 2^(64-s) = B := by rw [←Nat.pow_add, Nat.add_sub_of_le lt]
  have low : y.val / 2^(64-s) < 2^s := (Nat.div_lt_iff_lt_mul (by positivity)).2 (split ▸ y.bv.isLt)
  change (((x.bv <<< s).toNat) ||| ((y.bv >>> (64-s)).toNat)) = _
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  change (x.val*2^s % B ||| y.val/2^(64-s)) = _
  rw [←split,Nat.mul_comm x.val,Nat.mul_mod_mul_left,←Nat.two_pow_add_eq_or_of_lt low]

theorem limb (v : U256Muldiv) (j : Usize) (h : j.val < 4) :
    v.items.index_usize j = .ok v.items.val[j.val]! := by
  have bound : j.val < v.items.val.length := by rw [v.items.property]; exact h
  unfold Aeneas.Std.Array.index_usize
  rw [Aeneas.Std.Array.getElem?_Usize_eq,List.getElem?_eq_getElem bound,getElem!_pos]

theorem store (v : U256Muldiv) (j : Usize) (x : U64) (h : j.val < 4) :
    v.items.update j x = .ok (v.items.set j x) := by
  have bound : j.val < v.items.val.length := by rw [v.items.property]; exact h
  unfold Aeneas.Std.Array.update
  rw [Aeneas.Std.Array.getElem?_Usize_eq,List.getElem?_eq_getElem bound]; rfl
end OrcaPrep.Shifts

-- ShiftTraverse
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math
namespace OrcaPrep.Shifts
open Multiword

abbrev lr (n : Usize) : core.iter.adapters.rev.Rev (core.ops.range.Range Usize) := ⟨⟨1#usize,n⟩⟩
abbrev rr (n : Usize) : core.ops.range.Range Usize := ⟨n,3#usize⟩
abbrev fnext := core.iter.range.IteratorRange.next core.iter.range.StepUsize
def put (v : U256Muldiv) (i : Usize) (w : U64) : U256Muldiv := ⟨v.items.set i w⟩
def leftAt (v : U256Muldiv) (i k : Usize) (s t : Nat) :=
  put v i (lhs v.items.val[i.val]! s ||| rhs v.items.val[k.val]! t)
def rightAt (v : U256Muldiv) (i k : Usize) (s t : Nat) :=
  put v i (rhs v.items.val[i.val]! s ||| lhs v.items.val[k.val]! t)

private theorem lnext (hi j : Usize) (h : hi.val=j.val+1) (hj : 1 ≤ j.val) :
    rangeNext (lr hi) = .ok (some j, lr j) := by
  have cmp : core.iter.range.StepUsize.partialOrdInst.lt 1#usize hi = .ok true := by
    change Result.ok (decide ((1#usize).val < hi.val)) = _
    simp [h]; omega
  have back : core.iter.range.Step.backward_checked core.iter.range.StepUsize hi 1#usize = .ok (some j) := by
    change core.iter.range.UScalarStep.backward_checked hi 1#usize = _
    unfold core.iter.range.UScalarStep.backward_checked
    have one : (1#usize).val ≤ hi.val := by simp [h]
    simp only [one,↓reduceDIte]
    congr 2; apply UScalar.eq_of_val_eq; simp [h,UScalar.ofNatCore_val_eq]
  unfold rangeNext lr core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  simp only [core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,cmp,bind_ok,↓reduceIte]
  rw [back,bind_ok]; apply (bind_ok _ _).trans; rfl

private theorem rnext (i k : Usize) (h : k.val=i.val+1) (lt : i.val<3) :
    fnext (rr i) = .ok (some i,rr k) := by
  obtain ⟨⟨opt,⟨start,last⟩⟩,run,eq,sv,ev⟩ := success
    (core.iter.range.IteratorRange.next_Usize_some_spec (rr i) lt)
  change start.val = i.val+1 at sv
  have same := UScalar.eq_of_val_eq (sv.trans h.symm)
  change last = 3#usize at ev; subst start; subst opt; subst last; exact run

theorem lstep (v : U256Muldiv) (hi j k : Usize) (s t : U32)
    (hs : s.val<64) (ht : t.val<64) (sub : (U64_RESOLUTION-s : Result U32) = .ok t)
    (hj : hi.val=j.val+1) (jk : j.val=k.val+1) (room : j.val<4) :

    U256Muldiv.shift_left_loop1 (lr hi) s v =
      U256Muldiv.shift_left_loop1 (lr j) s (leftAt v j k s.val t.val) := by
  have nx := lnext hi j hj (by omega)
  unfold rangeNext at nx
  have dec : (j-1#usize : Result Usize) = .ok k := diff _ _ _ (by change 1 ≤ j.val; omega)
    (by change k.val=j.val-1; omega)
  have body : U256Muldiv.shift_left_loop1.body s (lr hi) v = .ok (.cont (lr j,leftAt v j k s.val t.val)) := by
    unfold U256Muldiv.shift_left_loop1.body
    rw [nx,bind_ok]
    change Std.bind (v.items.index_usize j) _ = _
    simp only [limb v j room,bind_ok,leftOK _ _ hs,dec,limb v k (by omega),sub,rightOK _ _ ht,lift,store v j _ room]; rfl
  unfold U256Muldiv.shift_left_loop1
  rw [loop.eq_def]
  change Std.bind (U256Muldiv.shift_left_loop1.body s (lr hi) v) _ = _
  rw [body,bind_ok]

theorem rstep (v : U256Muldiv) (i k : Usize) (s t : U32)
    (hs : s.val<64) (ht : t.val<64) (sub : (U64_RESOLUTION-s : Result U32) = .ok t)
    (ik : k.val=i.val+1) (room : i.val<3) :
    U256Muldiv.shift_right_loop1 (rr i) s v =
      U256Muldiv.shift_right_loop1 (rr k) s (rightAt v i k s.val t.val) := by
  have nx := rnext i k ik room
  unfold fnext at nx
  have inc := Multiword.DigitIO.sumOk i 1#usize k ik
  have body : U256Muldiv.shift_right_loop1.body s (rr i) v = .ok (.cont (rr k,rightAt v i k s.val t.val)) := by
    unfold U256Muldiv.shift_right_loop1.body
    rw [nx,bind_ok]
    change Std.bind (v.items.index_usize i) _ = _
    simp only [limb v i (by omega),bind_ok,rightOK _ _ hs,inc,limb v k (by omega),sub,leftOK _ _ ht,lift,store v i _ (by omega)]; rfl
  unfold U256Muldiv.shift_right_loop1
  rw [loop.eq_def]
  change Std.bind (U256Muldiv.shift_right_loop1.body s (rr i) v) _ = _
  rw [body,bind_ok]
end OrcaPrep.Shifts

-- ShiftExecution
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math
namespace OrcaPrep.Shifts
open Multiword

private theorem productLimit : (U64_RESOLUTION * UScalar.cast .U32 NUM_WORDS : Result U32) = .ok 256#u32 := by
  obtain ⟨w,h,hv⟩ := success (UScalar.mul_spec (x := U64_RESOLUTION) (y := UScalar.cast .U32 NUM_WORDS)
    (by simp [U64_RESOLUTION,NUM_WORDS,UScalar.cast_val_eq]; scalar_tac))
  exact h.trans (congrArg Result.ok (UScalar.eq_of_val_eq (by simpa [U64_RESOLUTION,NUM_WORDS,UScalar.cast_val_eq] using hv)))

private theorem passL (v : U256Muldiv) (s : U32) (h : s.val<64) :
    U256Muldiv.shift_left_loop0 s v = .ok (s,v) := by
  unfold U256Muldiv.shift_left_loop0
  rw [loop.eq_def]
  change Std.bind (U256Muldiv.shift_left_loop0.body s v) _ = _
  have no : ¬ s ≥ U64_RESOLUTION := by unfold U64_RESOLUTION; change ¬ s.val ≥ 64; omega
  unfold U256Muldiv.shift_left_loop0.body
  rw [ite_eq_right no,bind_ok]

private theorem endL (v : U256Muldiv) (s : U32) :
    U256Muldiv.shift_left_loop1 (lr 1#usize) s v = .ok v := by
  have cmp : core.iter.range.StepUsize.partialOrdInst.lt 1#usize 1#usize = .ok false := by
    change Result.ok (decide ((1#usize).val < (1#usize).val)) = _; simp
  have nx : rangeNext (lr 1#usize) = .ok (none,lr 1#usize) := by
    unfold rangeNext lr core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
    simp only [core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,cmp,bind_ok,Bool.false_eq_true,↓reduceIte]; rfl
  unfold rangeNext at nx
  unfold U256Muldiv.shift_left_loop1
  rw [loop.eq_def]
  change Std.bind (U256Muldiv.shift_left_loop1.body s (lr 1#usize) v) _ = _
  unfold U256Muldiv.shift_left_loop1.body
  rw [nx,bind_ok]; apply (bind_ok _ _).trans; rfl

def planL (v : U256Muldiv) (s t : Nat) : U256Muldiv :=
  let v1 := leftAt v 3#usize 2#usize s t
  let v2 := leftAt v1 2#usize 1#usize s t
  let v3 := leftAt v2 1#usize 0#usize s t
  put v3 0#usize (lhs v3.items.val[0]! s)

theorem executeL (v : U256Muldiv) (s : U32) (h : s.val<64) :
    v.shift_left s = .ok (if s.val=0 then v else planL v s.val (64-s.val)) := by
  unfold U256Muldiv.shift_left
  have hf : ¬ s ≥ 256#u32 := by change ¬ 256 ≤ s.val; omega
  simp only [lift,bind_ok,productLimit,ite_eq_right hf,copyExact,passL v s h]
  by_cases z : s.val=0
  · have e : s=0#u32 := UScalar.eq_of_val_eq z
    simp only [e]; rfl
  · have ne : s≠0#u32 := fun eq => z (eq ▸ rfl)
    change (if s = 0#u32 then _ else _) = _
    rw [ite_eq_right ne,ite_eq_right z]
    obtain ⟨t,sub,tv,_⟩ := success (UScalar.sub_spec (x := U64_RESOLUTION) (y := s) (by unfold U64_RESOLUTION; change s.val ≤ 64; omega))
    simp only [U64_RESOLUTION] at tv
    change t.val = 64-s.val at tv
    have ht : t.val<64 := by omega
    simp only [core.iter.traits.iterator.Iterator.rev.trait_default,core.iter.traits.iterator.Iterator.rev.default,bind_ok,NUM_WORDS]
    rw [lstep _ 4#usize 3#usize 2#usize s t h ht sub (by decide) (by decide) (by decide)]
    rw [lstep _ 3#usize 2#usize 1#usize s t h ht sub (by decide) (by decide) (by decide)]
    rw [lstep _ 2#usize 1#usize 0#usize s t h ht sub (by decide) (by decide) (by decide)]
    rw [endL,bind_ok,limb _ 0#usize (by decide),bind_ok,leftOK _ _ h,bind_ok,store _ 0#usize _ (by decide),bind_ok]
    rw [←tv]; rfl

private theorem passR (v : U256Muldiv) (s : U32) (h : s.val<64) :
    U256Muldiv.shift_right_loop0 s v = .ok (s,v) := by
  unfold U256Muldiv.shift_right_loop0
  rw [loop.eq_def]
  change Std.bind (U256Muldiv.shift_right_loop0.body s v) _ = _
  have no : ¬ s ≥ U64_RESOLUTION := by unfold U64_RESOLUTION; change ¬ s.val ≥ 64; omega
  unfold U256Muldiv.shift_right_loop0.body
  rw [ite_eq_right no,bind_ok]

private theorem endR (v : U256Muldiv) (s : U32) :
    U256Muldiv.shift_right_loop1 (rr 3#usize) s v = .ok v := by
  obtain ⟨⟨opt,it⟩,nx,oe,ie⟩ := success (core.iter.range.IteratorRange.next_Usize_none_spec (rr 3#usize) (by decide))
  subst opt; subst it
  unfold U256Muldiv.shift_right_loop1
  rw [loop.eq_def]
  change Std.bind (U256Muldiv.shift_right_loop1.body s (rr 3#usize) v) _ = _
  unfold U256Muldiv.shift_right_loop1.body
  rw [nx,bind_ok]; apply (bind_ok _ _).trans; rfl

def planR (v : U256Muldiv) (s t : Nat) : U256Muldiv :=
  let v1 := rightAt v 0#usize 1#usize s t
  let v2 := rightAt v1 1#usize 2#usize s t
  let v3 := rightAt v2 2#usize 3#usize s t
  put v3 3#usize (rhs v3.items.val[3]! s)

theorem executeR (v : U256Muldiv) (s : U32) (h : s.val<64) :
    v.shift_right s = .ok (if s.val=0 then v else planR v s.val (64-s.val)) := by
  unfold U256Muldiv.shift_right
  have hf : ¬ s ≥ 256#u32 := by change ¬ 256 ≤ s.val; omega
  simp only [lift,bind_ok,productLimit,ite_eq_right hf,copyExact,passR v s h]
  by_cases z : s.val=0
  · have e : s=0#u32 := UScalar.eq_of_val_eq z
    simp only [e]; rfl
  · have ne : s≠0#u32 := fun eq => z (eq ▸ rfl)
    change (if s = 0#u32 then _ else _) = _
    rw [ite_eq_right ne,ite_eq_right z]
    obtain ⟨t,sub,tv,_⟩ := success (UScalar.sub_spec (x := U64_RESOLUTION) (y := s) (by unfold U64_RESOLUTION; change s.val ≤ 64; omega))
    simp only [U64_RESOLUTION] at tv
    change t.val = 64-s.val at tv
    have ht : t.val<64 := by omega
    have dec : (NUM_WORDS-1#usize : Result Usize) = .ok 3#usize := diff NUM_WORDS 1#usize 3#usize (by simp [NUM_WORDS]) (by simp [NUM_WORDS])
    rw [dec,bind_ok]
    rw [rstep _ 0#usize 1#usize s t h ht sub (by decide) (by decide)]
    rw [rstep _ 1#usize 2#usize s t h ht sub (by decide) (by decide)]
    rw [rstep _ 2#usize 3#usize s t h ht sub (by decide) (by decide)]
    rw [endR,bind_ok,limb _ 3#usize (by decide),bind_ok,rightOK _ _ h,bind_ok,store _ 3#usize _ (by decide),bind_ok]
    rw [←tv]; rfl

end OrcaPrep.Shifts

-- ShiftScaling
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math
namespace OrcaPrep.Shifts
open Multiword

private def packedNat (a b c d : Nat) := ((a*B+b)*B+c)*B+d

private theorem transportL (a b c d p t : Nat) (ht : p*t=B) :
    packedNat (p*(a%t)+b/t) (p*(b%t)+c/t) (p*(c%t)+d/t) (p*(d%t)) + B^4*(a/t) =
      p*packedNat a b c d := by
  unfold packedNat
  conv_rhs =>
    rw [← Nat.mod_add_div a t, ← Nat.mod_add_div b t, ← Nat.mod_add_div c t, ← Nat.mod_add_div d t]
  rw [←ht]; ring

private theorem transportR (a b c d p t : Nat) (ht : p*t=B) :
    packedNat (a/p) (t*(a%p)+b/p) (t*(b%p)+c/p) (t*(c%p)+d/p)*p + d%p =
      packedNat a b c d := by
  unfold packedNat
  conv_rhs =>
    rw [← Nat.mod_add_div a p, ← Nat.mod_add_div b p, ← Nat.mod_add_div c p, ← Nat.mod_add_div d p]
  rw [←ht]; ring

private theorem exchange (x y : U64) (s t : Nat) :
    (rhs x s ||| lhs y t) = (lhs y t ||| rhs x s) := by
  apply UScalar.eq_of_val_eq
  apply Nat.or_comm

private theorem lowVal (x : U64) (s : Nat) (hs : s ≤ 64) :
    (lhs x s).val = 2^s*(x.val%2^(64-s)) := by
  change (x.bv <<< s).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  have split : 2^s*2^(64-s) = B := by rw [←Nat.pow_add,Nat.add_sub_of_le hs]
  change x.val*2^s % B = _
  rw [←split,Nat.mul_comm x.val,Nat.mul_mod_mul_left]

private theorem readPut (v : U256Muldiv) (i : Usize) (w : U64) (n : Nat) (hi : i.val < 4) :
    (put v i w).items.val[n]! = if i.val = n then w else v.items.val[n]! := by
  have size : i.val < v.items.val.length := by rw [v.items.property]; exact hi
  simp only [put,Aeneas.Std.Array.set_val_eq,List.getElem!_eq_getElem?_getD]
  split
  next e => subst n; rw [List.getElem?_set_self size]; rfl
  next e => rw [List.getElem?_set_ne e]

private theorem rjoin (x y : U64) (s : Nat) (hs : s ≤ 64) :
    (rhs x s ||| lhs y (64-s)).val = 2^(64-s)*(y.val%2^s)+x.val/2^s := by
  have eq := joinVal y x (64-s) (Nat.sub_le ..)
  rw [show 64-(64-s)=s by omega] at eq
  rw [exchange]; exact eq

theorem leftScale (v : U256Muldiv) (s : U32) (hs : s.val<64) :
    ∃ u, v.shift_left s = .ok u ∧
      wordsValue u + B^4*(v.items.val[3]!.val/2^(64-s.val)) = 2^s.val*wordsValue v := by
  rw [executeL _ _ hs]
  refine ⟨_,rfl,?_⟩
  by_cases z : s.val=0
  · have small := v.items.val[3]!.bv.isLt
    simp only [z,ite_true,Nat.sub_zero,pow_zero,Nat.one_mul,Nat.div_eq_of_lt (show v.items.val[3]!.val < 2^64 from small),Nat.mul_zero,Nat.add_zero]
  rw [ite_eq_right z]
  let p := 2^s.val
  let t := 2^(64-s.val)
  have eq := transportL v.items.val[3]!.val v.items.val[2]!.val v.items.val[1]!.val
    v.items.val[0]!.val p t (by dsimp [p,t]; rw [←Nat.pow_add,Nat.add_sub_of_le hs.le])
  simp +decide only [wordsValue,planL,leftAt,readPut,ite_false,ite_true]
  simp_rw [joinVal _ _ _ hs.le,lowVal _ _ hs.le]
  exact eq

theorem rightScale (v : U256Muldiv) (s : U32) (hs : s.val<64) :
    ∃ u, v.shift_right s = .ok u ∧ wordsValue u = wordsValue v/2^s.val := by
  rw [executeR _ _ hs]
  refine ⟨_,rfl,?_⟩
  by_cases z : s.val=0
  · simp [z]
  rw [ite_eq_right z]
  let p := 2^s.val
  let t := 2^(64-s.val)
  have eq := transportR v.items.val[3]!.val v.items.val[2]!.val v.items.val[1]!.val
    v.items.val[0]!.val p t (by dsimp [p,t]; rw [←Nat.pow_add,Nat.add_sub_of_le hs.le])
  have pos : 0<p := by dsimp [p]; positivity
  have re := congrArg (·/p) eq
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt (Nat.mod_lt _ pos),Nat.zero_add] at re
  simp +decide only [wordsValue,planR,rightAt,readPut,ite_false,ite_true]
  simp_rw [rjoin _ _ _ hs.le,rightVal]
  exact re

end OrcaPrep.Shifts

-- DivisionWidths
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math
namespace OrcaPrep.Shifts
open Multiword

theorem leading (x : U64) (nz : 0<x.val) :
    let s := (core.num.U64.leading_zeros x).val
    s<64 ∧ 2^(63-s) ≤ x.val ∧ x.val < 2^(64-s) := by
  let l := Nat.log 2 x.val
  have llt : l < 64 := (Nat.log_lt_iff_lt_pow (by decide) (Nat.ne_of_gt nz)).2 x.bv.isLt
  have ne : x.bv ≠ 0 := fun e => (Nat.ne_of_gt nz) (congrArg BitVec.toNat e)
  have sv : (core.num.U64.leading_zeros x).val = 64-l-1 := by
    change (Aeneas.Std.BitVec.leadingZeros x.bv)%2^32 = _
    rw [Aeneas.Std.BitVec.leadingZeros,ite_eq_right ne]
    apply Nat.mod_eq_of_lt
    omega
  dsimp only
  rw [sv,show 63-(64-l-1)=l by omega,show 64-(64-l-1)=l+1 by omega]
  exact ⟨by omega,Nat.pow_log_le_self 2 (Nat.ne_of_gt nz),Nat.lt_pow_succ_log_self (by decide) _⟩

theorem widthRange (v : U256Muldiv) (w : Usize) (hw : w=width256 (wordsValue v))
    (nz : 0<wordsValue v) :
    1 ≤ w.val ∧ w.val ≤ 4 ∧
      B^(w.val-1) ≤ wordsValue v ∧ wordsValue v < B^w.val := by
  have cap : wordsValue v < B^4 := by
    have b (i : Nat) : v.items.val[i]!.val < B := (v.items.val[i]!).bv.isLt
    have h0:=b 0; have h1:=b 1; have h2:=b 2; have h3:=b 3
    unfold wordsValue; dsimp only [B] at *; omega
  subst w
  unfold width256
  rw [ite_eq_right (Nat.ne_of_gt nz)]
  split_ifs <;> simp [B] at * <;> omega

theorem topBounds (v : U256Muldiv) (w : Nat) (lo : 1 ≤ w) (hi : w ≤ 4)
    (bound : wordsValue v < B^w) :
    let m := B^(w-1)
    let h := v.items.val[w-1]!.val
    m*h ≤ wordsValue v ∧ wordsValue v < m*(h+1) := by
  have b (i : Nat) : v.items.val[i]!.val < B := (v.items.val[i]!).bv.isLt
  have h0:=b 0; have h1:=b 1; have h2:=b 2; have h3:=b 3
  obtain e|e|e|e : w=1 ∨ w=2 ∨ w=3 ∨ w=4 := by omega
  all_goals subst w; dsimp [wordsValue,B] at *; omega

theorem topPositive (v : U256Muldiv) (w : Usize) (width : w=width256 (wordsValue v))
    (nz : 0<wordsValue v) : 0 < v.items.val[w.val-1]!.val := by
  obtain ⟨lo,hi,bound,cap⟩ := widthRange v w width nz
  have ⟨_,up⟩ := topBounds v w.val lo hi cap
  by_contra! bad
  rw [show v.items.val[w.val-1]!.val=0 by omega] at up
  simp at up
  omega

end OrcaPrep.Shifts

-- DivisionNormalize
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math
namespace OrcaPrep.Shifts
open Multiword

/-- The normalized divisor fits in the same number of words and its leading
    word has its high bit set. -/
theorem normalizeDivisor (v : U256Muldiv) (w : Usize) (width : w=width256 (wordsValue v))
    (nz : 0 < wordsValue v) :
    let s := core.num.U64.leading_zeros v.items.val[w.val-1]!
    ∃ u, v.shift_left s = .ok u ∧ wordsValue u = 2^s.val*wordsValue v ∧
      wordsValue u < B^w.val ∧ B ≤ 2*u.items.val[w.val-1]!.val := by
  let s := core.num.U64.leading_zeros v.items.val[w.val-1]!
  obtain ⟨hs,bit,cap⟩ := leading _ (topPositive v w width nz)
  change s.val < 64 at hs
  change 2^(63-s.val) ≤ _ at bit
  change _ < 2^(64-s.val) at cap
  obtain ⟨u,run,total⟩ := leftScale v s hs
  obtain ⟨wlo,whi,_,vcap⟩ := widthRange v w width nz
  obtain ⟨vl,vu⟩ := topBounds v w.val wlo whi vcap
  let m := B^(w.val-1)
  let p := 2^s.val
  let h := v.items.val[w.val-1]!.val
  have pw : B^w.val = m*B := by dsimp [m]; rw [←Nat.pow_succ]; congr 1; omega
  have mp : 0<m := Nat.pow_pos (by decide : 0<B)
  have pp : 0<p := Nat.pow_pos (by decide)
  have low : m*2^63 ≤ p*wordsValue v := calc
    m*2^63 = p*(m*2^(63-s.val)) := by
      rw [show 2^63 = 2^s.val*2^(63-s.val) by rw [←Nat.pow_add]; congr 1; omega]; dsimp [p]; ring
    _ ≤ p*(m*h) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bit)
    _ ≤ _ := Nat.mul_le_mul_left _ vl
  have high : p*wordsValue v < B^w.val := calc
    _ < p*(m*(h+1)) := Nat.mul_lt_mul_of_pos_left vu pp
    _ ≤ p*(m*2^(64-s.val)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cap)
    _ = _ := by rw [pw,show B=2^s.val*2^(64-s.val) by rw [←Nat.pow_add,Nat.add_sub_of_le hs.le]]; dsimp [p]; ring
  have max4 := Nat.pow_le_pow_right (by decide : 0<B) whi
  have nocarry : v.items.val[3]!.val / 2^(64-s.val) = 0 := by
    by_cases pos : v.items.val[3]!.val / 2^(64-s.val) = 0
    · exact pos
    have ge := Nat.mul_le_mul_left (B^4) (Nat.pos_of_ne_zero pos)
    change _ = p*wordsValue v at total
    omega
  rw [nocarry,Nat.mul_zero,Nat.add_zero] at total
  change wordsValue u = p*wordsValue v at total
  rw [←total] at low high
  have ⟨_,up⟩ := topBounds u w.val wlo whi high
  have le : 2^63 < u.items.val[w.val-1]!.val+1 :=
    Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt low up)
  exact ⟨u,run,total,high,by dsimp [B]; omega⟩

/-- The extra word stored above the 256-bit shifted dividend. -/
def carryInput (v : U256Muldiv) (n i : Usize) (b s : U32) : Result (U256Muldiv × U64) :=
  if n=NUM_WORDS then
    if b<s then do
      let a ← v.items.index_usize i
      let k ← U64_RESOLUTION-s
      let w ← a >>> k
      .ok (v,w)
    else .ok (v,0#u64)
  else .ok (v,0#u64)

theorem carryExact (v : U256Muldiv) (n i : Usize) (width : n=width256 (wordsValue v))
    (nz : 0<wordsValue v) (idx : i.val=n.val-1) (s : U32) (small : s.val<64) :
    let b := core.num.U64.leading_zeros v.items.val[i.val]!
    ∃ c, carryInput v n i b s = .ok (v,c) ∧ c.val = v.items.val[3]!.val/2^(64-s.val) := by
  obtain ⟨lo,hi,_,cap⟩ := widthRange v n width nz
  by_cases four : n=NUM_WORDS
  · have nd : n.val=4 := by rw [four]; simp [NUM_WORDS]
    have ix : i.val=3 := by omega
    obtain ⟨_,_,up⟩ := leading v.items.val[i.val]! (idx ▸ topPositive v n width nz)
    unfold carryInput
    dsimp only
    rw [ite_eq_left four]
    split
    next move =>
      change (core.num.U64.leading_zeros _).val < s.val at move
      obtain ⟨t,sub,tv,_⟩ := success (UScalar.sub_spec (x := U64_RESOLUTION) (y := s)
        (by unfold U64_RESOLUTION; change s.val ≤ 64; omega))
      simp only [U64_RESOLUTION] at tv
      change t.val=64-s.val at tv
      refine ⟨rhs v.items.val[i.val]! t.val,?_,?_⟩
      · rw [limb v i (by omega),bind_ok,sub,bind_ok,rightOK _ _ (by omega),bind_ok]
      · rw [rightVal,ix,tv]
    next no =>
      refine ⟨0#u64,rfl,?_⟩
      change ¬ (core.num.U64.leading_zeros _).val < s.val at no
      change 0 = _; symm
      rw [ix] at up no
      exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le up (Nat.pow_le_pow_right (by decide) (by omega)))
  · have h3 : n.val ≤ 3 := by
      by_contra! bad
      exact four (UScalar.eq_of_val_eq (by unfold NUM_WORDS; change n.val=4; omega))
    obtain ⟨h,_⟩ := topBounds v 4 (by decide) (by decide)
      (Nat.lt_of_lt_of_le cap (Nat.pow_le_pow_right (by decide) hi))
    have lim := Nat.lt_of_lt_of_le cap (Nat.pow_le_pow_right (by decide : 0<B) h3)
    have zero : v.items.val[3]!.val = 0 := by dsimp [B] at h lim; omega
    exact ⟨0#u64,by simp [carryInput,four],by rw [zero,Nat.zero_div]; rfl⟩

end OrcaPrep.Shifts

-- DivisionScope
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math

namespace OrcaPrep

/-- Exact outputs of a successful public call, including Orca's flag convention. -/
def ReturnsExact (n d : U256Muldiv) (flag : Bool) : Prop :=
  ∀ q r, n.div d flag = .ok (q,r) →
    wordsValue q = wordsValue n / wordsValue d ∧
    wordsValue r = (if flag then wordsValue n % wordsValue d else 0)

private theorem exactWhenReturned {n d : U256Muldiv} {flag : Bool}
    (h : DivisionExact n d flag) : ReturnsExact n d flag := by
  obtain ⟨q,r,run,qv,rv⟩ := h
  intro q' r' out
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (out.symm.trans run))
  exact ⟨qv,rv⟩

/-- Logical reduction of the public successful-return claim to precisely the
    normalized multi-word domain. A failed or divergent call makes no output claim. -/
theorem publicIffNormalized :
    (∀ n d flag, ReturnsExact n d flag) ↔
    (∀ (n d : U256Muldiv) (flag : Bool),
      2^128 ≤ wordsValue n → 2^64 ≤ wordsValue d →
      width256 (wordsValue d) ≤ width256 (wordsValue n) → ReturnsExact n d flag) := by
  constructor
  · intro all n d f _ _ _; exact all n d f
  · intro normalized n d f
    by_cases z : wordsValue d = 0
    · intro q r out
      rw [publicZeroDivisor n d f z] at out
      simp at out
    have pos := Nat.pos_of_ne_zero z
    by_cases covered : wordsValue n < 2^128 ∨ width256 (wordsValue n) < width256 (wordsValue d) ∨ wordsValue d < 2^64
    · exact exactWhenReturned (publicSimpleDivision n d f pos covered)
    · exact normalized n d f (Nat.le_of_not_lt (fun h => covered (Or.inl h)))
        (Nat.le_of_not_lt (fun h => covered (.inr (.inr h))))
        (le_of_not_gt (fun h => covered (.inr (.inl h))))

end OrcaPrep

-- PublicDivision
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math
namespace OrcaPrep
open Shifts Multiword

private theorem bindReturned {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : Std.bind m f = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases e : m.match with
  | ok a =>
    have eq := Result.match.isOk.mp e
    exact ⟨a,eq,by rwa [eq,bind_ok] at h⟩
  | div => simp [Result.match.isDiv.mp e,bind_div] at h
  | vis eff k => simp [Result.match.isVis.mp e,bind_vis] at h

private def finishDivision (s : U32) (flag : Bool) (rq : U256Muldiv × U256Muldiv) :
    Result (U256Muldiv × U256Muldiv) :=
  if flag then do
    let r ← rq.1.shift_right s
    .ok (rq.2,r)
  else .ok (rq.2,packed 0#u128)

private theorem decode (n d v u : U256Muldiv) (nw dw ni di gap hi : Usize)
    (c : U64) (flag : Bool) (q r : U256Muldiv)
    (ncount : n.num_words=.ok nw) (dcount : d.num_words=.ok dw)
    (dnz : dw ≠ 0#usize) (nnz : nw ≠ 0#usize) (ns : ¬ nw < dw)
    (nt : ¬ nw < 3#usize) (dno : dw ≠ 1#usize)
    (de : (dw-1#usize : Result Usize)=.ok di) (ne : (nw-1#usize : Result Usize)=.ok ni)
    (di4 : di.val<4) (ni4 : ni.val<4) :
    let s := core.num.U64.leading_zeros d.items.val[di.val]!
    let b := core.num.U64.leading_zeros n.items.val[ni.val]!
    carryInput n nw ni b s=.ok (n,c) → n.shift_left s=.ok v → d.shift_left s=.ok u →
    (nw-dw : Result Usize)=.ok gap → (gap+1#usize : Result Usize)=.ok hi →
    n.div d flag=.ok (q,r) →
    Std.bind (U256Muldiv.div_loop1 (downFrom hi) u v (packed 0#u128) dw c) (finishDivision s flag)=.ok (q,r) := by
  intro s b carry leftN leftD gsub hadd out
  unfold U256Muldiv.div at out
  simp only [copyExact,packExact,bind_ok,ncount,dcount,massert,dnz,not_false_eq_true,
    ite_true,ite_eq_right nnz,ite_eq_right ns,ite_eq_right nt,ite_eq_right dno,de,ne,
    U256Muldiv.get_word,limb d di (by omega),limb n ni (by omega),lift] at out
  unfold carryInput at carry
  simp only [limb n ni (by omega),bind_ok] at carry
  dsimp only [b,s] at carry
  rw [carry,bind_ok] at out
  change Std.bind (n.shift_left s) _ = _ at out
  rw [leftN,bind_ok,leftD,bind_ok,gsub,bind_ok,hadd,bind_ok] at out
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default,core.iter.traits.iterator.Iterator.rev.default,bind_ok] at out
  exact out

private theorem finishValues (s : U32) (hs : s.val < 64) (flag : Bool) (ro qo q r : U256Muldiv)
    (n d : Nat) (quot : wordsValue qo=n/d) (remn : wordsValue ro/2^s.val=n%d)
    (finish : finishDivision s flag (ro,qo) = .ok (q,r)) :
    wordsValue q=n/d ∧ wordsValue r=(if flag then n%d else 0) := by
  cases flag
  · change Result.ok (qo,packed 0#u128) = Result.ok (q,r) at finish
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    exact ⟨quot,packedValue _⟩
  · obtain ⟨re,rs,rv⟩ := rightScale ro s hs
    change Std.bind (ro.shift_right s) _ = _ at finish
    rw [rs,bind_ok] at finish
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    exact ⟨quot,rv.trans remn⟩

private theorem atLeastThree (x : Nat) (big : 2^128 ≤ x) : 3 ≤ (width256 x).val := by
  unfold width256; split_ifs <;> simp_all <;> omega

private theorem atLeastTwo (x : Nat) (big : 2^64 ≤ x) : 2 ≤ (width256 x).val := by
  unfold width256; split_ifs <;> simp_all; omega

private theorem normalizedPublic (n d : U256Muldiv) (flag : Bool)
    (bigN : 2^128 ≤ wordsValue n) (bigD : 2^64 ≤ wordsValue d)
    (same : width256 (wordsValue d) ≤ width256 (wordsValue n)) : ReturnsExact n d flag := by
  let nw := width256 (wordsValue n)
  let dw := width256 (wordsValue d)
  have npos : 0<wordsValue n := by omega
  have dpos : 0<wordsValue d := by omega
  obtain ⟨_,n4,nmin,nmax⟩ := widthRange n nw rfl npos
  obtain ⟨_,d4,dmin,_⟩ := widthRange d dw rfl dpos
  have n3 : 3≤nw.val := atLeastThree _ bigN
  have d2 : 2≤dw.val := atLeastTwo _ bigD
  have dn : dw.val≤nw.val := same
  have nnz : nw ≠ 0#usize := fun e => (show nw.val ≠ 0 by omega) (congrArg UScalar.val e)
  have dnz : dw ≠ 0#usize := fun e => (show dw.val ≠ 0 by omega) (congrArg UScalar.val e)
  have dno : dw ≠ 1#usize := fun e => (show dw.val ≠ 1 by omega) (congrArg UScalar.val e)
  have nt : ¬ nw < 3#usize := by exact Nat.not_lt_of_ge n3
  have ns : ¬ nw < dw := Nat.not_lt_of_ge dn
  obtain ⟨di,de,dival,_⟩ := success (UScalar.sub_spec (x := dw) (y := 1#usize) (by change 1≤dw.val; omega))
  obtain ⟨ni,ne,nival,_⟩ := success (UScalar.sub_spec (x := nw) (y := 1#usize) (by change 1≤nw.val; omega))
  change di.val=dw.val-1 at dival
  change ni.val=nw.val-1 at nival
  let s := core.num.U64.leading_zeros d.items.val[di.val]!
  let b := core.num.U64.leading_zeros n.items.val[ni.val]!
  have hs : s.val<64 := (leading _ (dival ▸ topPositive d dw rfl dpos)).1
  obtain ⟨u,leftD,valueD,fitD,norm⟩ := normalizeDivisor d dw rfl dpos
  rw [← dival] at leftD valueD
  change d.shift_left s = .ok u at leftD
  change wordsValue u=2^s.val*wordsValue d at valueD
  obtain ⟨v,leftN,valueN⟩ := leftScale n s hs
  obtain ⟨c,carry,cv⟩ := carryExact n nw ni rfl npos nival s hs
  change carryInput n nw ni b s = .ok (n,c) at carry
  have ve : extendedValue v c = 2^s.val*wordsValue n := by unfold extendedValue; rwa [cv]
  obtain ⟨gap,gsub,gv,_⟩ := success (UScalar.sub_spec (x := nw) (y := dw) dn)
  obtain ⟨hi,hadd,hv⟩ := success (UScalar.add_spec (x := gap) (y := 1#usize) (by scalar_tac))
  change hi.val=gap.val+1 at hv
  have idx : hi.val+(dw.val-1)=nw.val := by omega
  have range : wordsValue n < B^hi.val*wordsValue d := calc
    _ < B^nw.val := nmax
    _ = B^hi.val*B^(dw.val-1) := by rw [←Nat.pow_add,idx]
    _ ≤ _ := Nat.mul_le_mul_left _ dmin
  intro q r out
  have tail := decode n d v u nw dw ni di gap hi c flag q r (numWordsValue n) (numWordsValue d)
    dnz nnz ns nt dno de ne (by omega) (by omega) carry leftN leftD gsub hadd out
  obtain ⟨⟨ro,qo⟩,run,finish⟩ := bindReturned tail
  have z : wordsValue (packed 0#u128)=0 := packedValue _
  obtain ⟨quot,remn⟩ := divisionAtScale _ _ _ (Nat.pow_pos (by decide)) _ _ _ _ _ _ _ _
    d2 fitD norm (by omega) range ve valueD z run
  exact finishValues s hs flag ro qo q r _ _ quot remn finish

/-- Successful calls to the pinned public Orca function return the Euclidean
    quotient and, when requested, the Euclidean remainder. -/
theorem publicDivisionExact (n d : U256Muldiv) (flag : Bool) (q r : U256Muldiv)
    (returned : n.div d flag = .ok (q,r)) :
    wordsValue q = wordsValue n / wordsValue d ∧
      wordsValue r = (if flag then wordsValue n % wordsValue d else 0) :=
  publicIffNormalized.mpr normalizedPublic n d flag q r returned

end OrcaPrep

private theorem fourLimbFold (xs : List Aeneas.Std.U64) (length_eq : xs.length = 4) :
    xs.foldr (fun w acc => w.val + 2 ^ 64 * acc) 0 =
    ((xs[3]!.val * 2^64 + xs[2]!.val) * 2^64 + xs[1]!.val) * 2^64 + xs[0]!.val := by
  rcases xs with _ | ⟨a,xs⟩
  · simp at length_eq
  rcases xs with _ | ⟨b,xs⟩
  · simp at length_eq
  rcases xs with _ | ⟨c,xs⟩
  · simp at length_eq
  rcases xs with _ | ⟨d,xs⟩
  · simp at length_eq
  cases xs with
  | nil => simp; ring
  | cons e xs => simp at length_eq

private theorem foldIsWordsValue (v : orca_whirlpool_math.math.u256_math.U256Muldiv) :
    v.items.val.foldr (fun (w : Aeneas.Std.U64) (acc : Nat) => w.val + 2 ^ 64 * acc) 0 =
      OrcaPrep.wordsValue v :=
  fourLimbFold _ v.items.property


theorem orca_whirlpool_math.math.u256_math.U256Muldiv.div_ok_spec
    (n d q r : orca_whirlpool_math.math.u256_math.U256Muldiv) (return_remainder : Bool)
    (h : orca_whirlpool_math.math.u256_math.U256Muldiv.div n d return_remainder =
      Aeneas.Std.Result.ok (q, r)) :
    let v : orca_whirlpool_math.math.u256_math.U256Muldiv → Nat :=
      fun x => x.items.val.foldr (fun (w : Aeneas.Std.U64) (acc : Nat) => w.val + 2 ^ 64 * acc) 0
    v q = v n / v d ∧ v r = (if return_remainder then v n % v d else 0) := by
  dsimp only
  simp only [foldIsWordsValue]
  exact OrcaPrep.publicDivisionExact n d return_remainder q r h
