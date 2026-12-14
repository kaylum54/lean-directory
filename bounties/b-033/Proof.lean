import OrcaWhirlpoolMath

-- solanaqubits: division, swap traces, token rounding, input prices and settlement.
-- Price interval arithmetic adapted from rohanarun (Lean Directory PR 72,
-- 5c9e02cf02fcda28895c267faf4311252838392d). Control-flow decomposition
-- adapted from mahofmahof (PR 81, 5d8a1f149d93e1788b4312a3455653698bb7bfaa).
section
open Aeneas Aeneas.Std orca_whirlpool_math
open orca_whirlpool_math.math.u256_math

section

namespace OrcaPrep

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


private theorem bindSuccess {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := bind_ok x f

theorem successfulResult {α : Type} {m : Result α} {p : α → Prop}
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


namespace OrcaPrep.Multiword

abbrev B : Nat := 2^64
abbrev Range := core.ops.range.Range Usize

private theorem multiwordReturns {α : Type} {m : Result α} {p : α → Prop}
    (h : WP.spec m p) : ∃ v, m = .ok v ∧ p v :=
  OrcaPrep.successfulResult h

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

private theorem addInWindow (i len : Usize) (d v : U256Muldiv) (t : U128) (space : i.val+len.val ≤ 4) :
    ∃ u k, div_loop_loop2 ⟨0#usize,len⟩ i v d 0#u128 t = .ok (u,k) ∧
      frame v u i.val (i.val+len.val) ∧
      windowValue u i.val len.val + B^len.val*k.val = windowValue v i.val len.val + prefixValue d len.val := by
  obtain ⟨u,k,run,_,fr,eq⟩ := addBackExact i len d v t space
  exact ⟨u,k,run,fr,isolateSub u v _ _ _ _ space (fun p h => (fr p h).symm) eq⟩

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
    (h : WP.spec m p) : ∃ v, m = .ok v ∧ p v :=
  OrcaPrep.successfulResult h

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


theorem normalizedDigit (d : U256Muldiv) (len : Usize) (len2 : 2 ≤ len.val)
    (ds : wordsValue d < B^len.val) (norm : B ≤ 2*d.items.val[len.val-1]!.val) :
    DigitContract d len := by
  intro j v q c q' v' c' room bound aligned out
  obtain ⟨i,z,u,k,read,_,sub,_⟩ := actualWindow j len d v c room len2 ds norm bound
  by_cases b : (headWord v c i.val).val < k.val
  · exact digitBorrowExact j len i d v u q q' v' c c' z k room len2 ds norm bound aligned read sub b out
  · exact digitKeepExact j len i d v u q q' v' c c' z k room len2 ds norm bound aligned read sub b out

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

namespace OrcaPrep.Shifts
open Multiword

theorem success {α : Type} {m : Result α} {p : α → Prop} (spec : WP.spec m p) :
    ∃ x, m = .ok x ∧ p x :=
  OrcaPrep.successfulResult spec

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

open Multiword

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


namespace OrcaPrep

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

theorem publicDivisionExact (n d : U256Muldiv) (flag : Bool) (q r : U256Muldiv)
    (returned : n.div d flag = .ok (q,r)) :
    wordsValue q = wordsValue n / wordsValue d ∧
      wordsValue r = (if flag then wordsValue n % wordsValue d else 0) :=
  publicIffNormalized.mpr normalizedPublic n d flag q r returned

end OrcaPrep

end

section
namespace OrcaSwap

private theorem returns {α : Type} {m : Result α} {p : α → Prop} (spec : WP.spec m p) :
    ∃ x, m = .ok x ∧ p x :=
  OrcaPrep.successfulResult spec

private theorem product {x y z : U128} (h : U128.checked_mul x y = some z) :
    z.val = x.val * y.val := by
  have hm := U128.checked_mul_bv_spec x y
  simp only [h] at hm
  exact hm.2.1

def rounded (n d : Nat) (up : Bool) : Nat :=
  n / d + if up && decide (0 < n % d) then 1 else 0

theorem mulDivRounded (x y d : U128) (up : Bool) (z : U128)
    (h : math.bit_math.checked_mul_div_round_up_if x y d up = .ok (.Ok z)) :
    d.val ≠ 0 ∧ z.val = rounded (x.val * y.val) d.val up := by
  unfold math.bit_math.checked_mul_div_round_up_if at h
  by_cases hz : d = 0#u128
  · simp [hz] at h
  have hd : d.val ≠ 0 := fun eq => hz (UScalar.eq_of_val_eq eq)
  refine ⟨hd, ?_⟩
  cases he : U128.checked_mul x y with
  | none =>
    simp [hz, he, lift, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | some p =>
    have hp := product he
    obtain ⟨q,hq,qv⟩ := UScalar.div_spec p hd
    obtain ⟨r,hr,rv⟩ := returns (UScalar.rem_spec p hd)
    simp only [hz, ↓reduceIte, lift, he, bind_ok, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, hq] at h
    cases up with
    | false =>
      simpa [rounded, ← hp, ← qv] using congrArg UScalar.val (show z = q by simpa using h.symm)
    | true =>
      by_cases pos : 0 < r.val
      · have pos' : 0 < p.val % d.val := by exact rv ▸ (show 0 < r.val from pos)
        have qlt : q.val < 2^128 - 1 := by
          have rpos : 0 < r.val := pos
          have hrem := Nat.mod_add_div p.val d.val
          have hpbound := p.bv.isLt
          change p.val < 2^128 at hpbound
          have hle : p.val / d.val ≤ d.val * (p.val / d.val) :=
            Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hd)
          omega
        obtain ⟨a,ha,av,_⟩ := returns (UScalar.add_bv_spec (x := q) (y := 1#u128)
          (by rw [show UScalar.max .U128 = 2^128-1 by simp [U128.max, U128.numBits]]; change q.val + 1 ≤ 2^128-1; omega))
        simp [hr, pos, ha] at h
        subst z
        simp [rounded, ← hp, pos', ← qv, av]
      · simp [hr, pos] at h
        subst z
        have heq : p.val % d.val = 0 := by omega
        simp [rounded, ← hp, heq, qv]

theorem sortedPrices (x y : U128) :
    ∃ lo hi : U128, math.token_math.increasing_price_order x y = .ok (lo,hi) ∧
      lo.val = min x.val y.val ∧ hi.val = max x.val y.val := by
  unfold math.token_math.increasing_price_order
  split
  · rename_i hg
    change y.val < x.val at hg
    exact ⟨_,_,rfl,(min_eq_right (by change y.val ≤ x.val; omega)).symm,
      (max_eq_left (by change y.val ≤ x.val; omega)).symm⟩
  · rename_i hg
    change ¬ y.val < x.val at hg
    exact ⟨_,_,rfl,(min_eq_left (by change x.val ≤ y.val; omega)).symm,
      (max_eq_right (by change x.val ≤ y.val; omega)).symm⟩

theorem tokenBRounded (x y l : U128) (up : Bool) (z : U64)
    (h : math.token_math.try_get_amount_delta_b x y l up = .ok (.Ok (.Valid z))) :
    z.val = rounded (l.val * (max x.val y.val - min x.val y.val)) (2^64) up := by
  obtain ⟨lo,hi,hs,hl,hh⟩ := sortedPrices x y
  have ord : lo.val ≤ hi.val := by rw [hl,hh]; omega
  obtain ⟨d,hd,dv,_⟩ := returns (UScalar.sub_spec (x := hi) (y := lo) ord)
  rw [← hh, ← hl, ← dv]
  unfold math.token_math.try_get_amount_delta_b at h
  rw [hs,bind_ok] at h
  change Std.bind (hi - lo) _ = _ at h
  rw [hd,bind_ok] at h
  by_cases lz : l = 0#u128
  · subst l
    simp at h
    subst z
    simp [rounded]
  by_cases dz : d = 0#u128
  · subst d
    simp [lz] at h
    subst z
    simp [rounded]
  simp only [lz,dz,↓reduceIte,lift,bind_ok] at h
  cases he : U128.checked_mul l d with
  | none => simp [he] at h
  | some p =>
    rw [← product he]
    let top : U128 := ⟨p.bv.ushiftRight 64⟩
    have shift : (p >>> math.bit_math.Q64_RESOLUTION : Result U128) = .ok top := by
      unfold math.bit_math.Q64_RESOLUTION
      change UScalar.shiftRight p 64 = _
      simp only [UScalar.shiftRight, show 64 < UScalarTy.U128.numBits by decide, ↓reduceIte, top]
    let q := UScalar.cast .U64 top
    have qv : q.val = p.val / 2^64 := by
      change ((p.bv.ushiftRight 64).setWidth 64).toNat = _
      rw [BitVec.toNat_setWidth]
      change (p.val >>> 64) % 2^64 = _
      rw [Nat.shiftRight_eq_div_pow]
      apply Nat.mod_eq_of_lt
      have hlt := p.bv.isLt
      change p.val < 2^128 at hlt
      omega
    have mask : (p &&& math.bit_math.Q64_MASK).val = p.val % 2^64 := by
      change (p.bv &&& math.bit_math.Q64_MASK.bv).toNat = _
      rw [BitVec.toNat_and]
      unfold math.bit_math.Q64_MASK
      exact Nat.and_two_pow_sub_one_eq_mod p.val 64
    simp only [he,shift,bind_ok] at h
    simp only [← show q = UScalar.cast .U64 top from rfl] at h
    cases up <;> simp [mask] at h ⊢
    · subst z
      simpa [rounded] using qv
    · split at h
      · split at h
        · simp at h
        · rename_i notMax
          have qlt : q.val < 2^64-1 := by
            have bound := q.bv.isLt
            have ne : q.val ≠ (core.num.U64.MAX).val := fun e => notMax (UScalar.eq_of_val_eq e)
            change q.val ≠ 18446744073709551615 at ne
            change q.val < 2^64 at bound
            omega
          obtain ⟨a,ha,av,_⟩ := returns (UScalar.add_bv_spec (x := q) (y := 1#u64)
            (by rw [show UScalar.max .U64 = 2^64-1 by simp [U64.max,U64.numBits]]
                change q.val + 1 ≤ 2^64-1; omega))
          simp [ha] at h
          subst z
          simp_all [rounded]
      · simp_all [rounded]

theorem roundedBounds (n d : Nat) (hd : 0 < d) :
    rounded n d false * d ≤ n ∧ n ≤ rounded n d true * d := by
  have eq := Nat.mod_add_div n d
  have remLt := Nat.mod_lt n hd
  simp only [rounded, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
    Nat.add_zero, decide_eq_true_eq]
  rw [Nat.mul_comm (n / d)]
  constructor
  · omega
  · split <;> simp only [Nat.add_mul, Nat.one_mul, Nat.add_zero, Nat.mul_comm (n / d)] <;> omega

theorem tokenBBounds (x y l : U128) (up : Bool) (z : U64)
    (h : math.token_math.get_amount_delta_b x y l up = .ok (.Ok z)) :
    let n := l.val * (max x.val y.val - min x.val y.val)
    if up then n ≤ z.val * 2^64 else z.val * 2^64 ≤ n := by
  unfold math.token_math.get_amount_delta_b at h
  generalize eq : math.token_math.try_get_amount_delta_b x y l up = m at h
  cases em : m.match with
  | div => simp [Result.match.isDiv.mp em] at h
  | vis eff k => simp [Result.match.isVis.mp em] at h
  | ok r =>
    have er := Result.match.isOk.mp em
    rw [er,bind_ok] at h
    cases r with
    | Err e => simp at h
    | Ok delta =>
      cases delta with
      | ExceedsMax e => simp at h
      | Valid w =>
        simp at h
        subst z
        have hw := tokenBRounded x y l up w (eq.trans er)
        have hb := roundedBounds (l.val * (max x.val y.val - min x.val y.val)) (2^64) (by decide)
        cases up <;> simp_all only [Bool.false_eq_true, ↓reduceIte]

theorem feeRounded (a : U64) (rate : U16) (den q : U128) (fee : U64)
    (sub : (math.token_math.FEE_RATE_MUL_VALUE - UScalar.cast .U128 rate : Result U128) = .ok den)
    (mul : math.bit_math.checked_mul_div_round_up (UScalar.cast .U128 a)
      (UScalar.cast .U128 rate) den = .ok (.Ok q))
    (cast : U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from q = .ok (.Ok fee)) :
    fee.val = rounded (a.val * rate.val) (1000000 - rate.val) true ∧
    a.val * rate.val ≤ fee.val * (1000000 - rate.val) := by
  have widen64 : (UScalar.cast .U128 a).val = a.val := by scalar_tac
  have widen16 : (UScalar.cast .U128 rate).val = rate.val := by scalar_tac
  have million : math.token_math.FEE_RATE_MUL_VALUE.val = 1000000 := by
    unfold math.token_math.FEE_RATE_MUL_VALUE
    rfl
  have rb := rate.bv.isLt
  change rate.val < 2^16 at rb
  obtain ⟨d,ed,vd,_⟩ := returns (UScalar.sub_spec (x := math.token_math.FEE_RATE_MUL_VALUE)
    (y := UScalar.cast .U128 rate) (by rw [million,widen16]; omega))
  rw [sub] at ed
  have ed' : den = d := by simpa using ed
  subst d
  have hm := (mulDivRounded _ _ _ true _ mul).2
  rw [widen64,widen16,vd,million,widen16] at hm
  unfold U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from core.num.tryFromUScalar at cast
  split at cast
  · rename_i fits
    simp at cast
    subst fee
    have cv : (UScalar.cast .U64 q).val = q.val := by
      change (q.bv.setWidth 64).toNat = _
      rw [BitVec.toNat_setWidth]
      apply Nat.mod_eq_of_lt
      rw [show UScalar.max .U64 = 2^64-1 by simp [U64.max,U64.numBits]] at fits
      change q.val < 2^64; omega
    rw [cv, hm]
    exact ⟨rfl,(roundedBounds _ _ (by omega)).2⟩
  · simp at cast
end OrcaSwap

end

section
open Aeneas Aeneas.Std orca_whirlpool_math OrcaPrep

namespace OrcaSwap

theorem narrow256 {w : U256Muldiv} {x : U128}
    (h : w.try_into_u128 = .ok (.Ok x)) : x.val = wordsValue w := by
  by_cases small : wordsValue w < 2^128
  · obtain ⟨v,hv,vv⟩ := toU128Exact w small
    rw [h] at hv
    simp at hv
    exact hv ▸ vv
  · have big : width256 (wordsValue w) > 2#usize := by
      unfold width256
      split_ifs <;> first | decide | omega
    unfold U256Muldiv.try_into_u128 at h
    simp only [numWordsValue,bind_ok,ite_eq_left big] at h
    simp at h

theorem tokenADivision (n d q r : U256Muldiv) (up : Bool)
    (h : n.div d up = .ok (q,r)) :
    wordsValue q + (if up && decide (0 < wordsValue r) then 1 else 0) =
      rounded (wordsValue n) (wordsValue d) up := by
  obtain ⟨hq,hr⟩ := publicDivisionExact n d up q r h
  cases up <;> simp [hq,hr,rounded]

private abbrev base : Nat := 2^64

private theorem high (x : U128) :
    ∃ w : U128, U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 x = .ok w ∧ w.val = x.val / base := by
  refine ⟨⟨x.bv.ushiftRight 64⟩,?_,?_⟩
  · unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 U64_RESOLUTION
    change UScalar.shiftRight x 64 = _
    simp [UScalar.shiftRight]
  · change (x.val >>> 64) = _
    rw [Nat.shiftRight_eq_div_pow]

private theorem low (x : U128) :
    ∃ w : U128, U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 x = .ok w ∧ w.val = x.val % base := by
  refine ⟨x &&& 18446744073709551615#u128,?_,?_⟩
  · unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 U64_MAX
    rw [bind_ok]
    rfl
  · change (x.bv &&& _).toNat = _
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod x.val 64

private theorem pack2 (hi lo : U128) (p : U256Muldiv) (h : U256Muldiv.new hi lo = .ok p) :
    wordsValue p = hi.val * 2^128 + lo.val := by
  have highWord (x : U128) : U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi x =
      .ok (UScalar.cast .U64 (⟨x.bv.ushiftRight 64⟩ : U128)) := by
    unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi U64_RESOLUTION
    change Std.bind (UScalar.shiftRight x 64) _ = _
    simp only [UScalar.shiftRight, show 64 < UScalarTy.U128.numBits by decide, ↓reduceIte, bind_ok]
  unfold U256Muldiv.new at h
  simp [lowWord, highWord] at h
  subst p
  simp only [wordsValue,Aeneas.Std.Array.make_val]
  simp
  change (((hi.val >>> 64) % base * base + hi.val % base) * base +
    (lo.val >>> 64) % base) * base + lo.val % base = _
  have hb := hi.bv.isLt
  have lb := lo.bv.isLt
  change hi.val < 2^128 at hb
  change lo.val < 2^128 at lb
  simp only [Nat.shiftRight_eq_div_pow,base]
  omega

private theorem uintMul {x y z : U128} (h : (x*y : Result U128) = .ok z) :
    z.val = x.val*y.val := by
  change UScalar.mul x y = .ok z at h
  have hm := UScalar.mul_equiv x y
  rw [h] at hm
  simp at hm
  exact hm.2.1

private theorem uintAdd {x y z : U128} (h : (x+y : Result U128) = .ok z) :
    z.val = x.val+y.val := by
  have hm := UScalar.add_equiv x y
  rw [h] at hm
  simp at hm
  exact hm.2.1

theorem peel {α β : Type} {m : Result α} {k : α → Result β} {v : β}
    (h : Std.bind m k = .ok v) : ∃ x, m = .ok x ∧ k x = .ok v := by
  cases e : m.match with
  | ok x =>
    have hm := Result.match.isOk.mp e
    exact ⟨x,hm,by simpa [hm] using h⟩
  | div => simp [Result.match.isDiv.mp e] at h
  | vis eff k => simp [Result.match.isVis.mp e] at h

private theorem limbProduct (x y c a b t : Nat)
    (hc : c = (x%base)*(y%base)) (ha : a = (x%base)*(y/base))
    (hb : b = (x/base)*(y%base)) (ht : t = c/base + a%base + b%base) :
    ((x/base)*(y/base) + t/base + a/base + b/base)*2^128 +
      ((t%base)*base + c%base) = x*y := by
  have expand : x*y = ((x/base)*base + x%base)*((y/base)*base+y%base) := by
    rw [Nat.div_add_mod',Nat.div_add_mod']
  rw [expand]
  have ex : ((x/base)*base + x%base)*((y/base)*base+y%base) =
      ((x/base)*(y/base))*2^128 + (a+b)*base+c := by
    rw [hc,ha,hb]
    unfold base
    ring
  rw [ex]
  dsimp only [base] at *
  omega

theorem wideProduct (x y : U128) (p : U256Muldiv) (h : mul_u256 x y = .ok p) :
    wordsValue p = x.val*y.val := by
  unfold mul_u256 at h
  obtain ⟨xl, exl, vxl⟩ := low x
  obtain ⟨yl, eyl, vyl⟩ := low y
  obtain ⟨xh, exh, vxh⟩ := high x
  obtain ⟨yh, eyh, vyh⟩ := high y
  simp only [exl,eyl,exh,eyh,bind_ok] at h
  obtain ⟨c,hc,h⟩ := peel h
  obtain ⟨a,ha,h⟩ := peel h
  obtain ⟨b,hb,h⟩ := peel h
  obtain ⟨ch,ech,vch⟩ := high c
  obtain ⟨al,eal,val⟩ := low a
  obtain ⟨bl,ebl,vbl⟩ := low b
  simp only [ech,eal,ebl,bind_ok] at h
  obtain ⟨u,hu,h⟩ := peel h
  obtain ⟨t,ht,h⟩ := peel h
  simp only [lowWord,bind_ok] at h
  obtain ⟨lo,elo,vlo⟩ := hiLoValue (UScalar.cast .U64 t) (UScalar.cast .U64 c)
  rw [elo,bind_ok] at h
  obtain ⟨prod,hprod,h⟩ := peel h
  obtain ⟨th,eth,vth⟩ := high t
  obtain ⟨ah,eah,vah⟩ := high a
  obtain ⟨bh,ebh,vbh⟩ := high b
  simp only [eth,eah,ebh,bind_ok] at h
  obtain ⟨v,hv,h⟩ := peel h
  obtain ⟨w,hw,h⟩ := peel h
  obtain ⟨hi,hhi,h⟩ := peel h
  rw [pack2 _ _ _ h, uintAdd hhi, uintAdd hw, uintAdd hv, uintMul hprod,
    vxh,vyh,vth,vah,vbh,vlo]
  have lowCast (z : U128) : (UScalar.cast .U64 z).val = z.val % base :=
    BitVec.toNat_setWidth ..
  rw [lowCast,lowCast]
  apply limbProduct
  · rw [uintMul hc,vxl,vyl]
  · rw [uintMul ha,vxl,vyh]
  · rw [uintMul hb,vxh,vyl]
  · rw [uintAdd ht,uintAdd hu,vch,val,vbl]

end OrcaSwap

end

section

open Aeneas Aeneas.Std orca_whirlpool_math OrcaPrep
open OrcaPrep.Shifts OrcaPrep.Multiword.DigitIO

namespace OrcaSwap

private theorem shiftStep (v acc : U256Muldiv) (hi j : Usize)
    (hj : hi.val = j.val+1) (room : hi.val < 4) :
    U256Muldiv.shift_word_left_loop (downFrom hi) v acc =
      U256Muldiv.shift_word_left_loop (downFrom j) v (put acc hi v.items.val[j.val]!) := by
  have nx := predecessor hi j hj
  unfold rangeNext at nx
  have body : U256Muldiv.shift_word_left_loop.body v (downFrom hi) acc =
      .ok (.cont (downFrom j, put acc hi v.items.val[j.val]!)) := by
    unfold U256Muldiv.shift_word_left_loop.body
    rw [nx,bind_ok]
    change Std.bind (v.items.index_usize j) _ = _
    rw [limb v j (by omega),bind_ok,sumOk j 1#usize hi hj,bind_ok,store acc hi _ room,bind_ok]
    rfl
  unfold U256Muldiv.shift_word_left_loop
  rw [loop.eq_def]
  change Std.bind (U256Muldiv.shift_word_left_loop.body v (downFrom hi) acc) _ = _
  rw [body,bind_ok]

private theorem shiftDone (v acc : U256Muldiv) :
    U256Muldiv.shift_word_left_loop (downFrom 0#usize) v acc = .ok acc := by
  have nx := exhausted
  unfold rangeNext at nx
  have body : U256Muldiv.shift_word_left_loop.body v (downFrom 0#usize) acc = .ok (.done acc) := by
    unfold U256Muldiv.shift_word_left_loop.body
    rw [nx,bind_ok]
    rfl
  unfold U256Muldiv.shift_word_left_loop
  rw [loop.eq_def]
  change Std.bind (U256Muldiv.shift_word_left_loop.body v (downFrom 0#usize) acc) _ = _
  rw [body,bind_ok]

theorem checkedWordShift (v w : U256Muldiv) (h : v.checked_shift_word_left = .ok (some w)) :
    wordsValue w = wordsValue v * 2^64 := by
  have len : v.items.val.length = 4 := v.items.property
  have last : core.slice.Slice.last v.items.to_slice = .ok (some v.items.val[3]!) := by
    unfold core.slice.Slice.last
    simp only [Aeneas.Std.Array.to_slice, Slice.from_val]
    rw [List.getLast?_eq_getElem?,len]
    simp
  unfold U256Muldiv.checked_shift_word_left at h
  simp only [lift,bind_ok,last] at h
  split at h
  · simp at h
  · rename_i hz
    have zero : v.items.val[3]!.val = 0 := by change ¬ 0 < v.items.val[3]!.val at hz; omega
    have sub : (NUM_WORDS - 1#usize : Result Usize) = .ok 3#usize := by
      unfold NUM_WORDS
      exact diff _ _ _ (by decide) (by decide)
    unfold U256Muldiv.shift_word_left at h
    simp only [packExact,bind_ok,sub,core.iter.traits.iterator.Iterator.rev.trait_default,
      core.iter.traits.iterator.Iterator.rev.default] at h
    change Std.bind (U256Muldiv.shift_word_left_loop (downFrom 3#usize) v (packed 0#u128)) _ = _ at h
    rw [shiftStep _ _ 3#usize 2#usize (by simp) (by simp),
      shiftStep _ _ 2#usize 1#usize (by simp) (by simp),
      shiftStep _ _ 1#usize 0#usize (by simp) (by simp),shiftDone,bind_ok] at h
    simp at h
    subst w
    simp [wordsValue, put, packed]
    simpa using zero

private abbrev forward (i : Usize) : core.ops.range.Range Usize := ⟨i,4#usize⟩

private theorem nextIndex (i j : Usize) (room : i.val < 4) (inc : j.val = i.val+1) :
    fnext (forward i) = .ok (some i,forward j) := by
  obtain ⟨⟨opt,⟨start,last⟩⟩,run,eq,sv,ev⟩ := success
    (core.iter.range.IteratorRange.next_Usize_some_spec (forward i) room)
  change start.val = i.val+1 at sv
  have same := UScalar.eq_of_val_eq (sv.trans inc.symm)
  change last = 4#usize at ev
  subst start; subst opt; subst last
  exact run

private theorem endIndex : fnext (forward 4#usize) = .ok (none,forward 4#usize) := by
  have cmp : core.iter.range.StepUsize.partialOrdInst.lt 4#usize 4#usize = .ok false := by
    change Result.ok (decide ((4#usize).val < (4#usize).val)) = _; simp
  simp [fnext,core.iter.range.IteratorRange.next,forward,cmp]

private theorem zeroStep (v : U256Muldiv) (i j : Usize) (room : i.val < 4)
    (inc : j.val = i.val+1) :
    U256Muldiv.is_zero_loop (forward i) v = (if v.items.val[i.val]! != 0#u64 then
      .ok false else U256Muldiv.is_zero_loop (forward j) v) := by
  have nx := nextIndex i j room inc
  unfold fnext at nx
  unfold U256Muldiv.is_zero_loop
  rw [loop.eq_def]
  change Std.bind (U256Muldiv.is_zero_loop.body v (forward i)) _ = _
  unfold U256Muldiv.is_zero_loop.body
  rw [nx,bind_ok]
  change Std.bind (Std.bind (v.items.index_usize i) _) _ = _
  rw [limb v i room,bind_ok]
  split <;> simp [*]

theorem zeroTest (v : U256Muldiv) : v.is_zero = .ok (decide (wordsValue v = 0)) := by
  have endBody : U256Muldiv.is_zero_loop.body v (forward 4#usize) = .ok (.done true) := by
    unfold U256Muldiv.is_zero_loop.body
    have nx := endIndex
    unfold fnext at nx
    rw [nx,bind_ok]; rfl
  have stop : U256Muldiv.is_zero_loop (forward 4#usize) v = .ok true := by
    unfold U256Muldiv.is_zero_loop
    rw [loop.eq_def]
    rw [endBody,bind_ok]
  unfold U256Muldiv.is_zero NUM_WORDS
  change U256Muldiv.is_zero_loop (forward 0#usize) v = _
  rw [zeroStep _ 0#usize 1#usize (by simp) (by simp), zeroStep _ 1#usize 2#usize (by simp) (by simp),
    zeroStep _ 2#usize 3#usize (by simp) (by simp),zeroStep _ 3#usize 4#usize (by simp) (by simp),stop]
  have nz (w : U64) : (w != 0#u64) = true ↔ w.val ≠ 0 := by
    rw [bne_iff_ne]
    exact not_congr ⟨fun e => e ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
  simp only [nz,wordsValue]
  split_ifs <;> simp_all

private theorem addStep (v w acc : U256Muldiv) (c : U128) (i j : Usize)
    (room : i.val < 4) (inc : j.val = i.val + 1) (small : c.val ≤ 1) :
    ∃ (digit : U64) (carry : U128),
      U256Muldiv.add_loop (forward i) v w acc c =
        U256Muldiv.add_loop (forward j) v w (put acc i digit) carry ∧
      digit.val + 2^64 * carry.val = v.items.val[i.val]!.val + w.items.val[i.val]!.val + c.val ∧
      carry.val ≤ 1 := by
  let x := v.items.val[i.val]!
  let y := w.items.val[i.val]!
  have xb := x.bv.isLt
  have yb := y.bv.isLt
  change x.val < 2^64 at xb
  change y.val < 2^64 at yb
  have ub : UScalar.max .U128 = 2^128-1 := by simp [U128.max,U128.numBits]
  obtain ⟨s,add,sv⟩ := success (UScalar.add_spec (x := UScalar.cast .U128 x)
    (y := UScalar.cast .U128 y) (by rw [castWide,castWide,ub]; omega))
  rw [castWide,castWide] at sv
  obtain ⟨t,addc,tv⟩ := success (UScalar.add_spec (x := s) (y := c) (by rw [ub]; omega))
  let carry : U128 := ⟨t.bv.ushiftRight 64⟩
  have high : U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 t = .ok carry := by
    unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 U64_RESOLUTION
    change UScalar.shiftRight t 64 = _
    simp [UScalar.shiftRight,carry]
  have cv : carry.val = t.val / 2^64 := Nat.shiftRight_eq_div_pow ..
  let digit := UScalar.cast .U64 t
  have dv : digit.val = t.val % 2^64 := BitVec.toNat_setWidth ..
  refine ⟨digit,carry,?_,?_,by omega⟩
  · have nx := nextIndex i j room inc
    unfold fnext at nx
    have body : U256Muldiv.add_loop.body v w (forward i) acc c =
        .ok (.cont (forward j,put acc i digit,carry)) := by
      unfold U256Muldiv.add_loop.body
      rw [nx,bind_ok]
      change Std.bind (v.get_word_u128 i) _ = _
      simp only [read128 _ _ room,bind_ok,← show x = v.items.val[i.val]! from rfl,
        ← show y = w.items.val[i.val]! from rfl,add,addc,lowWord,high,putWord _ i _ room]
      rfl
    unfold U256Muldiv.add_loop
    rw [loop.eq_def]
    change Std.bind (U256Muldiv.add_loop.body v w (forward i) acc c) _ = _
    rw [body,bind_ok]
  · rw [dv,cv,Nat.mod_add_div,tv,sv]

private theorem addDone (v w acc : U256Muldiv) (c : U128) :
    U256Muldiv.add_loop (forward 4#usize) v w acc c = .ok acc := by
  have nx := endIndex
  unfold fnext at nx
  have body : U256Muldiv.add_loop.body v w (forward 4#usize) acc c = .ok (.done acc) := by
    unfold U256Muldiv.add_loop.body
    rw [nx,bind_ok]; rfl
  unfold U256Muldiv.add_loop
  rw [loop.eq_def]
  change Std.bind (U256Muldiv.add_loop.body v w (forward 4#usize) acc c) _ = _
  rw [body,bind_ok]

theorem addFourWords (v w z : U256Muldiv) (h : v.add w = .ok z) :
    wordsValue z = (wordsValue v + wordsValue w) % 2^256 := by
  unfold U256Muldiv.add NUM_WORDS at h
  rw [packExact, bind_ok] at h
  change U256Muldiv.add_loop (forward 0#usize) v w (packed 0#u128) 0#u128 = _ at h
  obtain ⟨d0,c0,e0,v0,h0⟩ := addStep v w _ _ 0#usize 1#usize (by simp) (by simp) (by decide : (0#u128).val ≤ 1)
  rw [e0] at h
  obtain ⟨d1,c1,e1,v1,h1⟩ := addStep v w _ _ 1#usize 2#usize (by simp) (by simp) h0
  rw [e1] at h
  obtain ⟨d2,c2,e2,v2,h2⟩ := addStep v w _ _ 2#usize 3#usize (by simp) (by simp) h1
  rw [e2] at h
  obtain ⟨d3,c3,e3,v3,_⟩ := addStep v w _ _ 3#usize 4#usize (by simp) (by simp) h2
  rw [e3,addDone] at h
  simp at h
  subst z
  unfold wordsValue
  simp only [put, Aeneas.Std.Array.set_val_eq,packed,Aeneas.Std.Array.make_val]
  simp at v0 v1 v2 v3 ⊢
  have bound (t : U64) : t.val < 2^64 := t.bv.isLt
  have := bound d0
  have := bound d1
  have := bound d2
  have := bound d3
  omega

private theorem valueBound (x : U256Muldiv) : wordsValue x < 2^256 := by
  have bound (i : Nat) : x.items.val[i]!.val < 2^64 := x.items.val[i]!.bv.isLt
  have := bound 0
  have := bound 1
  have := bound 2
  have := bound 3
  unfold wordsValue
  omega

private theorem incrementFits (n d : Nat) (hn : n < 2^256) (hd : 0 < d) (hr : n % d ≠ 0) :
    n / d + 1 < 2^256 := by
  have eq := Nat.mod_add_div n d
  have le := Nat.le_mul_of_pos_left (n / d) hd
  omega

theorem packedWordShift (x : U128) (w : U256Muldiv) (h : (packed x).shift_word_left = .ok w) :
    wordsValue w = x.val * 2^64 := by
  rw [← packedValue x]
  apply checkedWordShift
  have last : core.slice.Slice.last (packed x).items.to_slice = .ok (some 0#u64) := rfl
  unfold U256Muldiv.checked_shift_word_left
  simp only [lift,bind_ok,last]
  change Std.bind (packed x).shift_word_left _ = _
  rw [h,bind_ok]

private theorem roundedIncrement (n d q r : U256Muldiv) (dp : 0 < wordsValue d)
    (div : n.div d true = .ok (q,r)) (nz : wordsValue r ≠ 0)
    (inc : U256Muldiv) (ei : q.add (packed 1#u128) = .ok inc)
    (v : U128) (ev : inc.try_into_u128 = .ok (.Ok v)) :
    v.val = wordsValue q + (if true && decide (0 < wordsValue r) then 1 else 0) := by
  rw [narrow256 ev,addFourWords _ _ _ ei,packedValue]
  have qr := publicDivisionExact n d true q r div
  have rem : wordsValue n % wordsValue d ≠ 0 := by simpa [qr.2] using nz
  have fits := incrementFits _ _ (valueBound n) dp rem
  simp [Nat.pos_of_ne_zero nz,qr.1]
  exact fits

theorem divRounded256 (n d : U256Muldiv) (up : Bool) (v : U128)
    (h : math.bit_math.div_round_up_if_u256 n d up = .ok (.Ok v)) :
    0 < wordsValue d ∧ v.val = rounded (wordsValue n) (wordsValue d) up := by
  unfold math.bit_math.div_round_up_if_u256 at h
  obtain ⟨⟨q,r⟩,div,eval⟩ := peel h
  simp only [uncurry_apply_pair] at eval
  have dp : 0 < wordsValue d := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [publicZeroDivisor _ _ _ hz] at div
    simp at div
  refine ⟨dp,?_⟩
  rw [← tokenADivision _ _ _ _ up div]
  cases up with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,bind_ok] at eval
    simpa using narrow256 (w := q) (x := v) eval
  | true =>
    by_cases zr : wordsValue r = 0
    · simp only [zeroTest,zr,↓reduceIte,decide_true,bind_ok] at eval
      simpa [zr] using narrow256 (w := q) (x := v) eval
    · simp only [zeroTest,zr,↓reduceIte,decide_false,Bool.false_eq_true,bind_ok,packExact] at eval
      obtain ⟨inc,ei,ev⟩ := peel eval
      exact roundedIncrement n d q r dp div zr inc ei v ev

theorem tokenARounded (x y l : U128) (up : Bool) (z : U64)
    (h : math.token_math.try_get_amount_delta_a x y l up = .ok (.Ok (.Valid z))) :
    0 < max x.val y.val * min x.val y.val ∧
      z.val = rounded (l.val * (max x.val y.val - min x.val y.val) * 2^64)
      (max x.val y.val * min x.val y.val) up := by
  obtain ⟨lo,hi,hs,hl,hh⟩ := sortedPrices x y
  have ord : lo.val ≤ hi.val := by rw [hl,hh]; omega
  obtain ⟨diff,ed,vd,_⟩ := success (UScalar.sub_spec (x := hi) (y := lo) ord)
  simp only [← hh, ← hl, ← vd]
  unfold math.token_math.try_get_amount_delta_a at h
  rw [hs,bind_ok] at h
  change Std.bind (hi-lo) _ = _ at h
  rw [ed,bind_ok] at h
  obtain ⟨product,ep,h⟩ := peel h
  obtain ⟨o,es,h⟩ := peel h
  cases o with
  | none =>
    simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | some n =>
    simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    obtain ⟨d,em,h⟩ := peel h
    obtain ⟨⟨q,r⟩,div,h⟩ := peel h
    have nv := checkedWordShift _ _ es
    rw [wideProduct _ _ _ ep] at nv
    have dv := wideProduct _ _ _ em
    have dp : 0 < wordsValue d := by
      apply Nat.pos_of_ne_zero
      intro hz
      rw [publicZeroDivisor _ _ _ hz] at div
      simp at div
    simp only [← nv,← dv]
    refine ⟨dp,?_⟩
    obtain ⟨res,eval,h⟩ := peel h
    cases res with
    | Err e => simp at h
    | Ok v =>
      simp only [lift,bind_ok] at h
      split at h
      · simp at h
      · rename_i fits
        simp at h
        subst z
        have cv : (UScalar.cast .U64 v).val = v.val := by
          change (v.bv.setWidth 64).toNat = _
          rw [BitVec.toNat_setWidth]
          apply Nat.mod_eq_of_lt
          change ¬18446744073709551615 < v.val at fits
          change v.val < 2^64
          omega
        rw [cv, ← tokenADivision _ _ _ _ up div]
        cases up with
        | false =>
          simpa only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,Nat.add_zero]
            using narrow256 (w := q) (x := v) eval
        | true =>
          simp only [↓reduceIte,zeroTest,bind_ok,decide_eq_true_eq] at eval
          split at eval
          · rename_i zero
            simpa [zero] using narrow256 (w := q) (x := v) eval
          · rename_i nonzero
            rw [packExact,bind_ok] at eval
            obtain ⟨inc,ei,ev⟩ := peel eval
            exact roundedIncrement n d q r dp div nonzero inc ei v ev

theorem tokenABounds (x y l : U128) (up : Bool) (z : U64)
    (h : math.token_math.get_amount_delta_a x y l up = .ok (.Ok z)) :
    let n := l.val * (max x.val y.val - min x.val y.val) * 2^64
    let d := max x.val y.val * min x.val y.val
    if up then n ≤ z.val * d else z.val * d ≤ n := by
  unfold math.token_math.get_amount_delta_a at h
  obtain ⟨r,er,h⟩ := peel h
  cases r with
  | Err e => simp at h
  | Ok delta =>
    cases delta with
    | ExceedsMax e => simp at h
    | Valid w =>
      simp at h
      subst z
      obtain ⟨hd,hw⟩ := tokenARounded x y l up w er
      have hb := roundedBounds (l.val * (max x.val y.val - min x.val y.val) * 2^64)
        (max x.val y.val * min x.val y.val) hd
      cases up <;> simp_all only [Bool.false_eq_true, ↓reduceIte]

end OrcaSwap

end

section
namespace OrcaSwap

private theorem next {α β : Type _} {m : Result α} {k : α → Result β} {v : β}
    (h : Std.bind m k = .ok v) : ∃ x, m = .ok x ∧ k x = .ok v := by
  cases e : m.match with
  | ok x =>
    have hm := Result.match.isOk.mp e
    exact ⟨x,hm,by simpa [hm] using h⟩
  | div => simp [Result.match.isDiv.mp e] at h
  | vis eff k => simp [Result.match.isVis.mp e] at h

private theorem subtractionBudget {amount input fee : U64}
    (h : (amount - input : Result U64) = .ok fee) : input.val + fee.val = amount.val := by
  have hs := UScalar.sub_equiv amount input
  rw [h] at hs
  simp at hs
  obtain ⟨hle, hv, _⟩ := hs
  omega

private theorem fromCached (p t l : U128) (ei dir : Bool) (a : math.token_math.AmountDeltaU64) (w : U64)
    (h : math.swap_math.try_get_amount_fixed_delta p t l ei dir = .ok (.Ok a))
    (hv : a.value = .ok w) :
    math.swap_math.get_amount_fixed_delta p t l ei dir = .ok (.Ok w) := by
  cases a with
  | ExceedsMax e => simp [math.token_math.AmountDeltaU64.value] at hv
  | Valid v =>
    have eq : v = w := by simpa [math.token_math.AmountDeltaU64.value] using hv
    subst w
    unfold math.swap_math.try_get_amount_fixed_delta at h
    unfold math.swap_math.get_amount_fixed_delta
    split <;> rename_i dirEq
    · simp only [dirEq,↓reduceIte] at h
      simp [math.token_math.get_amount_delta_a,h]
    · simp only [dirEq,↓reduceIte] at h
      simp [math.token_math.get_amount_delta_b,h]

def ReturnedLegs (amount : U64) (p l : U128) (ei dir : Bool) (s : math.swap_math.SwapStepComputation) : Prop :=
  ∃ f u : U64,
    math.swap_math.get_amount_fixed_delta p s.next_price l ei dir = .ok (.Ok f) ∧
    math.swap_math.get_amount_unfixed_delta p s.next_price l ei dir = .ok (.Ok u) ∧
    s.amount_in = (if ei then f else u) ∧ s.amount_out.val = if ei then u.val else min f.val amount.val

def priceLimit (amount : U64) (rate : U16) (ei : Bool) : Nat :=
  if ei then amount.val * (1000000 - rate.val) / 1000000 else amount.val

private theorem checkedLimit (a : U64) (r : U16) (d q : U128) (lim : U64)
    (sub : (math.token_math.FEE_RATE_MUL_VALUE - UScalar.cast .U128 r : Result U128) = .ok d)
    (mul : math.bit_math.checked_mul_div (UScalar.cast .U128 a) d
      math.token_math.FEE_RATE_MUL_VALUE = .ok (.Ok q))
    (narrow : U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from q = .ok (.Ok lim)) :
    lim.val = priceLimit a r true := by
  have million : math.token_math.FEE_RATE_MUL_VALUE.val = 1000000 := by unfold math.token_math.FEE_RATE_MUL_VALUE; rfl
  have wa : (UScalar.cast .U128 a).val = a.val := by scalar_tac
  have hs := UScalar.sub_equiv math.token_math.FEE_RATE_MUL_VALUE (UScalar.cast .U128 r)
  rw [sub] at hs
  simp at hs
  rw [million] at hs
  have hd : d.val = 1000000-r.val := by omega
  have hm := (mulDivRounded _ _ _ false _ mul).2
  rw [wa, hd, million] at hm
  unfold U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from core.num.tryFromUScalar at narrow
  split at narrow
  · rename_i fits
    simp at narrow
    subst lim
    have same : (UScalar.cast .U64 q).val = q.val := by
      change (q.bv.setWidth 64).toNat = _
      rw [BitVec.toNat_setWidth]
      apply Nat.mod_eq_of_lt
      rw [show UScalar.max .U64 = 2^64-1 by simp [U64.max,U64.numBits]] at fits
      change q.val < 2^64; omega
    simpa only [same, priceLimit, rounded, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, Nat.add_zero] using hm
  · simp at narrow

def PriceChoice (a : U64) (rate : U16) (l p t : U128) (ei dir : Bool) (result : U128) : Prop :=
  ∃ (lim : U64) (val : math.token_math.AmountDeltaU64),
    lim.val = priceLimit a rate ei ∧
    math.swap_math.try_get_amount_fixed_delta p t l ei dir = .ok (.Ok val) ∧
    ((val.lte lim = .ok true ∧ result = t) ∨
      (val.lte lim = .ok false ∧
        math.token_math.get_next_sqrt_price p l lim ei dir = .ok (.Ok result)))

open math.token_math math.swap_math Aeneas.Std.Result
private abbrev StepResult := Result (core.result.Result SwapStepComputation errors.ErrorCode)
private abbrev sameError := core.convert.FromSame errors.ErrorCode
private abbrev intError := errors.ErrorCode.Insts.CoreConvertFromTryFromIntError
private abbrev tryU64 := U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from

private def andThenRust (m : Result (core.result.Result α ε)) (conv : core.convert.From errors.ErrorCode ε)
    (k : α → StepResult) : StepResult := do
  let r ← m
  let b ← core.result.Result.Insts.CoreOpsTry.branch r
  match b with
  | .Continue x => k x
  | .Break e =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual SwapStepComputation conv e

private theorem andThenInv {m : Result (core.result.Result α ε)} {conv k step}
    (h : andThenRust m conv k = ok (.Ok step)) :
    ∃ x, m = ok (.Ok x) ∧ k x = ok (.Ok step) := by
  unfold andThenRust at h
  obtain ⟨r_tr,hx,h⟩ := next h
  rcases r_tr with x | e_tr
  case Err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    obtain ⟨_,_,h⟩ := next h
    simp at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
  exact ⟨x,hx,h⟩

private def charge (rate : Std.U16) (p : Std.U128) (i o : Std.U64) : StepResult := do
  let a ← lift (UScalar.cast .U128 i)
  let f ← lift (UScalar.cast .U128 rate)
  let g ← lift (UScalar.cast .U128 rate)
  let d ← FEE_RATE_MUL_VALUE - g
  andThenRust (math.bit_math.checked_mul_div_round_up a f d) sameError fun v =>
    andThenRust (tryU64 v) intError fun fee => ok (.Ok ⟨i,o,p,fee⟩)

private def settle (rem : Std.U64) (rate : Std.U16) (p target : Std.U128)
    (input : Bool) (fixed unfixed : Std.U64) : StepResult := do
  let (i,o) ← if input then ok (fixed,unfixed) else ok (unfixed,fixed)
  let out ← if input then ok o else if o > rem then ok rem else ok o
  if input then
    if p = target then charge rate p i out
    else
      let fee ← rem - i
      ok (.Ok ⟨i,out,p,fee⟩)
  else charge rate p i out

private def atPrice (rem : Std.U64) (rate : Std.U16) (l cur target p : Std.U128)
    (input dir : Bool) (initial : AmountDeltaU64) : StepResult :=
  andThenRust (get_amount_unfixed_delta cur p l input dir) sameError fun unfixed => do
    let finish := fun fixed => settle rem rate p target input fixed unfixed
    let recalc := andThenRust (get_amount_fixed_delta cur p l input dir) sameError finish
    if p = target then
      let large ← initial.exceeds_max
      if large then recalc else
        let fixed ← initial.value
        finish fixed
    else recalc

private def choosePrice (rem : Std.U64) (rate : Std.U16) (l cur target : Std.U128)
    (input dir : Bool) (initial : AmountDeltaU64) (budget : Std.U64) : StepResult := do
  let reaches ← initial.lte budget
  let finish := fun p => atPrice rem rate l cur target p input dir initial
  if reaches then finish target
  else andThenRust (get_next_sqrt_price cur l budget input dir) sameError finish

private theorem bindCongr (m : Result α) {f g : α → Result β}
    (eq : ∀ x, f x = g x) : Aeneas.Std.bind m f = Aeneas.Std.bind m g :=
  congrArg (Aeneas.Std.bind m) (funext eq)

private theorem swapEq (rem : Std.U64) (rate : Std.U16) (l cur target : Std.U128)
    (input dir : Bool) :
    compute_swap rem rate l cur target input dir =
      andThenRust (try_get_amount_fixed_delta cur target l input dir) sameError (fun initial => do
        let choose := choosePrice rem rate l cur target input dir initial
        if input then
          let a ← lift (UScalar.cast .U128 rem)
          let f ← lift (UScalar.cast .U128 rate)
          let d ← FEE_RATE_MUL_VALUE - f
          andThenRust (math.bit_math.checked_mul_div a d FEE_RATE_MUL_VALUE) sameError (fun v =>
            andThenRust (tryU64 v) intError choose)
        else choose rem) := by
  cases input <;> simp only [compute_swap,andThenRust,choosePrice,atPrice,settle,charge,
    tryU64,sameError,intError,lift,bind_ok,uncurry,Bool.false_eq_true,↓reduceIte]
  all_goals
    repeat' first
      | apply bindCongr; intro v
      | split <;> try simp_all only [↓reduceIte]

private def Accounting (a : U64) (rate : U16) (target : U128) (input : Bool)
    (s : SwapStepComputation) : Prop :=
  let fee := rounded (s.amount_in.val * rate.val) (1000000-rate.val) true
  if input then (s.next_price = target ∧ s.fee_amount.val = fee) ∨
    (s.next_price ≠ target ∧ s.amount_in.val + s.fee_amount.val = a.val)
  else s.fee_amount.val = fee

private theorem chargeTrace {rate p i o s} (h : charge rate p i o = ok (.Ok s)) :
    s.amount_in = i ∧ s.amount_out = o ∧ s.next_price = p ∧
    s.fee_amount.val = rounded (i.val * rate.val) (1000000-rate.val) true := by
  simp only [charge,lift,bind_ok] at h
  obtain ⟨d,hd,h⟩ := next h
  obtain ⟨v,hv,h⟩ := andThenInv h
  obtain ⟨fee,hf,h⟩ := andThenInv h
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective h)
  exact ⟨rfl,rfl,rfl,(feeRounded _ _ _ _ _ hd hv hf).1⟩

private theorem settleTrace {a rate p t ei f u s} (h : settle a rate p t ei f u = ok (.Ok s)) :
    s.next_price = p ∧ s.amount_in = (if ei then f else u) ∧
    s.amount_out.val = (if ei then u.val else min f.val a.val) ∧ Accounting a rate t ei s := by
  cases ei with
  | false =>
    by_cases exceeds : f > a <;> simp only [settle, Bool.false_eq_true, ↓reduceIte,
      bind_ok, uncurry, exceeds] at h
    · change a.val < f.val at exceeds
      obtain ⟨hi,ho,hp,hf⟩ := chargeTrace h
      exact ⟨hp,hi,(congrArg UScalar.val ho).trans (min_eq_right (Nat.le_of_lt exceeds)).symm,by simpa [Accounting,hi] using hf⟩
    · change ¬ a.val < f.val at exceeds
      obtain ⟨hi,ho,hp,hf⟩ := chargeTrace h
      exact ⟨hp,hi,(congrArg UScalar.val ho).trans (min_eq_left (Nat.le_of_not_gt exceeds)).symm,by simpa [Accounting,hi] using hf⟩
  | true =>
    simp only [settle, ↓reduceIte, bind_ok, uncurry] at h
    split at h
    · rename_i eq
      obtain ⟨hi,ho,hp,hf⟩ := chargeTrace h
      exact ⟨hp,hi,congrArg UScalar.val ho,Or.inl ⟨hp.trans eq,hi ▸ hf⟩⟩
    · rename_i ne
      obtain ⟨fee,sub,h⟩ := next h
      obtain rfl := core.result.Result.Ok.inj (Result.ok_injective h)
      exact ⟨rfl,rfl,rfl,Or.inr ⟨ne,subtractionBudget sub⟩⟩

private def StepTrace (a : U64) (rate : U16) (l p t : U128) (ei dir : Bool)
    (s : SwapStepComputation) : Prop :=
  ReturnedLegs a p l ei dir s ∧ PriceChoice a rate l p t ei dir s.next_price ∧ Accounting a rate t ei s

private theorem finishTrace {a rate l p t v ei dir initial s}
    (init : try_get_amount_fixed_delta p t l ei dir = ok (.Ok initial))
    (price : PriceChoice a rate l p t ei dir v)
    (h : atPrice a rate l p t v ei dir initial = ok (.Ok s)) :
    StepTrace a rate l p t ei dir s := by
  unfold atPrice at h
  obtain ⟨u,hu,h⟩ := andThenInv h
  have finish (f : U64) (fixed : get_amount_fixed_delta p v l ei dir = ok (.Ok f))
      (hs : settle a rate v t ei f u = ok (.Ok s)) : StepTrace a rate l p t ei dir s := by
    obtain ⟨hp,hi,ho,hf⟩ := settleTrace hs
    exact ⟨⟨f,u,hp ▸ fixed,hp ▸ hu,hi,ho⟩,hp ▸ price,hf⟩
  dsimp only at h
  split at h
  · rename_i eq
    obtain ⟨large,_,h⟩ := next h
    cases large
    · obtain ⟨f,hf,h⟩ := next h
      subst v
      exact finish f (fromCached _ _ _ _ _ _ _ init hf) h
    · obtain ⟨f,hf,h⟩ := andThenInv h
      exact finish f hf h
  · obtain ⟨f,hf,h⟩ := andThenInv h
    exact finish f hf h

private theorem choiceTrace {a rate l p t ei dir initial lim s}
    (init : try_get_amount_fixed_delta p t l ei dir = ok (.Ok initial))
    (cap : lim.val = priceLimit a rate ei)
    (h : choosePrice a rate l p t ei dir initial lim = ok (.Ok s)) : StepTrace a rate l p t ei dir s := by
  unfold choosePrice at h
  obtain ⟨b,hb,h⟩ := next h
  cases b with
  | true => exact finishTrace init ⟨lim,initial,cap,init,Or.inl ⟨hb,rfl⟩⟩ h
  | false =>
    obtain ⟨v,hv,h⟩ := andThenInv h
    exact finishTrace init ⟨lim,initial,cap,init,Or.inr ⟨hb,hv⟩⟩ h

private theorem swapTrace (a : U64) (rate : U16) (l p t : U128) (ei dir : Bool)
    (s : SwapStepComputation) (h : compute_swap a rate l p t ei dir = ok (.Ok s)) :
    StepTrace a rate l p t ei dir s := by
  rw [swapEq] at h
  obtain ⟨initial,init,h⟩ := andThenInv h
  cases ei with
  | false => exact choiceTrace init rfl h
  | true =>
    simp only [↓reduceIte,lift,bind_ok] at h
    obtain ⟨d,sub,h⟩ := next h
    obtain ⟨v,mul,h⟩ := andThenInv h
    obtain ⟨lim,narrow,h⟩ := andThenInv h
    exact choiceTrace init (checkedLimit _ _ _ _ _ sub mul narrow) h

theorem returnedLegs (a : U64) (rate : U16) (l p t : U128) (ei dir : Bool)
    (s : SwapStepComputation) (h : compute_swap a rate l p t ei dir = ok (.Ok s)) :
    ReturnedLegs a p l ei dir s := (swapTrace _ _ _ _ _ _ _ _ h).1

theorem selectedPrice (a : U64) (rate : U16) (l p t : U128) (ei dir : Bool)
    (s : SwapStepComputation) (h : compute_swap a rate l p t ei dir = ok (.Ok s)) :
    PriceChoice a rate l p t ei dir s.next_price := (swapTrace _ _ _ _ _ _ _ _ h).2.1

theorem exactInputAccounting (a : U64) (rate : U16) (l p t : U128) (dir : Bool)
    (s : SwapStepComputation) (h : compute_swap a rate l p t true dir = ok (.Ok s)) :
    (s.next_price = t ∧ s.fee_amount.val = rounded (s.amount_in.val*rate.val) (1000000-rate.val) true) ∨
    (s.next_price ≠ t ∧ s.amount_in.val+s.fee_amount.val = a.val) := (swapTrace _ _ _ _ _ _ _ _ h).2.2

theorem exactOutputAccounting (a : U64) (rate : U16) (l p t : U128) (dir : Bool)
    (s : SwapStepComputation) (h : compute_swap a rate l p t false dir = ok (.Ok s)) :
    s.amount_out.val ≤ a.val ∧ s.fee_amount.val = rounded (s.amount_in.val*rate.val) (1000000-rate.val) true ∧
    s.amount_in.val*rate.val ≤ s.fee_amount.val*(1000000-rate.val) := by
  obtain ⟨⟨f,u,_,_,_,ho⟩,_,hf⟩ := swapTrace _ _ _ _ _ _ _ _ h
  change s.fee_amount.val = _ at hf
  have rateBound := rate.bv.isLt
  change rate.val < 2^16 at rateBound
  exact ⟨ho.trans_le (min_le_right ..),hf,hf ▸ (roundedBounds _ _ (by omega)).2⟩

theorem exactOutputCapAndFee (a : U64) (rate : U16) (l p t : U128) (dir : Bool)
    (s : SwapStepComputation) (h : compute_swap a rate l p t false dir = ok (.Ok s)) :
    s.amount_out.val ≤ a.val ∧ s.amount_in.val*rate.val ≤ s.fee_amount.val*(1000000-rate.val) := by
  have facts := exactOutputAccounting _ _ _ _ _ _ _ h
  exact ⟨facts.1,facts.2.2⟩

theorem cachedAmountLe {p t l : U128} {ei dir : Bool} {lim actual : U64}
    {val : math.token_math.AmountDeltaU64}
    (hf : math.swap_math.try_get_amount_fixed_delta p t l ei dir = .ok (.Ok val))
    (hc : val.lte lim = .ok true)
    (ha : math.swap_math.get_amount_fixed_delta p t l ei dir = .ok (.Ok actual)) :
    actual.val ≤ lim.val := by
  cases val with
  | ExceedsMax e => simp [math.token_math.AmountDeltaU64.lte] at hc
  | Valid v =>
    have e := fromCached p t l ei dir (.Valid v) v hf rfl
    rw [ha] at e
    have same : actual = v := by simpa using e
    simpa [same,math.token_math.AmountDeltaU64.lte] using hc

end OrcaSwap

end

section


namespace OrcaSwap

theorem ceilLeast (n d k : Nat) (hd : 0 < d) (hn : n ≤ k * d) :
    rounded n d true ≤ k := by
  have decomp := Nat.mod_add_div n d
  rw [Nat.mul_comm d] at decomp
  have qle : n / d ≤ k :=
    Nat.le_of_mul_le_mul_right (by omega) hd
  by_cases rem : 0 < n % d
  · have ne : n / d ≠ k := by
      intro eq
      rw [eq] at decomp
      omega
    simp [rounded, rem]
    omega
  · simpa [rounded, rem] using qle

private theorem accountingIff (i f a r d : Nat) (hd : 0 < d)
    (settled : f = rounded (i*r) d true ∨ i+f = a) :
    (i+f ≤ a ∧ i*r ≤ f*d) ↔ i*(d+r) ≤ a*d := by
  rw [Nat.mul_add]
  constructor
  · rintro ⟨hb,hf⟩
    have h := Nat.mul_le_mul_right d hb
    rw [Nat.add_mul] at h
    omega
  · intro h
    have ia : i ≤ a := Nat.le_of_mul_le_mul_right (by omega) hd
    have eq : i + (a-i) = a := by omega
    have bound := congrArg (· * d) eq
    rw [Nat.add_mul] at bound
    have rest : i*r ≤ (a-i)*d := by omega
    rcases settled with fee | spent
    · rw [fee]
      exact ⟨by have := ceilLeast _ _ _ hd rest; omega, (roundedBounds _ _ hd).2⟩
    · have fee : f = a-i := by omega
      exact ⟨by omega,fee ▸ rest⟩

theorem exactInputBudgetIff (amount : U64) (rate : U16) (liq price target : U128)
    (direction : Bool) (s : math.swap_math.SwapStepComputation)
    (h : math.swap_math.compute_swap amount rate liq price target true direction = .ok (.Ok s)) :
    (s.amount_in.val + s.fee_amount.val ≤ amount.val ∧
      s.amount_in.val * rate.val ≤ s.fee_amount.val * (1000000-rate.val)) ↔
    s.amount_in.val ≤ amount.val * (1000000-rate.val) / 1000000 := by
  have rb := rate.bv.isLt
  change rate.val < 2^16 at rb
  have pos : 0 < 1000000-rate.val := by omega
  have parts : (1000000-rate.val) + rate.val = 1000000 := by omega
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 1000000)]
  have splitFee := exactInputAccounting _ _ _ _ _ _ _ h
  have branch := splitFee.imp And.right And.right
  simpa only [parts] using (accountingIff _ _ _ _ _ pos branch)

end OrcaSwap

end

section


namespace OrcaSwap

private theorem boundAToB (x y l : U128) (i o clipped : U64)
    (hi : math.token_math.get_amount_delta_a x y l true = .ok (.Ok i))
    (ho : math.token_math.get_amount_delta_b x y l false = .ok (.Ok o)) (hc : clipped.val ≤ o.val) :
    l.val * (max x.val y.val - min x.val y.val) * 2^64 ≤ i.val * max x.val y.val * min x.val y.val ∧
    clipped.val * 2^64 ≤ l.val * (max x.val y.val - min x.val y.val) := by
  exact ⟨by simpa only [Nat.mul_assoc,↓reduceIte] using tokenABounds _ _ _ _ _ hi,
    (Nat.mul_le_mul_right _ hc).trans (tokenBBounds _ _ _ _ _ ho)⟩

private theorem boundBToA (x y l : U128) (i o clipped : U64)
    (hi : math.token_math.get_amount_delta_b x y l true = .ok (.Ok i))
    (ho : math.token_math.get_amount_delta_a x y l false = .ok (.Ok o)) (hc : clipped.val ≤ o.val) :
    l.val * (max x.val y.val - min x.val y.val) ≤ i.val * 2^64 ∧
    clipped.val * max x.val y.val * min x.val y.val ≤ l.val * (max x.val y.val - min x.val y.val) * 2^64 := by
  constructor
  · exact tokenBBounds _ _ _ _ _ hi
  · rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ hc).trans (tokenABounds _ _ _ _ _ ho)

theorem swapTokenBounds (amount : U64) (fee : U16) (l price target : U128)
    (exactIn aToB : Bool) (s : math.swap_math.SwapStepComputation)
    (h : math.swap_math.compute_swap amount fee l price target exactIn aToB = .ok (.Ok s)) :
    let lo := min price.val s.next_price.val
    let hi := max price.val s.next_price.val
    if aToB then
      l.val * (hi - lo) * 2^64 ≤ s.amount_in.val * hi * lo ∧
        s.amount_out.val * 2^64 ≤ l.val * (hi - lo)
    else
      l.val * (hi - lo) ≤ s.amount_in.val * 2^64 ∧
        s.amount_out.val * hi * lo ≤ l.val * (hi - lo) * 2^64 := by
  obtain ⟨f,u,ef,eu,hin,hout⟩ := returnedLegs _ _ _ _ _ _ _ _ h
  have outLe : s.amount_out.val ≤ (if exactIn then u else f).val := by
    cases exactIn <;> simp_all
  cases exactIn <;> cases aToB
  · rw [hin]; exact boundBToA _ _ _ u f _ eu ef outLe
  · rw [hin]; exact boundAToB _ _ _ u f _ eu ef outLe
  · rw [hin]; exact boundBToA _ _ _ f u _ ef eu outLe
  · rw [hin]; exact boundAToB _ _ _ f u _ ef eu outLe

def deltaQuote (x y liquidity : Nat) (tokenA up : Bool) : Nat :=
  let lo := min x y
  let hi := max x y
  let product := liquidity * (hi - lo)
  if tokenA then rounded (product * 2^64) (hi * lo) up else rounded product (2^64) up

private theorem quoteA (x y l : U128) (up : Bool) (z : U64)
    (h : math.token_math.get_amount_delta_a x y l up = .ok (.Ok z)) :
    z.val = deltaQuote x.val y.val l.val true up := by
  unfold math.token_math.get_amount_delta_a at h
  obtain ⟨r,er,h⟩ := peel h
  cases r with
  | Err e => simp at h
  | Ok a =>
    cases a with
    | ExceedsMax e => simp at h
    | Valid v =>
      simp at h
      subst z
      exact (tokenARounded x y l up v er).2

private theorem quoteB (x y l : U128) (up : Bool) (z : U64)
    (h : math.token_math.get_amount_delta_b x y l up = .ok (.Ok z)) :
    z.val = deltaQuote x.val y.val l.val false up := by
  unfold math.token_math.get_amount_delta_b at h
  obtain ⟨r,er,h⟩ := peel h
  cases r with
  | Err e => simp at h
  | Ok a =>
    cases a with
    | ExceedsMax e => simp at h
    | Valid v =>
      simp at h
      subst z
      exact tokenBRounded x y l up v er

private theorem settledAmounts (amount : U64) (l price : U128)
    (ei dir : Bool) (s : math.swap_math.SwapStepComputation)
    (legs : ReturnedLegs amount price l ei dir s) :
    s.amount_in.val = deltaQuote price.val s.next_price.val l.val dir true ∧
      s.amount_out.val = (if ei then deltaQuote price.val s.next_price.val l.val (!dir) false
        else min (deltaQuote price.val s.next_price.val l.val (!dir) false) amount.val) := by
  obtain ⟨f,u,ef,eu,hin,hout⟩ := legs
  cases ei <;> cases dir <;>
    simp only [math.swap_math.get_amount_fixed_delta,math.swap_math.get_amount_unfixed_delta,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.not_true, Bool.not_false,
      not_true_eq_false, not_false_eq_true, decide_true, decide_false] at ef eu hin hout ⊢
  · exact ⟨(congrArg UScalar.val hin).trans (quoteB price s.next_price l true u eu),
      hout.trans (congrArg (min · amount.val) (quoteA price s.next_price l false f ef))⟩
  · exact ⟨(congrArg UScalar.val hin).trans (quoteA price s.next_price l true u eu),
      hout.trans (congrArg (min · amount.val) (quoteB price s.next_price l false f ef))⟩
  · exact ⟨(congrArg UScalar.val hin).trans (quoteB price s.next_price l true f ef),
      hout.trans (quoteA price s.next_price l false u eu)⟩
  · exact ⟨(congrArg UScalar.val hin).trans (quoteA price s.next_price l true f ef),
      hout.trans (quoteB price s.next_price l false u eu)⟩

theorem exactSettlement (amount : U64) (fee : U16) (l price target : U128)
    (ei dir : Bool) (s : math.swap_math.SwapStepComputation)
    (h : math.swap_math.compute_swap amount fee l price target ei dir = .ok (.Ok s)) :
    let input := deltaQuote price.val s.next_price.val l.val dir true
    let output := deltaQuote price.val s.next_price.val l.val (!dir) false
    s.amount_in.val = input ∧
      s.amount_out.val = (if ei then output else min output amount.val) ∧
      s.fee_amount.val =
        (if ei && decide (s.next_price ≠ target) then amount.val - input
         else rounded (input * fee.val) (1000000 - fee.val) true) := by
  have amounts := settledAmounts _ _ _ _ _ _ (returnedLegs _ _ _ _ _ _ _ _ h)
  refine ⟨amounts.1,amounts.2,?_⟩
  rw [← amounts.1]
  cases ei with
  | false => exact (exactOutputAccounting _ _ _ _ _ _ _ h).2.1
  | true =>
    rcases exactInputAccounting _ _ _ _ _ _ _ h with ⟨atTarget,hfee⟩ | ⟨offTarget,budget⟩
    · simpa [atTarget] using hfee
    · simp [offTarget]
      omega

end OrcaSwap

end

section


namespace OrcaSwap

def priceBetween (price target result : Nat) (aToB : Bool) : Prop :=
  if aToB then target ≤ result ∧ result ≤ price else price ≤ result ∧ result ≤ target

def Remaining (amount : U64) (rate : U16) (price target : U128)
    (exactIn aToB : Bool) (s : math.swap_math.SwapStepComputation) : Prop :=
  priceBetween price.val target.val s.next_price.val aToB ∧
    (exactIn = true → s.amount_in.val ≤ amount.val * (1000000-rate.val) / 1000000)

theorem remainingIff (amount : U64) (rate : U16) (liq price target : U128)
    (ei dir : Bool) (s : math.swap_math.SwapStepComputation)
    (h : math.swap_math.compute_swap amount rate liq price target ei dir = .ok (.Ok s)) :
    Remaining amount rate price target ei dir s ↔
    (let lo := min price.val s.next_price.val
     let hi := max price.val s.next_price.val
     priceBetween price.val target.val s.next_price.val dir ∧
       (if dir then
          liq.val * (hi - lo) * 2^64 ≤ s.amount_in.val * hi * lo ∧
            s.amount_out.val * 2^64 ≤ liq.val * (hi - lo)
        else
          liq.val * (hi - lo) ≤ s.amount_in.val * 2^64 ∧
            s.amount_out.val * hi * lo ≤ liq.val * (hi - lo) * 2^64) ∧
       (if ei then s.amount_in.val + s.fee_amount.val ≤ amount.val
        else s.amount_out.val ≤ amount.val) ∧
       s.amount_in.val * rate.val ≤ s.fee_amount.val * (1000000-rate.val)) := by
  have token := swapTokenBounds _ _ _ _ _ _ _ _ h
  cases ei with
  | false =>
    have account := exactOutputCapAndFee _ _ _ _ _ _ _ h
    exact ⟨fun rem => ⟨rem.1,token,account⟩, fun all => ⟨all.1,by simp⟩⟩
  | true =>
    have cap := exactInputBudgetIff _ _ _ _ _ _ _ h
    exact ⟨fun rem => ⟨rem.1,token,cap.mpr (rem.2 rfl)⟩,
      fun all => ⟨all.1,fun _ => cap.mp all.2.2⟩⟩

end OrcaSwap

end

section


namespace OrcaSwap

def CalculatedInterval : Prop :=
  ∀ (p t l : U128) (lim : U64) (ei dir : Bool) (v : math.token_math.AmountDeltaU64) (out : U128),
    0 < p.val → (if dir then t.val ≤ p.val else p.val ≤ t.val) →
    math.swap_math.try_get_amount_fixed_delta p t l ei dir = .ok (.Ok v) →
    v.lte lim = .ok false →
    math.token_math.get_next_sqrt_price p l lim ei dir = .ok (.Ok out) →
    priceBetween p.val t.val out.val dir

def InputPriceEstimate : Prop :=
  ∀ (p l : U128) (lim : U64) (dir : Bool) (out : U128),
    math.token_math.get_next_sqrt_price p l lim true dir = .ok (.Ok out) →
    if dir then out.val ≤ p.val ∧
      l.val * (p.val - out.val) * 2^64 ≤ lim.val * (p.val * out.val)
    else p.val ≤ out.val ∧ l.val * (out.val - p.val) ≤ lim.val * 2^64

theorem selectedInterval (geometry : CalculatedInterval) (a : U64) (r : U16) (l p t : U128)
    (ei dir : Bool) (s : math.swap_math.SwapStepComputation) (pos : 0 < p.val)
    (direction : if dir then t.val ≤ p.val else p.val ≤ t.val)
    (h : math.swap_math.compute_swap a r l p t ei dir = .ok (.Ok s)) :
    priceBetween p.val t.val s.next_price.val dir := by
  obtain ⟨lim,v,_,hf,hit | miss⟩ := selectedPrice _ _ _ _ _ _ _ _ h
  · rw [hit.2]
    cases dir <;> simpa [priceBetween] using direction
  · exact geometry p t l lim ei dir v s.next_price pos direction hf miss.1 miss.2

private theorem quoteFromEstimate (est : InputPriceEstimate) (p l result : U128) (lim : U64)
    (dir : Bool) (positive : 0 < p.val * result.val)
    (he : math.token_math.get_next_sqrt_price p l lim true dir = .ok (.Ok result)) :
    deltaQuote p.val result.val l.val dir true ≤ lim.val := by
  have facts := est p l lim dir result he
  cases dir
  · obtain ⟨hle,hleLim⟩ := facts
    simpa only [deltaQuote, Bool.false_eq_true, ↓reduceIte, Nat.max_eq_right hle,
      Nat.min_eq_left hle] using ceilLeast _ _ _ (by decide : 0 < 2^64) hleLim
  · obtain ⟨hle,hleLim⟩ := facts
    simpa only [deltaQuote, ↓reduceIte, Nat.max_eq_left hle, Nat.min_eq_right hle] using
      ceilLeast _ _ _ positive hleLim

private theorem positiveA {p q l : U128} {up : Bool} {x : U64}
    (h : math.token_math.get_amount_delta_a p q l up = .ok (.Ok x)) :
    0 < p.val ∧ 0 < q.val := by
  unfold math.token_math.get_amount_delta_a at h
  obtain ⟨r,er,h⟩ := peel h
  cases r with
  | Err e => simp at h
  | Ok delta =>
    cases delta with
    | ExceedsMax e => simp at h
    | Valid v =>
      have hp := (tokenARounded _ _ _ _ _ er).1
      have hm : 0 < min p.val q.val := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hp)
      omega

theorem successfulPricesPositive (a : U64) (r : U16) (l p t : U128)
    (ei dir : Bool) (s : math.swap_math.SwapStepComputation)
    (h : math.swap_math.compute_swap a r l p t ei dir = .ok (.Ok s)) :
    0 < p.val ∧ 0 < s.next_price.val := by
  obtain ⟨f,u,ef,eu,_,_⟩ := returnedLegs _ _ _ _ _ _ _ _ h
  cases ei <;> cases dir
  · exact positiveA (up := false) ef
  · exact positiveA (up := true) eu
  · exact positiveA (up := false) eu
  · exact positiveA (up := true) ef

theorem selectedInputCap (estimate : InputPriceEstimate) (a : U64) (r : U16) (l p t : U128)
    (dir : Bool) (s : math.swap_math.SwapStepComputation)
    (h : math.swap_math.compute_swap a r l p t true dir = .ok (.Ok s)) :
    s.amount_in.val ≤ priceLimit a r true := by
  obtain ⟨lim,v,limit,hf,hit | miss⟩ := selectedPrice _ _ _ _ _ _ _ _ h
  · obtain ⟨f,u,ef,_,hi,_⟩ := returnedLegs _ _ _ _ _ _ _ _ h
    rw [hit.2] at ef
    have le := cachedAmountLe hf hit.1 ef
    rw [limit] at le
    rw [show s.amount_in = f from hi]
    exact le
  · obtain ⟨hp,hq⟩ := successfulPricesPositive _ _ _ _ _ _ _ _ h
    have le := quoteFromEstimate estimate _ _ _ _ _ (Nat.mul_pos hp hq) miss.2
    rw [← (exactSettlement _ _ _ _ _ _ _ _ h).1,limit] at le
    exact le

theorem remainingFromPrice (geometry : CalculatedInterval) (estimate : InputPriceEstimate)
    (a : U64) (r : U16) (l p t : U128) (ei dir : Bool) (s : math.swap_math.SwapStepComputation)
    (direction : if dir then t.val ≤ p.val else p.val ≤ t.val)
    (h : math.swap_math.compute_swap a r l p t ei dir = .ok (.Ok s)) :
    Remaining a r p t ei dir s := by
  have pos := (successfulPricesPositive _ _ _ _ _ _ _ _ h).1
  refine ⟨selectedInterval geometry _ _ _ _ _ _ _ _ pos direction h,?_⟩
  rintro rfl
  exact selectedInputCap estimate _ _ _ _ _ _ _ h

end OrcaSwap

end

section

open Aeneas Aeneas.Std orca_whirlpool_math OrcaPrep

namespace OrcaSwap

theorem roundingWindow (n d : Nat) (hd : 0 < d) (up : Bool) :
    (up = false → rounded n d up * d ≤ n ∧ n < (rounded n d up + 1) * d) ∧
    (up = true → n ≤ rounded n d up * d ∧ rounded n d up * d < n + d) := by
  have eq := Nat.mod_add_div n d
  rw [Nat.mul_comm d] at eq
  have small := Nat.mod_lt n hd
  cases up <;> by_cases rem : 0 < n % d <;> simp [rounded,rem,Nat.add_mul] <;> omega

private theorem shiftAmount (a : U64) :
    ∃ x : U128, (UScalar.cast .U128 a <<< math.bit_math.Q64_RESOLUTION : Result U128) = .ok x ∧
      x.val = a.val * 2^64 := by
  have res : math.bit_math.Q64_RESOLUTION.val = 64 := by unfold math.bit_math.Q64_RESOLUTION; rfl
  have wide : (UScalar.cast .U128 a).val = a.val := by scalar_tac
  obtain ⟨x,h,hv,_⟩ := Shifts.success (UScalar.ShiftLeft_spec (UScalar.cast .U128 a) math.bit_math.Q64_RESOLUTION
    (2^128) (by rw [res]; decide) (by simp [U128.size,U128.numBits]))
  refine ⟨x,h,?_⟩
  have small : a.val < 2^64 := a.bv.isLt
  rw [hv,wide,res,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]

private theorem floor128 (x d y : U128)
    (h : math.bit_math.div_round_up_if x d false = .ok (.Ok y)) :
    0 < d.val ∧ y.val = x.val / d.val := by
  unfold math.bit_math.div_round_up_if at h
  split at h
  · simp at h
  · rename_i nz
    have hn : d.val ≠ 0 := fun e => nz (UScalar.eq_of_val_eq e)
    obtain ⟨q,eq,v⟩ := UScalar.div_spec x hn
    simp [eq] at h
    subst y
    exact ⟨Nat.pos_of_ne_zero hn,v⟩

theorem nextBInput (p l : U128) (a : U64) (out : U128)
    (h : math.token_math.get_next_sqrt_price_from_b_round_down p l a true = .ok (.Ok out)) :
    0 < l.val ∧ out.val = p.val + a.val * 2^64 / l.val := by
  unfold math.token_math.get_next_sqrt_price_from_b_round_down at h
  obtain ⟨x,shift,hx⟩ := shiftAmount a
  simp only [lift,bind_ok,shift,↓reduceIte] at h
  obtain ⟨r,div,h⟩ := peel h
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok q =>
    have ⟨pos,quot⟩ := floor128 _ _ _ div
    cases eq : U128.checked_add p q with
    | none => simp [core.result.Result.Insts.CoreOpsTry.branch,eq,core.option.Option.ok_or] at h
    | some v =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,eq,core.option.Option.ok_or] at h
      subst out
      have add := U128.checked_add_bv_spec p q
      rw [eq] at add
      exact ⟨pos,by rw [add.2.1,quot,hx]⟩

private theorem denominatorFits (p l : U128) (a : U64) :
    l.val * 2^64 + p.val * a.val < 2^256 := by
  have hp : p.val < 2^128 := p.bv.isLt
  have hl : l.val < 2^128 := l.bv.isLt
  have ha : a.val < 2^64 := a.bv.isLt
  have bound := Nat.mul_le_mul (Nat.le_of_lt hp) (Nat.le_of_lt ha)
  omega

theorem nextAInput (p l : U128) (a : U64) (out : U128)
    (nz : a ≠ 0#u64)
    (h : math.token_math.get_next_sqrt_price_from_a_round_up p l a true = .ok (.Ok out)) :
    let d := l.val * 2^64 + p.val * a.val
    0 < d ∧ out.val = rounded (l.val * p.val * 2^64) d true := by
  unfold math.token_math.get_next_sqrt_price_from_a_round_up at h
  simp only [nz,↓reduceIte,lift,bind_ok] at h
  obtain ⟨prod,eprod,h⟩ := peel h
  obtain ⟨lp,elp,h⟩ := peel h
  obtain ⟨o,shift,h⟩ := peel h
  cases o with
  | none => simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | some num =>
    simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,packExact] at h
    obtain ⟨scaled,es,h⟩ := peel h
    obtain ⟨den,ed,h⟩ := peel h
    obtain ⟨r,div,h⟩ := peel h
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok v =>
      simp only [bind_ok] at h
      split at h
      · simp at h
      · split at h
        · simp at h
        · simp at h
          subst out
          have numEq := checkedWordShift _ _ shift
          rw [wideProduct _ _ _ elp] at numEq
          have wide : (UScalar.cast .U128 a).val = a.val := by scalar_tac
          have denEq := addFourWords _ _ _ ed
          rw [packedWordShift _ _ es,wideProduct _ _ _ eprod,wide,
            Nat.mod_eq_of_lt (denominatorFits p l a)] at denEq
          simpa only [numEq,denEq] using divRounded256 num den true v div

theorem inputPriceEstimate : InputPriceEstimate := by
  intro p l a dir out step
  unfold math.token_math.get_next_sqrt_price at step
  cases dir with
  | false =>
    have ⟨_,eq⟩ := nextBInput _ _ _ _ step
    simp only [Bool.false_eq_true,↓reduceIte,eq,Nat.le_add_right,Nat.add_sub_cancel_left,true_and]
    exact Nat.mul_div_le _ _
  | true =>
    change out.val ≤ p.val ∧ l.val * (p.val-out.val) * 2^64 ≤ a.val * (p.val*out.val)
    by_cases zero : a = 0#u64
    · subst a
      have same : p = out := by simpa [math.token_math.get_next_sqrt_price_from_a_round_up] using step
      simp [same]
    · obtain ⟨dp,eq⟩ := nextAInput _ _ _ _ zero step
      have hle : l.val*p.val*2^64 ≤ p.val*(l.val*2^64+p.val*a.val) := by
        calc
          _ = p.val*(l.val*2^64) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right ..)
      have upper : out.val ≤ p.val := eq ▸ ceilLeast _ _ _ dp hle
      have lower := (roundedBounds (l.val*p.val*2^64) _ dp).2
      rw [← eq] at lower
      have cancel := congrArg (fun z => l.val*z*2^64) (Nat.sub_add_cancel upper)
      exact ⟨upper,by nlinarith only [cancel,lower]⟩

theorem discountedInput (a : U64) (r : U16) (l p t : U128) (dir : Bool)
    (s : math.swap_math.SwapStepComputation)
    (h : math.swap_math.compute_swap a r l p t true dir = .ok (.Ok s)) :
    s.amount_in.val ≤ a.val * (1000000-r.val) / 1000000 :=
  selectedInputCap inputPriceEstimate _ _ _ _ _ _ _ h

end OrcaSwap

end

end

section
open Aeneas Aeneas.Std Result ControlFlow Error
open orca_whirlpool_math
open core.result.Result (Ok Err)
namespace PreProofB033
private abbrev bf := Bool.false_eq_true

private theorem bOk {α β : Type _} {m : Result α} {f : α → Result β} {b : β}
  (h : (m >>= f) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
 cases hm : m with
 | ret a => exact ⟨a, rfl, by simpa [hm] using h⟩
 | vis e k => simp [hm] at h
 | div => simp [hm] at h

private theorem tbOk {α ε : Type _} {r : core.result.Result α ε} {a : α}
  (h : core.result.Result.Insts.CoreOpsTry.branch r =
   ok (core.ops.control_flow.ControlFlow.Continue a)) :
  r = Ok a := by
 cases r with
 | Ok v =>
  simp [core.result.Result.Insts.CoreOpsTry.branch] at h
  exact congrArg Ok h
 | Err e =>
  simp [core.result.Result.Insts.CoreOpsTry.branch] at h

private theorem frNe {α ε1 ε2 : Type _}
  {inst : core.convert.From ε1 ε2} {e : core.result.Result Never ε2} {a : α}
  (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α inst e =
   ok (Ok a)) : False := by
 unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
 cases e with
 | Ok n => exact nomatch n
 | Err e2 =>
  simp only [] at h; obtain ⟨e1, _, he⟩ := bOk h
  simp at he

private theorem uscalar_cast_val_of_lt {ty0 ty1 : UScalarTy} (x : UScalar ty0)
  (hlt : x.val < 2 ^ ty1.numBits) :
  (UScalar.cast ty1 x).val = x.val := by
 simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth]
 exact Nat.mod_eq_of_lt hlt

private theorem c64 (x : Std.U64) : (UScalar.cast .U128 x).val = x.val := by
 apply uscalar_cast_val_of_lt
 change x.bv.toNat < 2 ^ 128
 have := x.bv.isLt
 omega

private theorem uDiv {ty : UScalarTy} {x y z : UScalar ty}
  (h : x / y = ok z) : y.val ≠ 0 ∧ z.val = x.val / y.val := by
 have hy : y.val ≠ 0 := by
  intro hz
  have hbv : y.bv = 0#ty.numBits := by
   apply BitVec.eq_of_toNat_eq
   simpa only [UScalar.val, BitVec.toNat_ofNat, Nat.zero_mod] using hz
  change UScalar.div x y = ok z at h
  unfold UScalar.div at h
  simp [hbv] at h
 obtain ⟨z', hz', hval, _⟩ := UScalar.div_bv_spec x hy; rw [h] at hz'; simp only [ok.injEq] at hz'; subst hz'
 exact ⟨hy, hval⟩

private theorem uRem {ty : UScalarTy} {x y z : UScalar ty}
  (h : x % y = ok z) : y.val ≠ 0 ∧ z.val = x.val % y.val := by
 change UScalar.rem x y = ok z at h
 unfold UScalar.rem at h
 split at h
 ·
  rename_i hy
  simp only [ok.injEq] at h; subst h; have hy' : y.val ≠ 0 := by simpa using hy
  exact ⟨hy', by
   change (x.bv % y.bv).toNat = x.bv.toNat % y.bv.toNat
   exact BitVec.toNat_umod⟩
 · simp at h

private theorem uAdd {ty : UScalarTy} {x y z : UScalar ty}
  (h : x + y = ok z) : z.val = x.val + y.val := by
 have hspec := UScalar.add_equiv x y; rw [h] at hspec; simp only [Result.match.ok] at hspec
 exact hspec.2.1

theorem div_round_up_if_spec (n d : Std.U128) (round_up : Bool) (res : Std.U128)
  (h : math.bit_math.div_round_up_if n d round_up = ok (Ok res)) :
  0 < d.val ∧
  (round_up = false → res.val = n.val / d.val) ∧
  (round_up = true → n.val ≤ res.val * d.val ∧ res.val * d.val < n.val + d.val) := by
 unfold math.bit_math.div_round_up_if at h
 split at h
 · simp at h
 ·
  rename_i hd0
  have hd_pos : 0 < d.val := by
   have hne : d.val ≠ 0 := by
    intro hz; apply hd0; exact UScalar.eq_of_val_eq hz
   omega
  obtain ⟨q, hdiv, h⟩ := bOk h; have hq : q.val = n.val / d.val := (uDiv hdiv).2
  cases round_up with
  | false =>
   simp only [bf, ↓reduceIte, ok.injEq, Ok.injEq] at h; subst h
   exact ⟨hd_pos, fun _ => hq, fun h' => by cases h'⟩
  | true =>
   simp only [↓reduceIte] at h; obtain ⟨rem, hrem, h⟩ := bOk h; have hrem_val : rem.val = n.val % d.val := (uRem hrem).2
   split at h
   ·
    rename_i hrem_pos
    obtain ⟨q1, hadd, h⟩ := bOk h; have hq1 : q1.val = q.val + 1 := uAdd hadd; simp only [ok.injEq, Ok.injEq] at h; subst h
    have hrem_gt : 0 < n.val % d.val := by
     have : 0 < rem.val := hrem_pos; omega
    have hdm := Nat.div_add_mod n.val d.val; have hlt := Nat.mod_lt n.val hd_pos
    refine ⟨hd_pos, (fun h' => by cases h'), fun _ => ?_⟩
    rw [hq1, hq]
    constructor <;> nlinarith
   ·
    rename_i hrem_zero
    simp only [ok.injEq, Ok.injEq] at h; subst h
    have hrem_eq : n.val % d.val = 0 := by
     have : ¬ (0 < rem.val) := hrem_zero; omega
    have hdm := Nat.div_add_mod n.val d.val
    refine ⟨hd_pos, (fun h' => by cases h'), fun _ => ?_⟩
    rw [hq]
    constructor <;> nlinarith

private theorem get_next_sqrt_price_from_b_output_spec
  (p L : Std.U128) (amount : Std.U64) (p_next : Std.U128)
  (h : math.token_math.get_next_sqrt_price_from_b_round_down p L amount false =
   ok (Ok p_next)) :
  p_next.val ≤ p.val ∧ 0 < L.val ∧
  (p.val - p_next.val) * L.val < amount.val * 2 ^ 64 + L.val := by
 unfold math.token_math.get_next_sqrt_price_from_b_round_down at h
 obtain ⟨i, hi, h⟩ := bOk h; simp only [lift, ok.injEq] at hi; subst hi; obtain ⟨ax64, hshl, h⟩ := bOk h
 have hax64 : ax64.val = amount.val * 2 ^ 64 := by
  change UScalar.shiftLeft_UScalar (UScalar.cast .U128 amount) math.bit_math.Q64_RESOLUTION = ok ax64 at hshl
  simp only [UScalar.shiftLeft_UScalar, UScalar.shiftLeft, math.bit_math.Q64_RESOLUTION] at hshl
  split at hshl
  ·
   simp only [ok.injEq] at hshl; subst hshl; have ham : amount.val < 2 ^ 64 := amount.bv.isLt; have hcast : (UScalar.cast .U128 amount).val = amount.val := c64 amount; simp only [UScalar.val]
   change ((UScalar.cast .U128 amount).bv.toNat <<< 64) % 2 ^ 128 = amount.val * 2 ^ 64
   rw [show (UScalar.cast .U128 amount).bv.toNat = amount.val from hcast, Nat.shiftLeft_eq]
   exact Nat.mod_eq_of_lt (by omega)
  · simp at hshl
 obtain ⟨r, hr, h⟩ := bOk h; obtain ⟨cf, hcf, h⟩ := bOk h
 cases cf with
 | Break res => exact False.elim (frNe h)
 | Continue val =>
  dsimp only at h; have hr_ok := tbOk hcf; rw [hr_ok] at hr; obtain ⟨hL_pos, _, hceil⟩ := div_round_up_if_spec ax64 L true val hr; obtain ⟨_, hceil_hi⟩ := hceil rfl; rw [hax64] at hceil_hi; simp only [bf, ↓reduceIte] at h; obtain ⟨o, ho, h⟩ := bOk h; simp only [lift, ok.injEq] at ho
  cases o with
  | none => simp [core.option.Option.ok_or] at h
  | some pn =>
   simp only [core.option.Option.ok_or, ok.injEq, Ok.injEq] at h; subst h; have hspec := core.num.checked_sub_UScalar_bv_spec p val
   change core.num.checked_sub_UScalar p val = some pn at ho
   rw [ho] at hspec; obtain ⟨hval_le, hpn_eq, _⟩ := hspec
   refine ⟨by omega, hL_pos, ?_⟩
   rw [show p.val - pn.val = val.val by omega]
   exact hceil_hi

private abbrev U256 := math.u256_math.U256Muldiv

def uW (u : U256) (i : Nat) : Nat :=
 (u.items.val.getD i 0#u64).val

def uN (u : U256) : Nat :=
 uW u 0 + uW u 1 * 2 ^ 64 + uW u 2 * 2 ^ 128 + uW u 3 * 2 ^ 192

private theorem limbEncoding (u : U256) : uN u = OrcaPrep.wordsValue u := by
  have limb (i : Nat) (hi : i < 4) : uW u i = u.items.val[i]!.val := by
    have h : i < u.items.val.length := u.items.property ▸ hi
    simp [uW, List.getD_eq_getElem?_getD, getElem?_pos u.items.val i h, getElem!_pos u.items.val i h]
  unfold uN OrcaPrep.wordsValue
  rw [limb 0 (by decide),limb 1 (by decide),limb 2 (by decide),limb 3 (by decide)]
  ring

private theorem mul_u256_ok (v n : Std.U128) (u : U256)
  (h : math.u256_math.mul_u256 v n = ok u) :
  uN u = v.val * n.val := by
  simpa only [limbEncoding] using OrcaSwap.wideProduct _ _ _ h

private theorem u256_checked_shift_word_left_ok (u u' : U256)
  (h : math.u256_math.U256Muldiv.checked_shift_word_left u = ok (some u')) :
  uN u' = uN u * 2 ^ 64 := by
  simpa only [limbEncoding] using OrcaSwap.checkedWordShift _ _ h

private theorem drU256
  (n d : U256) (round_up : Bool) (res : Std.U128)
  (h : math.bit_math.div_round_up_if_u256 n d round_up = ok (Ok res)) :
  0 < uN d ∧
  (round_up = false → res.val = uN n / uN d) ∧
  (round_up = true →
   uN n ≤ res.val * uN d ∧
   res.val * uN d < uN n + uN d) := by
  simp only [limbEncoding]
  obtain ⟨hd,hv⟩ := OrcaSwap.divRounded256 n d round_up res h
  refine ⟨hd,?_,?_⟩
  · rintro rfl
    simpa [OrcaSwap.rounded] using hv
  · rintro rfl
    rw [hv]
    exact (OrcaSwap.roundingWindow _ _ hd true).2 rfl

private theorem loop_ok_induction {α β : Type}
  (body : α → Result (ControlFlow α β))
  (I : α → Prop) (P : β → Prop) (μ : α → Nat)
  (hstep : ∀ a r, I a → body a = ok r →
   match r with
   | ControlFlow.cont a' => I a' ∧ μ a' < μ a
   | ControlFlow.done b => P b) :
  ∀ a b, I a → loop body a = ok b → P b := by
 intro a
 induction hn : μ a using Nat.strong_induction_on generalizing a with
 | ind k ih =>
  intro b hI hloop
  rw [loop] at hloop
  change (body a >>= _) = ok b at hloop
  obtain ⟨r, hr, hrest⟩ := bOk hloop; have h1 := hstep a r hI hr
  cases r with
  | done b' =>
   simp only [ok.injEq] at hrest; subst hrest
   exact h1
  | cont a' =>
   exact ih (μ a') (by omega) a' rfl b h1.1 hrest

private def rangeStart (r : core.ops.range.Range Std.Usize) : Std.Usize :=
 let ⟨s, _⟩ := r; s

private def rangeEnd (r : core.ops.range.Range Std.Usize) : Std.Usize :=
 let ⟨_, e⟩ := r; e

private theorem rev_range_next_ok (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (o : Option Std.Usize) (iter' : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (h : core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
   (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) iter = ok (o, iter')) :
  (rangeStart iter.iter).val < (rangeEnd iter.iter).val ∧
   (∃ v : Std.Usize, o = some v ∧ v.val + 1 = (rangeEnd iter.iter).val ∧
    rangeStart iter'.iter = rangeStart iter.iter ∧ (rangeEnd iter'.iter).val = v.val) ∨
  (rangeEnd iter.iter).val ≤ (rangeStart iter.iter).val ∧ o = none ∧ iter' = iter := by
 rcases iter with ⟨⟨s, e⟩⟩
 unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  core.ops.range.Range.Insts.DoubleEndedIterator
  core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back at h
 simp only [core.iter.range.StepUsize, core.iter.range.UScalarStep,
  core.iter.range.UScalarStep.backward_checked, core.cmp.PartialOrdUsize,
  core.clone.CloneUsize, bind_ok] at h
 by_cases hlt : s.val < e.val
 ·
  left
  split at h
  ·
   have hge1 : (1#usize).val ≤ e.val := by change 1 ≤ e.val; omega
   simp only [hge1, ↓reduceDIte, bind_ok] at h; have h' := Result.ok_injective h; simp only [Prod.mk.injEq] at h'
   rcases h' with ⟨ho, hiter'⟩
   subst ho; subst hiter'
   refine ⟨hlt, ⟨UScalar.ofNatCore (e.val - (1#usize).val) (by scalar_tac), rfl, ?_, rfl, ?_⟩⟩
   · simp only [rangeEnd, UScalar.ofNatCore_val_eq]; omega
   · simp only [rangeEnd, UScalar.ofNatCore_val_eq]
  ·
   rename_i hneg
   exfalso; apply hneg; exact decide_eq_true hlt
 ·
  right
  split at h
  ·
   rename_i hpos
   exfalso; exact hlt (of_decide_eq_true hpos)
  ·
   simp only [bind_ok] at h; have h' := Result.ok_injective h; simp only [Prod.mk.injEq] at h'
   rcases h' with ⟨ho, hiter'⟩
   subst ho; subst hiter'
   exact ⟨by simp only [rangeStart, rangeEnd]; omega, rfl, rfl⟩

private theorem uWLt (u : U256) (i : Nat) :
  uW u i < 2 ^ 64 := by
 exact (u.items.val.getD i 0#u64).bv.isLt

private theorem aIdx (u : U256) (i : Std.Usize) (w : Std.U64)
  (h : Array.index_usize u.items i = ok w) :
  i.val < 4 ∧ w.val = uW u i.val := by
 unfold Array.index_usize at h
 have hlen : u.items.val.length = 4 := u.items.property
 by_cases hi : i.val < 4
 ·
  have hi' : i.val < u.items.val.length := by omega
  have hget : u.items[i]? = some (u.items.val[i.val]'hi') := by
   change u.items.val[i.val]? = _
   exact List.getElem?_eq_getElem hi'
  rw [hget] at h; simp only [ok.injEq] at h; subst h
  refine ⟨hi, ?_⟩
  simp only [uW, List.getD, List.getElem?_eq_getElem hi', Option.getD_some]
 ·
  have hget : u.items[i]? = none := by
   change u.items.val[i.val]? = none
   exact List.getElem?_eq_none (by omega)
  rw [hget] at h
  simp at h

private theorem u256_lte_false_spec (a b : U256)
  (h : a.lte b = ok false) : uN b < uN a := by
 unfold math.u256_math.U256Muldiv.lte at h
 obtain ⟨s, hs, h⟩ := bOk h; simp only [lift, ok.injEq] at hs; subst hs; obtain ⟨iter, hiter, h⟩ := bOk h
 unfold core.iter.traits.iterator.Iterator.rev.trait_default at hiter
 have hiter' := Result.ok_injective hiter; subst hiter'
 have hlen : Slice.len (Array.to_slice a.items) = 4#usize := by
  apply UScalar.eq_of_val_eq
  simp [Slice.len, Array.to_slice, a.items.property]
 rw [hlen] at h
 unfold math.u256_math.U256Muldiv.lte_loop at h
 have hind := loop_ok_induction
  (fun it => math.u256_math.U256Muldiv.lte_loop.body a.items b it)
  (fun (it : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)) =>
   (rangeStart it.iter).val = 0 ∧ (rangeEnd it.iter).val ≤ 4 ∧
   (∀ j, (rangeEnd it.iter).val ≤ j → j < 4 → uW a j = uW b j))
  (fun r => r = false → uN b < uN a)
  (fun it => (rangeEnd it.iter).val)
  (fun it cf ⟨hs0, he4, heq⟩ hbody => by
   unfold math.u256_math.U256Muldiv.lte_loop.body at hbody
   obtain ⟨⟨o, it1⟩, hnext, hbody⟩ := bOk hbody; simp only [uncurry_apply_pair] at hbody; have hnr := rev_range_next_ok it o it1 hnext
   rcases hnr with ⟨hlt, v, ho_eq, hv_eq, hs1, he1⟩ | ⟨hle, ho_eq, hit1⟩
   ·
    subst ho_eq; have hi4 : v.val < 4 := by omega
    obtain ⟨i1, hi1, hbody⟩ := bOk hbody; obtain ⟨i2, hi2, hbody⟩ := bOk hbody; obtain ⟨o1, ho1, hbody⟩ := bOk hbody; simp only [lift, ok.injEq] at ho1; have hi1_w : i1.val = uW a v.val := (aIdx a v i1 hi1).2
    have hi2_w : i2.val = uW b v.val := (aIdx b v i2 hi2).2
    have hcmp : o1 = compare (uW a v.val) (uW b v.val) := by
     rw [← ho1, ← hi1_w, ← hi2_w]
    cases o1 with
    | lt =>
     simp only [ok.injEq] at hbody; subst hbody
     exact fun hc => by cases hc
    | eq =>
     simp only [ok.injEq] at hbody; subst hbody; have hweq : uW a v.val = uW b v.val := Nat.compare_eq_eq.mp hcmp.symm
     refine ⟨⟨by rw [hs1]; exact hs0, by omega, fun j hj1 hj2 => ?_⟩, by omega⟩
     by_cases hji : j = v.val
     · subst hji; exact hweq
     · exact heq j (by omega) hj2
    | gt =>
     simp only [ok.injEq] at hbody; subst hbody
     intro _
     have hwgt : uW b v.val < uW a v.val := Nat.compare_eq_gt.mp hcmp.symm
     unfold uN
     have ha0 := uWLt a 0; have ha1 := uWLt a 1; have ha2 := uWLt a 2; have hb0 := uWLt b 0; have hb1 := uWLt b 1; have hb2 := uWLt b 2
     rcases (show v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 by omega) with h0 | h1 | h2 | h3
     ·
      have e1 := heq 1 (by omega) (by omega); have e2 := heq 2 (by omega) (by omega); have e3 := heq 3 (by omega) (by omega); rw [h0] at hwgt; rw [e1, e2, e3]; omega
     ·
      have e2 := heq 2 (by omega) (by omega); have e3 := heq 3 (by omega) (by omega); rw [h1] at hwgt; rw [e2, e3]
      nlinarith only [hwgt, hb0]
     ·
      have e3 := heq 3 (by omega) (by omega); rw [h2] at hwgt; rw [e3]; have h128 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
      have hlo : uW b 0 + uW b 1 * 2 ^ 64 < 2 ^ 128 := by nlinarith only [hb0, hb1, h128]
      nlinarith only [hwgt, hlo]
     ·
      rw [h3] at hwgt; have h128 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
      have h192 : 2 ^ 192 = 2 ^ 64 * 2 ^ 128 := by rw [← Nat.pow_add]
      have hlo : uW b 0 + uW b 1 * 2 ^ 64 + uW b 2 * 2 ^ 128 < 2 ^ 192 := by
       nlinarith only [hb0, hb1, hb2, h128, h192]
      nlinarith only [hwgt, hlo]
   ·
    subst ho_eq; simp only [ok.injEq] at hbody; subst hbody
    exact fun hc => by cases hc)
  { iter := core.ops.range.Range.mk 0#usize 4#usize } false
  ⟨rfl, by decide, fun j hj1 hj2 => by simp only [rangeEnd] at hj1; change 4 ≤ j at hj1; omega⟩ h
 exact hind rfl

private theorem range_next_ok (r : core.ops.range.Range Std.Usize)
  (o : Option Std.Usize) (r' : core.ops.range.Range Std.Usize)
  (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize r = ok (o, r')) :
  (rangeStart r).val < (rangeEnd r).val ∧ o = some (rangeStart r) ∧
   (rangeStart r').val = (rangeStart r).val + 1 ∧ rangeEnd r' = rangeEnd r ∨
  (rangeEnd r).val ≤ (rangeStart r).val ∧ o = none ∧ r' = r := by
 rcases r with ⟨s, e⟩
 by_cases hlt : s.val < e.val
 ·
  left
  have hspec := core.iter.range.IteratorRange.next_UScalar_some_spec
   (ty := .Usize) (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
   (by intro x; rfl) (by intro a b; rfl) ⟨s, e⟩ hlt
  rw [h] at hspec; simp only [WP.spec_ok, WP.uncurry'_pair] at hspec
  exact ⟨hlt, hspec.1, hspec.2.1, hspec.2.2⟩
 ·
  right
  have hge : s.val ≥ e.val := by omega
  have hspec := core.iter.range.IteratorRange.next_UScalar_none_spec
   (ty := .Usize) (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
   (by intro a b; rfl) ⟨s, e⟩ hge
  rw [h] at hspec; simp only [WP.spec_ok, WP.uncurry'_pair] at hspec
  exact ⟨by simp only [rangeStart, rangeEnd]; omega, hspec.1, hspec.2⟩

private theorem uNLt (u : U256) : uN u < 2 ^ 256 := by
 unfold uN
 have h0 := uWLt u 0; have h1 := uWLt u 1; have h2 := uWLt u 2; have h3 := uWLt u 3
 omega

private theorem gW (u : U256) (i : Std.Usize) (w : Std.U64)
  (h : math.u256_math.U256Muldiv.get_word u i = ok w) :
  i.val < 4 ∧ w.val = uW u i.val :=
 aIdx u i w h

private theorem aUpd (u : U256) (i : Std.Usize) (w : Std.U64)
  (a : Array Std.U64 4#usize)
  (h : Array.update u.items i w = ok a) :
  i.val < 4 ∧
  (∀ j : Nat, j < 4 → uW ⟨a⟩ j = if j = i.val then w.val else uW u j) := by
 unfold Array.update at h
 have hlen : u.items.val.length = 4 := u.items.property
 by_cases hi : i.val < 4
 ·
  have hi' : i.val < u.items.val.length := by omega
  have hget : u.items[i]? = some (u.items.val[i.val]'hi') := by
   change u.items.val[i.val]? = _
   exact List.getElem?_eq_getElem hi'
  rw [hget] at h; simp only [ok.injEq] at h; subst h
  have hval : (Array.from (n := 4#usize) (u.items.val.set i.val w) (by simp [hlen])).val = u.items.val.set i.val w :=
   Array.from_val _ _
  refine ⟨hi, fun j hj => ?_⟩
  have hj' : j < (u.items.val.set i.val w).length := by simp [hlen, hj]
  have hj0 : j < u.items.val.length := by omega
  simp only [uW, hval, List.getD, List.getElem?_eq_getElem hj',
   List.getElem?_eq_getElem hj0, Option.getD_some, List.getElem_set]
  by_cases hji : j = i.val
  · subst hji; simp
  ·
   have hij : i.val ≠ j := Ne.symm hji
   simp [hji, hij]
 ·
  have hget : u.items[i]? = none := by
   change u.items.val[i.val]? = none
   exact List.getElem?_eq_none (by omega)
  rw [hget] at h
  simp at h

private theorem uWOk (u u' : U256) (i : Std.Usize) (w : Std.U64)
  (h : math.u256_math.U256Muldiv.update_word u i w = ok u') :
  i.val < 4 ∧
  (∀ j : Nat, j < 4 → uW u' j = if j = i.val then w.val else uW u j) := by
 unfold math.u256_math.U256Muldiv.update_word at h
 obtain ⟨a, ha, h⟩ := bOk h; simp only [ok.injEq] at h; subst h
 exact aUpd u i w a ha

private theorem nwC : math.u256_math.NUM_WORDS.val = 4 := by
 simp [math.u256_math.NUM_WORDS]

private def uP (u : U256) : Nat → Nat
 | 0 => 0
 | s + 1 => uP u s + uW u s * 2 ^ (64 * s)

private theorem pow64_mul (a b c : Nat) (h : a = b + c) :
  2 ^ (64 * a) = 2 ^ (64 * b) * 2 ^ (64 * c) := by
 rw [← Nat.pow_add, h, Nat.mul_add]

private theorem u64_overflowing_sub_spec (x y : Std.U64) :
  let (r, ov) := core.num.U64.overflowing_sub x y
  (ov = true ↔ x.val < y.val) ∧
  r.val + y.val = x.val + (if ov then 2 ^ 64 else 0) := by
 dsimp only [core.num.U64.overflowing_sub, UScalar.overflowing_sub]; have hx : x.val < 2 ^ 64 := x.bv.isLt; have hy : y.val < 2 ^ 64 := y.bv.isLt
 have hov : BitVec.usubOverflow x.bv y.bv = decide (x.val < y.val) := by
  simp only [BitVec.usubOverflow, UScalar.val]
 have hr : (⟨x.bv - y.bv⟩ : Std.U64).val = (2 ^ 64 + x.val - y.val) % 2 ^ 64 := by
  simp only [UScalar.val, BitVec.toNat_sub]
  change (2 ^ 64 - y.val + x.val) % 2 ^ 64 = (2 ^ 64 + x.val - y.val) % 2 ^ 64
  congr 1; omega
 rw [hov, hr]
 by_cases hlt : x.val < y.val
 ·
  have hlt2 : 2 ^ 64 + x.val - y.val < 2 ^ 64 := by omega
  refine ⟨by simp [hlt], ?_⟩
  simp only [hlt, decide_true, ↓reduceIte]; rw [Nat.mod_eq_of_lt hlt2]; omega
 ·
  have h1 : 2 ^ 64 + x.val - y.val = 2 ^ 64 + (x.val - y.val) := by omega
  have hlt2 : x.val - y.val < 2 ^ 64 := by omega
  refine ⟨by simp [hlt], ?_⟩
  simp only [hlt, decide_false, bf, ↓reduceIte]; rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]; omega

private theorem u256_sub_ok (a b r : U256) (hle : uN b ≤ uN a)
  (h : a.sub b = ok r) : uN r = uN a - uN b := by
 unfold math.u256_math.U256Muldiv.sub at h
 obtain ⟨z0, hz0, h⟩ := bOk h
 unfold math.u256_math.U256Muldiv.sub_loop at h
 have hnw : math.u256_math.NUM_WORDS.val = 4 := nwC; have hind := loop_ok_induction
  (fun (it, res, c) => math.u256_math.U256Muldiv.sub_loop.body a b it res c)
  (fun (st : core.ops.range.Range Std.Usize × U256 × Std.U64) =>
   let (it, res, c) := st
   (rangeStart it).val ≤ 4 ∧ (rangeEnd it).val = 4 ∧ c.val ≤ 1 ∧
   uP res (rangeStart it).val + uP b (rangeStart it).val =
    uP a (rangeStart it).val + c.val * 2 ^ (64 * (rangeStart it).val))
  (fun res => ∃ c : Nat, c ≤ 1 ∧ uN res + uN b = uN a + c * 2 ^ 256)
  (fun st => 4 - (rangeStart st.1).val)
  (fun ⟨it, res, c⟩ cf ⟨hs4, he4, hc1, hinv⟩ hbody => by
   unfold math.u256_math.U256Muldiv.sub_loop.body at hbody
   obtain ⟨⟨o, it1⟩, hnext, hbody⟩ := bOk hbody; simp only [uncurry_apply_pair] at hbody; have hnr := range_next_ok it o it1 hnext
   rcases hnr with ⟨hlt, ho_eq, hs1, he1⟩ | ⟨hle_r, ho_eq, hit1⟩
   ·
    subst ho_eq
    set i := rangeStart it
    have hi4 : i.val < 4 := by omega
    obtain ⟨x, hx, hbody⟩ := bOk hbody; obtain ⟨y, hy, hbody⟩ := bOk hbody; obtain ⟨⟨t0, o0⟩, ho0, hbody⟩ := bOk hbody; simp only [lift, ok.injEq] at ho0; simp only [uncurry_apply_pair] at hbody
    obtain ⟨⟨t1, o1⟩, ho1, hbody⟩ := bOk hbody; simp only [lift, ok.injEq] at ho1; simp only [uncurry_apply_pair] at hbody; obtain ⟨res1, hres1, hbody⟩ := bOk hbody; have hx_w : x.val = uW a i.val := (gW a i x hx).2; have hy_w : y.val = uW b i.val := (gW b i y hy).2
    have hs0 := u64_overflowing_sub_spec x y; have hs1' := u64_overflowing_sub_spec t0 c; rw [ho0] at hs0; rw [ho1] at hs1'
    have hres1_pref : uP res1 (i.val + 1) = uP res i.val + t1.val * 2 ^ (64 * i.val) := by
     have hupd := (uWOk res res1 i t1 hres1).2
     have hup : uP res1 i.val = uP res i.val := by
      rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 by omega) with h0 | h1 | h2 | h3
      · simp [h0, uP]
      · simp [h1, uP, hupd 0 (by omega)]
      · simp [h2, uP, hupd 0 (by omega), hupd 1 (by omega)]
      · simp [h3, uP, hupd 0 (by omega), hupd 1 (by omega), hupd 2 (by omega)]
     have hw_i : uW res1 i.val = t1.val := by simpa using hupd i.val hi4
     rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 by omega) with h | h | h | h <;>
      simp [h, uP] at hup hw_i ⊢ <;> rw [hw_i] <;> linarith only [hup]
    have ha_pref : uP a (i.val + 1) = uP a i.val + x.val * 2 ^ (64 * i.val) := by
     rw [hx_w]; rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 by omega) with h | h | h | h <;>
      simp [h, uP]
    have hb_pref : uP b (i.val + 1) = uP b i.val + y.val * 2 ^ (64 * i.val) := by
     rw [hy_w]; rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 by omega) with h | h | h | h <;>
      simp [h, uP]
    have hstep : ∀ (c1 : Std.U64),
      (o0 = true → c1.val = 1) →
      (o0 = false → o1 = true → c1.val = 1) →
      (o0 = false → o1 = false → c1.val = 0) →
      c1.val ≤ 1 ∧
      uP res1 (rangeStart it1).val + uP b (rangeStart it1).val =
       uP a (rangeStart it1).val + c1.val * 2 ^ (64 * (rangeStart it1).val) := by
     intro c1 hc_t hc_ft hc_ff
     have hword : t1.val + y.val + c.val = x.val + c1.val * 2 ^ 64 := by
      cases o0 with
      | true =>
       have hc1v := hc_t rfl
       have hnot_o1 : o1 = false := by
        by_contra ho1t
        have ho1' : o1 = true := by cases o1 <;> simp_all
        have hlt1 : t0.val < c.val := hs1'.1.mp ho1'; have hlt0 : x.val < y.val := hs0.1.mp rfl; have hy_lt : y.val < 2 ^ 64 := y.bv.isLt; have h0eq := hs0.2; simp only [↓reduceIte] at h0eq
        omega
       rw [hnot_o1] at hs1'; have h0eq := hs0.2; simp only [↓reduceIte] at h0eq; have h1eq := hs1'.2; simp only [bf, ↓reduceIte] at h1eq; rw [hc1v]; omega
      | false =>
       have h0eq := hs0.2; simp only [bf, ↓reduceIte] at h0eq
       cases o1 with
       | true =>
        have hc1v := hc_ft rfl rfl; have h1eq := hs1'.2; simp only [↓reduceIte] at h1eq; rw [hc1v]; omega
       | false =>
        have hc1v := hc_ff rfl rfl; have h1eq := hs1'.2; simp only [bf, ↓reduceIte] at h1eq; rw [hc1v]; omega
     have hc1_le : c1.val ≤ 1 := by
      cases o0 <;> cases o1 <;> first | exact le_of_eq (hc_t rfl) | exact le_of_eq (hc_ft rfl rfl) | (rw [hc_ff rfl rfl]; omega)
     refine ⟨hc1_le, ?_⟩
     have hpow : 2 ^ (64 * (i.val + 1)) = 2 ^ 64 * 2 ^ (64 * i.val) :=
      pow64_mul (i.val + 1) 1 i.val (by omega)
     rw [hs1, hres1_pref, ha_pref, hb_pref, hpow]; have hwm := congrArg (· * 2 ^ (64 * i.val)) hword
     linarith only [hinv, hwm,
      show (t1.val + y.val + c.val) * 2 ^ (64 * i.val) =
       t1.val * 2 ^ (64 * i.val) + y.val * 2 ^ (64 * i.val) + c.val * 2 ^ (64 * i.val) by ring,
      show (x.val + c1.val * 2 ^ 64) * 2 ^ (64 * i.val) =
       x.val * 2 ^ (64 * i.val) + c1.val * (2 ^ 64 * 2 ^ (64 * i.val)) by ring]
    have hdec : 4 - (rangeStart it1).val < 4 - (rangeStart it).val := by
     change (rangeStart it1).val = (rangeStart it).val + 1 at hs1
     change (rangeStart it).val < 4 at hi4; omega
    split at hbody
    ·
     rename_i ho0t
     simp only [ok.injEq] at hbody; subst hbody; have ⟨hc1_le, hinv1⟩ := hstep 1#u64 (fun _ => rfl) (fun h => by cases h.symm.trans ho0t) (fun h => by cases h.symm.trans ho0t)
     exact ⟨⟨by omega, by rw [he1]; exact he4, hc1_le, hinv1⟩, hdec⟩
    ·
     rename_i ho0f
     have ho0f' : o0 = false := by cases o0 <;> simp_all
     split at hbody
     ·
      rename_i ho1t
      simp only [ok.injEq] at hbody; subst hbody; have ⟨hc1_le, hinv1⟩ := hstep 1#u64 (fun h => by cases ho0f'.symm.trans h) (fun _ _ => rfl) (fun _ h => by cases h.symm.trans ho1t)
      exact ⟨⟨by omega, by rw [he1]; exact he4, hc1_le, hinv1⟩, hdec⟩
     ·
      rename_i ho1f
      have ho1f' : o1 = false := by cases o1 <;> simp_all
      simp only [ok.injEq] at hbody; subst hbody; have ⟨hc1_le, hinv1⟩ := hstep 0#u64 (fun h => by cases ho0f'.symm.trans h) (fun _ h => by cases ho1f'.symm.trans h) (fun _ _ => rfl)
      exact ⟨⟨by omega, by rw [he1]; exact he4, hc1_le, hinv1⟩, hdec⟩
   ·
    subst ho_eq; simp only [ok.injEq] at hbody; subst hbody; have hs_eq : (rangeStart it).val = 4 := by omega
    rw [hs_eq] at hinv
    have hpeq : ∀ u, uP u 4 = uN u := fun u => by simp [uP, uN]
    rw [hpeq, hpeq, hpeq] at hinv
    exact ⟨c.val, hc1, hinv⟩)
  (core.ops.range.Range.mk 0#usize math.u256_math.NUM_WORDS, z0, 0#u64) r
  ⟨by decide, hnw, by decide, by simp [uP, rangeStart]⟩ h
 obtain ⟨c, hc1, heq⟩ := hind; have hr_lt := uNLt r; have ha_lt := uNLt a
 have hc0 : c = 0 := by
  by_contra hne
  have hc_eq : c = 1 := by omega
  rw [hc_eq, one_mul] at heq
  have : uN a + 2 ^ 256 < 2 ^ 256 + uN a := by
   have h1 : uN r + uN b < 2 ^ 256 + uN a := Nat.add_lt_add_of_lt_of_le hr_lt hle; rw [heq] at h1; exact h1
  omega
 rw [hc0, zero_mul, add_zero] at heq
 exact Nat.eq_sub_of_add_eq heq

private theorem get_next_sqrt_price_from_a_output_spec
  (p L : Std.U128) (amount : Std.U64) (p_next : Std.U128) (hp_pos : 0 < p.val)
  (h : math.token_math.get_next_sqrt_price_from_a_round_up p L amount false =
   ok (Ok p_next)) :
  p.val ≤ p_next.val ∧
  (amount.val = 0 → p_next.val = p.val) ∧
  (0 < amount.val →
   p.val * amount.val < L.val * 2 ^ 64 ∧
   p_next.val * (L.val * 2 ^ 64 - p.val * amount.val) <
    L.val * p.val * 2 ^ 64 + (L.val * 2 ^ 64 - p.val * amount.val)) := by
 unfold math.token_math.get_next_sqrt_price_from_a_round_up at h
 split at h
 ·
  rename_i ham0
  simp only [ok.injEq, Ok.injEq] at h; subst h; have ham_v : amount.val = 0 := congrArg UScalar.val ham0
  exact ⟨le_refl _, fun _ => rfl, fun hpos => by omega⟩
 ·
  rename_i ham_ne0
  have ham_pos : 0 < amount.val := by
   have : amount.val ≠ 0 := fun hz => ham_ne0 (UScalar.eq_of_val_eq hz)
   omega
  obtain ⟨i, hi, h⟩ := bOk h; simp only [lift, ok.injEq] at hi; subst hi; obtain ⟨prod, hprod, h⟩ := bOk h
  have hprod_val : uN prod = p.val * amount.val := by
   rw [mul_u256_ok p _ prod hprod, c64]
  obtain ⟨um, hum, h⟩ := bOk h; have hum_val : uN um = L.val * p.val := mul_u256_ok L p um hum; obtain ⟨o, ho, h⟩ := bOk h; obtain ⟨r, hr, h⟩ := bOk h; obtain ⟨cf, hcf, h⟩ := bOk h
  cases o with
  | none =>
   simp [core.option.Option.ok_or] at hr; subst hr
   simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; subst hcf
   exact False.elim (frNe h)
  | some num =>
   simp [core.option.Option.ok_or] at hr; subst hr
   simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; subst hcf
   have hnum_val : uN num = L.val * p.val * 2 ^ 64 := by
    rw [u256_checked_shift_word_left_ok um num ho, hum_val]
   obtain ⟨um1, hum1, h⟩ := bOk h
   obtain ⟨lshl,hlshl,h⟩ := bOk h
   rw [OrcaPrep.packExact] at hum1
   have packed : OrcaPrep.packed L = um1 := by simpa using hum1
   rw [← packed] at hlshl
   have hlshl_val : uN lshl = L.val * 2^64 := by
    simpa only [limbEncoding] using OrcaSwap.packedWordShift _ _ hlshl
   simp only [bf, ↓reduceIte] at h; obtain ⟨b, hb, h⟩ := bOk h
   cases b with
   | true => simp at h
   | false =>
    simp only [bf, ↓reduceIte] at h
    have hlt_den : p.val * amount.val < L.val * 2 ^ 64 := by
     have := u256_lte_false_spec lshl prod hb
     rwa [hlshl_val, hprod_val] at this
    obtain ⟨den, hden, h⟩ := bOk h
    have hden_val : uN den = L.val * 2 ^ 64 - p.val * amount.val := by
     have := u256_sub_ok lshl prod den (by rw [hlshl_val, hprod_val]; exact Nat.le_of_lt hlt_den) hden
     rwa [hlshl_val, hprod_val] at this
    obtain ⟨r1, hr1, h⟩ := bOk h; obtain ⟨cf1, hcf1, h⟩ := bOk h
    cases cf1 with
    | Break res => exact False.elim (frNe h)
    | Continue val1 =>
     dsimp only at h; have hr1_ok := tbOk hcf1; rw [hr1_ok] at hr1; obtain ⟨hden_pos, _, hceil⟩ := drU256 num den true val1 hr1; obtain ⟨hceil_lo, hceil_hi⟩ := hceil rfl; rw [hnum_val, hden_val] at hceil_lo hceil_hi; rw [hden_val] at hden_pos
     split at h
     · simp at h
     ·
      split at h
      · simp at h
      ·
       simp only [ok.injEq, Ok.injEq] at h; subst h
       have hp_le : p.val ≤ val1.val := by
        have hlt1 : p.val * (L.val * 2 ^ 64 - p.val * amount.val) < L.val * p.val * 2 ^ 64 := by
         have hpa_pos : 0 < p.val * (p.val * amount.val) :=
          Nat.mul_pos hp_pos (Nat.mul_pos hp_pos ham_pos)
         have hsub := Nat.sub_add_cancel (Nat.le_of_lt hlt_den)
         have heq : p.val * (L.val * 2 ^ 64 - p.val * amount.val) + p.val * (p.val * amount.val) =
           L.val * p.val * 2 ^ 64 := by
          calc p.val * (L.val * 2 ^ 64 - p.val * amount.val) + p.val * (p.val * amount.val)
            = p.val * ((L.val * 2 ^ 64 - p.val * amount.val) + p.val * amount.val) := by ring
           _ = p.val * (L.val * 2 ^ 64) := by rw [hsub]
           _ = L.val * p.val * 2 ^ 64 := by ring
         linarith only [hpa_pos, heq]
        have hlt2 : p.val * (L.val * 2 ^ 64 - p.val * amount.val) <
          val1.val * (L.val * 2 ^ 64 - p.val * amount.val) := lt_of_lt_of_le hlt1 hceil_lo
        exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right hlt2)
       exact ⟨hp_le, fun h0 => by omega, fun _ => ⟨hlt_den, hceil_hi⟩⟩

private theorem uSub {ty : UScalarTy} {x y z : UScalar ty}
  (h : x - y = ok z) : y.val ≤ x.val ∧ z.val = x.val - y.val := by
 have hspec := UScalar.sub_equiv x y; rw [h] at hspec; simp only [Result.match.ok] at hspec
 exact ⟨hspec.1, by omega⟩

theorem increasing_price_order_spec (p0 p1 lo hi : Std.U128)
  (h : math.token_math.increasing_price_order p0 p1 = ok (lo, hi)) :
  lo.val = min p0.val p1.val ∧ hi.val = max p0.val p1.val := by
 unfold math.token_math.increasing_price_order at h
 split at h
 ·
  rename_i hgt
  simp only [ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  have : p1.val < p0.val := hgt
  omega
 ·
  rename_i hle
  simp only [ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  have : p0.val ≤ p1.val := Nat.not_lt.mp hle
  omega

theorem tgDB
  (p0 p1 L : Std.U128) (round_up : Bool) (v : Std.U64)
  (h : math.token_math.try_get_amount_delta_b p0 p1 L round_up =
   ok (Ok (math.token_math.AmountDeltaU64.Valid v))) :
  let dp := max p0.val p1.val - min p0.val p1.val
  (round_up = false → v.val * 2 ^ 64 ≤ L.val * dp ∧ L.val * dp < (v.val + 1) * 2 ^ 64) ∧
  (round_up = true → L.val * dp ≤ v.val * 2 ^ 64 ∧ v.val * 2 ^ 64 < L.val * dp + 2 ^ 64) := by
  rw [OrcaSwap.tokenBRounded _ _ _ _ _ h]
  exact OrcaSwap.roundingWindow _ _ (by decide) _

private theorem try_get_amount_delta_b_lte_false
  (p0 p1 L : Std.U128) (round_up : Bool) (val : math.token_math.AmountDeltaU64) (limit : Std.U64)
  (h : math.token_math.try_get_amount_delta_b p0 p1 L round_up = ok (Ok val))
  (hlte : val.lte limit = ok false) :
  let dp := max p0.val p1.val - min p0.val p1.val
  (round_up = true → limit.val * 2 ^ 64 < L.val * dp) ∧
  (round_up = false → (limit.val + 1) * 2 ^ 64 ≤ L.val * dp) := by
 cases val with
 | Valid v =>
  simp only [math.token_math.AmountDeltaU64.lte, ok.injEq, decide_eq_false_iff_not] at hlte; have hlt : limit.val < v.val := by have : ¬ (v.val ≤ limit.val) := hlte; omega
  obtain ⟨hdn, hup⟩ := tgDB p0 p1 L round_up v h
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  ·
   have hhi := (hup hr).2; have hle : (limit.val + 1) * 2 ^ 64 ≤ v.val * 2 ^ 64 := Nat.mul_le_mul_right _ hlt; have heq : (limit.val + 1) * 2 ^ 64 = limit.val * 2 ^ 64 + 2 ^ 64 := by ring
   linarith only [hhi, hle, heq]
  ·
   have hlo := (hdn hr).1
   exact le_trans (Nat.mul_le_mul_right _ hlt) hlo
 | ExceedsMax e =>
  unfold math.token_math.try_get_amount_delta_b at h
  obtain ⟨⟨lo, hi⟩, hord, h⟩ := bOk h; simp only [uncurry_apply_pair] at h; obtain ⟨hlo, hhi⟩ := increasing_price_order_spec p0 p1 lo hi hord; obtain ⟨n1, hsub, h⟩ := bOk h; have hn1 : n1.val = max p0.val p1.val - min p0.val p1.val := by rw [(uSub hsub).2, hlo, hhi]
  split at h
  · simp at h
  ·
   split at h
   · simp at h
   ·
    obtain ⟨o, ho, h⟩ := bOk h; simp only [lift, ok.injEq] at ho
    cases o with
    | none =>
     have hmul := core.num.checked_mul_UScalar_bv_spec L n1
     change core.num.checked_mul_UScalar L n1 = none at ho
     rw [ho] at hmul
     have hge : 2 ^ 128 ≤ L.val * n1.val := by
      have h1 : UScalar.max .U128 < L.val * n1.val := hmul; have hmax : UScalar.max .U128 = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]
      omega
     rw [hn1] at hge; have hlim : limit.val + 1 ≤ 2 ^ 64 := limit.bv.isLt; have h128 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← Nat.pow_add]
     have hle1 : (limit.val + 1) * 2 ^ 64 ≤ L.val * (max p0.val p1.val - min p0.val p1.val) :=
      le_trans (by rw [← h128]; exact Nat.mul_le_mul_right _ hlim) hge
     refine ⟨fun _ => ?_, fun _ => hle1⟩
     have heq : (limit.val + 1) * 2 ^ 64 = limit.val * 2 ^ 64 + 2 ^ 64 := by ring
     linarith only [hle1, heq, show 0 < 2 ^ 64 by positivity]
    | some p =>
     have hmul := core.num.checked_mul_UScalar_bv_spec L n1
     change core.num.checked_mul_UScalar L n1 = some p at ho
     rw [ho] at hmul; have hp_eq : p.val = L.val * (max p0.val p1.val - min p0.val p1.val) := by rw [hmul.2.1, hn1]
     obtain ⟨i, hshr, h⟩ := bOk h; obtain ⟨res, hcast, h⟩ := bOk h; simp only [lift, ok.injEq] at hcast; subst hcast; obtain ⟨sr, hsr, h⟩ := bOk h
     cases sr with
     | false =>
      simp only [bf, ↓reduceIte] at h; simp at h
     | true =>
      simp only [↓reduceIte] at h
      split at h
      ·
       rename_i hmax
       cases round_up with
       | false => simp at hsr
       | true =>
        simp only [↓reduceIte] at hsr; obtain ⟨i1, hi1, hsr⟩ := bOk hsr; simp only [lift, ok.injEq] at hi1; subst hi1; simp only [ok.injEq, decide_eq_true_eq] at hsr
        have hi_val : i.val = p.val / 2 ^ 64 := by
         change UScalar.shiftRight_UScalar p math.bit_math.Q64_RESOLUTION = ok i at hshr
         simp only [UScalar.shiftRight_UScalar, UScalar.shiftRight, math.bit_math.Q64_RESOLUTION] at hshr
         split at hshr
         ·
          simp only [ok.injEq] at hshr; subst hshr
          change (p.bv.ushiftRight 64).toNat = p.bv.toNat / 2 ^ 64
          simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
         · simp at hshr
        have hi_lt : i.val < 2 ^ 64 := by
         rw [hi_val]; exact Nat.div_lt_of_lt_mul (by
          have hp_lt : p.val < 2 ^ 128 := p.bv.isLt; have h128 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← Nat.pow_add]
          rwa [h128])
        have hres_eq : (UScalar.cast .U64 i).val = i.val := uscalar_cast_val_of_lt (ty1 := .U64) i hi_lt
        have hmax_v : i.val = 2 ^ 64 - 1 := by
         have h1 : (UScalar.cast .U64 i).val = core.num.U64.MAX.val := congrArg UScalar.val hmax; have h2 : core.num.U64.MAX.val = 2 ^ 64 - 1 := by decide
         omega
        have hmod_pos : 0 < p.val % 2 ^ 64 := by
         have hmask : (p &&& math.bit_math.Q64_MASK).val = p.val % 2 ^ 64 := by
          simp only [UScalar.val, HAnd.hAnd, AndOp.and, UScalar.and,
           math.bit_math.Q64_MASK]
          change (p.bv &&& BitVec.ofNat 128 (2 ^ 64 - 1)).toNat = p.bv.toNat % 2 ^ 64
          rw [BitVec.toNat_and, BitVec.toNat_ofNat]
          exact Nat.and_two_pow_sub_one_eq_mod p.bv.toNat 64
         have hgt0 : 0 < (p &&& math.bit_math.Q64_MASK).val := hsr
         omega
        have hdm := Nat.div_add_mod p.val (2 ^ 64)
        have hlim : limit.val ≤ 2 ^ 64 - 1 := by
         have hlt_lim : limit.val < 2 ^ 64 := limit.bv.isLt
         omega
        refine ⟨fun _ => ?_, fun hc => by cases hc⟩
        rw [← hp_eq, ← hdm, ← hi_val, hmax_v]
        have hle : limit.val * 2 ^ 64 ≤ 2 ^ 64 * (2 ^ 64 - 1) := by
         rw [Nat.mul_comm (2 ^ 64)]; exact Nat.mul_le_mul_right _ hlim
        omega
      · obtain ⟨_, _, h⟩ := bOk h; simp at h

private theorem u256_is_zero_ok (u : U256) (b : Bool)
  (h : math.u256_math.U256Muldiv.is_zero u = ok b) :
  b = true ↔ uN u = 0 := by
  rw [OrcaSwap.zeroTest] at h
  have hb : decide (OrcaPrep.wordsValue u = 0) = b := by simpa using h
  simp [← hb,limbEncoding]

private theorem u256_try_into_u128_ok (u : U256) (v : Std.U128)
  (h : math.u256_math.U256Muldiv.try_into_u128 u = ok (Ok v)) :
  uN u = v.val := by
  simpa only [limbEncoding] using (OrcaSwap.narrow256 h).symm

private theorem u256_add_ok (a b c : U256)
  (h : math.u256_math.U256Muldiv.add a b = ok c) :
  uN c = (uN a + uN b) % 2 ^ 256 := by
  simpa only [limbEncoding] using OrcaSwap.addFourWords _ _ _ h

private theorem u256_div_ok (self divisor q r : U256) (return_remainder : Bool)
  (h : math.u256_math.U256Muldiv.div self divisor return_remainder = ok (q, r)) :
  0 < uN divisor ∧
  uN q = uN self / uN divisor ∧
  (return_remainder = true → uN r = uN self % uN divisor) := by
  simp only [limbEncoding]
  have qr := OrcaPrep.publicDivisionExact self divisor return_remainder q r h
  refine ⟨?_,qr.1,?_⟩
  · apply Nat.pos_of_ne_zero
    intro zero
    rw [OrcaPrep.publicZeroDivisor _ _ _ zero] at h
    simp at h
  · rintro rfl
    simpa using qr.2

private theorem u256_div_add_one_no_wrap {n d : Nat} (hn : n < 2 ^ 256) (hd : 0 < d) (hrem : n % d ≠ 0) :
  n / d + 1 < 2 ^ 256 := by
 have hd_ge2 : 2 ≤ d := by
  by_contra hlt
  have hd1 : d = 1 := by omega
  rw [hd1, Nat.mod_one] at hrem
  exact hrem rfl
 have hq_le : n / d ≤ n / 2 := Nat.div_le_div_left hd_ge2 (by omega); have hpow : 2 ^ 256 = 2 * 2 ^ 255 := by rw [Nat.pow_succ, Nat.mul_comm]
 have h255 : n / 2 < 2 ^ 255 := Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hn); have hpos : 0 < 2 ^ 255 := Nat.pos_of_ne_zero (by positivity)
 calc n / d + 1 ≤ n / 2 + 1 := Nat.add_le_add_right hq_le 1
  _ ≤ 2 ^ 255 := h255
  _ < 2 ^ 255 + 2 ^ 255 := Nat.lt_add_of_pos_right hpos
  _ = 2 ^ 256 := by rw [hpow, Nat.two_mul]

theorem tgDA
  (p0 p1 L : Std.U128) (round_up : Bool) (v : Std.U64)
  (h : math.token_math.try_get_amount_delta_a p0 p1 L round_up =
   ok (Ok (math.token_math.AmountDeltaU64.Valid v))) :
  let p_lo := min p0.val p1.val
  let p_hi := max p0.val p1.val
  let dp := p_hi - p_lo
  0 < p_hi * p_lo ∧
  (round_up = false →
   v.val * (p_hi * p_lo) ≤ L.val * dp * 2 ^ 64 ∧
   L.val * dp * 2 ^ 64 < (v.val + 1) * (p_hi * p_lo)) ∧
  (round_up = true →
   L.val * dp * 2 ^ 64 ≤ v.val * (p_hi * p_lo) ∧
   v.val * (p_hi * p_lo) < L.val * dp * 2 ^ 64 + p_hi * p_lo) := by
  obtain ⟨hd,hv⟩ := OrcaSwap.tokenARounded _ _ _ _ _ h
  exact ⟨hd, hv ▸ OrcaSwap.roundingWindow _ _ hd _⟩

private theorem u256_try_into_u128_err_ge (u : U256) (e : errors.ErrorCode)
  (h : u.try_into_u128 = ok (Err e)) : 2 ^ 128 ≤ uN u := by
  rw [limbEncoding]
  by_contra! small
  obtain ⟨v,okv,_⟩ := OrcaPrep.toU128Exact u small
  rw [h] at okv
  simp at okv

private theorem try_get_amount_delta_a_lte_false
  (p0 p1 L : Std.U128) (round_up : Bool) (val : math.token_math.AmountDeltaU64) (limit : Std.U64)
  (h : math.token_math.try_get_amount_delta_a p0 p1 L round_up = ok (Ok val))
  (hlte : val.lte limit = ok false) :
  let p_lo := min p0.val p1.val
  let p_hi := max p0.val p1.val
  let dp := p_hi - p_lo
  0 < p_hi * p_lo ∧
  (round_up = true → limit.val * (p_hi * p_lo) < L.val * dp * 2 ^ 64) ∧
  (round_up = false → (limit.val + 1) * (p_hi * p_lo) ≤ L.val * dp * 2 ^ 64) := by
 cases val with
 | Valid v =>
  simp only [math.token_math.AmountDeltaU64.lte, ok.injEq, decide_eq_false_iff_not] at hlte; have hlt : limit.val < v.val := by have : ¬ (v.val ≤ limit.val) := hlte; omega
  obtain ⟨hpos, hdn, hup⟩ := tgDA p0 p1 L round_up v h
  refine ⟨hpos, fun hr => ?_, fun hr => ?_⟩
  ·
   have hhi := (hup hr).2
   have hle : (limit.val + 1) * (max p0.val p1.val * min p0.val p1.val) ≤
     v.val * (max p0.val p1.val * min p0.val p1.val) := Nat.mul_le_mul_right _ hlt
   have heq : (limit.val + 1) * (max p0.val p1.val * min p0.val p1.val) =
     limit.val * (max p0.val p1.val * min p0.val p1.val) + (max p0.val p1.val * min p0.val p1.val) := by ring
   linarith only [hhi, hle, heq]
  · exact le_trans (Nat.mul_le_mul_right _ hlt) (hdn hr).1
 | ExceedsMax e =>
  unfold math.token_math.try_get_amount_delta_a at h
  obtain ⟨⟨lo, hi⟩, hord, h⟩ := bOk h; simp only [uncurry_apply_pair] at h; obtain ⟨hlo, hhi⟩ := increasing_price_order_spec p0 p1 lo hi hord; obtain ⟨dp_u128, hsub, h⟩ := bOk h
  have hdp_val : dp_u128.val = max p0.val p1.val - min p0.val p1.val := by
   rw [(uSub hsub).2, hlo, hhi]
  obtain ⟨um, hum, h⟩ := bOk h; have hum_val : uN um = L.val * dp_u128.val := mul_u256_ok L dp_u128 um hum; obtain ⟨o, ho, h⟩ := bOk h; obtain ⟨r, hr, h⟩ := bOk h; obtain ⟨cf, hcf, h⟩ := bOk h
  cases o with
  | none =>
   simp [core.option.Option.ok_or] at hr; subst hr
   simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; subst hcf
   exact False.elim (frNe h)
  | some num =>
   simp [core.option.Option.ok_or] at hr; subst hr
   simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; subst hcf
   have hnum_val : uN num = L.val * (max p0.val p1.val - min p0.val p1.val) * 2 ^ 64 := by
    rw [u256_checked_shift_word_left_ok um num ho, hum_val, hdp_val]
   obtain ⟨den, hden, h⟩ := bOk h
   have hden_val : uN den = max p0.val p1.val * min p0.val p1.val := by
    rw [mul_u256_ok hi lo den hden, hhi, hlo]
   obtain ⟨⟨q, rem⟩, hdiv, h⟩ := bOk h; simp only [uncurry_apply_pair] at h; obtain ⟨hden_pos, hq_eq, hrem_eq⟩ := u256_div_ok num den q rem round_up hdiv; obtain ⟨res_u128, hres_u128, h⟩ := bOk h
   have hres_ge : ∀ (u : U256), u.try_into_u128 = ok res_u128 → 2 ^ 64 ≤ uN u := by
    intro u hu
    cases res_u128 with
    | Err e1 =>
     have h128 := u256_try_into_u128_err_ge u e1 hu
     exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) h128
    | Ok r1 =>
     obtain ⟨i, hi_c, h⟩ := bOk h; simp only [lift, ok.injEq] at hi_c; subst hi_c
     split at h
     ·
      rename_i hgt
      have hr1_eq := u256_try_into_u128_ok u r1 hu
      have hmax : (UScalar.cast .U128 core.num.U64.MAX).val = 2 ^ 64 - 1 := by
       rw [c64]; decide
      have hgt' : (UScalar.cast .U128 core.num.U64.MAX).val < r1.val := hgt
      omega
     · obtain ⟨_, _, h⟩ := bOk h; simp at h
   have hlim : limit.val + 1 ≤ 2 ^ 64 := limit.bv.isLt; have hdm := Nat.div_add_mod (uN num) (uN den); have hlt := Nat.mod_lt (uN num) hden_pos; rw [hden_val] at hden_pos; rw [hnum_val, hden_val] at hq_eq hrem_eq hdm hlt
   cases round_up with
   | false =>
    simp only [bf, ↓reduceIte] at hres_u128; have hq_ge : limit.val + 1 ≤ uN q := le_trans hlim (hres_ge q hres_u128)
    refine ⟨hden_pos, (fun hc => by cases hc), fun _ => ?_⟩
    calc (limit.val + 1) * (max p0.val p1.val * min p0.val p1.val)
      ≤ uN q * (max p0.val p1.val * min p0.val p1.val) := Nat.mul_le_mul_right _ hq_ge
     _ = (max p0.val p1.val * min p0.val p1.val) *
       (L.val * (max p0.val p1.val - min p0.val p1.val) * 2 ^ 64 /
        (max p0.val p1.val * min p0.val p1.val)) := by rw [hq_eq, Nat.mul_comm]
     _ ≤ L.val * (max p0.val p1.val - min p0.val p1.val) * 2 ^ 64 := Nat.mul_div_le _ _
   | true =>
    simp only [↓reduceIte] at hres_u128; obtain ⟨b, hb, hres_u128⟩ := bOk hres_u128; have hb_iff : b = true ↔ uN rem = 0 := u256_is_zero_ok rem b hb; have hrem_mod := hrem_eq rfl
    refine ⟨hden_pos, fun _ => ?_, fun hc => by cases hc⟩
    cases b with
    | true =>
     simp only [↓reduceIte] at hres_u128; have hq_ge : limit.val + 1 ≤ uN q := le_trans hlim (hres_ge q hres_u128)
     have hrem0 : L.val * (max p0.val p1.val - min p0.val p1.val) * 2 ^ 64 %
       (max p0.val p1.val * min p0.val p1.val) = 0 := by rw [← hrem_mod]; exact hb_iff.mp rfl
     rw [hrem0, add_zero] at hdm
     have hle1 : (limit.val + 1) * (max p0.val p1.val * min p0.val p1.val) ≤
       L.val * (max p0.val p1.val - min p0.val p1.val) * 2 ^ 64 := by
      rw [← hdm, Nat.mul_comm (max p0.val p1.val * min p0.val p1.val), ← hq_eq]
      exact Nat.mul_le_mul_right _ hq_ge
     have heq : (limit.val + 1) * (max p0.val p1.val * min p0.val p1.val) =
       limit.val * (max p0.val p1.val * min p0.val p1.val) + (max p0.val p1.val * min p0.val p1.val) := by ring
     linarith only [hle1, heq, hden_pos]
    | false =>
     simp only [bf, ↓reduceIte] at hres_u128; obtain ⟨one, hone, hres_u128⟩ := bOk hres_u128; obtain ⟨um2, hum2, hres_u128⟩ := bOk hres_u128
     have hone_val : uN one = 1 := by
      rw [OrcaPrep.packExact] at hone
      have packed : OrcaPrep.packed 1#u128 = one := by simpa using hone
      simp only [← packed,limbEncoding,OrcaPrep.packedValue]
      rfl
     have hrem_ne : L.val * (max p0.val p1.val - min p0.val p1.val) * 2 ^ 64 %
       (max p0.val p1.val * min p0.val p1.val) ≠ 0 := by
      intro h0; rw [← hrem_mod] at h0; exact Bool.false_ne_true (hb_iff.mpr h0)
     have hnowrap := u256_div_add_one_no_wrap (by rw [← hnum_val]; exact uNLt num) hden_pos hrem_ne
     have hum2_eq : uN um2 = L.val * (max p0.val p1.val - min p0.val p1.val) * 2 ^ 64 /
       (max p0.val p1.val * min p0.val p1.val) + 1 := by
      rw [u256_add_ok q one um2 hum2, hq_eq, hone_val, Nat.mod_eq_of_lt hnowrap]
     have hge1 : limit.val + 1 ≤ uN um2 := le_trans hlim (hres_ge um2 hres_u128); rw [hum2_eq] at hge1
     have hq_ge : limit.val ≤ L.val * (max p0.val p1.val - min p0.val p1.val) * 2 ^ 64 /
       (max p0.val p1.val * min p0.val p1.val) := by omega
     have hpos_rem : 0 < L.val * (max p0.val p1.val - min p0.val p1.val) * 2 ^ 64 %
       (max p0.val p1.val * min p0.val p1.val) := Nat.pos_of_ne_zero hrem_ne
     calc limit.val * (max p0.val p1.val * min p0.val p1.val)
       ≤ (L.val * (max p0.val p1.val - min p0.val p1.val) * 2 ^ 64 /
         (max p0.val p1.val * min p0.val p1.val)) * (max p0.val p1.val * min p0.val p1.val) :=
        Nat.mul_le_mul_right _ hq_ge
      _ = (max p0.val p1.val * min p0.val p1.val) *
        (L.val * (max p0.val p1.val - min p0.val p1.val) * 2 ^ 64 /
         (max p0.val p1.val * min p0.val p1.val)) := Nat.mul_comm _ _
      _ < (max p0.val p1.val * min p0.val p1.val) *
        (L.val * (max p0.val p1.val - min p0.val p1.val) * 2 ^ 64 /
         (max p0.val p1.val * min p0.val p1.val)) +
        L.val * (max p0.val p1.val - min p0.val p1.val) * 2 ^ 64 %
         (max p0.val p1.val * min p0.val p1.val) := Nat.lt_add_of_pos_right hpos_rem
      _ = L.val * (max p0.val p1.val - min p0.val p1.val) * 2 ^ 64 := hdm

theorem next_price_between_of_lte_false
  (p target L : Std.U128) (limit : Std.U64) (exact_in a_to_b : Bool)
  (val : math.token_math.AmountDeltaU64) (p_next : Std.U128)
  (hp_pos : 0 < p.val)
  (hdir : if a_to_b then target.val ≤ p.val else p.val ≤ target.val)
  (htry : math.swap_math.try_get_amount_fixed_delta p target L exact_in a_to_b =
   ok (Ok val))
  (hlte : val.lte limit = ok false)
  (hnext : math.token_math.get_next_sqrt_price p L limit exact_in a_to_b =
   ok (Ok p_next)) :
  if a_to_b then target.val ≤ p_next.val ∧ p_next.val ≤ p.val
  else p.val ≤ p_next.val ∧ p_next.val ≤ target.val := by
 unfold math.swap_math.try_get_amount_fixed_delta at htry
 unfold math.token_math.get_next_sqrt_price at hnext
 cases exact_in <;> cases a_to_b
 ·
  simp only [bf, ↓reduceIte] at hdir htry hnext ⊢; obtain ⟨hpos, _, hdn⟩ := try_get_amount_delta_a_lte_false p target L false val limit htry hlte; have hlo_ge := hdn rfl
  rw [Nat.min_eq_left hdir, Nat.max_eq_right hdir] at hlo_ge; obtain ⟨hp_le, h0, hpos_a⟩ := get_next_sqrt_price_from_a_output_spec p L limit p_next hp_pos hnext
  refine ⟨hp_le, ?_⟩
  by_cases hlim0 : limit.val = 0
  · rw [h0 hlim0]; exact hdir
  ·
   obtain ⟨hlt_den, hceil_hi⟩ := hpos_a (by omega)
   by_contra hgt
   have hle_pn : target.val + 1 ≤ p_next.val := by omega
   have h1 : (target.val + 1) * (L.val * 2 ^ 64 - p.val * limit.val) <
     L.val * p.val * 2 ^ 64 + (L.val * 2 ^ 64 - p.val * limit.val) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hle_pn) hceil_hi
   have heq1 : (target.val + 1) * (L.val * 2 ^ 64 - p.val * limit.val) =
     target.val * (L.val * 2 ^ 64 - p.val * limit.val) + (L.val * 2 ^ 64 - p.val * limit.val) := by ring
   have h2 : target.val * (L.val * 2 ^ 64 - p.val * limit.val) < L.val * p.val * 2 ^ 64 := by
    linarith only [h1, heq1]
   have hsub1 := Nat.sub_add_cancel (Nat.le_of_lt hlt_den); have hsub2 := Nat.sub_add_cancel hdir
   have h3 : L.val * (target.val - p.val) * 2 ^ 64 < limit.val * (target.val * p.val) := by
    have eA : target.val * (L.val * 2 ^ 64 - p.val * limit.val) + limit.val * (target.val * p.val) =
      target.val * (L.val * 2 ^ 64) := by
     calc target.val * (L.val * 2 ^ 64 - p.val * limit.val) + limit.val * (target.val * p.val)
       = target.val * ((L.val * 2 ^ 64 - p.val * limit.val) + p.val * limit.val) := by ring
      _ = target.val * (L.val * 2 ^ 64) := by rw [hsub1]
    have eB : L.val * (target.val - p.val) * 2 ^ 64 + L.val * p.val * 2 ^ 64 =
      target.val * (L.val * 2 ^ 64) := by
     calc L.val * (target.val - p.val) * 2 ^ 64 + L.val * p.val * 2 ^ 64
       = L.val * ((target.val - p.val) + p.val) * 2 ^ 64 := by ring
      _ = L.val * target.val * 2 ^ 64 := by rw [hsub2]
      _ = target.val * (L.val * 2 ^ 64) := by ring
    linarith only [h2, eA, eB]
   have h4 : limit.val * (target.val * p.val) < (limit.val + 1) * (target.val * p.val) := by
    have heq : (limit.val + 1) * (target.val * p.val) =
      limit.val * (target.val * p.val) + target.val * p.val := by ring
    rw [Nat.min_eq_left hdir, Nat.max_eq_right hdir] at hpos
    linarith only [heq, hpos]
   linarith only [hlo_ge, h3, h4]
 ·
  simp only [Bool.true_eq_false, bf, ↓reduceIte] at hdir htry hnext ⊢; have hlo_ge := (try_get_amount_delta_b_lte_false p target L false val limit htry hlte).2 rfl
  rw [Nat.min_eq_right hdir, Nat.max_eq_left hdir] at hlo_ge; obtain ⟨hpn_le, hL_pos, hceil_hi⟩ := get_next_sqrt_price_from_b_output_spec p L limit p_next hnext
  refine ⟨?_, hpn_le⟩
  by_contra hlt
  have hsub_le : (p.val - target.val) + 1 ≤ p.val - p_next.val := by omega
  have h1 : ((p.val - target.val) + 1) * L.val < limit.val * 2 ^ 64 + L.val :=
   lt_of_le_of_lt (Nat.mul_le_mul_right _ hsub_le) hceil_hi
  have heq1 : ((p.val - target.val) + 1) * L.val = L.val * (p.val - target.val) + L.val := by ring
  have heq2 : (limit.val + 1) * 2 ^ 64 = limit.val * 2 ^ 64 + 2 ^ 64 := by ring
  linarith only [hlo_ge, h1, heq1, heq2, show 0 < 2 ^ 64 by positivity]
 ·
  simp only [Bool.true_eq_false, bf, ↓reduceIte] at hdir htry hnext ⊢; have hgt_b := (try_get_amount_delta_b_lte_false p target L true val limit htry hlte).1 rfl
  rw [Nat.min_eq_left hdir, Nat.max_eq_right hdir] at hgt_b; obtain ⟨hp_le, hbound⟩ := OrcaSwap.inputPriceEstimate p L limit false p_next hnext
  refine ⟨hp_le, ?_⟩
  by_contra hgt
  have hle_dp : target.val - p.val ≤ p_next.val - p.val := by omega
  have h1 : L.val * (target.val - p.val) ≤ L.val * (p_next.val - p.val) :=
   Nat.mul_le_mul_left _ hle_dp
  linarith only [hgt_b, h1, hbound]
 ·
  simp only [↓reduceIte] at hdir htry hnext ⊢; have hgt_a := (try_get_amount_delta_a_lte_false p target L true val limit htry hlte).2.1 rfl; rw [Nat.min_eq_right hdir, Nat.max_eq_left hdir] at hgt_a; obtain ⟨hpn_le, hbound⟩ := OrcaSwap.inputPriceEstimate p L limit true p_next hnext
  refine ⟨?_, hpn_le⟩
  by_contra hlt
  have hpn_lt : p_next.val < target.val := by omega
  have hsub1 : (p.val - target.val) + (target.val - p_next.val) = p.val - p_next.val := by omega
  have h1 : L.val * (p.val - target.val) * 2 ^ 64 ≤ L.val * (p.val - p_next.val) * 2 ^ 64 :=
   Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have h2 : limit.val * (p.val * p_next.val) ≤ limit.val * (p.val * target.val) :=
   Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_lt hpn_lt))
  linarith only [hgt_a, h1, hbound, h2]
end PreProofB033

end

section
open Aeneas Aeneas.Std orca_whirlpool_math


namespace OrcaSwap

theorem orcaCalculatedInterval : CalculatedInterval := by
  intro p t l lim ei dir v result hp hd hf over step
  exact PreProofB033.next_price_between_of_lte_false p t l lim ei dir v result hp hd hf over step

theorem roundsForDirectedSwap
    (amount : Aeneas.Std.U64) (fee_rate : Aeneas.Std.U16)
    (liquidity price target : Aeneas.Std.U128) (exact_in a_to_b : Bool)
    (s : orca_whirlpool_math.math.swap_math.SwapStepComputation)
    (hdir : if a_to_b then target.val ≤ price.val else price.val ≤ target.val)
    (h : orca_whirlpool_math.math.swap_math.compute_swap amount fee_rate liquidity price target
      exact_in a_to_b = Aeneas.Std.Result.ok (.Ok s)) :
    let lo := min price.val s.next_price.val
    let hi := max price.val s.next_price.val
    (if a_to_b then target.val ≤ s.next_price.val ∧ s.next_price.val ≤ price.val
      else price.val ≤ s.next_price.val ∧ s.next_price.val ≤ target.val) ∧
    (if a_to_b then
      liquidity.val * (hi - lo) * 2 ^ 64 ≤ s.amount_in.val * hi * lo ∧
        s.amount_out.val * 2 ^ 64 ≤ liquidity.val * (hi - lo)
    else
      liquidity.val * (hi - lo) ≤ s.amount_in.val * 2 ^ 64 ∧
        s.amount_out.val * hi * lo ≤ liquidity.val * (hi - lo) * 2 ^ 64) ∧
    (if exact_in then s.amount_in.val + s.fee_amount.val ≤ amount.val
      else s.amount_out.val ≤ amount.val) ∧
    s.amount_in.val * fee_rate.val ≤ s.fee_amount.val * (1000000 - fee_rate.val) := by
  apply (remainingIff amount fee_rate liquidity price target exact_in a_to_b s h).mp
  exact remainingFromPrice orcaCalculatedInterval inputPriceEstimate _ _ _ _ _ _ _ _ hdir h

end OrcaSwap

theorem orca_whirlpool_math.math.swap_math.compute_swap_rounds_for_pool
    (amount : Aeneas.Std.U64) (fee_rate : Aeneas.Std.U16)
    (liquidity price target : Aeneas.Std.U128) (exact_in a_to_b : Bool)
    (s : orca_whirlpool_math.math.swap_math.SwapStepComputation)
    (hprice : 4295048016 ≤ price.val ∧ price.val ≤ 79226673515401279992447579055)
    (htarget : 4295048016 ≤ target.val ∧ target.val ≤ 79226673515401279992447579055)
    (hdir : if a_to_b then target.val ≤ price.val else price.val ≤ target.val)
    (h : orca_whirlpool_math.math.swap_math.compute_swap amount fee_rate liquidity price target
      exact_in a_to_b = Aeneas.Std.Result.ok (.Ok s)) :
    let lo := min price.val s.next_price.val
    let hi := max price.val s.next_price.val
    (if a_to_b then target.val ≤ s.next_price.val ∧ s.next_price.val ≤ price.val
      else price.val ≤ s.next_price.val ∧ s.next_price.val ≤ target.val) ∧
    (if a_to_b then
      liquidity.val * (hi - lo) * 2 ^ 64 ≤ s.amount_in.val * hi * lo ∧
        s.amount_out.val * 2 ^ 64 ≤ liquidity.val * (hi - lo)
    else
      liquidity.val * (hi - lo) ≤ s.amount_in.val * 2 ^ 64 ∧
        s.amount_out.val * hi * lo ≤ liquidity.val * (hi - lo) * 2 ^ 64) ∧
    (if exact_in then s.amount_in.val + s.fee_amount.val ≤ amount.val
      else s.amount_out.val ≤ amount.val) ∧
    s.amount_in.val * fee_rate.val ≤ s.fee_amount.val * (1000000 - fee_rate.val) := by
  exact (fun _ _ => OrcaSwap.roundsForDirectedSwap _ _ _ _ _ _ _ _ hdir h) hprice htarget

end
