import OrcaWhirlpoolMath
import Mathlib.Tactic.LinearCombination
open Aeneas Aeneas.Std Result
namespace B033
abbrev U256 := orca_whirlpool_math.math.u256_math.U256Muldiv
def word (x : U256) (i : Nat) : Nat := (x.items.val[i]!).val
def val256 (x : U256) : Nat :=
  word x 0 + word x 1 * 2^64 + word x 2 * 2^128 + word x 3 * 2^192
theorem items_length (x : U256) : x.items.val.length = 4 := by
  exact x.items.property
theorem word_lt (x : U256) (i : Nat) : word x i < 2^64 := by
  unfold word; have h := (x.items.val[i]!).hmax; simpa using h
theorem val256_lt (x : U256) : val256 x < 2^256 := by
  unfold val256
  have h0 := word_lt x 0; have h1 := word_lt x 1
  have h2 := word_lt x 2; have h3 := word_lt x 3
  nlinarith
theorem get_word_spec (x : U256) (i : Usize) (hi : i.val < 4) :
    ∃ w, orca_whirlpool_math.math.u256_math.U256Muldiv.get_word x i = ok w ∧ w.val = word x i.val := by
  unfold orca_whirlpool_math.math.u256_math.U256Muldiv.get_word word
  rw [Array.index_usize]; simp [hi]
theorem get_word_u128_spec (x : U256) (i : Usize) (hi : i.val < 4) :
    ∃ w, orca_whirlpool_math.math.u256_math.U256Muldiv.get_word_u128 x i = ok w ∧ w.val = word x i.val := by
  unfold orca_whirlpool_math.math.u256_math.U256Muldiv.get_word_u128 word
  rw [Array.index_usize]; simp [hi]
-- update_word at concrete indices: value equation
theorem update_word_spec (x : U256) (i : Usize) (v : U64) (hi : i.val < 4) :
    ∃ y, orca_whirlpool_math.math.u256_math.U256Muldiv.update_word x i v = ok y ∧
      (∀ j, j ≠ i.val → word y j = word x j) ∧ word y i.val = v.val := by
  unfold orca_whirlpool_math.math.u256_math.U256Muldiv.update_word
  rw [Array.update]
  simp only [Array.getElem?_Usize_eq]
  rw [List.getElem?_eq_getElem (by rw [items_length]; exact hi)]
  dsimp only
  refine ⟨⟨Array.from (x.items.val.set i.val v) ?_⟩, by simp, ?_, ?_⟩
  · have h := items_length x; simp [h]
  · intro j hj; simp [word, hj]
  · simp [word, hi]
theorem land_mask (n k : Nat) : n &&& (2^k - 1) = n % 2^k := by
  apply Nat.eq_of_testBit_eq; intro i; simp
@[step]
theorem lo_spec (l : U128) : orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo l ⦃ w => w.val = l.val % 2^64 ⦄ := by
  unfold orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo
    orca_whirlpool_math.math.u256_math.U64_MAX
  step
  have hi64 : i.val = l.val % 2^64 := by
    rw [i_post]
    simp only [UScalar.val_and, UScalar.cast_val_eq]
    show l.val &&& (2^64 - 1) = l.val % 2^64
    exact land_mask _ _
  simp [UScalar.cast_val_eq, hi64]
@[step]
theorem hi_spec (l : U128) : orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi l ⦃ w => w.val = l.val / 2^64 ⦄ := by
  unfold orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi
    orca_whirlpool_math.math.u256_math.U64_RESOLUTION
  step
  have hl := l.hmax
  simp [UScalar.cast_val_eq] at *
  omega
theorem new_spec (h l : U128) :
    orca_whirlpool_math.math.u256_math.U256Muldiv.new h l ⦃ y =>
      val256 y = h.val * 2^128 + l.val ∧
      word y 0 = l.val % 2^64 ∧ word y 1 = l.val / 2^64 ∧
      word y 2 = h.val % 2^64 ∧ word y 3 = h.val / 2^64 ⦄ := by
  unfold orca_whirlpool_math.math.u256_math.U256Muldiv.new
  step*
  have hl := Nat.div_add_mod l.val (2^64)
  have hh := Nat.div_add_mod h.val (2^64)
  simp [val256, word] at *
  omega
theorem val256_eq_zero_iff (x : U256) :
    val256 x = 0 ↔ word x 0 = 0 ∧ word x 1 = 0 ∧ word x 2 = 0 ∧ word x 3 = 0 := by
  unfold val256; omega
theorem update_word_val (x : U256) (i : Usize) (v : U64) (hi : i.val < 4) :
    ∃ y, orca_whirlpool_math.math.u256_math.U256Muldiv.update_word x i v = ok y ∧
      val256 y + word x i.val * 2^(64 * i.val) = val256 x + v.val * 2^(64 * i.val) := by
  obtain ⟨y, hy, hne, heq⟩ := update_word_spec x i v hi
  refine ⟨y, hy, ?_⟩
  have hc : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases hc with h|h|h|h <;> simp [h] at heq <;> simp [val256, h, hne, heq] <;> omega
/-- Exact quotient/remainder specification for Knuth div (stage target). -/
def DivSpec (dividend divisor : U256) : Prop :=
  val256 divisor ≠ 0 →
  ∀ (q r : U256),
    orca_whirlpool_math.math.u256_math.U256Muldiv.div dividend divisor true = ok (q, r) →
    val256 dividend = val256 q * val256 divisor + val256 r ∧ val256 r < val256 divisor


@[step]
theorem copy_spec (x : U256) :
    orca_whirlpool_math.math.u256_math.U256Muldiv.copy x
    ⦃ y => (∀ i, i < 4 → word y i = word x i) ∧ val256 y = val256 x ⦄ := by
  unfold orca_whirlpool_math.math.u256_math.U256Muldiv.copy
  step*
  constructor
  · intro i hi; simp [word, s2_post, s1_post, to_slice_mut_back_post]
  · simp [val256, word, s2_post, s1_post, to_slice_mut_back_post]
theorem rev_next_spec (it : core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
    (hs : it.iter.start.val = 0) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) it
    ⦃ r => (it.iter.«end».val = 0 ∧ r.1 = none ∧ r.2 = it) ∨
      (0 < it.iter.«end».val ∧ ∃ i, r.1 = some i ∧ i.val = it.iter.«end».val - 1 ∧
        r.2.iter.start.val = 0 ∧ r.2.iter.«end».val = it.iter.«end».val - 1) ⦄ := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
    core.ops.range.Range.Insts.DoubleEndedIterator
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back
  by_cases hend : it.iter.«end».val = 0
  · simp [hs, hend, core.iter.range.StepUsize, core.iter.range.UScalarStep,
      core.iter.range.UScalarStep.backward_checked, core.cmp.impls.PartialOrdUsize.lt]
  · simp [hs, hend, core.iter.range.StepUsize, core.iter.range.UScalarStep,
      core.iter.range.UScalarStep.backward_checked, core.cmp.impls.PartialOrdUsize.lt,
      show 0 < it.iter.«end».val from Nat.pos_of_ne_zero hend,
      show 1 ≤ it.iter.«end».val from Nat.pos_of_ne_zero hend]
def numWordsNat (x : U256) : Nat :=
  if word x 3 ≠ 0 then 4 else if word x 2 ≠ 0 then 3
  else if word x 1 ≠ 0 then 2 else if word x 0 ≠ 0 then 1 else 0
theorem numWordsNat_of_high_zero (x : U256) (k : Nat) (hk : k ≤ 4)
    (hz : ∀ j, k ≤ j → j < 4 → word x j = 0) (h : numWordsNat x ≠ 0) :
    numWordsNat x ≤ k := by
  unfold numWordsNat at h ⊢
  by_cases h3 : word x 3 ≠ 0
  · simp [h3]; by_contra hc; push_neg at hc
    exact h3 (hz 3 (by omega) (by norm_num))
  by_cases h2 : word x 2 ≠ 0
  · simp [h3, h2]; by_contra hc; push_neg at hc
    exact h2 (hz 2 (by omega) (by norm_num))
  by_cases h1 : word x 1 ≠ 0
  · simp [h3, h2, h1]; by_contra hc; push_neg at hc
    exact h1 (hz 1 (by omega) (by norm_num))
  by_cases h0 : word x 0 ≠ 0
  · simp [h3, h2, h1, h0]; by_contra hc; push_neg at hc
    exact h0 (hz 0 (by omega) (by norm_num))
  · simp [h3, h2, h1, h0] at h
@[step]
theorem num_words_spec (x : U256) :
    orca_whirlpool_math.math.u256_math.U256Muldiv.num_words x
    ⦃ n => n.val = numWordsNat x ∧ n.val ≤ 4 ∧
      (n.val = 0 ↔ val256 x = 0) ∧
      (∀ j, n.val ≤ j → j < 4 → word x j = 0) ∧
      (0 < n.val → word x (n.val - 1) ≠ 0) ⦄ := by
  unfold orca_whirlpool_math.math.u256_math.U256Muldiv.num_words
    orca_whirlpool_math.math.u256_math.U256Muldiv.num_words_loop
  step*
  have hlen : s.len.val = 4 := by simp [s_post]
  apply loop.spec_decr_nat (fun it => it.iter.«end».val)
    (fun it => it.iter.start.val = 0 ∧ it.iter.«end».val ≤ 4 ∧
      ∀ j, it.iter.«end».val ≤ j → j < 4 → word x j = 0)
  · intro it hit
    obtain ⟨hs, he, hz⟩ := hit
    unfold orca_whirlpool_math.math.u256_math.U256Muldiv.num_words_loop.body
    apply WP.spec_bind (rev_next_spec it hs)
    rintro ⟨o, it'⟩ hr
    dsimp only at hr
    rcases hr with ⟨hend, ho, hit'⟩ | ⟨hend, i, ho, hi, hs', he'⟩
    · subst ho; subst hit'
      show ok (ControlFlow.done 0#usize) ⦃ _ ⦄
      simp only [WP.spec_ok]
      have hz' : ∀ j, j < 4 → word x j = 0 := fun j hj => hz j (by omega) hj
      have h0 := hz' 0 (by norm_num); have h1 := hz' 1 (by norm_num)
      have h2 := hz' 2 (by norm_num); have h3 := hz' 3 (by norm_num)
      refine ⟨?_, by norm_num, ?_, fun j _ hj => hz' j hj, by simp⟩
      · simp [numWordsNat, h0, h1, h2, h3]
      · simp [val256, h0, h1, h2, h3]
    · rw [ho]
      step*
      · rename_i hne
        have hw : word x i.val = i1.val := by
          simp [word, i1_post, items_length, show i.val < 4 by omega]
        have hi1 : i1.val ≠ 0 := by
          intro hc; simp [hc] at hne
        have hwi : word x i.val ≠ 0 := by rw [hw]; exact hi1
        have hnum : numWordsNat x = i.val + 1 := by
          have hc : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
          rcases hc with h|h|h|h <;> rw [h] at hwi
          · simp [numWordsNat, h, hwi, hz 3 (by omega) (by norm_num),
              hz 2 (by omega) (by norm_num), hz 1 (by omega) (by norm_num)]
          · simp [numWordsNat, h, hwi, hz 3 (by omega) (by norm_num),
              hz 2 (by omega) (by norm_num)]
          · simp [numWordsNat, h, hwi, hz 3 (by omega) (by norm_num)]
          · simp [numWordsNat, h, hwi]
        refine ⟨by omega, by omega, ?_, ?_, ?_⟩
        · constructor
          · intro hc; omega
          · intro hc
            have hz0 := (val256_eq_zero_iff x).mp hc
            have hc2 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
            rcases hc2 with h|h|h|h <;> simp [h] at hwi <;> tauto
        · intro j hj hj4; exact hz j (by omega) hj4
        · intro _; have hsub : i2.val - 1 = i.val := by omega
          rw [hsub]; exact hwi
      · rename_i hne
        have hw : word x i.val = i1.val := by
          simp [word, i1_post, items_length, show i.val < 4 by omega]
        have hi1 : i1.val = 0 := by
          by_contra hc
          apply hne
          simp [hc]
        refine ⟨hs', by omega, ?_, by omega⟩
        intro j hj hj4
        by_cases hji : j = i.val
        · subst hji; rw [hw, hi1]
        · exact hz j (by omega) hj4
  · refine ⟨?_, ?_, ?_⟩ <;> simp [iter_post, hlen] <;> omega
theorem or_shift_add (a b : Nat) (hb : b < 2^64) :
    (a <<< 64) ||| b = a * 2^64 + b := by
  have hb' : b < 18446744073709551616 := hb
  have hdiv : ((a <<< 64) ||| b) / 2^64 = a := by
    rw [Nat.or_div_two_pow, Nat.shiftLeft_eq]
    have hd : b / 18446744073709551616 = 0 := Nat.div_eq_of_lt hb'
    simp [hd]
  have hmod : ((a <<< 64) ||| b) % 2^64 = b := by
    rw [Nat.or_mod_two_pow, Nat.shiftLeft_eq]
    have hm : b % 18446744073709551616 = b := Nat.mod_eq_of_lt hb'
    simp [hm]
  have h := Nat.div_add_mod ((a <<< 64) ||| b) (2^64)
  omega
@[step]
theorem range_next_spec (r : core.ops.range.Range Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize r
    ⦃ (o : Option Usize) (r' : core.ops.range.Range Usize) =>
      (if r.start.val < r.«end».val then
         o = some r.start ∧ r'.start.val = r.start.val + 1
       else o = none ∧ r'.start = r.start) ∧ r'.«end» = r.«end» ⦄ := by
  apply core.iter.range.IteratorRange.next_UScalar_spec
  · intro y; simp [core.clone.CloneUsize]
  · intro a b
    simp [core.iter.range.StepUsize, core.iter.range.UScalarStep,
      core.cmp.impls.PartialOrdUsize.lt]
@[step]
theorem try_into_u128_spec (x : U256) :
    orca_whirlpool_math.math.u256_math.U256Muldiv.try_into_u128 x
    ⦃ r => (val256 x < 2^128 ∧ ∃ v, r = core.result.Result.Ok v ∧ v.val = val256 x) ∨
      (2^128 ≤ val256 x ∧ r = core.result.Result.Err orca_whirlpool_math.errors.ErrorCode.NumberDownCastError) ⦄ := by
  unfold orca_whirlpool_math.math.u256_math.U256Muldiv.try_into_u128
  step*
  · rename_i hgt
    have hi34 : i.val = 3 ∨ i.val = 4 := by scalar_tac
    have hne := i_post4 (by scalar_tac)
    rcases hi34 with h|h <;> rw [h] at hne <;> norm_num at hne
    · have hw2 : word x 2 ≥ 1 := Nat.pos_of_ne_zero hne
      simp only [val256]
      have p64 : (2:Nat)^64 = 18446744073709551616 := by norm_num
      have p128 : (2:Nat)^128 = 340282366920938463463374607431768211456 := by norm_num
      have p192 : (2:Nat)^192 = 6277101735386680763835789423207666416102355444464034512896 := by norm_num
      rw [p64, p128, p192]; omega
    · have hw3 : word x 3 ≥ 1 := Nat.pos_of_ne_zero hne
      simp only [val256]
      have p64 : (2:Nat)^64 = 18446744073709551616 := by norm_num
      have p128 : (2:Nat)^128 = 340282366920938463463374607431768211456 := by norm_num
      have p192 : (2:Nat)^192 = 6277101735386680763835789423207666416102355444464034512896 := by norm_num
      rw [p64, p128, p192]; omega
  · norm_num [orca_whirlpool_math.math.u256_math.U64_RESOLUTION]
  · rename_i hle
    left
    have hw2 : word x 2 = 0 := i_post3 2 (by scalar_tac) (by norm_num)
    have hw3 : word x 3 = 0 := i_post3 3 (by scalar_tac) (by norm_num)
    have hw0 : word x 0 = i4.val := by
      simp [word, i4_post, items_length]
    have hw1 : word x 1 = i1.val := by
      simp [word, i1_post, items_length]
    have hval : val256 x = i4.val + i1.val * 2^64 := by
      simp [val256, hw0, hw1, hw2, hw3]
    have hi6 : i6.val = val256 x := by
      have h1v : i1.val < 2^64 := i1.hmax
      have h4v : i4.val < 2^64 := i4.hmax
      have hmod : (i1.val <<< 64) % U128.size = i1.val <<< 64 := by
        apply Nat.mod_eq_of_lt
        have h1v' : i1.val < 18446744073709551616 := h1v
        simp [Nat.shiftLeft_eq, U128.size, U128.numBits]
        nlinarith [h1v']
      simp [i6_post, i3_post, i2_post, i5_post,
        orca_whirlpool_math.math.u256_math.U64_RESOLUTION, hval, hmod,
        or_shift_add _ _ h4v]
      omega
    have hlt128 : val256 x < 2^128 := by
      rw [hval]
      have h1v' : i1.val < 18446744073709551616 := i1.hmax
      have h4v' : i4.val < 18446744073709551616 := i4.hmax
      have p128 : (2:Nat)^128 = 340282366920938463463374607431768211456 := by norm_num
      have p64 : (2:Nat)^64 = 18446744073709551616 := by norm_num
      rw [p128, p64]
      nlinarith [h1v', h4v']
    exact ⟨hlt128, i6, rfl, hi6⟩
@[step]
theorem is_zero_spec (x : U256) :
    orca_whirlpool_math.math.u256_math.U256Muldiv.is_zero x
    ⦃ b => b = true ↔ val256 x = 0 ⦄ := by
  unfold orca_whirlpool_math.math.u256_math.U256Muldiv.is_zero
    orca_whirlpool_math.math.u256_math.U256Muldiv.is_zero_loop
  apply loop.spec_decr_nat (fun r => 4 - r.start.val)
    (fun r => r.start.val ≤ 4 ∧ r.«end».val = 4 ∧
      ∀ j, j < r.start.val → word x j = 0)
  · intro r hr
    obtain ⟨hle, hend, hz⟩ := hr
    unfold orca_whirlpool_math.math.u256_math.U256Muldiv.is_zero_loop.body
    apply WP.spec_bind (range_next_spec r)
    rintro ⟨o, iter1⟩ ⟨o_post, hend'⟩
    by_cases hlt : r.start.val < r.«end».val
    · simp [hlt] at o_post
      obtain ⟨ho, hstart'⟩ := o_post
      subst ho
      show (do
        let i1 ← x.items.index_usize r.start
        if (i1 != 0#u64) = true then ok (ControlFlow.done false)
        else ok (ControlFlow.cont iter1)) ⦃ _ ⦄
      step*
      · rename_i hne
        have hw : word x r.start.val = i1.val := by
          simp [word, i1_post, items_length, show r.start.val < 4 by omega]
        have hi1 : i1.val ≠ 0 := by
          intro hc; simp [hc] at hne
        constructor
        · intro hc; simp at hc
        · intro hc
          have hz0 := (val256_eq_zero_iff x).mp hc
          have hc4 : r.start.val = 0 ∨ r.start.val = 1 ∨ r.start.val = 2 ∨ r.start.val = 3 := by omega
          rcases hc4 with h|h|h|h <;> rw [h] at hw <;> omega
      · rename_i hne
        have hw : word x r.start.val = i1.val := by
          simp [word, i1_post, items_length, show r.start.val < 4 by omega]
        have hi1 : i1.val = 0 := by
          by_contra hc; apply hne; simp [hc]
        have hend1 : iter1.«end».val = 4 := by rw [hend']; exact hend
        have hs1 : iter1.start.val = r.start.val + 1 := hstart'
        refine ⟨?_, ?_, ?_, ?_⟩
        · omega
        · omega
        · intro j hj
          by_cases hji : j = r.start.val
          · subst hji; rw [hw, hi1]
          · exact hz j (by omega)
        · omega
    · simp [hlt] at o_post
      obtain ⟨ho, hstart'⟩ := o_post
      subst ho
      show ok (ControlFlow.done true) ⦃ _ ⦄
      simp only [WP.spec_ok]
      have hstart : r.start.val = 4 := by omega
      have h0 := hz 0 (by omega); have h1 := hz 1 (by omega)
      have h2 := hz 2 (by omega); have h3 := hz 3 (by omega)
      simp [val256, h0, h1, h2, h3]
  · constructor
    · norm_num
    constructor
    · unfold orca_whirlpool_math.math.u256_math.NUM_WORDS; rfl
    · intro j hj; norm_num at hj
@[step]
theorem shift_word_right_spec (x : U256) :
    orca_whirlpool_math.math.u256_math.U256Muldiv.shift_word_right x
    ⦃ y => (∀ i, i < 3 → word y i = word x (i+1)) ∧ word y 3 = 0 ∧
      val256 y = val256 x / 2^64 ⦄ := by
  unfold orca_whirlpool_math.math.u256_math.U256Muldiv.shift_word_right
    orca_whirlpool_math.math.u256_math.U256Muldiv.shift_word_right_loop
  apply WP.spec_bind (new_spec 0#u128 0#u128)
  intro result hr
  step*
  · unfold orca_whirlpool_math.math.u256_math.NUM_WORDS; norm_num
  apply loop.spec_decr_nat (fun p : core.ops.range.Range Usize × U256 => 3 - p.1.start.val)
    (fun p : core.ops.range.Range Usize × U256 => p.1.start.val ≤ 3 ∧ p.1.«end».val = 3 ∧
      (∀ i, i < p.1.start.val → word p.2 i = word x (i+1)) ∧
      (∀ i, p.1.start.val ≤ i → i < 4 → word p.2 i = 0))
  · rintro ⟨r, result⟩ ⟨hle, hend, hdone, hzero⟩
    dsimp only at hle hend hdone hzero
    unfold orca_whirlpool_math.math.u256_math.U256Muldiv.shift_word_right_loop.body
    apply WP.spec_bind (range_next_spec r)
    rintro ⟨o, iter1⟩ ⟨o_post, hend'⟩
    by_cases hlt : r.start.val < r.«end».val
    · simp [hlt] at o_post
      obtain ⟨ho, hstart'⟩ := o_post
      subst ho
      step*
      · rename_i hi2
        have hw : word x (r.start.val + 1) = i2.val := by
          have hidx : i1.val = r.start.val + 1 := i1_post
          simp [word, i2_post, items_length, hidx, show r.start.val + 1 < 4 by omega]
        have hword : ∀ j, j < 4 → word ({ items := a } : U256) j =
            if j = r.start.val then i2.val else word result j := by
          intro j hj
          by_cases hji : j = r.start.val
          · subst hji; simp [word, a_post, items_length, hj]
          · simp [word, a_post, items_length, hji, hj]
        refine ⟨by rw [hstart']; omega, by rw [hend']; exact hend, ?_, ?_, by omega⟩
        · intro j hj
          rw [hword j (by omega)]
          by_cases hji : j = r.start.val
          · subst hji; simp [hw]
          · simp [hji]; exact hdone j (by omega)
        · intro j hj hj4
          rw [hword j hj4]
          by_cases hji : j = r.start.val
          · subst hji; omega
          · simp [hji]; exact hzero j (by omega) hj4
    · simp [hlt] at o_post
      obtain ⟨ho, hstart'⟩ := o_post
      subst ho
      show ok (ControlFlow.done result) ⦃ _ ⦄
      simp only [WP.spec_ok]
      have hstart : r.start.val = 3 := by omega
      refine ⟨fun i hi => hdone i (by omega), hzero 3 (by omega) (by norm_num), ?_⟩
      have h0 : word result 0 = word x 1 := hdone 0 (by omega)
      have h1 : word result 1 = word x 2 := hdone 1 (by omega)
      have h2 : word result 2 = word x 3 := hdone 2 (by omega)
      have h3 : word result 3 = 0 := hzero 3 (by omega) (by norm_num)
      have hw0 := word_lt x 0
      simp [val256, h0, h1, h2, h3]
      omega
  · refine ⟨by norm_num, ?_, fun i hi => by norm_num at hi, ?_⟩
    · simp [i_post, orca_whirlpool_math.math.u256_math.NUM_WORDS]
    · intro i _ hi
      have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hc with h|h|h|h <;> simp [h, hr]
@[step]
theorem shift_word_left_spec (x : U256) :
    orca_whirlpool_math.math.u256_math.U256Muldiv.shift_word_left x
    ⦃ y => word y 0 = 0 ∧ (∀ i, 0 < i → i < 4 → word y i = word x (i-1)) ∧
      val256 y = (val256 x * 2^64) % 2^256 ⦄ := by
  unfold orca_whirlpool_math.math.u256_math.U256Muldiv.shift_word_left
    orca_whirlpool_math.math.u256_math.U256Muldiv.shift_word_left_loop
  apply WP.spec_bind (new_spec 0#u128 0#u128)
  intro result hr
  step*
  · unfold orca_whirlpool_math.math.u256_math.NUM_WORDS; norm_num
  apply loop.spec_decr_nat
    (fun p : core.iter.adapters.rev.Rev (core.ops.range.Range Usize) × U256 => p.1.iter.«end».val)
    (fun p : core.iter.adapters.rev.Rev (core.ops.range.Range Usize) × U256 =>
      p.1.iter.start.val = 0 ∧ p.1.iter.«end».val ≤ 3 ∧
      (∀ i, p.1.iter.«end».val < i → i < 4 → word p.2 i = word x (i-1)) ∧
      (∀ i, i ≤ p.1.iter.«end».val → i < 4 → word p.2 i = 0))
  · rintro ⟨it, result⟩ ⟨hs, he, hdone, hzero⟩
    dsimp only at hs he hdone hzero
    unfold orca_whirlpool_math.math.u256_math.U256Muldiv.shift_word_left_loop.body
    apply WP.spec_bind (rev_next_spec it hs)
    rintro ⟨o, it'⟩ hr2
    dsimp only at hr2
    rcases hr2 with ⟨hend, ho, hit'⟩ | ⟨hend, i, ho, hi, hs', he'⟩
    · subst ho; subst hit'
      show ok (ControlFlow.done result) ⦃ _ ⦄
      simp only [WP.spec_ok]
      have h0 : word result 0 = 0 := hzero 0 (by omega) (by norm_num)
      have h1 : word result 1 = word x 0 := hdone 1 (by omega) (by norm_num)
      have h2 : word result 2 = word x 1 := hdone 2 (by omega) (by norm_num)
      have h3 : word result 3 = word x 2 := hdone 3 (by omega) (by norm_num)
      refine ⟨h0, ?_, ?_⟩
      · intro j hj hj4
        have hc : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases hc with h|h|h <;> simp [h, h1, h2, h3]
      · have hw0 := word_lt x 0; have hw1 := word_lt x 1
        have hw2 := word_lt x 2; have hw3 := word_lt x 3
        simp [val256, h0, h1, h2, h3]
        omega
    · subst ho
      show (do
        let i1 ← x.items.index_usize i
        let i2 ← i + 1#usize
        let a ← result.items.update i2 i1
        ok (ControlFlow.cont (it', ({ items := a } : U256)))) ⦃ _ ⦄
      step*
      · rename_i hi2
        have hw : word x i.val = i1.val := by
          simp [word, i1_post, items_length, show i.val < 4 by omega]
        have hidx : i2.val = i.val + 1 := i2_post
        have hword : ∀ j, j < 4 → word ({ items := a } : U256) j =
            if j = i.val + 1 then i1.val else word result j := by
          intro j hj
          by_cases hji : j = i.val + 1
          · simp [word, a_post, hji, hj, hidx, items_length, show i.val + 1 < 4 by omega]
          · simp [word, a_post, items_length, hji, hj, hidx]
        refine ⟨hs', by omega, ?_, ?_, by omega⟩
        · intro j hj hj4
          rw [hword j hj4]
          by_cases hji : j = i.val + 1
          · subst hji; simp [hw]
          · simp [hji]; exact hdone j (by omega) hj4
        · intro j hj hj4
          rw [hword j hj4]
          by_cases hji : j = i.val + 1
          · subst hji; omega
          · simp [hji]; exact hzero j (by omega) hj4
  · refine ⟨by simp [iter_post], ?_, fun i hi _ => by simp [iter_post, i_post, orca_whirlpool_math.math.u256_math.NUM_WORDS] at hi; omega, ?_⟩
    · simp [iter_post, i_post, orca_whirlpool_math.math.u256_math.NUM_WORDS]
    · intro i _ hi
      have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hc with h|h|h|h <;> simp [h, hr]
@[step]
theorem checked_shift_word_left_spec (x : U256) :
    orca_whirlpool_math.math.u256_math.U256Muldiv.checked_shift_word_left x
    ⦃ o => (word x 3 = 0 ∧ ∃ y, o = some y ∧ val256 y = val256 x * 2^64) ∨
      (word x 3 ≠ 0 ∧ o = none) ⦄ := by
  unfold orca_whirlpool_math.math.u256_math.U256Muldiv.checked_shift_word_left
  step*
  by_cases hw : word x 3 = 0
  · have hlast : core.slice.Slice.last s = ok (some ⟨word x 3, word_lt x 3⟩) := by
      simp [core.slice.Slice.last, s_post, word, items_length, List.getLast?_eq_getElem?]; rfl
    rw [hlast]
    have hcond : ¬ ((⟨word x 3, word_lt x 3⟩ : U64) > 0#u64) := by show ¬ 0 < word x 3; omega
    step*
    · left
      refine ⟨hw, um, rfl, ?_⟩
      rw [um_post2, Nat.mod_eq_of_lt]
      have hw0 := word_lt x 0; have hw1 := word_lt x 1; have hw2 := word_lt x 2
      simp only [val256, hw]
      omega
  · have hlast : core.slice.Slice.last s = ok (some ⟨word x 3, word_lt x 3⟩) := by
      simp [core.slice.Slice.last, s_post, word, items_length, List.getLast?_eq_getElem?]; rfl
    rw [hlast]
    have hcond : (⟨word x 3, word_lt x 3⟩ : U64) > 0#u64 := by
      show 0 < word x 3; omega
    step*
theorem shift_right_words_val (x y : U256) (s : Nat) (hs : 0 < s) (hs64 : s < 64)
    (h0 : word y 0 = word x 0 / 2^s + (word x 1 % 2^s) * 2^(64-s))
    (h1 : word y 1 = word x 1 / 2^s + (word x 2 % 2^s) * 2^(64-s))
    (h2 : word y 2 = word x 2 / 2^s + (word x 3 % 2^s) * 2^(64-s))
    (h3 : word y 3 = word x 3 / 2^s) :
    val256 y = val256 x / 2^s := by
  have hab : 2^s * 2^(64-s) = 2^64 := by rw [← pow_add]; congr 1; omega
  have hd0 := Nat.div_add_mod (word x 0) (2^s)
  have hd1 := Nat.div_add_mod (word x 1) (2^s)
  have hd2 := Nat.div_add_mod (word x 2) (2^s)
  have hd3 := Nat.div_add_mod (word x 3) (2^s)
  have hmod : word x 0 % 2^s < 2^s := Nat.mod_lt _ (by positivity)
  have heq : val256 x = 2^s * val256 y + word x 0 % 2^s := by
    simp only [val256, h0, h1, h2, h3]
    linear_combination -hd0 - 2^64 * hd1 - 2^128 * hd2 - 2^192 * hd3
      - (word x 1 % 2^s) * hab - 2^64 * (word x 2 % 2^s) * hab
      - 2^128 * (word x 3 % 2^s) * hab
  have hpos : 0 < 2^s := by positivity
  rw [heq, Nat.mul_comm (2^s) (val256 y), add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hmod, zero_add]
theorem mul_pow_mod_word (w s : Nat) (hs64 : s < 64) :
    (w * 2^s) % 2^64 = (w % 2^(64-s)) * 2^s := by
  have hab : 2^s * 2^(64-s) = 2^64 := by rw [← pow_add]; congr 1; omega
  have hd : w = 2^(64-s) * (w / 2^(64-s)) + w % 2^(64-s) := (Nat.div_add_mod _ _).symm
  conv_lhs => rw [hd]
  have hmul : (2^(64-s) * (w / 2^(64-s)) + w % 2^(64-s)) * 2^s
      = (w % 2^(64-s)) * 2^s + 2^64 * (w / 2^(64-s)) := by
    linear_combination (w / 2^(64-s)) * hab
  rw [hmul, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  have h1 : w % 2^(64-s) < 2^(64-s) := Nat.mod_lt _ (by positivity)
  have h2 : 0 < 2^s := by positivity
  nlinarith [hab, h1, h2]
theorem shift_left_words_val (x y : U256) (s : Nat) (hs : 0 < s) (hs64 : s < 64)
    (h0 : word y 0 = (word x 0 * 2^s) % 2^64)
    (h1 : word y 1 = (word x 1 * 2^s) % 2^64 + word x 0 / 2^(64-s))
    (h2 : word y 2 = (word x 2 * 2^s) % 2^64 + word x 1 / 2^(64-s))
    (h3 : word y 3 = (word x 3 * 2^s) % 2^64 + word x 2 / 2^(64-s)) :
    val256 y = (val256 x * 2^s) % 2^256 := by
  have hab : 2^s * 2^(64-s) = 2^64 := by rw [← pow_add]; congr 1; omega
  have hd0 := Nat.div_add_mod (word x 0) (2^(64-s))
  have hd1 := Nat.div_add_mod (word x 1) (2^(64-s))
  have hd2 := Nat.div_add_mod (word x 2) (2^(64-s))
  have hd3 := Nat.div_add_mod (word x 3) (2^(64-s))
  have heq : val256 x * 2^s = val256 y + 2^256 * (word x 3 / 2^(64-s)) := by
    simp only [val256, h0, h1, h2, h3,
      mul_pow_mod_word (word x 0) s hs64, mul_pow_mod_word (word x 1) s hs64,
      mul_pow_mod_word (word x 2) s hs64, mul_pow_mod_word (word x 3) s hs64]
    linear_combination -(2^s * hd0) - 2^64 * 2^s * hd1 - 2^128 * 2^s * hd2
      - 2^192 * 2^s * hd3
      + (word x 0 / 2^(64-s)) * hab + 2^64 * (word x 1 / 2^(64-s)) * hab
      + 2^128 * (word x 2 / 2^(64-s)) * hab + 2^192 * (word x 3 / 2^(64-s)) * hab
  rw [heq, Nat.add_mul_mod_self_left]
  exact (Nat.mod_eq_of_lt (val256_lt y)).symm
theorem shift_right_loop0_spec (x : U256) (s : U32) :
    orca_whirlpool_math.math.u256_math.U256Muldiv.shift_right_loop0 s x
    ⦃ p => p.1.val < 64 ∧ ∃ k, s.val = p.1.val + 64 * k ∧
      val256 p.2 = val256 x / 2^(64*k) ⦄ := by
  unfold orca_whirlpool_math.math.u256_math.U256Muldiv.shift_right_loop0
  apply loop.spec_decr_nat (fun p : U32 × U256 => p.1.val)
    (fun p : U32 × U256 => ∃ k, s.val = p.1.val + 64 * k ∧
      val256 p.2 = val256 x / 2^(64*k))
  · rintro ⟨s1, result⟩ ⟨k, hk, hv⟩
    dsimp only at hk hv
    unfold orca_whirlpool_math.math.u256_math.U256Muldiv.shift_right_loop0.body
    by_cases hge : s1.val ≥ 64
    · have hcond : s1 ≥ orca_whirlpool_math.math.u256_math.U64_RESOLUTION := by
        simp [orca_whirlpool_math.math.u256_math.U64_RESOLUTION, hge]
      show (if s1 ≥ orca_whirlpool_math.math.u256_math.U64_RESOLUTION then _ else _) ⦃ _ ⦄
      rw [if_pos hcond]
      step*
      · have hs2 : shift_amount1.val = s1.val - 64 := by
          simp [shift_amount1_post, orca_whirlpool_math.math.u256_math.U64_RESOLUTION]
        refine ⟨⟨k+1, by omega, ?_⟩, by omega⟩
        rw [result1_post2, hv]
        rw [show 64*(k+1) = 64*k + 64 by ring, pow_add, Nat.div_div_eq_div_mul]
    · have hcond : ¬ s1 ≥ orca_whirlpool_math.math.u256_math.U64_RESOLUTION := by
        simp [orca_whirlpool_math.math.u256_math.U64_RESOLUTION]; omega
      show (if s1 ≥ orca_whirlpool_math.math.u256_math.U64_RESOLUTION then _ else _) ⦃ _ ⦄
      rw [if_neg hcond]
      show ok (ControlFlow.done (s1, result)) ⦃ _ ⦄
      simp only [WP.spec_ok]
      exact ⟨by omega, k, hk, hv⟩
  · exact ⟨0, by simp, by simp⟩
theorem shift_left_loop0_spec (x : U256) (s : U32) :
    orca_whirlpool_math.math.u256_math.U256Muldiv.shift_left_loop0 s x
    ⦃ p => p.1.val < 64 ∧ ∃ k, s.val = p.1.val + 64 * k ∧
      val256 p.2 = (val256 x * 2^(64*k)) % 2^256 ⦄ := by
  unfold orca_whirlpool_math.math.u256_math.U256Muldiv.shift_left_loop0
  apply loop.spec_decr_nat (fun p : U32 × U256 => p.1.val)
    (fun p : U32 × U256 => ∃ k, s.val = p.1.val + 64 * k ∧
      val256 p.2 = (val256 x * 2^(64*k)) % 2^256)
  · rintro ⟨s1, result⟩ ⟨k, hk, hv⟩
    dsimp only at hk hv
    unfold orca_whirlpool_math.math.u256_math.U256Muldiv.shift_left_loop0.body
    by_cases hge : s1.val ≥ 64
    · have hcond : s1 ≥ orca_whirlpool_math.math.u256_math.U64_RESOLUTION := by
        simp [orca_whirlpool_math.math.u256_math.U64_RESOLUTION, hge]
      show (if s1 ≥ orca_whirlpool_math.math.u256_math.U64_RESOLUTION then _ else _) ⦃ _ ⦄
      rw [if_pos hcond]
      step*
      · have hs2 : shift_amount1.val = s1.val - 64 := by
          simp [shift_amount1_post, orca_whirlpool_math.math.u256_math.U64_RESOLUTION]
        refine ⟨⟨k+1, by omega, ?_⟩, by omega⟩
        rw [result1_post2, hv]
        have hpow : (2:Nat)^(64*(k+1)) = 2^(64*k) * 2^64 := by
          rw [show 64*(k+1) = 64*k + 64 by ring, pow_add]
        rw [hpow]
        have : val256 x * (2^(64*k) * 2^64) % 2^256
            = (val256 x * 2^(64*k) % 2^256) * 2^64 % 2^256 := by
          rw [← Nat.mul_assoc, ← Nat.mod_mul_mod]
        rw [this]
    · have hcond : ¬ s1 ≥ orca_whirlpool_math.math.u256_math.U64_RESOLUTION := by
        simp [orca_whirlpool_math.math.u256_math.U64_RESOLUTION]; omega
      show (if s1 ≥ orca_whirlpool_math.math.u256_math.U64_RESOLUTION then _ else _) ⦃ _ ⦄
      rw [if_neg hcond]
      show ok (ControlFlow.done (s1, result)) ⦃ _ ⦄
      simp only [WP.spec_ok]
      exact ⟨by omega, k, hk, hv⟩
  · exact ⟨0, by simp, by simp; exact (Nat.mod_eq_of_lt (val256_lt x)).symm⟩

theorem or_add_of_lt_mul (a c s : Nat) (hs : s < 64) (ha : a < 2^(64-s)) :
    a ||| (c % 2^s) * 2^(64-s) = a + (c % 2^s) * 2^(64-s) := by
  have hdiv : (a ||| (c % 2^s) * 2^(64-s)) / 2^(64-s) = c % 2^s := by
    rw [Nat.or_div_two_pow]
    simp [Nat.div_eq_of_lt ha]
  have hmod : (a ||| (c % 2^s) * 2^(64-s)) % 2^(64-s) = a := by
    rw [Nat.or_mod_two_pow]
    simp [Nat.mod_eq_of_lt ha]
  have h := Nat.div_add_mod (a ||| (c % 2^s) * 2^(64-s)) (2^(64-s))
  rw [hdiv, hmod] at h
  rw [← h]; ring
theorem or_add_of_lt_mul' (a c s : Nat) (hs : 0 < s) (hs64 : s < 64)
    (ha : a < 2^s) :
    (c % 2^(64-s)) * 2^s ||| a = (c % 2^(64-s)) * 2^s + a := by
  rw [Nat.or_comm]
  have h := or_add_of_lt_mul a c (64-s) (by omega) (by simpa [show 64-(64-s)=s by omega] using ha)
  simpa [show 64-(64-s)=s by omega, Nat.add_comm] using h

@[step]
theorem shift_right_loop1_spec (x : U256) (s : U32) (hs : 0 < s.val) (hs64 : s.val < 64)
    (r : core.ops.range.Range Usize) (hr : r.start.val = 0 ∧ r.«end».val = 3) :
    orca_whirlpool_math.math.u256_math.U256Muldiv.shift_right_loop1 r s x
    ⦃ y => (∀ i, i < 3 → word y i = word x i / 2^s.val + (word x (i+1) % 2^s.val) * 2^(64-s.val)) ∧
      word y 3 = word x 3 ⦄ := by
  obtain ⟨hr0, hr3⟩ := hr
  unfold orca_whirlpool_math.math.u256_math.U256Muldiv.shift_right_loop1
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Usize × U256 => 3 - p.1.start.val)
    (fun p : core.ops.range.Range Usize × U256 =>
      p.1.start.val ≤ 3 ∧ p.1.«end».val = 3 ∧
      (∀ i, i < p.1.start.val → word p.2 i =
        word x i / 2^s.val + (word x (i+1) % 2^s.val) * 2^(64-s.val)) ∧
      (∀ i, p.1.start.val ≤ i → i < 4 → word p.2 i = word x i))
  · rintro ⟨r, result⟩ ⟨hle, hend, hdone, hrest⟩
    dsimp only at hle hend hdone hrest
    unfold orca_whirlpool_math.math.u256_math.U256Muldiv.shift_right_loop1.body
    apply WP.spec_bind (range_next_spec r)
    rintro ⟨o, iter1⟩ ⟨o_post, hend'⟩
    by_cases hlt : r.start.val < r.«end».val
    · simp [hlt] at o_post
      obtain ⟨ho, hstart'⟩ := o_post
      subst ho
      step*
      · simp [orca_whirlpool_math.math.u256_math.U64_RESOLUTION]; omega
      · simp [i5_post, orca_whirlpool_math.math.u256_math.U64_RESOLUTION]; omega
      · have hwi : word result r.start.val = word x r.start.val :=
          hrest _ (le_refl _) (by omega)
        have hwi1 : word result (r.start.val + 1) = word x (r.start.val + 1) :=
          hrest _ (by omega) (by omega)
        have hi1 : i1.val = word x r.start.val := by
          simp only [word, items_length, show r.start.val < 4 by omega,
            List.getElem!_eq_getElem?_getD] at hwi
          rw [i1_post]; simp [word, items_length, show r.start.val < 4 by omega, List.getElem?_eq_getElem] at hwi ⊢; exact hwi
        have hi4 : i4.val = word x (r.start.val + 1) := by
          have hidx : i3.val = r.start.val + 1 := i3_post
          simp only [word, items_length, show r.start.val + 1 < 4 by omega,
            List.getElem!_eq_getElem?_getD] at hwi1
          rw [i4_post]
          simp only [hidx]
          simp [word, items_length, show r.start.val + 1 < 4 by omega, List.getElem?_eq_getElem] at hwi1 ⊢; exact hwi1
        have hi2 : i2.val = word x r.start.val / 2^s.val := by
          simp [i2_post, hi1, Nat.shiftRight_eq_div_pow]
        have hi5 : i5.val = 64 - s.val := by
          simp [i5_post, orca_whirlpool_math.math.u256_math.U64_RESOLUTION]
        have hi6 : i6.val = (word x (r.start.val + 1) % 2^s.val) * 2^(64-s.val) := by
          have h := mul_pow_mod_word (word x (r.start.val + 1)) (64 - s.val) (by omega)
          rw [show 64 - (64 - s.val) = s.val by omega] at h
          norm_num at h
          simp [i6_post, hi4, hi5, Nat.shiftLeft_eq, U64.size, U64.numBits, h]
        have hi7 : i7.val = word x r.start.val / 2^s.val +
            (word x (r.start.val + 1) % 2^s.val) * 2^(64-s.val) := by
          have hlt2 : word x r.start.val / 2^s.val < 2^(64-s.val) := by
            have hw := word_lt x r.start.val
            have hab : 2^s.val * 2^(64-s.val) = 2^64 := by
              rw [← pow_add]; congr 1; omega
            apply Nat.div_lt_of_lt_mul
            nlinarith [hab, hw, show 0 < 2^s.val by positivity]
          simp [i7_post, hi2, hi6, or_add_of_lt_mul _ _ _ hs64 hlt2]
        have hword : ∀ j, j < 4 → word ({ items := a } : U256) j =
            if j = r.start.val then i7.val else word result j := by
          intro j hj
          by_cases hji : j = r.start.val
          · subst hji; simp [word, a_post, items_length, hj]
          · simp [word, a_post, items_length, hji, hj]
        refine ⟨by rw [hstart']; omega, by rw [hend']; exact hend, ?_, ?_, by omega⟩
        · intro j hj
          rw [hword j (by omega)]
          by_cases hji : j = r.start.val
          · subst hji; simp [hi7]
          · simp [hji]; exact hdone j (by omega)
        · intro j hj hj4
          rw [hword j hj4]
          by_cases hji : j = r.start.val
          · subst hji; omega
          · simp [hji]; exact hrest j (by omega) hj4
    · simp [hlt] at o_post
      obtain ⟨ho, hstart'⟩ := o_post
      subst ho
      show ok (ControlFlow.done result) ⦃ _ ⦄
      simp only [WP.spec_ok]
      refine ⟨fun i hi => hdone i (by omega), hrest 3 (by omega) (by norm_num)⟩
  · refine ⟨by dsimp only; rw [hr0]; norm_num, by dsimp only; exact hr3,
      fun i hi => by dsimp only at hi; rw [hr0] at hi; omega, fun i _ _ => rfl⟩
theorem rev_next_spec_gen (it : core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) it
    ⦃ r => (it.iter.«end».val ≤ it.iter.start.val ∧ r.1 = none ∧ r.2 = it) ∨
      (it.iter.start.val < it.iter.«end».val ∧ ∃ i, r.1 = some i ∧
        i.val = it.iter.«end».val - 1 ∧ r.2.iter.start.val = it.iter.start.val ∧
        r.2.iter.«end».val = it.iter.«end».val - 1) ⦄ := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
    core.ops.range.Range.Insts.DoubleEndedIterator
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back
  by_cases hlt : it.iter.start.val < it.iter.«end».val
  · simp [hlt, core.iter.range.StepUsize, core.iter.range.UScalarStep,
      core.iter.range.UScalarStep.backward_checked, core.cmp.impls.PartialOrdUsize.lt,
      show 1 ≤ it.iter.«end».val by omega]
  · simp [hlt, core.iter.range.StepUsize, core.iter.range.UScalarStep,
      core.iter.range.UScalarStep.backward_checked, core.cmp.impls.PartialOrdUsize.lt,
      show it.iter.«end».val ≤ it.iter.start.val by omega]
@[step]
theorem shift_left_loop1_spec (x : U256) (s : U32) (hs : 0 < s.val) (hs64 : s.val < 64)
    (it : core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
    (hit : it.iter.start.val = 1 ∧ it.iter.«end».val = 4) :
    orca_whirlpool_math.math.u256_math.U256Muldiv.shift_left_loop1 it s x
    ⦃ y => word y 0 = word x 0 ∧
      (∀ i, 0 < i → i < 4 → word y i =
        (word x i * 2^s.val) % 2^64 + word x (i-1) / 2^(64-s.val)) ⦄ := by
  obtain ⟨hit1, hit4⟩ := hit
  unfold orca_whirlpool_math.math.u256_math.U256Muldiv.shift_left_loop1
  apply loop.spec_decr_nat
    (fun p : core.iter.adapters.rev.Rev (core.ops.range.Range Usize) × U256 =>
      p.1.iter.«end».val)
    (fun p : core.iter.adapters.rev.Rev (core.ops.range.Range Usize) × U256 =>
      p.1.iter.start.val = 1 ∧ 1 ≤ p.1.iter.«end».val ∧ p.1.iter.«end».val ≤ 4 ∧
      (∀ i, p.1.iter.«end».val ≤ i → i < 4 → word p.2 i =
        (word x i * 2^s.val) % 2^64 + word x (i-1) / 2^(64-s.val)) ∧
      (∀ i, i < p.1.iter.«end».val → i < 4 → word p.2 i = word x i))
  · rintro ⟨it, result⟩ ⟨hs1, he1, he4, hdone, hrest⟩
    dsimp only at hs1 he1 he4 hdone hrest
    unfold orca_whirlpool_math.math.u256_math.U256Muldiv.shift_left_loop1.body
    apply WP.spec_bind (rev_next_spec_gen it)
    rintro ⟨o, it'⟩ hr
    dsimp only at hr
    rcases hr with ⟨hle, ho, hit'⟩ | ⟨hlt, i, ho, hi, hs', he'⟩
    · subst ho; subst hit'
      show ok (ControlFlow.done result) ⦃ _ ⦄
      simp only [WP.spec_ok]
      have hend1 := le_antisymm (by rw [hs1] at hle; exact hle) he1
      refine ⟨hrest 0 (by rw [hend1]; norm_num) (by norm_num), ?_⟩
      intro j hj hj4
      exact hdone j (by rw [hend1]; exact hj) hj4
    · subst ho
      show (do
        let i1 ← result.items.index_usize i
        let i2 ← i1 <<< s
        let i3 ← i - 1#usize
        let i4 ← result.items.index_usize i3
        let i5 ← orca_whirlpool_math.math.u256_math.U64_RESOLUTION - s
        let i6 ← i4 >>> i5
        let i7 ← lift (i2 ||| i6)
        let a ← result.items.update i i7
        ok (ControlFlow.cont (it', ({ items := a } : U256)))) ⦃ _ ⦄
      step*
      · simp [orca_whirlpool_math.math.u256_math.U64_RESOLUTION]; omega
      · simp [i5_post, orca_whirlpool_math.math.u256_math.U64_RESOLUTION]; omega
      · have hwi : word result i.val = word x i.val :=
          hrest _ (by omega) (by omega)
        have hwi1 : word result (i.val - 1) = word x (i.val - 1) :=
          hrest _ (by omega) (by omega)
        have hi1 : i1.val = word x i.val := by
          simp only [word, items_length, show i.val < 4 by omega,
            List.getElem!_eq_getElem?_getD] at hwi
          rw [i1_post]
          simp [word, items_length, show i.val < 4 by omega,
            List.getElem?_eq_getElem] at hwi ⊢; exact hwi
        have hi3 : i3.val = i.val - 1 := i3_post
        have hi4 : i4.val = word x (i.val - 1) := by
          simp only [word, items_length, show i.val - 1 < 4 by omega,
            List.getElem!_eq_getElem?_getD] at hwi1
          rw [i4_post]
          simp only [hi3]
          simp [word, items_length, show i.val - 1 < 4 by omega,
            List.getElem?_eq_getElem] at hwi1 ⊢; exact hwi1
        have hi2 : i2.val = (word x i.val % 2^(64-s.val)) * 2^s.val := by
          have h := mul_pow_mod_word (word x i.val) s.val hs64
          norm_num at h
          simp [i2_post, hi1, Nat.shiftLeft_eq, U64.size, U64.numBits, h]
        have hi5 : i5.val = 64 - s.val := by
          simp [i5_post, orca_whirlpool_math.math.u256_math.U64_RESOLUTION]
        have hi6 : i6.val = word x (i.val - 1) / 2^(64-s.val) := by
          simp [i6_post, hi4, hi5, Nat.shiftRight_eq_div_pow]
        have hi7 : i7.val = (word x i.val * 2^s.val) % 2^64 +
            word x (i.val - 1) / 2^(64-s.val) := by
          have hlt2 : word x (i.val - 1) / 2^(64-s.val) < 2^s.val := by
            have hw := word_lt x (i.val - 1)
            have hab : 2^s.val * 2^(64-s.val) = 2^64 := by
              rw [← pow_add]; congr 1; omega
            apply Nat.div_lt_of_lt_mul
            nlinarith [hab, hw, show 0 < 2^(64-s.val) by positivity]
          have h := mul_pow_mod_word (word x i.val) s.val hs64
          norm_num at h
          simp [i7_post, hi2, hi6, or_add_of_lt_mul' _ _ _ hs hs64 hlt2, h]
        have hword : ∀ j, j < 4 → word ({ items := a } : U256) j =
            if j = i.val then i7.val else word result j := by
          intro j hj
          by_cases hji : j = i.val
          · subst hji; simp [word, a_post, items_length, hj]
          · simp [word, a_post, items_length, hji, hj]
        refine ⟨by rw [hs']; exact hs1, by rw [he']; omega, by rw [he']; omega, ?_, ?_, by rw [he']; omega⟩
        · intro j hj hj4
          rw [hword j hj4]
          by_cases hji : j = i.val
          · subst hji; simp [hi7]
          · simp [hji]; exact hdone j (by omega) hj4
        · intro j hj hj4
          rw [hword j hj4]
          by_cases hji : j = i.val
          · subst hji; omega
          · simp [hji]; exact hrest j (by omega) hj4
  · refine ⟨by dsimp only; exact hit1, by dsimp only; rw [hit4]; norm_num,
      by dsimp only; rw [hit4], ?_, fun i _ _ => rfl⟩
    intro i hi hi4
    dsimp only at hi
    rw [hit4] at hi
    omega
@[step]
theorem shift_right_spec (x : U256) (s : U32) :
    orca_whirlpool_math.math.u256_math.U256Muldiv.shift_right x s
    ⦃ y => val256 y = val256 x / 2^s.val ⦄ := by
  unfold orca_whirlpool_math.math.u256_math.U256Muldiv.shift_right
  step*
  · simp [i_post, orca_whirlpool_math.math.u256_math.U64_RESOLUTION,
      orca_whirlpool_math.math.u256_math.NUM_WORDS, U32.max, U32.numBits]
  · rename_i hge
    have hi1 : i1.val = 256 := by
      simp [i1_post, i_post, orca_whirlpool_math.math.u256_math.U64_RESOLUTION,
        orca_whirlpool_math.math.u256_math.NUM_WORDS]
    have hs256 : 256 ≤ s.val := by
      have : i1.val ≤ s.val := hge
      omega
    apply WP.spec_mono (new_spec 0#u128 0#u128)
    intro y hy
    simp at hy
    rw [hy.1]
    simp
    exact calc val256 x < 2^256 := val256_lt x
      _ ≤ 2^s.val := Nat.pow_le_pow_right (by norm_num) hs256
  · rename_i hlt
    have hi1 : i1.val = 256 := by
      simp [i1_post, i_post, orca_whirlpool_math.math.u256_math.U64_RESOLUTION,
        orca_whirlpool_math.math.u256_math.NUM_WORDS]
    have hs256 : s.val < 256 := by
      by_contra hc
      apply hlt
      show i1.val ≤ s.val
      omega
    apply WP.spec_bind (shift_right_loop0_spec result s)
    rintro ⟨s1, result1⟩ ⟨hs64, k, hk, hv⟩
    dsimp only at hs64 hk hv
    rw [result_post1] at hv
    by_cases hs0 : s1.val = 0
    · have hcond : s1 = 0#u32 := by
        apply UScalar.eq_of_val_eq
        simp [hs0]
      show (if s1 = 0#u32 then ok result1 else _) ⦃ _ ⦄
      rw [if_pos hcond]
      show ok result1 ⦃ _ ⦄
      simp only [WP.spec_ok]
      rw [hv]
      congr 2
      omega
    · have hcond : ¬ s1 = 0#u32 := by
        intro hc
        apply hs0
        have : s1.val = (0#u32).val := by rw [hc]
        simpa using this
      show (if s1 = 0#u32 then ok result1 else _) ⦃ _ ⦄
      rw [if_neg hcond]
      step*
      · simp [i2_post, orca_whirlpool_math.math.u256_math.NUM_WORDS]
      · have hw0 : word ({ items := a } : U256) 0 =
            word result1 0 / 2^s1.val + (word result1 1 % 2^s1.val) * 2^(64-s1.val) := by
          have h := result2_post 0 (by norm_num)
          simp [word, a_post, items_length] at h ⊢
          exact h
        have hw1 : word ({ items := a } : U256) 1 =
            word result1 1 / 2^s1.val + (word result1 2 % 2^s1.val) * 2^(64-s1.val) := by
          have h := result2_post 1 (by norm_num)
          simp [word, a_post, items_length] at h ⊢
          exact h
        have hw2 : word ({ items := a } : U256) 2 =
            word result1 2 / 2^s1.val + (word result1 3 % 2^s1.val) * 2^(64-s1.val) := by
          have h := result2_post 2 (by norm_num)
          simp [word, a_post, items_length] at h ⊢
          exact h
        have hw3 : word ({ items := a } : U256) 3 = word result1 3 / 2^s1.val := by
          have hi3 : i3.val = word result1 3 := by
            rw [i3_post]
            simp only [word, items_length, List.getElem!_eq_getElem?_getD,
              List.getElem?_eq_getElem] at result2_post1 ⊢
            simp [items_length] at result2_post1 ⊢
            exact result2_post1
          simp [word, a_post, items_length, i4_post, hi3, Nat.shiftRight_eq_div_pow]
        have hval := shift_right_words_val result1 ({ items := a } : U256) s1.val
          (by omega) hs64 hw0 hw1 hw2 hw3
        rw [hval, hv]
        rw [show s.val = s1.val + 64 * k from hk, pow_add, Nat.div_div_eq_div_mul]
        congr 1
        ring
@[step]
theorem shift_left_spec (x : U256) (s : U32) :
    orca_whirlpool_math.math.u256_math.U256Muldiv.shift_left x s
    ⦃ y => val256 y = (val256 x * 2^s.val) % 2^256 ⦄ := by
  unfold orca_whirlpool_math.math.u256_math.U256Muldiv.shift_left
  step*
  · simp [i_post, orca_whirlpool_math.math.u256_math.U64_RESOLUTION,
      orca_whirlpool_math.math.u256_math.NUM_WORDS, U32.max, U32.numBits]
  · rename_i hge
    have hi1 : i1.val = 256 := by
      simp [i1_post, i_post, orca_whirlpool_math.math.u256_math.U64_RESOLUTION,
        orca_whirlpool_math.math.u256_math.NUM_WORDS]
    have hs256 : 256 ≤ s.val := by
      have : i1.val ≤ s.val := hge
      omega
    apply WP.spec_mono (new_spec 0#u128 0#u128)
    intro y hy
    simp at hy
    rw [hy.1]
    simp
    have hdiv : 2^256 ∣ 2^s.val := Nat.pow_dvd_pow 2 hs256
    obtain ⟨c, hc⟩ := hdiv
    rw [hc]
    have : val256 x * (2^256 * c) = 2^256 * (val256 x * c) := by ring
    rw [this]
    norm_num [Nat.mul_mod_right]
  · rename_i hlt
    have hi1 : i1.val = 256 := by
      simp [i1_post, i_post, orca_whirlpool_math.math.u256_math.U64_RESOLUTION,
        orca_whirlpool_math.math.u256_math.NUM_WORDS]
    have hs256 : s.val < 256 := by
      by_contra hc
      apply hlt
      show i1.val ≤ s.val
      omega
    apply WP.spec_bind (shift_left_loop0_spec result s)
    rintro ⟨s1, result1⟩ ⟨hs64, k, hk, hv⟩
    dsimp only at hs64 hk hv
    rw [result_post1] at hv
    by_cases hs0 : s1.val = 0
    · have hcond : s1 = 0#u32 := by
        apply UScalar.eq_of_val_eq
        simp [hs0]
      show (if s1 = 0#u32 then ok result1 else _) ⦃ _ ⦄
      rw [if_pos hcond]
      show ok result1 ⦃ _ ⦄
      simp only [WP.spec_ok]
      rw [hv, show s.val = 64 * k by omega]
    · have hcond : ¬ s1 = 0#u32 := by
        intro hc
        apply hs0
        have : s1.val = (0#u32).val := by rw [hc]
        simpa using this
      show (if s1 = 0#u32 then ok result1 else _) ⦃ _ ⦄
      rw [if_neg hcond]
      step*
      · simp [iter_post, orca_whirlpool_math.math.u256_math.NUM_WORDS]
      · have hw0 : word ({ items := a } : U256) 0 =
            (word result1 0 * 2^s1.val) % 2^64 := by
          have hi2 : i2.val = word result1 0 := by
            rw [i2_post]
            simp only [word, items_length, List.getElem!_eq_getElem?_getD,
              List.getElem?_eq_getElem] at result2_post ⊢
            simp [items_length] at result2_post ⊢
            exact result2_post
          simp [word, a_post, items_length, i3_post, hi2, Nat.shiftLeft_eq,
            U64.size, U64.numBits]
        have hw1 : word ({ items := a } : U256) 1 =
            (word result1 1 * 2^s1.val) % 2^64 + word result1 0 / 2^(64-s1.val) := by
          have h := result2_post1 1 (by norm_num) (by norm_num)
          simp [word, a_post, items_length] at h ⊢
          exact h
        have hw2 : word ({ items := a } : U256) 2 =
            (word result1 2 * 2^s1.val) % 2^64 + word result1 1 / 2^(64-s1.val) := by
          have h := result2_post1 2 (by norm_num) (by norm_num)
          simp [word, a_post, items_length] at h ⊢
          exact h
        have hw3 : word ({ items := a } : U256) 3 =
            (word result1 3 * 2^s1.val) % 2^64 + word result1 2 / 2^(64-s1.val) := by
          have h := result2_post1 3 (by norm_num) (by norm_num)
          simp [word, a_post, items_length] at h ⊢
          exact h
        have hval := shift_left_words_val result1 ({ items := a } : U256) s1.val
          (by omega) hs64 hw0 hw1 hw2 hw3
        rw [hval, hv]
        have hpow : (2:Nat)^s.val = 2^(64*k) * 2^s1.val := by
          rw [show s.val = s1.val + 64 * k from hk, pow_add]; ring
        rw [hpow, ← Nat.mul_assoc]
        exact Nat.mod_mul_mod _ _ _

@[step]
theorem hi_u128_spec (l : U128) :
    orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 l
    ⦃ w => w.val = l.val / 2^64 ⦄ := by
  unfold orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128
    orca_whirlpool_math.math.u256_math.U64_RESOLUTION
  step*
@[step]
theorem get_word_u128_wp (x : U256) (i : Usize) (hi : i.val < 4) :
    orca_whirlpool_math.math.u256_math.U256Muldiv.get_word_u128 x i
    ⦃ w => w.val = word x i.val ⦄ := by
  obtain ⟨w, hw, hval⟩ := get_word_u128_spec x i hi
  rw [hw]; simp only [WP.spec_ok]; exact hval
@[step]
theorem get_word_wp (x : U256) (i : Usize) (hi : i.val < 4) :
    orca_whirlpool_math.math.u256_math.U256Muldiv.get_word x i
    ⦃ w => w.val = word x i.val ⦄ := by
  obtain ⟨w, hw, hval⟩ := get_word_spec x i hi
  rw [hw]; simp only [WP.spec_ok]; exact hval
@[step]
theorem update_word_wp (x : U256) (i : Usize) (v : U64) (hi : i.val < 4) :
    orca_whirlpool_math.math.u256_math.U256Muldiv.update_word x i v
    ⦃ y => (∀ j, j < 4 → j ≠ i.val → word y j = word x j) ∧
      word y i.val = v.val ∧
      val256 y + word x i.val * 2^(64 * i.val) =
        val256 x + v.val * 2^(64 * i.val) ⦄ := by
  obtain ⟨y, hy, hne, heq⟩ := update_word_spec x i v hi
  obtain ⟨y2, hy2, hval⟩ := update_word_val x i v hi
  rw [hy] at hy2
  simp at hy2
  subst hy2
  rw [hy]; simp only [WP.spec_ok]
  exact ⟨fun j _ hj => hne j hj, heq, hval⟩
@[step]
theorem add_spec (x y : U256) :
    orca_whirlpool_math.math.u256_math.U256Muldiv.add x y
    ⦃ z => val256 z = (val256 x + val256 y) % 2^256 ⦄ := by
  unfold orca_whirlpool_math.math.u256_math.U256Muldiv.add
    orca_whirlpool_math.math.u256_math.U256Muldiv.add_loop
  apply WP.spec_bind (new_spec 0#u128 0#u128)
  intro result hr
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Usize × U256 × U128 => 4 - p.1.start.val)
    (fun p : core.ops.range.Range Usize × U256 × U128 =>
      p.1.start.val ≤ 4 ∧ p.1.«end».val = 4 ∧ p.2.2.val ≤ 1 ∧
      (∀ i, p.1.start.val ≤ i → i < 4 → word p.2.1 i = 0) ∧
      val256 p.2.1 + p.2.2.val * 2^(64 * p.1.start.val) =
        ∑ i ∈ Finset.range p.1.start.val, (word x i + word y i) * 2^(64*i))
  · rintro ⟨r, result, carry⟩ ⟨hle, hend, hcarry, hzero, heq⟩
    dsimp only at hle hend hcarry hzero heq
    unfold orca_whirlpool_math.math.u256_math.U256Muldiv.add_loop.body
    apply WP.spec_bind (range_next_spec r)
    rintro ⟨o, iter1⟩ ⟨o_post, hend'⟩
    by_cases hlt : r.start.val < r.«end».val
    · simp [hlt] at o_post
      obtain ⟨ho, hstart'⟩ := o_post
      subst ho
      show (do
        let x1 ← orca_whirlpool_math.math.u256_math.U256Muldiv.get_word_u128 x r.start
        let y1 ← orca_whirlpool_math.math.u256_math.U256Muldiv.get_word_u128 y r.start
        let i1 ← x1 + y1
        let t ← i1 + carry
        let i2 ← orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo t
        let result1 ← orca_whirlpool_math.math.u256_math.U256Muldiv.update_word result r.start i2
        let carry1 ← orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 t
        ok (ControlFlow.cont (iter1, result1, carry1))) ⦃ _ ⦄
      step*
      · have hwx := word_lt x r.start.val
        have hwy := word_lt y r.start.val
        simp [x1_post, y1_post, U128.max, U128.numBits]
        omega
      · have hwx := word_lt x r.start.val
        have hwy := word_lt y r.start.val
        simp [i1_post, x1_post, y1_post, U128.max, U128.numBits]
        omega
      · have hx1 : x1.val = word x r.start.val := x1_post
        have hy1 : y1.val = word y r.start.val := y1_post
        have ht : t.val = word x r.start.val + word y r.start.val + carry.val := by
          simp [t_post, i1_post, hx1, hy1]
        have hi2 : i2.val = t.val % 2^64 := i2_post
        have hc1 : carry1.val = t.val / 2^64 := carry1_post
        have hwx := word_lt x r.start.val
        have hwy := word_lt y r.start.val
        have htlt : t.val < 2 * 2^64 := by omega
        have hword := result1_post
        have hval := result1_post2
        have hzeroi : word result r.start.val = 0 := hzero _ (le_refl _) (by omega)
        refine ⟨by rw [hstart']; omega, by rw [hend']; exact hend, by omega, ?_, ?_, by omega⟩
        · intro j hj hj4
          by_cases hji : j = r.start.val
          · subst hji; omega
          · rw [hword j hj4 hji]
            exact hzero j (by omega) hj4
        · have hsum : ∑ i ∈ Finset.range (r.start.val + 1),
              (word x i + word y i) * 2^(64*i) =
              (∑ i ∈ Finset.range r.start.val, (word x i + word y i) * 2^(64*i)) +
              (word x r.start.val + word y r.start.val) * 2^(64 * r.start.val) :=
            Finset.sum_range_succ _ _
          rw [hstart', hsum, ← heq]
          have hdiv := Nat.div_add_mod t.val (2^64)
          have hpow : (2:Nat)^(64 * (r.start.val + 1)) =
              2^64 * 2^(64 * r.start.val) := by
            rw [show 64 * (r.start.val + 1) = 64 + 64 * r.start.val by ring, pow_add]
          rw [hpow, hc1]
          rw [hzeroi] at hval
          simp only [zero_mul, add_zero] at hval
          rw [hi2] at hval
          linear_combination hval + (2^(64 * r.start.val)) * hdiv
            + (2^(64 * r.start.val)) * ht
    · simp [hlt] at o_post
      obtain ⟨ho, hstart'⟩ := o_post
      subst ho
      show ok (ControlFlow.done result) ⦃ _ ⦄
      simp only [WP.spec_ok]
      have hstart : r.start.val = 4 := by omega
      rw [hstart] at heq
      have hsum : ∑ i ∈ Finset.range 4, (word x i + word y i) * 2^(64*i) =
          val256 x + val256 y := by
        simp [Finset.sum_range_succ, val256]
        ring
      rw [hsum] at heq
      have hthis : val256 x + val256 y = val256 result + carry.val * 2^256 := by
        have hpow : (2:Nat)^(64*4) = 2^256 := by norm_num
        rw [hpow] at heq
        omega
      rw [hthis]
      simp [Nat.add_mul_mod_self_left]
      exact (Nat.mod_eq_of_lt (val256_lt result)).symm
  · refine ⟨by norm_num, ?_, by norm_num, ?_, by simp [hr]⟩
    · simp [orca_whirlpool_math.math.u256_math.NUM_WORDS]
    · intro i _ hi
      have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hc with h|h|h|h <;> simp [h, hr]
set_option maxHeartbeats 800000 in
@[step]
theorem hi_lo_spec (a b : U64) :
    orca_whirlpool_math.math.u256_math.hi_lo a b
    ⦃ w => w.val = a.val * 2^64 + b.val ⦄ := by
  unfold orca_whirlpool_math.math.u256_math.hi_lo
    orca_whirlpool_math.math.u256_math.U64_RESOLUTION
  step*
  · have ha := a.hmax
    have hb := b.hmax
    simp at ha hb
    simp only [i_post, i1_post, i2_post, UScalar.cast_val_eq, UScalar.val_or, Nat.shiftLeft_eq,
      U128.size, U128.numBits]
    have hnb : UScalarTy.U128.numBits = 128 := rfl
    simp only [hnb]
    norm_num only []
    rw [Nat.mod_eq_of_lt (show a.val < 340282366920938463463374607431768211456 by omega),
      Nat.mod_eq_of_lt (show b.val < 340282366920938463463374607431768211456 by omega),
      Nat.mod_eq_of_lt (show a.val * 18446744073709551616 <
      340282366920938463463374607431768211456 by nlinarith [ha])]
    have h := or_shift_add a.val b.val (by omega)
    rw [Nat.shiftLeft_eq] at h
    norm_num at h
    exact h
set_option maxHeartbeats 800000 in
theorem val256_div_pow_succ (x : U256) (j : Nat) (hj : j < 4) :
    val256 x / 2^(64 * j) = (val256 x / 2^(64 * (j+1))) * 2^64 + word x j := by
  have h0 := word_lt x 0; have h1 := word_lt x 1
  have h2 := word_lt x 2; have h3 := word_lt x 3
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hc with h|h|h|h <;> simp [val256, h] <;> omega

theorem div_add_mul_div_eq (a q P B : Nat) (hP : 0 < P) (hB : 0 < B) (hq : q < B)
    (ha : a % P < P) (hdecomp : P * (a / P) + a % P = a)
    (hdiv : a / P = (a / (P * B)) * B) :
    (a + q * P) / (P * B) = a / (P * B) := by
  have hlow : a % P + q * P < P * B := by
    nlinarith [ha, hq, hP]
  have haeq : a = (P * B) * (a / (P * B)) + a % P := by
    nlinarith [hdecomp, hdiv]
  conv_lhs => rw [haeq]
  have : (P * B) * (a / (P * B)) + a % P + q * P =
      (a % P + q * P) + (P * B) * (a / (P * B)) := by ring
  rw [this, Nat.add_mul_div_left _ _ (by positivity : 0 < P * B),
    Nat.div_eq_of_lt hlow, zero_add]
set_option maxHeartbeats 1600000 in
theorem div_loop0_spec (x d q0 : U256) (n : Usize) (hn : n.val ≤ 4)
    (hd : 0 < word d 0) (hq0 : ∀ i, i < 4 → word q0 i = 0)
    (hx : ∀ i, n.val ≤ i → i < 4 → word x i = 0)
    (it : core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
    (hit : it.iter.start.val = 0 ∧ it.iter.«end».val = n.val) :
    orca_whirlpool_math.math.u256_math.U256Muldiv.div_loop0 it d x q0 0#u128
    ⦃ p => val256 x = val256 p.1 * word d 0 + p.2.val ∧
      p.2.val < word d 0 ∧ (∀ i, n.val ≤ i → i < 4 → word p.1 i = 0) ⦄ := by
  obtain ⟨hit0, hitn⟩ := hit
  unfold orca_whirlpool_math.math.u256_math.U256Muldiv.div_loop0
  apply loop.spec_decr_nat
    (fun p : core.iter.adapters.rev.Rev (core.ops.range.Range Usize) × U256 × U128 =>
      p.1.iter.«end».val)
    (fun p : core.iter.adapters.rev.Rev (core.ops.range.Range Usize) × U256 × U128 =>
      p.1.iter.start.val = 0 ∧ p.1.iter.«end».val ≤ n.val ∧
      p.2.2.val < word d 0 ∧
      (∀ i, i < p.1.iter.«end».val → word p.2.1 i = 0) ∧
      (∀ i, n.val ≤ i → i < 4 → word p.2.1 i = 0) ∧
      val256 x / 2^(64 * p.1.iter.«end».val) =
        (val256 p.2.1 / 2^(64 * p.1.iter.«end».val)) * word d 0 + p.2.2.val)
  · rintro ⟨it, q, k⟩ ⟨hs, hm, hk, hqlo, hqhi, heq⟩
    dsimp only at hs hm hk hqlo hqhi heq
    unfold orca_whirlpool_math.math.u256_math.U256Muldiv.div_loop0.body
    apply WP.spec_bind (rev_next_spec it hs)
    rintro ⟨o, it'⟩ hr
    dsimp only at hr
    rcases hr with ⟨hend, ho, hit'⟩ | ⟨hend, j, ho, hj, hs', he'⟩
    · subst ho; subst hit'
      show ok (ControlFlow.done (q, k)) ⦃ _ ⦄
      simp only [WP.spec_ok]
      rw [hend] at heq
      simp at heq
      exact ⟨heq, hk, hqhi⟩
    · subst ho
      show (do
        let i ← orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo k
        let i1 ← orca_whirlpool_math.math.u256_math.U256Muldiv.get_word x j
        let d1 ← orca_whirlpool_math.math.u256_math.hi_lo i i1
        let d2 ← orca_whirlpool_math.math.u256_math.U256Muldiv.get_word_u128 d 0#usize
        let q1 ← d1 / d2
        let i2 ← d2 * q1
        let k1 ← d1 - i2
        let i3 ← orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo q1
        let quotient1 ← orca_whirlpool_math.math.u256_math.U256Muldiv.update_word q j i3
        ok (ControlFlow.cont (it', quotient1, k1))) ⦃ _ ⦄
      step*
      · have hkm : k.val % 2^64 = k.val :=
          Nat.mod_eq_of_lt (lt_trans hk (word_lt d 0))
        have hd1 : d1.val = k.val * 2^64 + word x j.val := by
          rw [d1_post, i_post, i1_post, hkm]
        have h1 : d1.val < word d 0 * 2^64 := by
          rw [hd1]
          have hw := word_lt x j.val
          nlinarith [hk, hw]
        have hq1lt : q1.val < 2^64 := by
          rw [q1_post, d2_post]
          apply Nat.div_lt_of_lt_mul
          nlinarith [h1]
        have hle : d2.val * q1.val ≤ d1.val := by
          rw [q1_post, d2_post]
          exact Nat.mul_div_le _ _
        have hd1lt : d1.val < 2^128 := by
          have hw := word_lt d 0
          nlinarith [h1, hw]
        have hmax : U128.max = 2^128 - 1 := by simp [U128.max, U128.numBits]
        rw [hmax, d2_post] at *
        omega
      · have hd2 : d2.val = word d 0 := d2_post
        have hle : d2.val * q1.val ≤ d1.val := by
          rw [q1_post, d2_post]
          exact Nat.mul_div_le _ _
        omega
      · have hkm : k.val % 2^64 = k.val :=
          Nat.mod_eq_of_lt (lt_trans hk (word_lt d 0))
        have hd1 : d1.val = k.val * 2^64 + word x j.val := by
          rw [d1_post, i_post, i1_post, hkm]
        have hq1 : q1.val = d1.val / word d 0 := by
          rw [q1_post, d2_post]
        have hk1 : k1.val = d1.val % word d 0 := by
          have hdiv := Nat.div_add_mod d1.val (word d 0)
          rw [k1_post, i2_post, d2_post, hq1]
          omega
        have hi3 : i3.val = q1.val := by
          rw [i3_post]
          apply Nat.mod_eq_of_lt
          have h1 : d1.val < word d 0 * 2^64 := by
            rw [hd1]
            have hw := word_lt x j.val
            nlinarith [hk, hw]
          rw [hq1]
          apply Nat.div_lt_of_lt_mul
          nlinarith [h1]
        have hqword := quotient1_post
        have hqval := quotient1_post2
        refine ⟨hs', by omega, by rw [hk1]; exact Nat.mod_lt _ hd, ?_, ?_, ?_, by omega⟩
        · intro i hi
          by_cases hij : i = j.val
          · subst hij; omega
          · rw [hqword i (by omega) hij]
            exact hqlo i (by omega)
        · intro i hi hi4
          by_cases hij : i = j.val
          · subst hij; omega
          · rw [hqword i hi4 hij]
            exact hqhi i hi hi4
        · have hm1 : it'.iter.«end».val = j.val := by omega
          rw [hm1]
          have hsplitx : val256 x / 2^(64 * j.val) =
              (val256 x / 2^(64 * it.iter.«end».val)) * 2^64 + word x j.val := by
            have h := val256_div_pow_succ x j.val (by omega)
            rwa [show j.val + 1 = it.iter.«end».val by omega] at h
          have hsplitq : val256 quotient1 / 2^(64 * j.val) =
              (val256 q / 2^(64 * it.iter.«end».val)) * 2^64 + q1.val := by
            have h1 := val256_div_pow_succ quotient1 j.val (by omega)
            rw [show j.val + 1 = it.iter.«end».val by omega] at h1
            have h2 : val256 quotient1 / 2^(64 * it.iter.«end».val) =
                val256 q / 2^(64 * it.iter.«end».val) := by
              have hqj : word q j.val = 0 := hqlo j.val (by omega)
              rw [hqj] at hqval
              simp only [zero_mul, add_zero] at hqval
              rw [hqval, hi3]
              have hpow : (2:Nat)^(64 * it.iter.«end».val) =
                  2^(64 * j.val) * 2^64 := by
                rw [show it.iter.«end».val = j.val + 1 by omega,
                  show 64 * (j.val + 1) = 64 * j.val + 64 by ring, pow_add]
              rw [hpow]
              have hqlo' : val256 q / 2^(64 * j.val) =
                  (val256 q / 2^(64 * it.iter.«end».val)) * 2^64 := by
                have h := val256_div_pow_succ q j.val (by omega)
                rw [show j.val + 1 = it.iter.«end».val by omega, hqj, add_zero] at h
                exact h
              have hlt : q1.val < 2^64 := by
                have h1' : d1.val < word d 0 * 2^64 := by
                  rw [hd1]
                  have hw := word_lt x j.val
                  nlinarith [hk, hw]
                rw [hq1]
                apply Nat.div_lt_of_lt_mul
                nlinarith [h1']
              have hmodq : val256 q % 2^(64 * j.val) < 2^(64 * j.val) :=
                Nat.mod_lt _ (by positivity)
              have hdecomp := Nat.div_add_mod (val256 q) (2^(64 * j.val))
              exact div_add_mul_div_eq (val256 q) q1.val (2^(64 * j.val)) (2^64)
                (by positivity) (by positivity) hlt hmodq hdecomp (by
                  rw [hqlo']
                  congr 1
                  rw [show it.iter.«end».val = j.val + 1 by omega,
                    show 64 * (j.val + 1) = 64 * j.val + 64 by ring, pow_add])
            rw [h2] at h1
            have hwordj : word quotient1 j.val = q1.val := by
              rw [quotient1_post1, hi3]
            rwa [hwordj] at h1
          rw [hsplitx, hsplitq, heq, hq1, hk1]
          have hdiv := Nat.div_add_mod d1.val (word d 0)
          nlinarith [hdiv, hd1]
  · refine ⟨by dsimp only; exact hit0, by dsimp only; omega, hd,
      fun i hi => hq0 i (by dsimp only at hi; omega),
      fun i _ hi => hq0 i hi, ?_⟩
    have hx0 : val256 x / 2^(64 * n.val) = 0 := by
      apply Nat.div_eq_of_lt
      have hc : n.val = 0 ∨ n.val = 1 ∨ n.val = 2 ∨ n.val = 3 ∨ n.val = 4 := by omega
      have h0 := word_lt x 0; have h1 := word_lt x 1
      have h2 := word_lt x 2; have h3 := word_lt x 3
      rcases hc with h|h|h|h|h
      · simp [val256, h, hx 0 (by omega) (by norm_num), hx 1 (by omega) (by norm_num),
          hx 2 (by omega) (by norm_num), hx 3 (by omega) (by norm_num)]
      · simp only [val256]
        rw [h, hx 1 (by omega) (by norm_num), hx 2 (by omega) (by norm_num),
          hx 3 (by omega) (by norm_num)]
        omega
      · simp only [val256]
        rw [h, hx 2 (by omega) (by norm_num), hx 3 (by omega) (by norm_num)]
        omega
      · simp only [val256]
        rw [h, hx 3 (by omega) (by norm_num)]
        omega
      · simp only [val256]
        rw [h]
        omega
    dsimp only
    rw [hitn, hx0]
    simp [val256, hq0]

theorem lo_u128_spec (l : U128) :
    orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 l
    ⦃ w => w.val = l.val % 2^64 ⦄ := by
  unfold orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128
    orca_whirlpool_math.math.u256_math.U64_MAX
  step*
  simp only [UScalar.val_and]
  show l.val &&& (2^64 - 1) = l.val % 2^64
  exact land_mask _ _

theorem mod_add_sub_of_le (a e M : Nat) (hM : 0 < M) (he : e < M)
    (h : e ≤ (a + e) % M) : (a + e) % M - e = a % M := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt he] at h ⊢
  by_cases hc : a % M + e < M
  · rw [Nat.mod_eq_of_lt hc] at h ⊢; omega
  · have h1 : (a % M + e) % M = a % M + e - M := by
      rw [Nat.mod_eq_sub_mod (by omega : M ≤ a % M + e)]
      apply Nat.mod_eq_of_lt
      have := Nat.mod_lt a hM; omega
    rw [h1] at h
    have := Nat.mod_lt a hM; omega
set_option maxHeartbeats 1600000 in
theorem div_loop_loop0_spec (d1 e q0 r0 cmp10 cmp20 : U128) (u : Nat)
    (hd1lo : 2^63 ≤ d1.val) (hd1hi : d1.val < 2^64) (he : e.val < 2^64)
    (hu : u < 2^64) (hr0 : r0.val < d1.val)
    (hC : q0.val * d1.val + r0.val < d1.val * 2^64 + 2^64)
    (hcmp1 : cmp10.val = r0.val * 2^64 + u)
    (hcmp2 : cmp20.val = (q0.val * e.val) % 2^128) :
    orca_whirlpool_math.math.u256_math.div_loop_loop0 d1 q0 r0 e cmp10 cmp20
    ⦃ q' => q'.val < 2^64 ∧ q'.val ≤ q0.val ∧
      ∃ r', q'.val * d1.val + r' = q0.val * d1.val + r0.val ∧
        (q'.val * e.val ≤ r' * 2^64 + u ∨ 2^64 ≤ r') ⦄ := by
  unfold orca_whirlpool_math.math.u256_math.div_loop_loop0
  apply loop.spec_decr_nat
    (fun p : U128 × U128 × U128 × U128 => p.1.val)
    (fun p : U128 × U128 × U128 × U128 =>
      p.1.val ≤ q0.val ∧ p.2.1.val < 2^64 ∧
      p.1.val * d1.val + p.2.1.val = q0.val * d1.val + r0.val ∧
      p.2.2.1.val = p.2.1.val * 2^64 + u ∧
      p.2.2.2.val = (p.1.val * e.val) % 2^128)
  · rintro ⟨q, r, cmp1, cmp2⟩ ⟨hqle, hrB, heq, hcmp1', hcmp2'⟩
    dsimp only at hqle hrB heq hcmp1' hcmp2'
    have hqbound : q.val ≤ 2^64 + 1 := by
      by_contra h
      push Not at h
      nlinarith [heq, hC, hd1lo, hrB]
    unfold orca_whirlpool_math.math.u256_math.div_loop_loop0.body
    step*
    · -- done, hi q ≠ 0, hi rhat1 ≠ 0
      have hqne : (i != 0#u64) = true := by assumption
      have hrne : (i1 != 0#u64) = true := by assumption
      simp only [bne_iff_ne, ne_eq] at hqne hrne
      have hi0 : i.val ≠ 0 := fun hv => hqne (UScalar.eq_of_val_eq hv)
      have hi10 : i1.val ≠ 0 := fun hv => hrne (UScalar.eq_of_val_eq hv)
      have hqB : 2^64 ≤ q.val := by omega
      have hrB1 : 2^64 ≤ rhat1.val := by omega
      have hqleB : q.val ≤ 2^64 := by
        by_contra h; push Not at h
        have hqeq : q.val = 2^64 + 1 := by omega
        nlinarith [heq, hC, hqeq, rhat1_post, hrB1]
      refine ⟨by omega, by omega, rhat1.val, ?_, Or.inr hrB1⟩
      have hmul : qhat1.val * d1.val = q.val * d1.val - d1.val := by
        rw [qhat1_post, Nat.sub_mul, one_mul]
      have hqd : d1.val ≤ q.val * d1.val :=
        Nat.le_mul_of_pos_left _ qhat1_post1
      omega
    · -- side e ≤ cmp2, hi q ≠ 0
      have hqne : (i != 0#u64) = true := by assumption
      simp only [bne_iff_ne, ne_eq] at hqne
      have hi0 : i.val ≠ 0 := fun hv => hqne (UScalar.eq_of_val_eq hv)
      have hqB : 2^64 ≤ q.val := by omega
      have hqeq : q.val = 2^64 ∨ q.val = 2^64 + 1 := by omega
      rw [hcmp2']
      rcases hqeq with hqeq | hqeq <;> rw [hqeq]
      · rw [Nat.mod_eq_of_lt (by nlinarith [he])]
        nlinarith [he]
      · by_cases he1 : e.val = 2^64 - 1
        · rw [he1]
          have hprod : (2^64 + 1) * (2^64 - 1) = 2^128 - 1 := by
            have h2 : (2:Nat)^128 = 2^64 * 2^64 := by
              rw [show (128:Nat) = 64 + 64 from rfl, pow_add]
            have h3 : (2^64 + 1) * (2^64 - 1) =
                (2^64 + 1) * 2^64 - (2^64 + 1) := by
              rw [Nat.mul_sub, Nat.mul_one]
            have h4 : (2^64 + 1) * 2^64 = 2^64 * 2^64 + 2^64 := by
              rw [Nat.add_mul, Nat.one_mul]
            omega
          rw [hprod, Nat.mod_eq_of_lt (by norm_num)]
          omega
        · rw [Nat.mod_eq_of_lt (by nlinarith [he, he1])]
          nlinarith [he]
    · -- cont, hi q ≠ 0
      have hrne : ¬ (i1 != 0#u64) = true := by assumption
      simp only [bne_iff_ne, ne_eq, not_not] at hrne
      have hi10 : i1.val = 0 := by
        have h := congrArg UScalar.val hrne; simpa using h
      have hrhatB : rhat1.val < 2^64 := by omega
      have hmul : qhat1.val * d1.val = q.val * d1.val - d1.val := by
        rw [qhat1_post, Nat.sub_mul, one_mul]
      have hqd : d1.val ≤ q.val * d1.val :=
        Nat.le_mul_of_pos_left _ qhat1_post1
      refine ⟨by omega, hrhatB, by omega, ?_, ?_, by omega⟩
      · have hmod : (r.val * 2^64 + u) % 2^64 = u := by
          rw [Nat.mul_comm r.val (2^64), Nat.add_comm (2^64 * r.val) u,
            Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hu]
        rw [cmp11_post, i2_post, i3_post, Nat.mod_eq_of_lt hrhatB, hcmp1', hmod]
      · have hqe : q.val * e.val = qhat1.val * e.val + e.val := by
          have h1 : qhat1.val * e.val = q.val * e.val - e.val := by
            rw [qhat1_post, Nat.sub_mul, one_mul]
          have h2 : e.val ≤ q.val * e.val :=
            Nat.le_mul_of_pos_left _ qhat1_post1
          omega
        have hle : e.val ≤ (qhat1.val * e.val + e.val) % 2^128 := by
          rw [← hqe, ← hcmp2']; exact cmp21_post1
        rw [cmp21_post, hcmp2', hqe]
        exact mod_add_sub_of_le _ _ _ (by norm_num) (by omega) hle
    · -- done, hi q = 0, cmp2 > cmp1, hi rhat1 ≠ 0
      have hqne : ¬ (i != 0#u64) = true := by assumption
      have hrne : (i1 != 0#u64) = true := by assumption
      simp only [bne_iff_ne, ne_eq, not_not] at hqne
      simp only [bne_iff_ne, ne_eq] at hrne
      have hi0 : i.val = 0 := by
        have h := congrArg UScalar.val hqne; simpa using h
      have hi10 : i1.val ≠ 0 := fun hv => hrne (UScalar.eq_of_val_eq hv)
      have hqB : q.val < 2^64 := by omega
      have hrB1 : 2^64 ≤ rhat1.val := by omega
      have hmul : qhat1.val * d1.val = q.val * d1.val - d1.val := by
        rw [qhat1_post, Nat.sub_mul, one_mul]
      have hqd : d1.val ≤ q.val * d1.val :=
        Nat.le_mul_of_pos_left _ qhat1_post1
      refine ⟨by omega, by omega, rhat1.val, by omega, Or.inr hrB1⟩
    · -- side e ≤ cmp2, hi q = 0, cmp2 > cmp1
      have hqne : ¬ (i != 0#u64) = true := by assumption
      have hcmp : cmp2 > cmp1 := by assumption
      simp only [bne_iff_ne, ne_eq, not_not] at hqne
      have hi0 : i.val = 0 := by
        have h := congrArg UScalar.val hqne; simpa using h
      have hqB : q.val < 2^64 := by omega
      have hcmp2eq : cmp2.val = q.val * e.val := by
        rw [hcmp2', Nat.mod_eq_of_lt (by nlinarith [hqB, he])]
      have hqpos : 0 < q.val := by
        by_contra h; push Not at h
        have hq0 : q.val = 0 := by omega
        have hlt : cmp1.val < cmp2.val := hcmp
        omega
      rw [hcmp2eq]
      exact Nat.le_mul_of_pos_left _ hqpos
    · -- cont, hi q = 0, cmp2 > cmp1
      have hrne : ¬ (i1 != 0#u64) = true := by assumption
      simp only [bne_iff_ne, ne_eq, not_not] at hrne
      have hi10 : i1.val = 0 := by
        have h := congrArg UScalar.val hrne; simpa using h
      have hrhatB : rhat1.val < 2^64 := by omega
      have hmul : qhat1.val * d1.val = q.val * d1.val - d1.val := by
        rw [qhat1_post, Nat.sub_mul, one_mul]
      have hqd : d1.val ≤ q.val * d1.val :=
        Nat.le_mul_of_pos_left _ qhat1_post1
      refine ⟨by omega, hrhatB, by omega, ?_, ?_, by omega⟩
      · have hmod : (r.val * 2^64 + u) % 2^64 = u := by
          rw [Nat.mul_comm r.val (2^64), Nat.add_comm (2^64 * r.val) u,
            Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hu]
        rw [cmp11_post, i2_post, i3_post, Nat.mod_eq_of_lt hrhatB, hcmp1', hmod]
      · have hqe : q.val * e.val = qhat1.val * e.val + e.val := by
          have h1 : qhat1.val * e.val = q.val * e.val - e.val := by
            rw [qhat1_post, Nat.sub_mul, one_mul]
          have h2 : e.val ≤ q.val * e.val :=
            Nat.le_mul_of_pos_left _ qhat1_post1
          omega
        have hle : e.val ≤ (qhat1.val * e.val + e.val) % 2^128 := by
          rw [← hqe, ← hcmp2']; exact cmp21_post1
        rw [cmp21_post, hcmp2', hqe]
        exact mod_add_sub_of_le _ _ _ (by norm_num) (by omega) hle
    · -- done, hi q = 0, cmp2 ≤ cmp1
      have hqne : ¬ (i != 0#u64) = true := by assumption
      have hcmp : ¬ cmp2 > cmp1 := by assumption
      simp only [bne_iff_ne, ne_eq, not_not] at hqne
      have hi0 : i.val = 0 := by
        have h := congrArg UScalar.val hqne; simpa using h
      have hqB : q.val < 2^64 := by omega
      have hcmp2eq : cmp2.val = q.val * e.val := by
        rw [hcmp2', Nat.mod_eq_of_lt (by nlinarith [hqB, he])]
      refine ⟨hqB, hqle, r.val, heq, Or.inl ?_⟩
      have hle : cmp2.val ≤ cmp1.val := by
        by_contra h; push Not at h
        apply hcmp
        exact h
      omega
  · dsimp only
    exact ⟨le_refl _, by omega, rfl, hcmp1, hcmp2⟩

theorem wrapping_add_val (a b : U128) :
    (core.num.U128.wrapping_add a b).val = (a.val + b.val) % 2^128 := by
  show (a.bv + b.bv).toNat = (a.bv.toNat + b.bv.toNat) % 2^128
  rw [BitVec.toNat_add]
theorem wrapping_sub_val64 (a b : U64) :
    (core.num.U64.wrapping_sub a b).val = (a.val + 2^64 - b.val) % 2^64 := by
  show (a.bv - b.bv).toNat = (a.bv.toNat + 2^64 - b.bv.toNat) % 2^64
  rw [BitVec.toNat_sub]
  have ha : a.bv.toNat < 2^64 := a.bv.isLt
  have hb : b.bv.toNat < 2^64 := b.bv.isLt
  omega
theorem wrapping_sub_val (a b : U128) :
    (core.num.U128.wrapping_sub a b).val = (a.val + 2^128 - b.val) % 2^128 := by
  show (a.bv - b.bv).toNat = (a.bv.toNat + 2^128 - b.bv.toNat) % 2^128
  rw [BitVec.toNat_sub]
  have ha : a.bv.toNat < 2^128 := a.bv.isLt
  have hb : b.bv.toNat < 2^128 := b.bv.isLt
  omega
def seg (x : U256) (a m : Nat) : Nat :=
  ∑ i ∈ Finset.range m, word x (a + i) * 2^(64 * (a + i))
theorem seg_zero (x : U256) (a : Nat) : seg x a 0 = 0 := by simp [seg]
theorem seg_succ (x : U256) (a m : Nat) :
    seg x a (m + 1) = seg x a m + word x (a + m) * 2^(64 * (a + m)) := by
  simp [seg, Finset.sum_range_succ]
theorem val256_eq_seg (x : U256) : val256 x = seg x 0 4 := by
  simp [seg, val256, Finset.sum_range_succ]
theorem seg_eq_of_words_eq (x y : U256) (a m : Nat)
    (h : ∀ i, i < m → word y (a + i) = word x (a + i)) :
    seg y a m = seg x a m := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]
theorem seg_update_succ (x y : U256) (a m : Nat)
    (hlo : ∀ i, i < m → word y (a + i) = word x (a + i)) :
    seg y a (m + 1) = seg x a m + word y (a + m) * 2^(64 * (a + m)) := by
  rw [seg_succ, seg_eq_of_words_eq x y a m hlo]

set_option maxHeartbeats 6400000 in
theorem div_loop_loop2_spec (index n : Usize) (dividend divisor : U256) (t0 : U128)
    (hidxn : index.val + n.val ≤ 4) :
    orca_whirlpool_math.math.u256_math.div_loop_loop2
      { start := 0#usize, «end» := n } index dividend divisor 0#u128 t0
    ⦃ p => seg p.1 index.val n.val + p.2.val * 2^(64 * (index.val + n.val)) =
        seg dividend index.val n.val + 2^(64 * index.val) * seg divisor 0 n.val ∧
      p.2.val ≤ 1 ∧
      (∀ j, j < 4 → (j < index.val ∨ index.val + n.val ≤ j) →
        word p.1 j = word dividend j) ⦄ := by
  unfold orca_whirlpool_math.math.u256_math.div_loop_loop2
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Usize × U256 × U128 × U128 =>
      n.val - p.1.start.val)
    (fun p : core.ops.range.Range Usize × U256 × U128 × U128 =>
      p.1.start.val ≤ n.val ∧ p.1.«end».val = n.val ∧ p.2.2.1.val ≤ 1 ∧
      seg p.2.1 index.val p.1.start.val +
          p.2.2.1.val * 2^(64 * (index.val + p.1.start.val)) =
        seg dividend index.val p.1.start.val +
          2^(64 * index.val) * seg divisor 0 p.1.start.val ∧
      (∀ j, j < 4 → (j < index.val ∨ index.val + p.1.start.val ≤ j) →
        word p.2.1 j = word dividend j))
  · rintro ⟨r, cur, k, t⟩ ⟨hmn, hend, hk, heq, hout⟩
    dsimp only at hmn hend hk heq hout
    unfold orca_whirlpool_math.math.u256_math.div_loop_loop2.body
    apply WP.spec_bind (range_next_spec r)
    rintro ⟨o, iter1⟩ ⟨o_post, hend'⟩
    by_cases hlt : r.start.val < r.«end».val
    · simp [hlt] at o_post
      obtain ⟨ho, hstart'⟩ := o_post
      subst ho
      show (do
        let i1 ← index + r.start
        let i2 ← orca_whirlpool_math.math.u256_math.U256Muldiv.get_word_u128 cur i1
        let i3 ← orca_whirlpool_math.math.u256_math.U256Muldiv.get_word_u128 divisor r.start
        let i4 ← lift (core.num.U128.wrapping_add i2 i3)
        let t1 ← lift (core.num.U128.wrapping_add i4 k)
        let i5 ← orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo t1
        let dividend1 ← orca_whirlpool_math.math.u256_math.U256Muldiv.update_word cur i1 i5
        let k1 ← t1 >>> orca_whirlpool_math.math.u256_math.U64_RESOLUTION
        ok (ControlFlow.cont (iter1, dividend1, k1, t1))) ⦃ _ ⦄
      step*
      · unfold orca_whirlpool_math.math.u256_math.U64_RESOLUTION
        norm_num
      · have hi1 : i1.val = index.val + r.start.val := i1_post
        have hwordcur : word cur i1.val = word dividend i1.val :=
          hout i1.val (by omega) (Or.inr (by omega))
        have ht1 : t1.val = word dividend i1.val + word divisor r.start.val + k.val := by
          rw [t1_post, wrapping_add_val, i4_post, wrapping_add_val, i2_post, i3_post,
            hwordcur]
          have hw1 := word_lt dividend i1.val
          have hw2 := word_lt divisor r.start.val
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hk1 : k1.val = t1.val / 2^64 := by
          rw [k1_post]
          simp [orca_whirlpool_math.math.u256_math.U64_RESOLUTION,
            Nat.shiftRight_eq_div_pow]
        have hw1 := word_lt dividend i1.val
        have hw2 := word_lt divisor r.start.val

        refine ⟨by omega, by rw [hend', hend], by omega, ?_, ?_, by omega⟩
        · have hseg1 : seg dividend1 index.val (r.start.val + 1) =
              seg cur index.val r.start.val +
                i5.val * 2^(64 * (index.val + r.start.val)) := by
            have h := seg_update_succ cur dividend1 index.val r.start.val
              (fun i hi => dividend1_post (index.val + i) (by omega) (by omega))
            rwa [← hi1, dividend1_post1, hi1] at h
          have hpow1 : 2^(64 * (index.val + (r.start.val + 1))) =
              2^64 * 2^(64 * (index.val + r.start.val)) := by
            rw [show 64 * (index.val + (r.start.val + 1)) =
              64 + 64 * (index.val + r.start.val) by ring, pow_add]
          have hpow2 : 2^(64 * index.val) *
                (word divisor (0 + r.start.val) * 2^(64 * (0 + r.start.val))) =
              word divisor r.start.val * 2^(64 * (index.val + r.start.val)) := by
            simp only [zero_add]
            rw [← Nat.mul_assoc, Nat.mul_comm (2^(64 * index.val))
                (word divisor r.start.val), Nat.mul_assoc, ← pow_add,
              show 64 * index.val + 64 * r.start.val =
                64 * (index.val + r.start.val) by ring]
          have ht1P : t1.val * 2^(64 * (index.val + r.start.val)) =
              (word dividend i1.val + word divisor r.start.val + k.val) *
                2^(64 * (index.val + r.start.val)) := by rw [ht1]
          have hdivmod := Nat.div_add_mod t1.val (2^64)
          rw [hi1] at ht1P
          have hkey0 : i5.val + 2^64 * k1.val = t1.val := by
            rw [i5_post, hk1, Nat.add_comm]
            exact Nat.div_add_mod t1.val (2^64)
          have hkey : (i5.val + 2^64 * k1.val) *
                2^(64 * (index.val + r.start.val)) =
              t1.val * 2^(64 * (index.val + r.start.val)) := by
            rw [hkey0]
          rw [hstart', hseg1, seg_succ dividend index.val r.start.val,
            seg_succ divisor 0 r.start.val,
            Nat.left_distrib (2^(64 * index.val)) (seg divisor 0 r.start.val) _,
            hpow1, hpow2]
          set P := 2^(64 * (index.val + r.start.val)) with hP
          linear_combination heq + hkey + ht1P
        · intro j hj4 hj
          by_cases hji : j = i1.val
          · omega
          · rw [dividend1_post j hj4 hji]
            exact hout j hj4 (by omega)
    · simp [hlt] at o_post
      obtain ⟨ho, hstart'⟩ := o_post
      subst ho
      show ok (ControlFlow.done (cur, k)) ⦃ _ ⦄
      simp only [WP.spec_ok]
      have hm : r.start.val = n.val := by omega
      rw [hm] at heq hout
      exact ⟨heq, hk, hout⟩
  · dsimp only
    refine ⟨by simp, rfl, by simp, by simp [seg], fun j _ _ => rfl⟩

theorem mulsub_identity (w k p t i5 i6 k1 i8 i9 i10 : Nat)
    (hw : w < 2^64) (hk : k < 2^64)
    (hpbound : p ≤ (2^64 - 1) * (2^64 - 1))
    (hi5 : i5 = p % 2^64)
    (htcase : (k + i5 ≤ w ∧ t = w - k - i5) ∨ (w < k + i5 ∧ t = w + 2^128 - k - i5))
    (hi6 : i6 = t % 2^64)
    (hi8 : i8 = (p / 2^64) % 2^64)
    (hi9 : i9 = t / 2^64)
    (hi10 : i10 = i9 % 2^64)
    (hk1 : k1 = (i8 + 2^64 - i10) % 2^64) (htlt0 : t < 2^128) :
    w + 2^64 * k1 = i6 + k + p := by
  have hi5lt : i5 < 2^64 := by rw [hi5]; exact Nat.mod_lt _ (by norm_num)
  have hi6lt : i6 < 2^64 := by rw [hi6]; exact Nat.mod_lt _ (by norm_num)
  have hpdiv : p = 2^64 * (p / 2^64) + i5 := by
    rw [hi5]; exact (Nat.div_add_mod p (2^64)).symm
  have hpdivlt : p / 2^64 ≤ 2^64 - 2 := by
    by_contra h; push Not at h
    have hmul := Nat.mul_le_mul_left (2^64) (show 2^64 - 1 ≤ p / 2^64 by omega)
    omega
  have hi8' : i8 = p / 2^64 := by
    rw [hi8, Nat.mod_eq_of_lt (by omega)]
  have htdiv : t = 2^64 * (t / 2^64) + i6 := by
    rw [hi6]; exact (Nat.div_add_mod t (2^64)).symm
  have htdivlt : t / 2^64 < 2^64 := by
    by_contra h; push Not at h
    have hmul := Nat.mul_le_mul_left (2^64) h
    have hdivle := Nat.mul_div_le t (2^64)
    omega
  have hi10' : i10 = t / 2^64 := by
    rw [hi10, hi9, Nat.mod_eq_of_lt htdivlt]
  have htdivval : t / 2^64 = 0 ∨ t / 2^64 = 2^64 - 1 ∨ t / 2^64 = 2^64 - 2 := by
    rcases htcase with ⟨-, ht⟩|⟨-, ht⟩
    · left
      apply Nat.div_eq_of_lt
      omega
    · have hge : 2^64 - 2 ≤ t / 2^64 := by
        rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2^64)]
        omega
      omega
  rcases htdivval with h|h|h
  · have hk1val : k1 = i8 := by
      rw [hk1]
      have hi10val : i10 = 0 := by omega
      rw [hi10val, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hk1val : k1 = i8 + 1 := by
      rw [hk1]
      have hi10val : i10 = 2^64 - 1 := by omega
      have harg : i8 + 2^64 - i10 = i8 + 1 := by omega
      rw [harg, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hi8le : i8 ≤ 2^64 - 3 := by omega
    have hk1val : k1 = i8 + 2 := by
      rw [hk1]
      have hi10val : i10 = 2^64 - 2 := by omega
      have harg : i8 + 2^64 - i10 = i8 + 2 := by omega
      rw [harg, Nat.mod_eq_of_lt (by omega)]
    omega

attribute [step] lo_u128_spec
set_option maxHeartbeats 6400000 in
theorem div_loop_loop1_spec (index n : Usize) (dividend divisor : U256)
    (qhat : U128) (hqhat : qhat.val < 2^64)
    (hidxn : index.val + n.val ≤ 4) :
    orca_whirlpool_math.math.u256_math.div_loop_loop1
      { start := 0#usize, «end» := n } index dividend divisor qhat 0#u128
    ⦃ p => seg dividend index.val n.val +
          p.2.val * 2^(64 * (index.val + n.val)) =
        seg p.1 index.val n.val +
          qhat.val * (2^(64 * index.val) * seg divisor 0 n.val) ∧
      p.2.val < 2^64 ∧
      (∀ j, j < 4 → (j < index.val ∨ index.val + n.val ≤ j) →
        word p.1 j = word dividend j) ⦄ := by
  unfold orca_whirlpool_math.math.u256_math.div_loop_loop1
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Usize × U256 × U128 =>
      n.val - p.1.start.val)
    (fun p : core.ops.range.Range Usize × U256 × U128 =>
      p.1.start.val ≤ n.val ∧ p.1.«end».val = n.val ∧ p.2.2.val < 2^64 ∧
      seg dividend index.val p.1.start.val +
          p.2.2.val * 2^(64 * (index.val + p.1.start.val)) =
        seg p.2.1 index.val p.1.start.val +
          qhat.val * (2^(64 * index.val) * seg divisor 0 p.1.start.val) ∧
      (∀ j, j < 4 → (j < index.val ∨ index.val + p.1.start.val ≤ j) →
        word p.2.1 j = word dividend j))
  · rintro ⟨r, cur, k⟩ ⟨hmn, hend, hk, heq, hout⟩
    dsimp only at hmn hend hk heq hout
    unfold orca_whirlpool_math.math.u256_math.div_loop_loop1.body
    apply WP.spec_bind (range_next_spec r)
    rintro ⟨o, iter1⟩ ⟨o_post, hend'⟩
    by_cases hlt : r.start.val < r.«end».val
    · simp [hlt] at o_post
      obtain ⟨ho, hstart'⟩ := o_post
      subst ho
      show (do
        let i1 ← orca_whirlpool_math.math.u256_math.U256Muldiv.get_word_u128 divisor r.start
        let p ← qhat * i1
        let i2 ← index + r.start
        let i3 ← orca_whirlpool_math.math.u256_math.U256Muldiv.get_word_u128 cur i2
        let i4 ← lift (core.num.U128.wrapping_sub i3 k)
        let i5 ← orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 p
        let t ← lift (core.num.U128.wrapping_sub i4 i5)
        let i6 ← orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo t
        let dividend1 ← orca_whirlpool_math.math.u256_math.U256Muldiv.update_word cur i2 i6
        let i7 ← p >>> orca_whirlpool_math.math.u256_math.U64_RESOLUTION
        let i8 ← lift (UScalar.cast .U64 i7)
        let i9 ← t >>> orca_whirlpool_math.math.u256_math.U64_RESOLUTION
        let i10 ← lift (UScalar.cast .U64 i9)
        let i11 ← lift (core.num.U64.wrapping_sub i8 i10)
        let k1 ← lift (UScalar.cast .U128 i11)
        ok (ControlFlow.cont (iter1, dividend1, k1))) ⦃ _ ⦄
      step*
      · have hw := word_lt divisor r.start.val
        have hmul := Nat.mul_le_mul (show qhat.val ≤ 2^64 - 1 by omega)
          (show i1.val ≤ 2^64 - 1 by omega)
        have hmax : U128.max = 2^128 - 1 := by simp [U128.max, U128.numBits]
        rw [hmax]
        omega
      · unfold orca_whirlpool_math.math.u256_math.U64_RESOLUTION
        norm_num
      · unfold orca_whirlpool_math.math.u256_math.U64_RESOLUTION
        norm_num
      · have hi2 : i2.val = index.val + r.start.val := i2_post
        have hwordcur : word cur i2.val = word dividend i2.val :=
          hout i2.val (by omega) (Or.inr (by omega))
        have hw := word_lt dividend i2.val
        have hwd := word_lt divisor r.start.val
        have hp : p.val = qhat.val * word divisor r.start.val := by
          rw [p_post, i1_post]
        have hpbound : p.val ≤ (2^64 - 1) * (2^64 - 1) := by
          rw [hp]
          exact Nat.mul_le_mul (by omega) (by omega)
        have htcase : (k.val + i5.val ≤ word dividend i2.val ∧
              t.val = word dividend i2.val - k.val - i5.val) ∨
            (word dividend i2.val < k.val + i5.val ∧
              t.val = word dividend i2.val + 2^128 - k.val - i5.val) := by
          rw [t_post, wrapping_sub_val, i4_post, wrapping_sub_val, i3_post,
            hwordcur]
          have hi5 : i5.val < 2^64 := by rw [i5_post]; exact Nat.mod_lt _ (by norm_num)
          omega
        have hi7 : i7.val = p.val / 2^64 := by
          rw [i7_post]
          simp [orca_whirlpool_math.math.u256_math.U64_RESOLUTION,
            Nat.shiftRight_eq_div_pow]
        have hi9 : i9.val = t.val / 2^64 := by
          rw [i9_post]
          simp [orca_whirlpool_math.math.u256_math.U64_RESOLUTION,
            Nat.shiftRight_eq_div_pow]
        have hi8 : i8.val = i7.val % 2^64 := by
          rw [i8_post]; simp [UScalar.cast_val_eq]
        have hi10 : i10.val = i9.val % 2^64 := by
          rw [i10_post]; simp [UScalar.cast_val_eq]
        have hi11 : i11.val = (i8.val + 2^64 - i10.val) % 2^64 := by
          rw [i11_post]; exact wrapping_sub_val64 i8 i10
        have hk1 : k1.val = i11.val := by
          rw [k1_post]; simp only [UScalar.cast_val_eq]
          have hnb : UScalarTy.U128.numBits = 128 := rfl
          rw [hnb]
          exact Nat.mod_eq_of_lt (by have h : i11.val < 2^64 := i11.hmax; omega)
        have hid : word dividend i2.val + 2^64 * k1.val =
            i6.val + k.val + p.val := by
          rw [hk1, hi11]
          exact mulsub_identity _ _ _ _ _ _ _ _ _ _ hw hk hpbound i5_post
            htcase i6_post (by rw [hi8, hi7]) hi9 (by rw [hi10]) rfl
            t.hmax
        have hk1lt : k1.val < 2^64 := by rw [hk1]; exact i11.hmax
        refine ⟨by omega, by rw [hend', hend], hk1lt, ?_, ?_, by omega⟩
        · have hseg1 : seg dividend1 index.val (r.start.val + 1) =
              seg cur index.val r.start.val +
                i6.val * 2^(64 * (index.val + r.start.val)) := by
            have h := seg_update_succ cur dividend1 index.val r.start.val
              (fun i hi => dividend1_post (index.val + i) (by omega) (by omega))
            rwa [← hi2, dividend1_post1, hi2] at h
          have hpow1 : 2^(64 * (index.val + (r.start.val + 1))) =
              2^64 * 2^(64 * (index.val + r.start.val)) := by
            rw [show 64 * (index.val + (r.start.val + 1)) =
              64 + 64 * (index.val + r.start.val) by ring, pow_add]
          have hpow2 : qhat.val * (2^(64 * index.val) *
                (word divisor (0 + r.start.val) * 2^(64 * (0 + r.start.val)))) =
              p.val * 2^(64 * (index.val + r.start.val)) := by
            simp only [zero_add]
            rw [hp, show 64 * (index.val + r.start.val) =
              64 * index.val + 64 * r.start.val by ring, pow_add]
            ring
          have hidP : (word dividend i2.val + 2^64 * k1.val) *
                2^(64 * (index.val + r.start.val)) =
              (i6.val + k.val + p.val) *
                2^(64 * (index.val + r.start.val)) := by rw [hid]
          rw [hi2] at hidP
          rw [hstart', seg_succ dividend index.val r.start.val, hseg1,
            seg_succ divisor 0 r.start.val,
            Nat.left_distrib (2^(64 * index.val)) (seg divisor 0 r.start.val) _,
            Nat.left_distrib qhat.val _ _, hpow1, hpow2]
          set P := 2^(64 * (index.val + r.start.val)) with hP
          linear_combination heq + hidP
        · intro j hj4 hj
          by_cases hji : j = i2.val
          · omega
          · rw [dividend1_post j hj4 hji]
            exact hout j hj4 (by omega)
    · simp [hlt] at o_post
      obtain ⟨ho, hstart'⟩ := o_post
      subst ho
      show ok (ControlFlow.done (cur, k)) ⦃ _ ⦄
      simp only [WP.spec_ok]
      have hm : r.start.val = n.val := by omega
      rw [hm] at heq hout
      exact ⟨heq, hk, hout⟩
  · dsimp only
    refine ⟨by simp, rfl, by simp, by simp [seg], fun j _ _ => rfl⟩

set_option maxHeartbeats 1600000 in
theorem div_loop_loop0_spec2 (d1 e q0 r0 cmp10 cmp20 : U128) (u : Nat)
    (hd1lo : 2^63 ≤ d1.val) (hd1hi : d1.val < 2^64) (he : e.val < 2^64)
    (hu : u < 2^64) (hr0 : r0.val < d1.val)
    (hC : q0.val * d1.val + r0.val < d1.val * 2^64 + 2^64)
    (hcmp1 : cmp10.val = r0.val * 2^64 + u)
    (hcmp2 : cmp20.val = (q0.val * e.val) % 2^128) :
    orca_whirlpool_math.math.u256_math.div_loop_loop0 d1 q0 r0 e cmp10 cmp20
    ⦃ q' => q'.val < 2^64 ∧ q'.val ≤ q0.val ∧ q0.val ≤ q'.val + 2 ∧
      ∃ r', q'.val * d1.val + r' = q0.val * d1.val + r0.val ∧
        (q'.val * e.val ≤ r' * 2^64 + u ∨ 2^64 ≤ r') ∧
        (q'.val < q0.val → (q'.val + 1) * e.val > (r' - d1.val) * 2^64 + u ∨ 2^64 ≤ q'.val + 1) ∧
        (q'.val + 1 < q0.val →
          (q'.val + 2) * e.val > (r' - 2 * d1.val) * 2^64 + u ∨
            2^64 ≤ q'.val + 2) ⦄ := by
  unfold orca_whirlpool_math.math.u256_math.div_loop_loop0
  apply loop.spec_decr_nat
    (fun p : U128 × U128 × U128 × U128 => p.1.val)
    (fun p : U128 × U128 × U128 × U128 =>
      p.1.val ≤ q0.val ∧ p.2.1.val < 2^64 ∧
      p.1.val * d1.val + p.2.1.val = q0.val * d1.val + r0.val ∧
      p.2.2.1.val = p.2.1.val * 2^64 + u ∧
      p.2.2.2.val = (p.1.val * e.val) % 2^128 ∧
      q0.val ≤ p.1.val + 2 ∧
      (p.1.val < q0.val → (p.1.val + 1) * e.val > (p.2.1.val - d1.val) * 2^64 + u ∨ 2^64 ≤ p.1.val + 1) ∧
      (p.1.val + 1 < q0.val →
        (p.1.val + 2) * e.val > (p.2.1.val - 2 * d1.val) * 2^64 + u ∨
          2^64 ≤ p.1.val + 2))
  · rintro ⟨q, r, cmp1, cmp2⟩ ⟨hqle, hrB, heq, hcmp1', hcmp2', hq02, hhist1, hhist2⟩
    dsimp only at hqle hrB heq hcmp1' hcmp2' hq02 hhist1 hhist2
    have hqbound : q.val ≤ 2^64 + 1 := by
      by_contra h
      push Not at h
      nlinarith [heq, hC, hd1lo, hrB]
    have hq01 : q0.val ≤ q.val + 1 := by
      by_contra h
      push Not at h
      have hmul := Nat.mul_le_mul_right d1.val (show q.val + 2 ≤ q0.val by omega)
      rw [Nat.add_mul] at hmul
      omega
    have hcond : cmp1.val < cmp2.val → q.val * e.val > r.val * 2^64 + u := by
      intro hcmp
      have hqe128 : q.val * e.val < 2^128 := by nlinarith [hqbound, he]
      rw [hcmp2', Nat.mod_eq_of_lt hqe128, hcmp1'] at hcmp
      exact hcmp
    unfold orca_whirlpool_math.math.u256_math.div_loop_loop0.body
    step*
    · -- done, hi q ≠ 0, hi rhat1 ≠ 0
      have hqne : (i != 0#u64) = true := by assumption
      have hrne : (i1 != 0#u64) = true := by assumption
      simp only [bne_iff_ne, ne_eq] at hqne hrne
      have hi0 : i.val ≠ 0 := fun hv => hqne (UScalar.eq_of_val_eq hv)
      have hi10 : i1.val ≠ 0 := fun hv => hrne (UScalar.eq_of_val_eq hv)
      have hqB : 2^64 ≤ q.val := by omega
      have hrB1 : 2^64 ≤ rhat1.val := by omega
      have hqleB : q.val ≤ 2^64 := by
        by_contra h; push Not at h
        have hqeq : q.val = 2^64 + 1 := by omega
        nlinarith [heq, hC, hqeq, rhat1_post, hrB1]
      refine ⟨by omega, by omega, by omega, rhat1.val, ?_, Or.inr hrB1, ?_, ?_⟩
      have hmul : qhat1.val * d1.val = q.val * d1.val - d1.val := by
        rw [qhat1_post, Nat.sub_mul, one_mul]
      have hqd : d1.val ≤ q.val * d1.val :=
        Nat.le_mul_of_pos_left _ qhat1_post1
      omega
      · intro _
        by_cases hqne : (i != 0#u64) = true
        · right
          simp only [bne_iff_ne, ne_eq] at hqne
          have hi0 : i.val ≠ 0 := fun hv => hqne (UScalar.eq_of_val_eq hv)
          rw [i_post] at hi0
          have h1 : 1 ≤ q.val / 2^64 := Nat.pos_of_ne_zero hi0
          have hqB : 1 * 2^64 ≤ q.val :=
            (Nat.le_div_iff_mul_le (by norm_num)).mp h1
          show 2^64 ≤ qhat1.val + 1
          rw [qhat1_post]
          omega
        · left
          have hcmp : cmp2 > cmp1 := by
            first | assumption | exact absurd (by assumption) hqne
          have hc := hcond hcmp
          have h1 : qhat1.val + 1 = q.val := by omega
          have h2 : rhat1.val - d1.val = r.val := by omega
          rw [h1, h2]; exact hc
      · intro hlt
        have h1 : qhat1.val + 2 = q.val + 1 := by omega
        have h2 : rhat1.val - 2 * d1.val = r.val - d1.val := by omega
        rw [h1, h2]
        exact hhist1 (by omega)
    · -- cont, hi q ≠ 0
      have hrne : ¬ (i1 != 0#u64) = true := by assumption
      simp only [bne_iff_ne, ne_eq, not_not] at hrne
      have hi10 : i1.val = 0 := by
        have h := congrArg UScalar.val hrne; simpa using h
      have hrhatB : rhat1.val < 2^64 := by omega
      have hmul : qhat1.val * d1.val = q.val * d1.val - d1.val := by
        rw [qhat1_post, Nat.sub_mul, one_mul]
      have hqd : d1.val ≤ q.val * d1.val :=
        Nat.le_mul_of_pos_left _ qhat1_post1
      refine ⟨by omega, hrhatB, by omega, ?_, ?_, by omega, ?_, ?_, by omega⟩
      · have hmod : (r.val * 2^64 + u) % 2^64 = u := by
          rw [Nat.mul_comm r.val (2^64), Nat.add_comm (2^64 * r.val) u,
            Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hu]
        rw [cmp11_post, i2_post, i3_post, Nat.mod_eq_of_lt hrhatB, hcmp1', hmod]
      · have hqe : q.val * e.val = qhat1.val * e.val + e.val := by
          have h1 : qhat1.val * e.val = q.val * e.val - e.val := by
            rw [qhat1_post, Nat.sub_mul, one_mul]
          have h2 : e.val ≤ q.val * e.val :=
            Nat.le_mul_of_pos_left _ qhat1_post1
          omega
        have hle : e.val ≤ (qhat1.val * e.val + e.val) % 2^128 := by
          rw [← hqe, ← hcmp2']; exact cmp21_post1
        rw [cmp21_post, hcmp2', hqe]
        exact mod_add_sub_of_le _ _ _ (by norm_num) (by omega) hle
      · intro _
        by_cases hqne : (i != 0#u64) = true
        · right
          simp only [bne_iff_ne, ne_eq] at hqne
          have hi0 : i.val ≠ 0 := fun hv => hqne (UScalar.eq_of_val_eq hv)
          rw [i_post] at hi0
          have h1 : 1 ≤ q.val / 2^64 := Nat.pos_of_ne_zero hi0
          have hqB : 1 * 2^64 ≤ q.val :=
            (Nat.le_div_iff_mul_le (by norm_num)).mp h1
          show 2^64 ≤ qhat1.val + 1
          rw [qhat1_post]
          omega
        · left
          have hcmp : cmp2 > cmp1 := by
            first | assumption | exact absurd (by assumption) hqne
          have hc := hcond hcmp
          have h1 : qhat1.val + 1 = q.val := by omega
          have h2 : rhat1.val - d1.val = r.val := by omega
          rw [h1, h2]; exact hc
      · intro hlt
        have h1 : qhat1.val + 2 = q.val + 1 := by omega
        have h2 : rhat1.val - 2 * d1.val = r.val - d1.val := by omega
        rw [h1, h2]
        exact hhist1 (by omega)
    · -- done, hi q = 0, cmp2 > cmp1, hi rhat1 ≠ 0
      have hqne : ¬ (i != 0#u64) = true := by assumption
      have hrne : (i1 != 0#u64) = true := by assumption
      simp only [bne_iff_ne, ne_eq, not_not] at hqne
      simp only [bne_iff_ne, ne_eq] at hrne
      have hi0 : i.val = 0 := by
        have h := congrArg UScalar.val hqne; simpa using h
      have hi10 : i1.val ≠ 0 := fun hv => hrne (UScalar.eq_of_val_eq hv)
      have hqB : q.val < 2^64 := by omega
      have hrB1 : 2^64 ≤ rhat1.val := by omega
      have hmul : qhat1.val * d1.val = q.val * d1.val - d1.val := by
        rw [qhat1_post, Nat.sub_mul, one_mul]
      have hqd : d1.val ≤ q.val * d1.val :=
        Nat.le_mul_of_pos_left _ qhat1_post1
      refine ⟨by omega, by omega, by omega, rhat1.val, by omega, Or.inr hrB1, ?_, ?_⟩
      · intro _
        by_cases hqne : (i != 0#u64) = true
        · right
          simp only [bne_iff_ne, ne_eq] at hqne
          have hi0 : i.val ≠ 0 := fun hv => hqne (UScalar.eq_of_val_eq hv)
          rw [i_post] at hi0
          have h1 : 1 ≤ q.val / 2^64 := Nat.pos_of_ne_zero hi0
          have hqB : 1 * 2^64 ≤ q.val :=
            (Nat.le_div_iff_mul_le (by norm_num)).mp h1
          show 2^64 ≤ qhat1.val + 1
          rw [qhat1_post]
          omega
        · left
          have hcmp : cmp2 > cmp1 := by
            first | assumption | exact absurd (by assumption) hqne
          have hc := hcond hcmp
          have h1 : qhat1.val + 1 = q.val := by omega
          have h2 : rhat1.val - d1.val = r.val := by omega
          rw [h1, h2]; exact hc
      · intro hlt
        have h1 : qhat1.val + 2 = q.val + 1 := by omega
        have h2 : rhat1.val - 2 * d1.val = r.val - d1.val := by omega
        rw [h1, h2]
        exact hhist1 (by omega)
    · -- side e ≤ cmp2, hi q = 0, cmp2 > cmp1
      have hqne : ¬ (i != 0#u64) = true := by assumption
      have hcmp : cmp2 > cmp1 := by assumption
      simp only [bne_iff_ne, ne_eq, not_not] at hqne
      have hi0 : i.val = 0 := by
        have h := congrArg UScalar.val hqne; simpa using h
      have hqB : q.val < 2^64 := by omega
      have hcmp2eq : cmp2.val = q.val * e.val := by
        rw [hcmp2', Nat.mod_eq_of_lt (by nlinarith [hqB, he])]
      have hqpos : 0 < q.val := by
        by_contra h; push Not at h
        have hq0 : q.val = 0 := by omega
        have hlt : cmp1.val < cmp2.val := hcmp
        omega
      rw [hcmp2eq]
      exact Nat.le_mul_of_pos_left _ hqpos
    · -- cont, hi q = 0, cmp2 > cmp1
      have hrne : ¬ (i1 != 0#u64) = true := by assumption
      simp only [bne_iff_ne, ne_eq, not_not] at hrne
      have hi10 : i1.val = 0 := by
        have h := congrArg UScalar.val hrne; simpa using h
      have hrhatB : rhat1.val < 2^64 := by omega
      have hmul : qhat1.val * d1.val = q.val * d1.val - d1.val := by
        rw [qhat1_post, Nat.sub_mul, one_mul]
      have hqd : d1.val ≤ q.val * d1.val :=
        Nat.le_mul_of_pos_left _ qhat1_post1
      refine ⟨by omega, hrhatB, by omega, ?_, ?_, by omega, ?_, ?_, by omega⟩
      · have hmod : (r.val * 2^64 + u) % 2^64 = u := by
          rw [Nat.mul_comm r.val (2^64), Nat.add_comm (2^64 * r.val) u,
            Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hu]
        rw [cmp11_post, i2_post, i3_post, Nat.mod_eq_of_lt hrhatB, hcmp1', hmod]
      · have hqe : q.val * e.val = qhat1.val * e.val + e.val := by
          have h1 : qhat1.val * e.val = q.val * e.val - e.val := by
            rw [qhat1_post, Nat.sub_mul, one_mul]
          have h2 : e.val ≤ q.val * e.val :=
            Nat.le_mul_of_pos_left _ qhat1_post1
          omega
        have hle : e.val ≤ (qhat1.val * e.val + e.val) % 2^128 := by
          rw [← hqe, ← hcmp2']; exact cmp21_post1
        rw [cmp21_post, hcmp2', hqe]
        exact mod_add_sub_of_le _ _ _ (by norm_num) (by omega) hle
      · intro _
        by_cases hqne : (i != 0#u64) = true
        · right
          simp only [bne_iff_ne, ne_eq] at hqne
          have hi0 : i.val ≠ 0 := fun hv => hqne (UScalar.eq_of_val_eq hv)
          rw [i_post] at hi0
          have h1 : 1 ≤ q.val / 2^64 := Nat.pos_of_ne_zero hi0
          have hqB : 1 * 2^64 ≤ q.val :=
            (Nat.le_div_iff_mul_le (by norm_num)).mp h1
          show 2^64 ≤ qhat1.val + 1
          rw [qhat1_post]
          omega
        · left
          have hcmp : cmp2 > cmp1 := by
            first | assumption | exact absurd (by assumption) hqne
          have hc := hcond hcmp
          have h1 : qhat1.val + 1 = q.val := by omega
          have h2 : rhat1.val - d1.val = r.val := by omega
          rw [h1, h2]; exact hc
      · intro hlt
        have h1 : qhat1.val + 2 = q.val + 1 := by omega
        have h2 : rhat1.val - 2 * d1.val = r.val - d1.val := by omega
        rw [h1, h2]
        exact hhist1 (by omega)
    · -- done, hi q = 0, cmp2 ≤ cmp1
      have hqne : ¬ (i != 0#u64) = true := by assumption
      have hcmp : ¬ cmp2 > cmp1 := by assumption
      simp only [bne_iff_ne, ne_eq, not_not] at hqne
      have hi0 : i.val = 0 := by
        have h := congrArg UScalar.val hqne; simpa using h
      have hqB : q.val < 2^64 := by omega
      have hcmp2eq : cmp2.val = q.val * e.val := by
        rw [hcmp2', Nat.mod_eq_of_lt (by nlinarith [hqB, he])]
      refine ⟨hqB, hqle, hq02, r.val, heq, Or.inl ?_, hhist1, hhist2⟩
      have hle : cmp2.val ≤ cmp1.val := by
        by_contra h; push Not at h
        apply hcmp
        exact h
      omega
  · dsimp only
    exact ⟨Nat.le_refl _, by omega, rfl, hcmp1, hcmp2, by omega, by omega, by omega⟩


theorem knuth_digit (A B d1 e u L Ldiv d0 q0 r0 q' r' S Dabs : Nat)
    (hA : 0 < A) (hL : L < A) (hLdiv : Ldiv < A) (hr0 : r0 < d1) (hu : u < B) (hd1B : d1 < B)
    (hq02 : q0 ≤ q' + 2) (hqle : q' ≤ q0)
    (heq : q' * d1 + r' = q0 * d1 + r0) (hd0 : d0 = q0 * d1 + r0)
    (hcond : q' * e ≤ r' * B + u ∨ B ≤ r')
    (hhist1 : q' < q0 → (q' + 1) * e > (r' - d1) * B + u ∨ B ≤ q' + 1)
    (hhist2 : q' + 1 < q0 → (q' + 2) * e > (r' - 2 * d1) * B + u ∨ B ≤ q' + 2)
    (hS : S = (d0 * B + u) * A + Ldiv)
    (hD : Dabs = (d1 * B + e) * A + L)
    (hSlt : S < B * Dabs) :
    S < (q' + 1) * Dabs := by
  by_contra hsup
  push Not at hsup
  have hineq : (q' + 1) * (d1 * B + e) ≤ d0 * B + u := by
    by_contra h
    push Not at h
    have hmul := Nat.mul_le_mul_right A (show d0 * B + u + 1 ≤ (q' + 1) * (d1 * B + e) by omega)
    rw [Nat.add_mul, one_mul] at hmul
    have hD2 : (q' + 1) * Dabs = (q' + 1) * (d1 * B + e) * A + (q' + 1) * L := by
      rw [hD]; ring
    nlinarith [hsup, hS, hD2, hLdiv, hmul]
  have hineq2 : d1 * B + q' * e + e ≤ r' * B + u := by
    have h1 : (q' + 1) * (d1 * B + e) = q' * (d1 * B) + (d1 * B + q' * e + e) := by ring
    have h2 : d0 * B + u = q' * (d1 * B) + (r' * B + u) := by
      have hd0' : d0 = q' * d1 + r' := by omega
      rw [hd0']; ring
    rw [h1, h2] at hineq
    exact Nat.le_of_add_le_add_left hineq
  by_cases hcase : q' = q0
  · subst hcase
    have hr' : r' = r0 := by omega
    have hmul := Nat.mul_le_mul_right B (show r0 + 1 ≤ d1 by omega)
    rw [Nat.add_mul, one_mul] at hmul
    rw [hr'] at hineq2
    rcases hcond with hc | hc
    · rw [hr'] at hc; omega
    · omega
  · by_cases hcase2 : q' + 1 = q0
    · have hr' : r' = r0 + d1 := by
        have hmul : q0 * d1 = q' * d1 + d1 := by
          rw [← hcase2]; ring
        omega
      rcases hhist1 (by omega) with hh | hh
      · have h1 : (q' + 1) * e = q' * e + e := by ring
        have h2 : r' - d1 = r0 := by omega
        rw [hr'] at hineq2
        rw [h2] at hh
        have h3 : (r0 + d1) * B = r0 * B + d1 * B := by ring
        omega
      · have hmul := Nat.mul_le_mul_right Dabs hh
        linarith [hmul, hSlt, hsup]
    · have hq'2 : q' + 2 = q0 := by omega
      have hr' : r' = r0 + 2 * d1 := by
        have hmul : q0 * d1 = q' * d1 + 2 * d1 := by
          rw [← hq'2]; ring
        omega
      rcases hhist1 (by omega) with hh | hh
      · have h1 : (q' + 1) * e = q' * e + e := by ring
        have h2 : r' - d1 = r0 + d1 := by omega
        rw [hr'] at hineq2
        rw [h2] at hh
        have h3 : (r0 + 2 * d1) * B = r0 * B + 2 * (d1 * B) := by ring
        have h4 : (r0 + d1) * B = r0 * B + d1 * B := by ring
        omega
      · have hmul := Nat.mul_le_mul_right Dabs hh
        have hle : (q' + 1) * Dabs ≤ B * Dabs := by
          apply Nat.mul_le_mul_right
          omega
        linarith [hle, hSlt, hsup]


theorem seg_lt_pow (x : U256) (a m : Nat) :
    seg x a m < 2^(64 * (a + m)) := by
  induction m with
  | zero =>
    simp only [seg_zero, Nat.add_zero]
    exact pow_pos (by norm_num) _
  | succ m ih =>
    rw [seg_succ]
    have hw := word_lt x (a + m)
    have hpow : 2^(64 * (a + (m + 1))) = 2^64 * 2^(64 * (a + m)) := by
      rw [show 64 * (a + (m + 1)) = 64 + 64 * (a + m) by ring, pow_add]
    rw [hpow]
    nlinarith [ih, hw, pow_pos (show (0:Nat) < 2 by norm_num) (64 * (a + m))]
theorem seg_top2 (x : U256) (a n : Nat) (hn : 2 ≤ n) :
    seg x a n = seg x a (n - 2) + word x (a + (n - 2)) * 2^(64 * (a + (n - 2))) +
      word x (a + (n - 1)) * 2^(64 * (a + (n - 1))) := by
  have h1 : n = (n - 2) + 2 := by omega
  conv_lhs => rw [h1]
  rw [seg_succ, seg_succ]
  have e1 : a + ((n - 2) + 1) = a + (n - 1) := by omega
  rw [e1]


theorem wp_ok {α : Type} {m : Result α} {P : α → Prop} {x : α}
    (h : m ⦃ P ⦄) (hx : m = ok x) : P x := by
  rw [hx] at h; simpa using h
theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h
theorem sub_ok_val {ty : UScalarTy} {x y z : UScalar ty} (h : x - y = ok z) :
    y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have h' : UScalar.sub x y = ok z := h
  unfold UScalar.sub at h'
  by_cases hx : x.val < y.val
  · simp [hx] at h'
  · simp only [hx, ↓reduceIte] at h'
    have hz : z.val = x.val - y.val := by
      have hv := congrArg UScalar.val (Result.ok_injective h')
      calc z.val = (BitVec.ofNat ty.numBits (x.val - y.val)).toNat := hv.symm
      _ = x.val - y.val := by
          simp [Nat.mod_eq_of_lt (show x.val - y.val < 2^ty.numBits from
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.hmax)]
    omega
theorem get_word_u128_ok (x : U256) (i : Usize) (w : U128)
    (h : orca_whirlpool_math.math.u256_math.U256Muldiv.get_word_u128 x i = ok w) :
    i.val < 4 ∧ w.val = word x i.val := by
  by_cases hi : i.val < 4
  · obtain ⟨w', hw', hval⟩ := get_word_u128_spec x i hi
    rw [h] at hw'
    have hww : w = w' := Result.ok_injective hw'
    exact ⟨hi, by rw [hww]; exact hval⟩
  · exfalso
    unfold orca_whirlpool_math.math.u256_math.U256Muldiv.get_word_u128
      Array.index_usize at h
    have hlen : x.items.val.length = 4 := items_length x
    simp [hi, hlen] at h
theorem wrapping_mul_val (a b : U128) :
    (core.num.U128.wrapping_mul a b).val = (a.val * b.val) % 2^128 := by
  show (a.bv * b.bv).toNat = (a.bv.toNat * b.bv.toNat) % 2^128
  rw [BitVec.toNat_mul]
theorem knuth_digit_lower (A B d1 e u L Ldiv d0 q' r' S Dabs : Nat)
    (hL : L < A) (hLdiv : Ldiv < A) (hd1 : 1 ≤ d1) (hq'B : q' < B) (heB : e < B)
    (heq : q' * d1 + r' = d0)
    (hcond : q' * e ≤ r' * B + u ∨ B ≤ r')
    (hS : S = (d0 * B + u) * A + Ldiv)
    (hD : Dabs = (d1 * B + e) * A + L) :
    (q' - 1) * Dabs ≤ S := by
  by_cases hq' : q' = 0
  · simp [hq']
  · have hqe : q' * e ≤ r' * B + u := by
      rcases hcond with h | h
      · exact h
      · have h1 : q' * e < B * B := mul_lt_mul'' hq'B heB (Nat.zero_le _) (Nat.zero_le _)
        have h2 : B * B ≤ r' * B := Nat.mul_le_mul_right B h
        omega
    have hqeA : q' * e * A ≤ (r' * B + u) * A := Nat.mul_le_mul_right A hqe
    have hqL : q' * L ≤ d1 * B * A := by
      have h1 : q' * L ≤ B * A := Nat.mul_le_mul (by omega) (by omega)
      have h2 : B * A ≤ d1 * B * A := by
        have h3 : B * A ≤ d1 * (B * A) := Nat.le_mul_of_pos_left _ hd1
        calc B * A ≤ d1 * (B * A) := h3
        _ = d1 * B * A := by ring
      omega
    have hexp1 : q' * Dabs = q' * d1 * B * A + q' * e * A + q' * L := by
      rw [hD]; ring
    have hexp2 : S + Dabs = q' * d1 * B * A + (r' * B + u) * A + Ldiv +
        (d1 * B * A + e * A + L) := by
      rw [hS, hD, ← heq]; ring
    have hle : q' * Dabs ≤ S + Dabs := by omega
    have hq1 : (q' - 1) * Dabs + Dabs = q' * Dabs := by
      have hqq : q' = (q' - 1) + 1 := by omega
      conv_rhs => rw [hqq]
      rw [Nat.add_mul, one_mul]
    omega

set_option maxHeartbeats 6400000 in
theorem div_loop_step_spec (index n : Usize) (dividend : U256) (carry : U64)
    (divisor quotient : U256)
    (hn : 2 ≤ n.val) (hjn : index.val + n.val ≤ 4)
    (hd1norm : 2^63 ≤ word divisor (n.val - 1))
    (hSlt : seg dividend index.val n.val +
        (if index.val + n.val = 4 then carry.val
         else word dividend (index.val + n.val)) *
          2^(64 * (index.val + n.val)) <
        2^64 * (2^(64 * index.val) * seg divisor 0 n.val))
    (res : (U256 × U256) × U64)
    (hres : orca_whirlpool_math.math.u256_math.div_loop
        index n dividend carry divisor quotient = ok res) :
    ∃ qf finalHead, qf < 2^64 ∧ finalHead < 2^64 ∧
      word res.1.1 index.val = qf ∧
      (∀ t, t < 4 → t ≠ index.val → word res.1.1 t = word quotient t) ∧
      seg dividend index.val n.val +
          (if index.val + n.val = 4 then carry.val
           else word dividend (index.val + n.val)) *
            2^(64 * (index.val + n.val)) =
        qf * (2^(64 * index.val) * seg divisor 0 n.val) +
          (seg res.1.2 index.val n.val +
            finalHead * 2^(64 * (index.val + n.val))) ∧
      seg res.1.2 index.val n.val +
          finalHead * 2^(64 * (index.val + n.val)) <
        2^(64 * index.val) * seg divisor 0 n.val ∧
      (∀ t, t < 4 → (t < index.val ∨ index.val + n.val < t) →
        word res.1.2 t = word dividend t) ∧
      (index.val + n.val = 4 → res.2.val = finalHead) ∧
      (index.val + n.val < 4 → res.2 = carry ∧
        word res.1.2 (index.val + n.val) = finalHead) := by
  set P : Nat := 2^(64 * (index.val + n.val)) with hPdef
  set A : Nat := 2^(64 * (index.val + n.val - 2)) with hAdef
  set head : Nat := if index.val + n.val = 4 then carry.val
    else word dividend (index.val + n.val) with hheaddef
  set Dabs : Nat := 2^(64 * index.val) * seg divisor 0 n.val with hDabsdef
  set S : Nat := seg dividend index.val n.val + head * P with hSdef
  have hPpos : 0 < P := by rw [hPdef]; positivity
  have hApos : 0 < A := by rw [hAdef]; positivity
  have hPBA : P = 2^64 * 2^64 * A := by
    rw [hPdef, hAdef,
      show 64 * (index.val + n.val) = 64 + 64 + 64 * (index.val + n.val - 2) by omega,
      pow_add, pow_add]
  have hheadB : head < 2^64 := by
    rw [hheaddef]; split
    · have h : carry.val < 2^64 := carry.hmax; exact h
    · exact word_lt dividend _
  have hsegD : seg divisor 0 n.val = seg divisor 0 (n.val - 2) +
      word divisor (n.val - 2) * 2^(64 * (n.val - 2)) +
      word divisor (n.val - 1) * 2^(64 * (n.val - 1)) := by
    have h := seg_top2 divisor 0 n.val hn
    simpa using h
  have hDabs_eq : Dabs = (word divisor (n.val - 1) * 2^64 +
      word divisor (n.val - 2)) * A +
      2^(64 * index.val) * seg divisor 0 (n.val - 2) := by
    rw [hDabsdef, hsegD]
    have e1 : 2^(64 * index.val) *
        (word divisor (n.val - 2) * 2^(64 * (n.val - 2))) =
        word divisor (n.val - 2) * A := by
      rw [hAdef, show 64 * (index.val + n.val - 2) =
          64 * index.val + 64 * (n.val - 2) by
        have h1 : index.val + n.val - 2 = index.val + (n.val - 2) := by omega
        rw [h1]; ring, pow_add]; ring
    have e2 : 2^(64 * index.val) *
        (word divisor (n.val - 1) * 2^(64 * (n.val - 1))) =
        word divisor (n.val - 1) * 2^64 * A := by
      have hexp : 2^(64 * index.val) * 2^(64 * (n.val - 1)) =
          2^64 * 2^(64 * (index.val + n.val - 2)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc 2^(64 * index.val) *
            (word divisor (n.val - 1) * 2^(64 * (n.val - 1)))
          = word divisor (n.val - 1) *
            (2^(64 * index.val) * 2^(64 * (n.val - 1))) := by ring
        _ = word divisor (n.val - 1) * (2^64 * A) := by rw [hexp, hAdef]
        _ = word divisor (n.val - 1) * 2^64 * A := by ring
    rw [Nat.left_distrib, Nat.left_distrib, e1, e2]; ring
  have hsegU : seg dividend index.val n.val = seg dividend index.val (n.val - 2) +
      word dividend (index.val + n.val - 2) * A +
      word dividend (index.val + n.val - 1) * (2^64 * A) := by
    have h := seg_top2 dividend index.val n.val hn
    have e1 : index.val + (n.val - 2) = index.val + n.val - 2 := by omega
    have e2 : index.val + (n.val - 1) = index.val + n.val - 1 := by omega
    rw [e1, e2] at h
    rw [h, hAdef,
      show 64 * (index.val + n.val - 1) = 64 + 64 * (index.val + n.val - 2) by
        have h1 : index.val + n.val - 1 = (index.val + n.val - 2) + 1 := by omega
        rw [h1]; ring, pow_add]
  have hS_eq : S = ((head * 2^64 + word dividend (index.val + n.val - 1)) * 2^64 +
      word dividend (index.val + n.val - 2)) * A +
      seg dividend index.val (n.val - 2) := by
    rw [hSdef, hsegU, hPBA]; ring
  have hL_lt : 2^(64 * index.val) * seg divisor 0 (n.val - 2) < A := by
    have h1 := seg_lt_pow divisor 0 (n.val - 2)
    simp only [zero_add] at h1
    have h2 : 2^(64 * index.val) * seg divisor 0 (n.val - 2) <
        2^(64 * index.val) * 2^(64 * (n.val - 2)) :=
      Nat.mul_lt_mul_of_pos_left h1 (by positivity)
    have e : 2^(64 * index.val) * 2^(64 * (n.val - 2)) = A := by
      rw [hAdef, ← pow_add]; congr 1
      have h1 : index.val + n.val - 2 = index.val + (n.val - 2) := by omega
      rw [h1]; ring
    omega
  have hLdiv_lt : seg dividend index.val (n.val - 2) < A := by
    have h1 := seg_lt_pow dividend index.val (n.val - 2)
    have e : index.val + (n.val - 2) = index.val + n.val - 2 := by omega
    rw [e] at h1
    exact h1
  have hDabs_lt_P : Dabs < P := by
    rw [hDabsdef, hPdef]
    have h1 := seg_lt_pow divisor 0 n.val
    simp only [zero_add] at h1
    have h2 : 2^(64 * index.val) * seg divisor 0 n.val <
        2^(64 * index.val) * 2^(64 * n.val) :=
      Nat.mul_lt_mul_of_pos_left h1 (by positivity)
    have e : 2^(64 * index.val) * 2^(64 * n.val) =
        2^(64 * (index.val + n.val)) := by
      rw [← pow_add]; congr 1; ring
    omega
  -- invert div_loop
  unfold orca_whirlpool_math.math.u256_math.div_loop at hres
  obtain ⟨i, hi_op, hres⟩ := bind_eq_ok hres
  have hadd_max : index.val + n.val ≤ Usize.max := by scalar_tac
  have hi_val : i.val = index.val + n.val :=
    by have hv := wp_ok (Usize.add_spec (x := index) (y := n) hadd_max) hi_op; exact hv
  have hi_eq_iff : i = orca_whirlpool_math.math.u256_math.NUM_WORDS ↔
      index.val + n.val = 4 := by
    constructor
    · intro h
      have hv := congrArg UScalar.val h
      simp [orca_whirlpool_math.math.u256_math.NUM_WORDS] at hv
      omega
    · intro h
      apply UScalar.eq_of_val_eq
      simp [orca_whirlpool_math.math.u256_math.NUM_WORDS, hi_val, h]
  obtain ⟨div_hi, hdiv_hi_op, hres⟩ := bind_eq_ok hres
  have hdiv_hi : div_hi.val = head := by
    by_cases h4 : index.val + n.val = 4
    · rw [if_pos (hi_eq_iff.mpr h4)] at hdiv_hi_op
      have hcc : div_hi = carry := (Result.ok_injective hdiv_hi_op).symm
      rw [hcc, hheaddef, if_pos h4]
    · rw [if_neg (fun h => h4 (hi_eq_iff.mp h))] at hdiv_hi_op
      have hv := wp_ok (get_word_wp dividend i (by omega)) hdiv_hi_op
      rw [hv, hi_val, hheaddef, if_neg h4]
  obtain ⟨i1, hi1_op, hres⟩ := bind_eq_ok hres
  have hi1_val : i1.val = index.val + n.val - 1 := by
    have hv := (wp_ok (UScalar.sub_spec (show (1#usize).val ≤ i.val by
      simp; omega)) hi1_op).1
    simp at hv; omega
  obtain ⟨i2, hi2_op, hres⟩ := bind_eq_ok hres
  have hi2_val : i2.val = word dividend (index.val + n.val - 1) := by
    have hv := wp_ok (get_word_wp dividend i1 (by omega)) hi2_op
    rw [hv, hi1_val]
  obtain ⟨d0, hd0_op, hres⟩ := bind_eq_ok hres
  have hd0_val : d0.val = head * 2^64 + word dividend (index.val + n.val - 1) := by
    have hv := wp_ok (hi_lo_spec div_hi i2) hd0_op
    rw [hv, hdiv_hi, hi2_val]
  obtain ⟨i3, hi3_op, hres⟩ := bind_eq_ok hres
  have hi3_val : i3.val = n.val - 1 := by
    have hv := (wp_ok (UScalar.sub_spec (show (1#usize).val ≤ n.val by
      simp; omega)) hi3_op).1
    simp at hv; omega
  obtain ⟨d1, hd1_op, hres⟩ := bind_eq_ok hres
  have hd1_val : d1.val = word divisor (n.val - 1) := by
    have hv := wp_ok (get_word_u128_wp divisor i3 (by omega)) hd1_op
    rw [hv, hi3_val]
  have hd1B : d1.val < 2^64 := by rw [hd1_val]; exact word_lt divisor _
  have hd1pos : 0 < d1.val := by rw [hd1_val]; omega
  obtain ⟨qhat, hqhat_op, hres⟩ := bind_eq_ok hres
  have hqhat_val : qhat.val = d0.val / d1.val := by
    have hv := wp_ok (U128.div_spec d0 (show d1.val ≠ 0 by omega)) hqhat_op
    exact hv
  obtain ⟨i4, hi4_op, hres⟩ := bind_eq_ok hres
  have hd0lt : d0.val < 2^128 := by
    rw [hd0_val]
    have hw := word_lt dividend (index.val + n.val - 1)
    nlinarith [hheadB, hw]
  have hi4_val : i4.val = d1.val * qhat.val := by
    apply wp_ok _ hi4_op
    apply U128.mul_spec
    have hle : d1.val * qhat.val ≤ d0.val := by
      rw [hqhat_val]; exact Nat.mul_div_le d0.val d1.val
    simp [U128.max, U128.numBits]; omega
  obtain ⟨rhat, hrhat_op, hres⟩ := bind_eq_ok hres
  have hrhat_val : rhat.val = d0.val % d1.val := by
    have hv := (wp_ok (UScalar.sub_spec (show i4.val ≤ d0.val by
      rw [hi4_val, hqhat_val]; exact Nat.mul_div_le d0.val d1.val)) hrhat_op).1
    rw [hv, hi4_val, hqhat_val, Nat.mul_comm]
    have hdm := Nat.div_add_mod d0.val d1.val
    rw [Nat.mul_comm d1.val (d0.val / d1.val)] at hdm
    omega
  obtain ⟨i5, hi5_op, hres⟩ := bind_eq_ok hres
  have hi5_val : i5.val = index.val + n.val - 2 := by
    have hv := (wp_ok (UScalar.sub_spec (show (2#usize).val ≤ i.val by
      simp; omega)) hi5_op).1
    simp at hv; omega
  obtain ⟨d0_2, hd02_op, hres⟩ := bind_eq_ok hres
  have hd02_val : d0_2.val = word dividend (index.val + n.val - 2) := by
    have hv := wp_ok (get_word_wp dividend i5 (by omega)) hd02_op
    rw [hv, hi5_val]
  obtain ⟨i6, hi6_op, hres⟩ := bind_eq_ok hres
  have hi6_val : i6.val = n.val - 2 := by
    have hv := (wp_ok (UScalar.sub_spec (show (2#usize).val ≤ n.val by
      simp; omega)) hi6_op).1
    simp at hv; omega
  obtain ⟨d1_2, hd12_op, hres⟩ := bind_eq_ok hres
  have hd12_val : d1_2.val = word divisor (n.val - 2) := by
    have hv := wp_ok (get_word_u128_wp divisor i6 (by omega)) hd12_op
    rw [hv, hi6_val]
  obtain ⟨i7, hi7_op, hres⟩ := bind_eq_ok hres
  have hi7_val : i7.val = rhat.val := by
    have hv := wp_ok (lo_spec rhat) hi7_op
    rw [hv, Nat.mod_eq_of_lt (by
      have h1 : rhat.val < d1.val := by
        rw [hrhat_val]; exact Nat.mod_lt _ hd1pos
      omega)]
  obtain ⟨cmp1, hcmp1_op, hres⟩ := bind_eq_ok hres
  have hcmp1_val : cmp1.val = rhat.val * 2^64 +
      word dividend (index.val + n.val - 2) := by
    have hv := wp_ok (hi_lo_spec i7 d0_2) hcmp1_op
    rw [hv, hi7_val, hd02_val]
  obtain ⟨cmp2, hcmp2_op, hres⟩ := bind_eq_ok hres
  have hcmp2_val : cmp2.val = (qhat.val * word divisor (n.val - 2)) % 2^128 := by
    have hcc : cmp2 = core.num.U128.wrapping_mul qhat d1_2 :=
      (Result.ok_injective hcmp2_op).symm
    rw [hcc, wrapping_mul_val, hd12_val]
  -- qhat bound for loop0 (hC)
  have hd0_bound : d0.val < d1.val * 2^64 + 2^64 := by
    by_contra hge
    push Not at hge
    have h1 : (d1.val * 2^64 + 2^64) * (2^64 * A) ≤ d0.val * (2^64 * A) :=
      Nat.mul_le_mul_right _ hge
    have hexpS : S = d0.val * (2^64 * A) +
        word dividend (index.val + n.val - 2) * A +
        seg dividend index.val (n.val - 2) := by
      rw [hS_eq, ← hd0_val]; ring
    have hexpB : 2^64 * Dabs = d1.val * 2^64 * 2^64 * A +
        2^64 * word divisor (n.val - 2) * A +
        2^64 * (2^(64 * index.val) * seg divisor 0 (n.val - 2)) := by
      rw [hDabs_eq, ← hd1_val]; ring
    have hexpR : (d1.val * 2^64 + 2^64) * (2^64 * A) =
        d1.val * 2^64 * 2^64 * A + 2^64 * 2^64 * A := by ring
    have heA : 2^64 * word divisor (n.val - 2) * A + 2^64 * A ≤
        2^64 * 2^64 * A := by
      have he := word_lt divisor (n.val - 2)
      have h2 : 2^64 * (word divisor (n.val - 2) + 1) ≤ 2^64 * 2^64 :=
        Nat.mul_le_mul_left _ (by omega)
      have h3 : (2^64 * (word divisor (n.val - 2) + 1)) * A ≤
          (2^64 * 2^64) * A := Nat.mul_le_mul_right A h2
      have e1 : 2^64 * word divisor (n.val - 2) * A + 2^64 * A =
          (2^64 * (word divisor (n.val - 2) + 1)) * A := by ring
      have e2 : 2^64 * 2^64 * A = (2^64 * 2^64) * A := by ring
      omega
    have hLbound : 2^64 * (2^(64 * index.val) * seg divisor 0 (n.val - 2)) <
        2^64 * A := Nat.mul_lt_mul_of_pos_left hL_lt (by norm_num)
    omega
  obtain ⟨qhat1, hqhat1_op, hres⟩ := bind_eq_ok hres
  have hloop0 := wp_ok (div_loop_loop0_spec2 d1 d1_2 qhat rhat cmp1 cmp2
    (word dividend (index.val + n.val - 2))
    (by rw [hd1_val]; exact hd1norm) hd1B
    (by rw [hd12_val]; exact word_lt divisor _)
    (word_lt dividend _)
    (by rw [hrhat_val]; exact Nat.mod_lt _ hd1pos)
    (by have hdm := Nat.div_add_mod d0.val d1.val
        rw [← hqhat_val, ← hrhat_val, Nat.mul_comm d1.val qhat.val] at hdm; omega)
    hcmp1_val
    (by rw [hcmp2_val, hd12_val])) hqhat1_op
  obtain ⟨hq1B, hq1le, hq02, r', hr'eq, hcond, hhist1, hhist2⟩ := hloop0
  rw [hd12_val] at hcond hhist1 hhist2
  have hd0_eq : d0.val = qhat.val * d1.val + rhat.val := by
    have hdm := Nat.div_add_mod d0.val d1.val
    rw [← hqhat_val, ← hrhat_val, Nat.mul_comm d1.val qhat.val] at hdm; omega
  have hr'eq' : qhat1.val * d1.val + r' = d0.val := by omega
  have hS_eq' : S = (d0.val * 2^64 +
      word dividend (index.val + n.val - 2)) * A +
      seg dividend index.val (n.val - 2) := by
    rw [hS_eq, ← hd0_val]
  have hDabs_eq' : Dabs = (d1.val * 2^64 + word divisor (n.val - 2)) * A +
      2^(64 * index.val) * seg divisor 0 (n.val - 2) := by
    rw [hDabs_eq, ← hd1_val]
  have hknuth : S < (qhat1.val + 1) * Dabs :=
    knuth_digit A (2^64) d1.val (word divisor (n.val - 2))
      (word dividend (index.val + n.val - 2))
      (2^(64 * index.val) * seg divisor 0 (n.val - 2))
      (seg dividend index.val (n.val - 2))
      d0.val qhat.val rhat.val qhat1.val r' S Dabs
      hApos hL_lt hLdiv_lt
      (by rw [hrhat_val]; exact Nat.mod_lt _ hd1pos)
      (word_lt dividend _) hd1B hq02 hq1le hr'eq hd0_eq
      hcond hhist1 hhist2 hS_eq' hDabs_eq' hSlt
  have hlower : (qhat1.val - 1) * Dabs ≤ S :=
    knuth_digit_lower A (2^64) d1.val (word divisor (n.val - 2))
      (word dividend (index.val + n.val - 2))
      (2^(64 * index.val) * seg divisor 0 (n.val - 2))
      (seg dividend index.val (n.val - 2))
      d0.val qhat1.val r' S Dabs
      hL_lt hLdiv_lt hd1pos hq1B (word_lt divisor _)
      hr'eq' hcond hS_eq' hDabs_eq'
  obtain ⟨⟨dividend1, k⟩, hloop1_op, hres⟩ := bind_eq_ok hres
  have hloop1 := wp_ok (div_loop_loop1_spec index n dividend divisor qhat1
    hq1B hjn) hloop1_op
  obtain ⟨hloop1_eq, hkB, hloop1_out⟩ := hloop1
  dsimp only at hloop1_eq hloop1_out hkB
  rw [← hPdef, ← hDabsdef] at hloop1_eq
  obtain ⟨d_head, hdhead_op, hres⟩ := bind_eq_ok hres
  have hd_head : d_head.val = head := by
    by_cases h4 : index.val + n.val = 4
    · rw [if_pos (hi_eq_iff.mpr h4)] at hdhead_op
      have hcc : d_head = UScalar.cast .U128 carry :=
        (Result.ok_injective hdhead_op).symm
      rw [hcc, UScalar.cast_val_eq, show UScalarTy.U128.numBits = 128 from rfl,
        hheaddef, if_pos h4]
      apply Nat.mod_eq_of_lt
      have hc : carry.val < 2^64 := carry.hmax
      have h128 : (2:Nat)^64 < 2^128 := by norm_num
      omega
    · rw [if_neg (fun h => h4 (hi_eq_iff.mp h))] at hdhead_op
      obtain ⟨i8, hi8_op, hdhead_op⟩ := bind_eq_ok hdhead_op
      have hi8_val : i8.val = index.val + n.val :=
        by have hv := wp_ok (Usize.add_spec (x := index) (y := n) hadd_max) hi8_op; exact hv
      have hv := wp_ok (get_word_u128_wp dividend1 i8 (by omega)) hdhead_op
      rw [hv, hi8_val, hloop1_out (index.val + n.val) (by omega) (Or.inr (le_refl _)),
        hheaddef, if_neg h4]
  obtain ⟨t, ht_op, hres⟩ := bind_eq_ok hres
  have ht_val : t.val = (head + 2^128 - k.val) % 2^128 := by
    have hcc : t = core.num.U128.wrapping_sub d_head k :=
      (Result.ok_injective ht_op).symm
    rw [hcc, wrapping_sub_val, hd_head]
  obtain ⟨⟨dividend2, carry1⟩, hpair_op, hres⟩ := bind_eq_ok hres
  have hseg2 : seg dividend2 index.val n.val = seg dividend1 index.val n.val ∧
      (∀ t, t < 4 → (t < index.val ∨ index.val + n.val < t) →
        word dividend2 t = word dividend t) ∧
      (if index.val + n.val = 4 then carry1.val
       else word dividend2 (index.val + n.val)) = t.val % 2^64 ∧
      (index.val + n.val < 4 → carry1 = carry) := by
    by_cases h4 : index.val + n.val = 4
    · rw [if_pos (hi_eq_iff.mpr h4)] at hpair_op
      obtain ⟨c2, hc2_op, hpair_op⟩ := bind_eq_ok hpair_op
      have hpair : (dividend1, c2) = (dividend2, carry1) :=
        Result.ok_injective hpair_op
      have hdiv2 : dividend2 = dividend1 := (Prod.mk.injEq .. |>.mp hpair.symm).1
      have hcarry1 : carry1 = c2 := (Prod.mk.injEq .. |>.mp hpair.symm).2
      have hc2_val : c2.val = t.val % 2^64 := by have hv := wp_ok (lo_spec t) hc2_op; exact hv
      refine ⟨by rw [hdiv2], ?_, ?_, by omega⟩
      · intro tt htt htout
        rw [hdiv2]
        exact hloop1_out tt htt (by omega)
      · rw [if_pos h4, hcarry1, hc2_val]
    · rw [if_neg (fun h => h4 (hi_eq_iff.mp h))] at hpair_op
      obtain ⟨i8, hi8_op, hpair_op⟩ := bind_eq_ok hpair_op
      obtain ⟨i9, hi9_op, hpair_op⟩ := bind_eq_ok hpair_op
      obtain ⟨dividend3, hdiv3_op, hpair_op⟩ := bind_eq_ok hpair_op
      have hpair : (dividend3, carry) = (dividend2, carry1) :=
        Result.ok_injective hpair_op
      have hdiv2 : dividend2 = dividend3 := (Prod.mk.injEq .. |>.mp hpair.symm).1
      have hcarry1 : carry1 = carry := (Prod.mk.injEq .. |>.mp hpair.symm).2
      have hi8_val : i8.val = index.val + n.val :=
        by have hv := wp_ok (Usize.add_spec (x := index) (y := n) hadd_max) hi8_op; exact hv
      have hi9_val : i9.val = t.val % 2^64 := by have hv := wp_ok (lo_spec t) hi9_op; exact hv
      have hupd := wp_ok (update_word_wp dividend1 i8 i9 (by omega)) hdiv3_op
      obtain ⟨hupd_out, hupd_at, -⟩ := hupd
      refine ⟨?_, ?_, ?_, fun _ => hcarry1⟩
      · rw [hdiv2]
        apply seg_eq_of_words_eq
        intro ii hii
        exact hupd_out (index.val + ii) (by omega) (by omega)
      · intro tt htt htout
        rw [hdiv2, hupd_out tt htt (by omega)]
        exact hloop1_out tt htt (by omega)
      · rw [if_neg h4, hdiv2, ← hi8_val, hupd_at, hi9_val]
  obtain ⟨hseg2, hout2, hhead2, hcarry1_if⟩ := hseg2
  by_cases hkd : k > d_head
  · -- add-back branch
    simp only [if_pos hkd] at hres
    have hkd_val : head < k.val := by
      have h1 : d_head.val < k.val := hkd
      omega
    obtain ⟨qhat2, hqhat2_op, hres⟩ := bind_eq_ok hres
    obtain ⟨hq1pos, hqhat2_val⟩ := sub_ok_val hqhat2_op
    simp at hq1pos hqhat2_val
    obtain ⟨⟨dividend3, k1⟩, hloop2_op, hres⟩ := bind_eq_ok hres
    have hloop2 := wp_ok (div_loop_loop2_spec index n dividend2 divisor t
      hjn) hloop2_op
    obtain ⟨hloop2_eq, hk1le, hloop2_out⟩ := hloop2
    dsimp only at hloop2_eq hloop2_out hk1le
    rw [← hPdef, ← hDabsdef] at hloop2_eq
    obtain ⟨i8, hi8_op, hres⟩ := bind_eq_ok hres
    have hi8_val : i8.val = index.val + n.val :=
      by have hv := wp_ok (Usize.add_spec (x := index) (y := n) hadd_max) hi8_op; exact hv
    obtain ⟨i9, hi9_op, hres⟩ := bind_eq_ok hres
    obtain ⟨hi8_lt, hi9_val⟩ := get_word_u128_ok dividend3 i8 i9 hi9_op
    have hjn_lt : index.val + n.val < 4 := by omega
    have hi9_val' : i9.val = t.val % 2^64 := by
      rw [hi9_val, hi8_val,
        hloop2_out (index.val + n.val) hjn_lt (Or.inr (le_refl _))]
      have h2 := hhead2
      rw [if_neg (by omega : ¬ index.val + n.val = 4)] at h2
      exact h2
    obtain ⟨i10, hi10_op, hres⟩ := bind_eq_ok hres
    obtain ⟨new_carry, hnc_op, hres⟩ := bind_eq_ok hres
    obtain ⟨⟨dividend4, carry2⟩, hpair_op, hres⟩ := bind_eq_ok hres
    rw [if_neg (fun h => by
      have h4 := hi_eq_iff.mp h; omega)] at hpair_op
    obtain ⟨i11, hi11_op, hpair_op⟩ := bind_eq_ok hpair_op
    obtain ⟨i12, hi12_op, hpair_op⟩ := bind_eq_ok hpair_op
    obtain ⟨i13, hi13_op, hpair_op⟩ := bind_eq_ok hpair_op
    obtain ⟨dividend5, hdiv5_op, hpair_op⟩ := bind_eq_ok hpair_op
    have hpair : (dividend5, carry1) = (dividend4, carry2) :=
      Result.ok_injective hpair_op
    have hdiv4 : dividend4 = dividend5 := (Prod.mk.injEq .. |>.mp hpair.symm).1
    have hcarry2 : carry2 = carry1 := (Prod.mk.injEq .. |>.mp hpair.symm).2
    have hi11_val : i11.val = t.val % 2^64 := by
      have hv := wp_ok (get_word_u128_wp dividend3 i8 (by omega)) hi11_op
      rw [hv, hi8_val,
        hloop2_out (index.val + n.val) hjn_lt (Or.inr (le_refl _))]
      have h2 := hhead2
      rw [if_neg (by omega : ¬ index.val + n.val = 4)] at h2
      exact h2
    have hi12_val : i12.val = (i11.val + k1.val) % 2^128 := by
      have hcc : i12 = core.num.U128.wrapping_add i11 k1 :=
        (Result.ok_injective hi12_op).symm
      rw [hcc, wrapping_add_val]
    have hi13_val : i13.val = i12.val % 2^64 := by have hv := wp_ok (lo_spec i12) hi13_op; exact hv
    have hupd := wp_ok (update_word_wp dividend3 i8 i13 (by omega)) hdiv5_op
    obtain ⟨hupd_out, hupd_at, -⟩ := hupd
    obtain ⟨i14, hi14_op, hres⟩ := bind_eq_ok hres
    have hi14_val : i14.val = qhat2.val := by
      have hv := wp_ok (lo_spec qhat2) hi14_op
      rw [hv, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨quotient1, hquot_op, hres⟩ := bind_eq_ok hres
    have hqupd := wp_ok (update_word_wp quotient index i14 (by omega)) hquot_op
    obtain ⟨hqupd_out, hqupd_at, -⟩ := hqupd
    have hres_eq : res = ((quotient1, dividend4), carry2) :=
      (Result.ok_injective hres).symm
    subst hres_eq
    dsimp only
    -- arithmetic: k = head + 1, k1 = 1, final head 0
    have hseg1_lt : seg dividend1 index.val n.val < P := by
      have h1 := seg_lt_pow dividend1 index.val n.val
      rwa [← hPdef] at h1
    have hseg3_lt : seg dividend3 index.val n.val < P := by
      have h1 := seg_lt_pow dividend3 index.val n.val
      rwa [← hPdef] at h1
    have hdiff : k.val * P = head * P + (k.val - head) * P := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega : head ≤ k.val)]
    have hdiff_ge : P ≤ (k.val - head) * P :=
      Nat.le_mul_of_pos_left P (by omega)
    have hqD_gt : S < qhat1.val * Dabs := by omega
    have hqD_le : qhat1.val * Dabs ≤ S + Dabs := by
      have hexp : qhat1.val * Dabs = (qhat1.val - 1) * Dabs + Dabs := by
        have hqq : qhat1.val = (qhat1.val - 1) + 1 := by omega
        conv_lhs => rw [hqq]
        rw [Nat.add_mul, one_mul]
      omega
    have hk_eq : k.val = head + 1 := by
      by_contra hne
      have hge : 2 * P ≤ (k.val - head) * P :=
        Nat.mul_le_mul_right P (by omega)
      omega
    have hk1_eq : k1.val = 1 := by
      have hkP : k.val * P = head * P + P := by
        rw [hk_eq, Nat.add_mul, one_mul]
      have hseg1D : P ≤ seg dividend1 index.val n.val + Dabs := by omega
      by_cases hk10 : k1.val = 0
      · rw [hk10] at hloop2_eq
        simp at hloop2_eq
        omega
      · omega
    have ht_mod : t.val % 2^64 = 2^64 - 1 := by
      have ht_eq : t.val = 2^128 - 1 := by
        rw [ht_val]; omega
      rw [ht_eq]; omega
    have hi13_zero : i13.val = 0 := by
      rw [hi13_val, hi12_val, hi11_val, ht_mod, hk1_eq]
      omega
    have hseg4 : seg dividend4 index.val n.val =
        seg dividend3 index.val n.val := by
      rw [hdiv4]
      apply seg_eq_of_words_eq
      intro ii hii
      exact hupd_out (index.val + ii) (by omega) (by omega)
    refine ⟨qhat2.val, 0, by omega, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hqupd_at, hi14_val]
    · intro tt htt hne
      exact hqupd_out tt htt hne
    · have hkP : k.val * P = head * P + P := by
        rw [hk_eq, Nat.add_mul, one_mul]
      have hk1P : k1.val * P = P := by rw [hk1_eq, one_mul]
      have hexp : qhat1.val * Dabs = qhat2.val * Dabs + Dabs := by
        rw [hqhat2_val]
        have hqq : qhat1.val = (qhat1.val - 1) + 1 := by omega
        conv_lhs => rw [hqq]
        rw [Nat.add_mul, one_mul]
      simp only [zero_mul, add_zero]
      omega
    · have hkP : k.val * P = head * P + P := by
        rw [hk_eq, Nat.add_mul, one_mul]
      have hk1P : k1.val * P = P := by rw [hk1_eq, one_mul]
      have hexp : qhat1.val * Dabs = qhat2.val * Dabs + Dabs := by
        rw [hqhat2_val]
        have hqq : qhat1.val = (qhat1.val - 1) + 1 := by omega
        conv_lhs => rw [hqq]
        rw [Nat.add_mul, one_mul]
      simp only [zero_mul, add_zero]
      omega
    · intro tt htt htout
      rw [hdiv4, hupd_out tt htt (by omega),
        hloop2_out tt htt (by omega)]
      exact hout2 tt htt htout
    · intro h4; omega
    · intro _
      refine ⟨by rw [hcarry2]; exact hcarry1_if hjn_lt, ?_⟩
      rw [hdiv4, ← hi8_val, hupd_at, hi13_zero]
  · -- no add-back branch
    simp only [if_neg hkd] at hres
    have hkd_val : k.val ≤ head := by
      by_contra hgt
      push Not at hgt
      apply hkd
      show d_head.val < k.val
      omega
    obtain ⟨i8, hi8_op, hres⟩ := bind_eq_ok hres
    have hi8_val : i8.val = qhat1.val := by
      have hv := wp_ok (lo_spec qhat1) hi8_op
      rw [hv, Nat.mod_eq_of_lt hq1B]
    obtain ⟨quotient1, hquot_op, hres⟩ := bind_eq_ok hres
    have hqupd := wp_ok (update_word_wp quotient index i8 (by omega)) hquot_op
    obtain ⟨hqupd_out, hqupd_at, -⟩ := hqupd
    have hres_eq : res = ((quotient1, dividend2), carry1) :=
      (Result.ok_injective hres).symm
    subst hres_eq
    dsimp only
    have ht_eq : t.val = head - k.val := by
      rw [ht_val]; omega
    have ht_mod : t.val % 2^64 = head - k.val := by
      rw [ht_eq, Nat.mod_eq_of_lt (by omega)]
    have hsubP : (head - k.val) * P = head * P - k.val * P := Nat.sub_mul ..
    have hSeq : S = qhat1.val * Dabs +
        (seg dividend2 index.val n.val + (head - k.val) * P) := by
      have hkleP : k.val * P ≤ head * P := Nat.mul_le_mul_right P hkd_val
      omega
    refine ⟨qhat1.val, head - k.val, hq1B, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hqupd_at, hi8_val]
    · intro tt htt hne
      exact hqupd_out tt htt hne
    · exact hSeq
    · have hexp : (qhat1.val + 1) * Dabs = qhat1.val * Dabs + Dabs := by
        rw [Nat.add_mul, one_mul]
      omega
    · exact hout2
    · intro h4
      have h2 := hhead2
      rw [if_pos h4] at h2
      rw [h2, ht_mod]
    · intro hlt
      refine ⟨hcarry1_if hlt, ?_⟩
      have h2 := hhead2
      rw [if_neg (by omega : ¬ index.val + n.val = 4)] at h2
      rw [h2, ht_mod]

attribute [step] new_spec lo_u128_spec

/-- Pure arithmetic behind `mul_u256`: with `a, a'` the low/high 64-bit
halves of one factor and `b, b'` of the other, every intermediate fits in
u128 and the assembled result is the exact product. -/
theorem mul_u256_arith (a a' b b' : Nat)
    (ha : a < 2^64) (ha' : a' < 2^64) (hb : b < 2^64) (hb' : b' < 2^64) :
    a' * b < 2^128 ∧
    a' * b' < 2^128 ∧
    a' * b' + ((a * b) / 2^64 + (a * b') % 2^64 + (a' * b) % 2^64) / 2^64
      < 2^128 ∧
    a' * b' + ((a * b) / 2^64 + (a * b') % 2^64 + (a' * b) % 2^64) / 2^64
      + (a * b') / 2^64 < 2^128 ∧
    a' * b' + ((a * b) / 2^64 + (a * b') % 2^64 + (a' * b) % 2^64) / 2^64
      + (a * b') / 2^64 + (a' * b) / 2^64 < 2^128 ∧
    (a' * b' + ((a * b) / 2^64 + (a * b') % 2^64 + (a' * b) % 2^64) / 2^64
      + (a * b') / 2^64 + (a' * b) / 2^64) * 2^128
      + (((a * b) / 2^64 + (a * b') % 2^64 + (a' * b) % 2^64) % 2^64 * 2^64
        + (a * b) % 2^64)
      = (a + a' * 2^64) * (b + b' * 2^64) := by
  set B := 2^64 with hBdef
  have hB : 2 ≤ B := by rw [hBdef]; norm_num
  have h128 : (2 : Nat)^128 = B * B := by rw [hBdef]; ring
  rw [h128]
  have hc0 := Nat.div_add_mod (a * b) B
  have ha1 := Nat.div_add_mod (a * b') B
  have hb0 := Nat.div_add_mod (a' * b) B
  have hc1 := Nat.div_add_mod ((a * b) / B + (a * b') % B + (a' * b) % B) B
  have hid : (a' * b' + ((a * b) / B + (a * b') % B + (a' * b) % B) / B
        + (a * b') / B + (a' * b) / B) * (B * B)
      + (((a * b) / B + (a * b') % B + (a' * b) % B) % B * B + (a * b) % B)
      = (a + a' * B) * (b + b' * B) := by
    linear_combination hc0 + B * ha1 + B * hb0 + B * hc1
  have hvlt : a + a' * B < B * B := by
    have h1 : a' * B ≤ (B - 1) * B :=
      Nat.mul_le_mul_right B (by omega)
    have h2 : (B - 1) * B = B * B - B := by
      rw [Nat.sub_mul, one_mul]
    omega
  have hnlt : b + b' * B < B * B := by
    have h1 : b' * B ≤ (B - 1) * B :=
      Nat.mul_le_mul_right B (by omega)
    have h2 : (B - 1) * B = B * B - B := by
      rw [Nat.sub_mul, one_mul]
    omega
  have hc11lt : a' * b' + ((a * b) / B + (a * b') % B + (a' * b) % B) / B
      + (a * b') / B + (a' * b) / B < B * B := by
    by_contra h
    have h : B * B ≤ a' * b' + ((a * b) / B + (a * b') % B + (a' * b) % B) / B
        + (a * b') / B + (a' * b) / B := Nat.le_of_not_lt h
    have hprod : (a + a' * B) * (b + b' * B) < (B * B) * (B * B) :=
      Nat.mul_lt_mul'' hvlt hnlt
    have hge : (B * B) * (B * B) ≤
        (a' * b' + ((a * b) / B + (a * b') % B + (a' * b) % B) / B
          + (a * b') / B + (a' * b) / B) * (B * B) :=
      Nat.mul_le_mul_right (B * B) h
    omega
  refine ⟨Nat.mul_lt_mul'' ha' hb, Nat.mul_lt_mul'' ha' hb', by omega,
    by omega, hc11lt, hid⟩

/-- Exact spec of `mul_u256`: 128x128 -> 256, no wrapping, no overflow. -/
@[step]
theorem mul_u256_spec (v n : U128) :
    orca_whirlpool_math.math.u256_math.mul_u256 v n
    ⦃ y => val256 y = v.val * n.val ⦄ := by
  unfold orca_whirlpool_math.math.u256_math.mul_u256
  step*
  · -- a1 = lo(v) * hi(n) fits in u128 (i3 not yet introduced here)
    have hiB : i.val < 2^64 := by
      rw [i_post]; exact Nat.mod_lt _ (by norm_num)
    have hnlt : n.val < 2^128 := by
      have h := n.hmax; simp at h; omega
    have hi2B : i2.val < 2^64 := by
      rw [i2_post]
      apply Nat.div_lt_of_lt_mul
      have h64 : (2 : Nat)^64 * 2^64 = 2^128 := by ring
      omega
    simp only [U128.max, U128.numBits, UScalarTy.numBits]
    have h := Nat.mul_lt_mul'' hiB hi2B
    have h64 : (2 : Nat)^64 * 2^64 = 2^128 := by ring
    omega
  all_goals
    have hiB : i.val < 2^64 := by
      rw [i_post]; exact Nat.mod_lt _ (by norm_num)
    have hi1B : i1.val < 2^64 := by
      rw [i1_post]; exact Nat.mod_lt _ (by norm_num)
    have hvlt : v.val < 2^128 := by
      have h := v.hmax; simp at h; omega
    have hnlt : n.val < 2^128 := by
      have h := n.hmax; simp at h; omega
    have hi3B : i3.val < 2^64 := by
      rw [i3_post]
      apply Nat.div_lt_of_lt_mul
      have h64 : (2 : Nat)^64 * 2^64 = 2^128 := by ring
      omega
    have hi2B : i2.val < 2^64 := by
      rw [i2_post]
      apply Nat.div_lt_of_lt_mul
      have h64 : (2 : Nat)^64 * 2^64 = 2^128 := by ring
      omega
    have key := mul_u256_arith i.val i3.val i1.val i2.val hiB hi3B hi1B hi2B
  · -- b0 = hi(v) * lo(n) fits in u128
    simp only [U128.max, U128.numBits, UScalarTy.numBits]
    have h := key.1; omega
  · -- i10 = hi(v) * hi(n) fits in u128
    simp only [U128.max, U128.numBits, UScalarTy.numBits]
    have h := key.2.1; omega
  · -- i12 = i10 + hi(c1) fits in u128
    rw [i10_post, i11_post, c1_post, i6_post, i7_post, i4_post,
      i5_post, c0_post, a1_post, b0_post]
    simp only [U128.max, U128.numBits, UScalarTy.numBits]
    have h := key.2.2.1; omega
  · -- i14 = i12 + hi(a1) fits in u128
    rw [i12_post, i10_post, i11_post, i13_post, c1_post, i6_post,
      i7_post, i4_post, i5_post, c0_post, a1_post, b0_post]
    simp only [U128.max, U128.numBits, UScalarTy.numBits]
    have h := key.2.2.2.1; omega
  · -- c11 = i14 + hi(b0) fits in u128
    rw [i14_post, i12_post, i10_post, i11_post, i13_post, i15_post,
      c1_post, i6_post, i7_post, i4_post, i5_post, c0_post, a1_post, b0_post]
    simp only [U128.max, U128.numBits, UScalarTy.numBits]
    have h := key.2.2.2.2.1; omega
  · -- assembled value is the exact product
    rw [y_post, c11_post, i14_post, i12_post, i10_post, i11_post, i13_post,
      i15_post, c01_post, i8_post, i9_post, c1_post, i6_post, i7_post,
      i4_post, i5_post, c0_post, a1_post, b0_post]
    have hv : v.val = i.val + i3.val * 2^64 := by
      rw [i_post, i3_post]
      have h := Nat.div_add_mod v.val (2^64); omega
    have hn : n.val = i1.val + i2.val * 2^64 := by
      rw [i1_post, i2_post]
      have h := Nat.div_add_mod n.val (2^64); omega
    rw [hv, hn]
    exact key.2.2.2.2.2


-- ===== Stage 10: div assembly =====
theorem seg_split (x : U256) (a m1 m2 : Nat) :
    seg x a (m1 + m2) = seg x a m1 + seg x (a + m1) m2 := by
  unfold seg
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show a + (m1 + i) = a + m1 + i by ring]

theorem seg_eq_zero_of_words (x : U256) (a m : Nat)
    (h : ∀ i, i < m → word x (a + i) = 0) : seg x a m = 0 := by
  unfold seg
  apply Finset.sum_eq_zero
  intro i hi
  rw [h i (Finset.mem_range.mp hi), zero_mul]

theorem val_eq_seg_of_high_zero (x : U256) (n : Nat) (hn : n ≤ 4)
    (h : ∀ j, n ≤ j → j < 4 → word x j = 0) : val256 x = seg x 0 n := by
  rw [val256_eq_seg, show 4 = n + (4 - n) by omega, seg_split]
  simp only [zero_add]
  rw [seg_eq_zero_of_words x n (4 - n) (by
    intro i hi; exact h (n + i) (by omega) (by omega)),
    add_zero]

theorem seg_zero_add (x : U256) (m : Nat) : seg x 0 m = seg x 0 m := rfl

theorem seg_dvd (x : U256) (a m : Nat) : 2^(64 * a) ∣ seg x a m := by
  unfold seg
  apply Finset.dvd_sum
  intro i _
  use word x (a + i) * 2^(64 * i)
  rw [show 64 * (a + i) = 64 * a + 64 * i by ring, pow_add]
  ring

theorem val_ge_word (x : U256) (j : Nat) (hj : j < 4) :
    word x j * 2^(64 * j) ≤ val256 x := by
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hc with h|h|h|h <;> simp [val256, h] <;> omega

theorem word_eq_zero_of_val_lt (x : U256) (k j : Nat)
    (hval : val256 x < 2^(64 * k)) (hkj : k ≤ j) (hj : j < 4) :
    word x j = 0 := by
  by_contra hne
  have h1 : 2^(64 * k) ≤ 2^(64 * j) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2^(64 * j) ≤ word x j * 2^(64 * j) := by
    conv_lhs => rw [← one_mul (2^(64 * j))]
    exact Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hne)
  have h3 := val_ge_word x j hj
  omega

theorem word_extract (x : U256) (j : Nat) (hj : j < 4) :
    word x j = (val256 x / 2^(64 * j)) % 2^64 := by
  have h0 := word_lt x 0; have h1 := word_lt x 1
  have h2 := word_lt x 2; have h3 := word_lt x 3
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hc with h|h|h|h <;> simp [val256, h] <;> omega

theorem leading_zeros_spec (w : U64) (hw : w.val ≠ 0) :
    (core.num.U64.leading_zeros w).val ≤ 63 ∧
    2^(63 - (core.num.U64.leading_zeros w).val) ≤ w.val ∧
    w.val < 2^(64 - (core.num.U64.leading_zeros w).val) := by
  set L := Nat.log 2 w.val with hLdef
  have hwlt : w.val < 2^64 := w.hmax
  have hle : 2^L ≤ w.val := Nat.pow_log_le_self 2 hw
  have hlt : w.val < 2^(L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hL63 : L ≤ 63 := by
    by_contra hc
    push_neg at hc
    have : (2:Nat)^64 ≤ 2^L := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hsval : (core.num.U64.leading_zeros w).val = 63 - L := by
    have hbv : w.bv ≠ 0#64 := by
      intro hc; apply hw; rw [show w.val = w.bv.toNat from rfl, hc]; rfl
    unfold core.num.U64.leading_zeros Aeneas.Std.BitVec.leadingZeros
    rw [if_neg (show ¬ w.bv = 0 from hbv)]
    show (BitVec.ofNat 32 (64 - Nat.log 2 w.val - 1)).toNat = 63 - L
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hsval]
  refine ⟨by omega, ?_, ?_⟩
  · rw [show 63 - (63 - L) = L by omega]; exact hle
  · rw [show 64 - (63 - L) = L + 1 by omega]; exact hlt


theorem val_update_of_words (x y : U256) (j : Nat) (hj : j < 4) (v : Nat)
    (hout : ∀ t, t < 4 → t ≠ j → word y t = word x t)
    (hat : word y j = v) :
    val256 y + word x j * 2^(64 * j) = val256 x + v * 2^(64 * j) := by
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hc with rfl|rfl|rfl|rfl
  · simp only [val256, hat, hout 1 (by norm_num) (by norm_num),
      hout 2 (by norm_num) (by norm_num), hout 3 (by norm_num) (by norm_num)]
    ring
  · simp only [val256, hat, hout 0 (by norm_num) (by norm_num),
      hout 2 (by norm_num) (by norm_num), hout 3 (by norm_num) (by norm_num)]
    ring
  · simp only [val256, hat, hout 0 (by norm_num) (by norm_num),
      hout 1 (by norm_num) (by norm_num), hout 3 (by norm_num) (by norm_num)]
    ring
  · simp only [val256, hat, hout 0 (by norm_num) (by norm_num),
      hout 1 (by norm_num) (by norm_num), hout 2 (by norm_num) (by norm_num)]
    ring

/-- Remaining extended remainder before processing digit `e-1`
(`e` = number of digits still to process). At `e = 0` this is
`seg dvd 0 n`, i.e. the final remainder value. -/
def remSeg (e n : Nat) (dvd : U256) (carry : U64) : Nat :=
  seg dvd 0 (e + n - 1) +
    (if e + n - 1 = 4 then carry.val else word dvd (e + n - 1)) *
      2^(64 * (e + n - 1))

set_option maxHeartbeats 3200000 in
/-- Iteration of the Knuth step over `div_loop1`, in `∀ ok` form
(the add-back word-4 panic makes totality false, so this is proved
by strong induction on the number of remaining digits, not by WP). -/
theorem div_loop1_spec (dv : U256) (n : Usize) (hn2 : 2 ≤ n.val)
    (hn4 : n.val ≤ 4)
    (hdnorm : 2^63 ≤ word dv (n.val - 1)) (V0 : Nat)
    (it : core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
    (dvd q : U256) (carry : U64)
    (hit : it.iter.start.val = 0)
    (hen : it.iter.«end».val + n.val ≤ 5)
    (hEq : V0 = val256 q * seg dv 0 n.val +
      remSeg it.iter.«end».val n.val dvd carry)
    (hBound : remSeg it.iter.«end».val n.val dvd carry <
      seg dv 0 n.val * 2^(64 * it.iter.«end».val))
    (hqzero : ∀ t, t < it.iter.«end».val → word q t = 0)
    (hdvdhigh : ∀ t, it.iter.«end».val + n.val - 1 < t → t < 4 →
      word dvd t = 0)
    (hcarry : it.iter.«end».val + n.val - 1 < 4 → carry.val = 0)
    (res : U256 × U256)
    (hres : orca_whirlpool_math.math.u256_math.U256Muldiv.div_loop1
      it dv dvd q n carry = ok res) :
    V0 = val256 res.2 * seg dv 0 n.val + val256 res.1 ∧
    val256 res.1 < seg dv 0 n.val := by
  have hDdpos : 0 < seg dv 0 n.val := by
    have h1 : word dv (n.val - 1) * 2^(64 * (n.val - 1)) ≤ seg dv 0 n.val := by
      have hsplit : seg dv 0 n.val =
          seg dv 0 (n.val - 1) + seg dv (0 + (n.val - 1)) 1 := by
        conv_lhs => rw [show n.val = (n.val - 1) + 1 by omega]
        rw [seg_split]
      rw [hsplit]
      have hseg1 : seg dv (0 + (n.val - 1)) 1 =
          word dv (n.val - 1) * 2^(64 * (n.val - 1)) := by
        simp [seg, Finset.sum_range_succ]
      omega
    have h2 : 0 < word dv (n.val - 1) * 2^(64 * (n.val - 1)) :=
      Nat.mul_pos (by omega) (by positivity)
    omega
  have hDdlt : seg dv 0 n.val < 2^(64 * n.val) := by
    have h := seg_lt_pow dv 0 n.val
    simpa using h
  have key : ∀ e : Nat,
      ∀ (it : core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
        (dvd q : U256) (carry : U64) (res : U256 × U256),
        it.iter.«end».val = e →
        it.iter.start.val = 0 →
        it.iter.«end».val + n.val ≤ 5 →
        V0 = val256 q * seg dv 0 n.val +
          remSeg it.iter.«end».val n.val dvd carry →
        remSeg it.iter.«end».val n.val dvd carry <
          seg dv 0 n.val * 2^(64 * it.iter.«end».val) →
        (∀ t, t < it.iter.«end».val → word q t = 0) →
        (∀ t, it.iter.«end».val + n.val - 1 < t → t < 4 →
          word dvd t = 0) →
        (it.iter.«end».val + n.val - 1 < 4 → carry.val = 0) →
        orca_whirlpool_math.math.u256_math.U256Muldiv.div_loop1
          it dv dvd q n carry = ok res →
        V0 = val256 res.2 * seg dv 0 n.val + val256 res.1 ∧
        val256 res.1 < seg dv 0 n.val := by
    intro e
    induction e using Nat.strong_induction_on with
    | _ e ih =>
      intro it dvd q carry res he hit hen hEq hBound hqzero hdvdhigh hcarry
        hres
      -- unfold one loop iteration
      unfold orca_whirlpool_math.math.u256_math.U256Muldiv.div_loop1 at hres
      unfold loop at hres
      obtain ⟨cf, hbody, hcont⟩ := bind_eq_ok hres
      dsimp only at hcont
      unfold orca_whirlpool_math.math.u256_math.U256Muldiv.div_loop1.body
        at hbody
      obtain ⟨⟨o, it'⟩, hnext, hmatch⟩ := bind_eq_ok hbody
      have hr := wp_ok (rev_next_spec it hit) hnext
      dsimp only at hr
      rcases hr with ⟨hend, ho, hit'⟩ | ⟨hend, j, ho, hj, hs', he'⟩
      · -- done: e = 0, res = (dvd, q)
        subst ho
        have hcf : cf = ControlFlow.done (dvd, q) :=
          (Result.ok_injective hmatch).symm
        subst hcf
        have hreseq : res = (dvd, q) := (Result.ok_injective hcont).symm
        subst hreseq
        dsimp only
        have hrem : remSeg it.iter.«end».val n.val dvd carry =
            seg dvd 0 n.val := by
          unfold remSeg
          rw [hend, show 0 + n.val - 1 = n.val - 1 by omega,
            if_neg (by omega : ¬ n.val - 1 = 4)]
          have hsplit : seg dvd 0 n.val =
              seg dvd 0 (n.val - 1) + word dvd (n.val - 1) *
                2^(64 * (n.val - 1)) := by
            conv_lhs => rw [show n.val = (n.val - 1) + 1 by omega]
            rw [seg_succ]
            simp only [zero_add]
          omega
        have hval : val256 dvd = seg dvd 0 n.val := by
          apply val_eq_seg_of_high_zero dvd n.val (by omega)
          intro t ht ht4
          exact hdvdhigh t (by omega) ht4
        rw [hend] at hBound
        simp only [Nat.mul_zero, pow_zero, mul_one] at hBound
        constructor
        · rw [hEq, hrem, ← hval]
        · rw [hval, ← hrem, hend]; exact hBound
      · -- step j = e - 1
        subst ho
        have hej : it.iter.«end».val = j.val + 1 := by omega
        have he'j : it'.iter.«end».val = j.val := by omega
        have hjn : j.val + n.val ≤ 4 := by omega
        have hj4 : j.val < 4 := by omega
        obtain ⟨⟨⟨q', dvd'⟩, carry'⟩, hstep, hmatch2⟩ := bind_eq_ok hmatch
        have hcf : cf = ControlFlow.cont (it', dvd', q', carry') :=
          (Result.ok_injective hmatch2).symm
        subst hcf
        -- hcont : div_loop1 it' dv dvd' q' n carry' = ok res (up to unfold)
        have hloopres :
            orca_whirlpool_math.math.u256_math.U256Muldiv.div_loop1
              it' dv dvd' q' n carry' = ok res := hcont
        have hrem : remSeg it.iter.«end».val n.val dvd carry =
            seg dvd 0 j.val + (seg dvd j.val n.val +
              (if j.val + n.val = 4 then carry.val
               else word dvd (j.val + n.val)) * 2^(64 * (j.val + n.val))) := by
          unfold remSeg
          rw [show it.iter.«end».val + n.val - 1 = j.val + n.val by omega]
          have hsplit : seg dvd 0 (j.val + n.val) =
              seg dvd 0 j.val + seg dvd j.val n.val := by
            have h := seg_split dvd 0 j.val n.val
            simpa using h
          rw [hsplit]; omega
        have hSlt : seg dvd j.val n.val +
            (if j.val + n.val = 4 then carry.val
             else word dvd (j.val + n.val)) * 2^(64 * (j.val + n.val)) <
            2^64 * (2^(64 * j.val) * seg dv 0 n.val) := by
          have h1 : seg dvd j.val n.val +
              (if j.val + n.val = 4 then carry.val
               else word dvd (j.val + n.val)) * 2^(64 * (j.val + n.val)) ≤
              remSeg it.iter.«end».val n.val dvd carry := by
            rw [hrem]; omega
          have h2 : seg dv 0 n.val * 2^(64 * it.iter.«end».val) =
              2^64 * (2^(64 * j.val) * seg dv 0 n.val) := by
            rw [hej, show 64 * (j.val + 1) = 64 + 64 * j.val by ring, pow_add]
            ring
          omega
        obtain ⟨qf, finalHead, hqf, hfh, hq'j, hq'out, hSeq, hS'lt,
          hdvd'out, hcarry'4, hcarry'lt⟩ :=
          div_loop_step_spec j n dvd carry dv q hn2 hjn hdnorm hSlt
            ((q', dvd'), carry') hstep
        dsimp only at hq'j hq'out hSeq hS'lt hdvd'out hcarry'4 hcarry'lt
        have hfh0 : finalHead = 0 := by
          by_contra hne
          have h1 : 2^(64 * (j.val + n.val)) ≤
              seg dvd' j.val n.val +
                finalHead * 2^(64 * (j.val + n.val)) := by
            have h2 : 2^(64 * (j.val + n.val)) ≤
                finalHead * 2^(64 * (j.val + n.val)) := by
              conv_lhs => rw [← one_mul (2^(64 * (j.val + n.val)))]
              exact Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hne)
            omega
          have h3 : 2^(64 * j.val) * seg dv 0 n.val <
              2^(64 * (j.val + n.val)) := by
            have h4 : 2^(64 * j.val) * seg dv 0 n.val <
                2^(64 * j.val) * 2^(64 * n.val) :=
              Nat.mul_lt_mul_of_pos_left hDdlt (by positivity)
            have h5 : 2^(64 * j.val) * 2^(64 * n.val) =
                2^(64 * (j.val + n.val)) := by
              rw [← pow_add]; congr 1; ring
            omega
          omega
        rw [hfh0] at hSeq hS'lt
        simp only [zero_mul, add_zero] at hSeq hS'lt
        have hrem' : remSeg it'.iter.«end».val n.val dvd' carry' =
            seg dvd 0 j.val + seg dvd' j.val n.val := by
          unfold remSeg
          rw [he'j, if_neg (by omega : ¬ j.val + n.val - 1 = 4)]
          have hsplit : seg dvd' 0 (j.val + n.val) =
              seg dvd' 0 j.val + seg dvd' j.val n.val := by
            have h := seg_split dvd' 0 j.val n.val
            simpa using h
          have hseg' : seg dvd' 0 (j.val + n.val - 1) +
              word dvd' (j.val + n.val - 1) * 2^(64 * (j.val + n.val - 1)) =
              seg dvd' 0 (j.val + n.val) := by
            conv_rhs =>
              rw [show j.val + n.val = (j.val + n.val - 1) + 1 by omega]
            rw [seg_succ]
            simp only [zero_add]
          rw [hseg', hsplit]
          have hlow : seg dvd' 0 j.val = seg dvd 0 j.val := by
            apply seg_eq_of_words_eq
            intro i hi
            simp only [zero_add]
            exact hdvd'out i (by omega) (Or.inl (by omega))
          rw [hlow]
        have hqval : val256 q' = val256 q + qf * 2^(64 * j.val) := by
          have h := val_update_of_words q q' j.val hj4 qf
            (fun t ht hne => hq'out t ht hne) hq'j
          rw [hqzero j.val (by omega)] at h
          simp only [zero_mul, add_zero] at h
          omega
        apply ih j.val (by omega) it' dvd' q' carry' res he'j hs' (by omega)
        · -- equation preserved
          have hqDd : val256 q' * seg dv 0 n.val =
              val256 q * seg dv 0 n.val +
                qf * (2^(64 * j.val) * seg dv 0 n.val) := by
            rw [hqval]; ring
          rw [hrem']
          omega
        · -- bound preserved
          rw [hrem', he'j]
          obtain ⟨k, hk⟩ := seg_dvd dvd' j.val n.val
          have hklt : k < seg dv 0 n.val := by
            by_contra hc
            push_neg at hc
            have h1 : 2^(64 * j.val) * seg dv 0 n.val ≤
                seg dvd' j.val n.val := by
              rw [hk]
              exact Nat.mul_le_mul_left _ hc
            omega
          have hseglow : seg dvd 0 j.val < 2^(64 * j.val) := by
            have h := seg_lt_pow dvd 0 j.val
            simpa using h
          have h2 : seg dvd' j.val n.val + 2^(64 * j.val) ≤
              seg dv 0 n.val * 2^(64 * j.val) := by
            rw [hk]
            have h3 : 2^(64 * j.val) * k + 2^(64 * j.val) =
                2^(64 * j.val) * (k + 1) := by ring
            rw [h3]
            have h4 : 2^(64 * j.val) * (k + 1) ≤
                2^(64 * j.val) * seg dv 0 n.val :=
              Nat.mul_le_mul_left _ hklt
            have h5 : 2^(64 * j.val) * seg dv 0 n.val =
                seg dv 0 n.val * 2^(64 * j.val) := by ring
            omega
          omega
        · intro t ht
          rw [he'j] at ht
          rw [hq'out t (by omega) (by omega)]
          exact hqzero t (by omega)
        · intro t ht ht4
          rw [he'j] at ht
          by_cases htn : t = j.val + n.val
          · subst htn
            by_cases h4 : j.val + n.val = 4
            · omega
            · have hlt4 : j.val + n.val < 4 := by omega
              rw [(hcarry'lt hlt4).2, hfh0]
          · rw [hdvd'out t ht4 (Or.inr (by omega))]
            exact hdvdhigh t (by omega) ht4
        · intro _
          by_cases h4 : j.val + n.val = 4
          · rw [hcarry'4 h4, hfh0]
          · have hlt4 : j.val + n.val < 4 := by omega
            rw [(hcarry'lt hlt4).1]
            exact hcarry (by omega)
        · exact hloopres
  exact key _ it dvd q carry res rfl hit hen hEq hBound hqzero hdvdhigh
    hcarry hres


theorem get_word_ok (x : U256) (i : Usize) (w : U64)
    (h : orca_whirlpool_math.math.u256_math.U256Muldiv.get_word x i = ok w) :
    i.val < 4 ∧ w.val = word x i.val := by
  by_cases hi : i.val < 4
  · obtain ⟨w', hw', hval⟩ := get_word_spec x i hi
    rw [h] at hw'
    have hww : w = w' := Result.ok_injective hw'
    exact ⟨hi, by rw [hww]; exact hval⟩
  · exfalso
    unfold orca_whirlpool_math.math.u256_math.U256Muldiv.get_word
      Array.index_usize at h
    have hlen : x.items.val.length = 4 := items_length x
    simp [hi, hlen] at h

theorem add_ok_val {ty : UScalarTy} {x y z : UScalar ty}
    (h : x + y = ok z) (hmax : x.val + y.val ≤ UScalar.max ty) :
    z.val = x.val + y.val := by
  have h2 := wp_ok (UScalar.add_spec hmax) h
  exact h2

theorem div_ok_val {ty : UScalarTy} {x y z : UScalar ty}
    (h : x / y = ok z) (hy : y.val ≠ 0) : z.val = x.val / y.val := by
  obtain ⟨z', hz', hval⟩ := UScalar.div_spec x hy
  rw [h] at hz'
  have : z = z' := Result.ok_injective hz'
  rw [this]; exact hval

theorem rem_ok_val {ty : UScalarTy} {x y z : UScalar ty}
    (h : x % y = ok z) (hy : y.val ≠ 0) : z.val = x.val % y.val := by
  have h2 := wp_ok (UScalar.rem_spec x hy) h
  exact h2

theorem shr_ok_val {x : U64} {s : U32} {z : U64}
    (h : x >>> s = ok z) : s.val < 64 ∧ z.val = x.val / 2^s.val := by
  have h' : UScalar.shiftRight_UScalar x s = ok z := h
  unfold UScalar.shiftRight_UScalar UScalar.shiftRight at h'
  by_cases hs : s.val < 64
  · rw [if_pos (by simpa using hs)] at h'
    have hz : z.val = x.val / 2^s.val := by
      have hv := congrArg UScalar.val (Result.ok_injective h')
      rw [← hv]
      show (x.bv.ushiftRight s.val).toNat = x.val / 2^s.val
      simp [Nat.shiftRight_eq_div_pow]
    exact ⟨hs, hz⟩
  · rw [if_neg (by simpa using hs)] at h'
    simp at h'

/-- Finish of the Knuth branch: from the normalized loop result,
extract the exact remainder of the original division. -/
theorem knuth_finish (x d dividend2 divisor1 quotient : U256)
    (carry : U64) (nU : Usize) (m s : Nat)
    (hn2 : 2 ≤ nU.val) (hnm : nU.val ≤ m) (hm4 : m ≤ 4)
    (hDd : seg divisor1 0 nU.val = val256 d * 2^s)
    (hdnorm : 2^63 ≤ word divisor1 (nU.val - 1))
    (hqval0 : val256 quotient = 0)
    (hV0 : val256 dividend2 + carry.val * 2^256 = val256 x * 2^s)
    (hvalx_lt : val256 x < 2^(64 * m))
    (hvald_ge : 2^(64 * (nU.val - 1)) ≤ val256 d)
    (hremSeg : remSeg (m - nU.val + 1) nU.val dividend2 carry =
      val256 dividend2 + carry.val * 2^256)
    (hqzero : ∀ t, t < m - nU.val + 1 → word quotient t = 0)
    (hdvdhigh : ∀ t, m < t → t < 4 → word dividend2 t = 0)
    (hcarry : m < 4 → carry.val = 0)
    (it : core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
    (hit : it.iter.start.val = 0)
    (hend : it.iter.«end».val = m - nU.val + 1)
    (dividend3 quotient1 : U256)
    (hloop : orca_whirlpool_math.math.u256_math.U256Muldiv.div_loop1
      it divisor1 dividend2 quotient nU carry = ok (dividend3, quotient1)) :
    ∃ rem, val256 x = val256 quotient1 * val256 d + rem ∧
      rem < val256 d ∧ val256 dividend3 = rem * 2^s := by
  have hbound : remSeg it.iter.«end».val nU.val dividend2 carry <
      seg divisor1 0 nU.val * 2^(64 * it.iter.«end».val) := by
    rw [hend, hremSeg, hV0, hDd]
    have h1 : val256 x < val256 d * 2^(64 * (m - nU.val + 1)) := by
      have hpow : (2:Nat)^(64 * m) =
          2^(64 * (nU.val - 1)) * 2^(64 * (m - nU.val + 1)) := by
        rw [← pow_add]; congr 1; omega
      have h2 : 2^(64 * (nU.val - 1)) * 2^(64 * (m - nU.val + 1)) ≤
          val256 d * 2^(64 * (m - nU.val + 1)) :=
        Nat.mul_le_mul_right _ hvald_ge
      omega
    have h3 : val256 x * 2^s <
        (val256 d * 2^(64 * (m - nU.val + 1))) * 2^s :=
      Nat.mul_lt_mul_of_pos_right h1 (by positivity)
    have h4 : (val256 d * 2^(64 * (m - nU.val + 1))) * 2^s =
        val256 d * 2^s * 2^(64 * (m - nU.val + 1)) := by ring
    omega
  obtain ⟨hEq, hlt⟩ := div_loop1_spec divisor1 nU hn2 (by omega) hdnorm
    (val256 x * 2^s) it dividend2 quotient carry hit
    (by omega) (by rw [hend, hremSeg, hV0, hqval0]; simp)
    hbound
    (by intro t ht; rw [hend] at ht; exact hqzero t ht)
    (by intro t ht ht4; rw [hend] at ht; exact hdvdhigh t (by omega) ht4)
    (by intro hlt4; rw [hend] at hlt4; exact hcarry (by omega))
    (dividend3, quotient1) hloop
  dsimp only at hEq hlt
  rw [hDd] at hEq hlt
  refine ⟨val256 x - val256 quotient1 * val256 d, ?_, ?_, ?_⟩
  · have hle : val256 quotient1 * val256 d ≤ val256 x := by
      by_contra hc
      push_neg at hc
      have h1 : val256 x * 2^s <
          (val256 quotient1 * val256 d) * 2^s :=
        Nat.mul_lt_mul_of_pos_right hc (by positivity)
      have h2 : val256 quotient1 * (val256 d * 2^s) =
          (val256 quotient1 * val256 d) * 2^s := by ring
      omega
    omega
  · by_contra hc
    push_neg at hc
    have h1 : val256 d * 2^s ≤
        (val256 x - val256 quotient1 * val256 d) * 2^s :=
      Nat.mul_le_mul_right _ hc
    have hle : val256 quotient1 * val256 d ≤ val256 x := by
      by_contra hc2
      push_neg at hc2
      have h2 : val256 x * 2^s <
          (val256 quotient1 * val256 d) * 2^s :=
        Nat.mul_lt_mul_of_pos_right hc2 (by positivity)
      have h3 : val256 quotient1 * (val256 d * 2^s) =
          (val256 quotient1 * val256 d) * 2^s := by ring
      omega
    have h4 : (val256 x - val256 quotient1 * val256 d) * 2^s =
        val256 x * 2^s - (val256 quotient1 * val256 d) * 2^s :=
      Nat.sub_mul _ _ _
    have h5 : val256 quotient1 * (val256 d * 2^s) =
        (val256 quotient1 * val256 d) * 2^s := by ring
    omega
  · have hle : val256 quotient1 * val256 d ≤ val256 x := by
      by_contra hc
      push_neg at hc
      have h1 : val256 x * 2^s <
          (val256 quotient1 * val256 d) * 2^s :=
        Nat.mul_lt_mul_of_pos_right hc (by positivity)
      have h2 : val256 quotient1 * (val256 d * 2^s) =
          (val256 quotient1 * val256 d) * 2^s := by ring
      omega
    have h4 : (val256 x - val256 quotient1 * val256 d) * 2^s =
        val256 x * 2^s - (val256 quotient1 * val256 d) * 2^s :=
      Nat.sub_mul _ _ _
    have h5 : val256 quotient1 * (val256 d * 2^s) =
        (val256 quotient1 * val256 d) * 2^s := by ring
    omega


/-- Normalized divisor facts: shifting by `s = leading_zeros top`
is exact and makes the top word `≥ 2^63`. -/
theorem shift_divisor_facts (d divisor1 : U256) (n s : Nat)
    (hn2 : 2 ≤ n) (hn4 : n ≤ 4) (hs63 : s ≤ 63)
    (hdval : val256 d = seg d 0 n)
    (htop_lo : 2^(63 - s) ≤ word d (n - 1))
    (htop_hi : word d (n - 1) < 2^(64 - s))
    (hshift : val256 divisor1 = (val256 d * 2^s) % 2^256) :
    seg divisor1 0 n = val256 d * 2^s ∧
    2^63 ≤ word divisor1 (n - 1) ∧
    val256 divisor1 = val256 d * 2^s := by
  set A : Nat := 2^(64 * (n - 1)) with hAdef
  have hApos : 0 < A := by rw [hAdef]; positivity
  have hsegd : seg d 0 n = seg d 0 (n - 1) + word d (n - 1) * A := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [seg_succ]
    simp only [zero_add, hAdef]
  have hseglow : seg d 0 (n - 1) < A := by
    have h := seg_lt_pow d 0 (n - 1)
    simpa [hAdef] using h
  have hvald_lt : val256 d < 2^(64 * n - s) := by
    have h1 : val256 d < (word d (n - 1) + 1) * A := by
      rw [hdval, hsegd]
      nlinarith [hseglow, hApos]
    have h2 : (word d (n - 1) + 1) * A ≤ 2^(64 - s) * A :=
      Nat.mul_le_mul_right A htop_hi
    have h3 : 2^(64 - s) * A = 2^(64 * n - s) := by
      rw [hAdef, ← pow_add]; congr 1; omega
    omega
  have hprod_lt : val256 d * 2^s < 2^(64 * n) := by
    have h1 : val256 d * 2^s < 2^(64 * n - s) * 2^s :=
      Nat.mul_lt_mul_of_pos_right hvald_lt (by positivity)
    have h2 : (2:Nat)^(64 * n - s) * 2^s = 2^(64 * n) := by
      rw [← pow_add]; congr 1; omega
    omega
  have hval1 : val256 divisor1 = val256 d * 2^s := by
    rw [hshift, Nat.mod_eq_of_lt]
    have h1 : (2:Nat)^(64 * n) ≤ 2^256 :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hseg1 : seg divisor1 0 n = val256 d * 2^s := by
    rw [← hval1]
    symm
    apply val_eq_seg_of_high_zero divisor1 n hn4
    intro j hj hj4
    apply word_eq_zero_of_val_lt divisor1 n j _ hj hj4
    rw [hval1]; exact hprod_lt
  have hvald_ge : 2^(64 * n - 1) ≤ val256 d * 2^s := by
    have h1 : word d (n - 1) * A ≤ val256 d := by
      rw [hdval, hsegd]; omega
    have h2 : 2^(63 - s) * A ≤ word d (n - 1) * A :=
      Nat.mul_le_mul_right A htop_lo
    have h3 : (2^(63 - s) * A) * 2^s = 2^(64 * n - 1) := by
      rw [hAdef, ← pow_add, ← pow_add]; congr 1; omega
    have h4 : (word d (n - 1) * A) * 2^s ≤ val256 d * 2^s :=
      Nat.mul_le_mul_right _ h1
    have h5 : (2^(63 - s) * A) * 2^s ≤ (word d (n - 1) * A) * 2^s :=
      Nat.mul_le_mul_right _ h2
    omega
  have hnorm : 2^63 ≤ word divisor1 (n - 1) := by
    rw [word_extract divisor1 (n - 1) (by omega)]
    have hdiv_lo : 2^63 ≤ val256 divisor1 / A := by
      rw [Nat.le_div_iff_mul_le hApos]
      have h1 : 2^63 * A = 2^(64 * n - 1) := by
        rw [hAdef, ← pow_add]; congr 1; omega
      rw [hval1]; omega
    have hdiv_hi : val256 divisor1 / A < 2^64 := by
      apply Nat.div_lt_of_lt_mul
      have h1 : A * 2^64 = 2^(64 * n) := by
        rw [hAdef, ← pow_add]; congr 1; omega
      rw [hval1]; omega
    have hAeq : (2:Nat)^(64 * (n - 1)) = A := rfl
    rw [hAeq, Nat.mod_eq_of_lt hdiv_hi]
    exact hdiv_lo
  exact ⟨hseg1, hnorm, hval1⟩

/-- Extended dividend facts: `val dividend2 + carry * 2^256 =
val x * 2^s`, the `remSeg` initial value, and high words zero.
`dividend` is the copy of `x`, `m` its word count, `n` the divisor
word count, `b` the leading zeros of the dividend top word. -/
theorem shift_dividend_facts (x dividend dividend2 : U256) (carry : U64)
    (m n s b : Nat) (hm3 : 3 ≤ m) (hm4 : m ≤ 4) (hnm : n ≤ m)
    (hs63 : s ≤ 63)
    (hval : val256 dividend = val256 x)
    (hhigh : ∀ j, m ≤ j → j < 4 → word dividend j = 0)
    (hvalx_lt : val256 x < 2^(64 * m))
    (htop_hi : word dividend (m - 1) < 2^(64 - b))
    (hshift : val256 dividend2 = (val256 x * 2^s) % 2^256)
    (hcarry : (carry.val = 0 ∧ (m < 4 ∨ s ≤ b)) ∨
      (m = 4 ∧ b < s ∧ carry.val = word dividend 3 / 2^(64 - s))) :
    val256 dividend2 + carry.val * 2^256 = val256 x * 2^s ∧
    remSeg (m - n + 1) n dividend2 carry =
      val256 dividend2 + carry.val * 2^256 ∧
    (∀ t, m < t → t < 4 → word dividend2 t = 0) ∧
    (m < 4 → carry.val = 0) := by
  have hcarry0 : m < 4 → carry.val = 0 := by
    intro hm
    rcases hcarry with ⟨h0, -⟩ | ⟨hm4', -, -⟩
    · exact h0
    · omega
  have hval2_lt : val256 dividend2 < 2^(64 * (m + 1)) := by
    by_cases hm : m = 4
    · subst hm
      have h1 := val256_lt dividend2
      have h2 : (2:Nat)^256 ≤ 2^(64 * (4 + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by norm_num)
      omega
    · have h1 : val256 dividend2 ≤ val256 x * 2^s := by
        rw [hshift]; exact Nat.mod_le _ _
      have h2 : val256 x * 2^s < 2^(64 * m) * 2^63 :=
        lt_of_le_of_lt
          (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by norm_num) hs63))
          (Nat.mul_lt_mul_of_pos_right hvalx_lt (by positivity))
      have h3 : (2:Nat)^(64 * m) * 2^63 = 2^(64 * m + 63) := by
        rw [← pow_add]
      have h4 : (2:Nat)^(64 * m + 63) < 2^(64 * (m + 1)) :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
  have hdvdhigh : ∀ t, m < t → t < 4 → word dividend2 t = 0 := by
    intro t ht ht4
    exact word_eq_zero_of_val_lt dividend2 (m + 1) t hval2_lt (by omega) ht4
  have hsegd : val256 dividend =
      seg dividend 0 (m - 1) + word dividend (m - 1) * 2^(64 * (m - 1)) := by
    have h1 : val256 dividend = seg dividend 0 m :=
      val_eq_seg_of_high_zero dividend m hm4 hhigh
    rw [h1]
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [seg_succ]
    simp only [zero_add]
  have hseglow : seg dividend 0 (m - 1) < 2^(64 * (m - 1)) := by
    have h := seg_lt_pow dividend 0 (m - 1)
    simpa using h
  have hV0 : val256 dividend2 + carry.val * 2^256 = val256 x * 2^s := by
    rcases hcarry with ⟨hc0, hcase⟩ | ⟨hm4', hbs, hcform⟩
    · have hprod_lt : val256 x * 2^s < 2^256 := by
        rcases hcase with hm | hsb
        · have h2 : val256 x * 2^s < 2^(64 * m) * 2^63 :=
            lt_of_le_of_lt
              (Nat.mul_le_mul_left _
                (Nat.pow_le_pow_right (by norm_num) hs63))
              (Nat.mul_lt_mul_of_pos_right hvalx_lt (by positivity))
          have h3 : (2:Nat)^(64 * m) * 2^63 = 2^(64 * m + 63) := by
            rw [← pow_add]
          have h4 : (2:Nat)^(64 * m + 63) ≤ 2^256 :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        · have htop : word dividend (m - 1) < 2^(64 - s) :=
            lt_of_lt_of_le htop_hi
              (Nat.pow_le_pow_right (by norm_num) (by omega))
          have hvalx_lt2 : val256 x < 2^(64 * m - s) := by
            have h1 : val256 x <
                (word dividend (m - 1) + 1) * 2^(64 * (m - 1)) := by
              rw [← hval, hsegd]
              nlinarith [hseglow, pow_pos (show (0:Nat) < 2 by norm_num)
                (64 * (m - 1))]
            have h2 : (word dividend (m - 1) + 1) * 2^(64 * (m - 1)) ≤
                2^(64 - s) * 2^(64 * (m - 1)) :=
              Nat.mul_le_mul_right _ htop
            have h3 : (2:Nat)^(64 - s) * 2^(64 * (m - 1)) =
                2^(64 * m - s) := by
              rw [← pow_add]; congr 1; omega
            omega
          have h2 : val256 x * 2^s < 2^(64 * m - s) * 2^s :=
            Nat.mul_lt_mul_of_pos_right hvalx_lt2 (by positivity)
          have h3 : (2:Nat)^(64 * m - s) * 2^s = 2^(64 * m) := by
            rw [← pow_add]; congr 1; omega
          have h4 : (2:Nat)^(64 * m) ≤ 2^256 :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      rw [hshift, Nat.mod_eq_of_lt hprod_lt, hc0]
      simp
    · -- m = 4, carry captures the shifted-out top bits
      subst hm4'
      have htop3 : word dividend 3 = word dividend (4 - 1) := by norm_num
      have hvalx_eq : val256 x =
          seg dividend 0 3 + word dividend 3 * 2^192 := by
        rw [← hval, hsegd]
      have hseg3 : seg dividend 0 3 < 2^192 := by
        have h := seg_lt_pow dividend 0 3
        simpa using h
      have hpowpos : 0 < 2^(64 - s) := by positivity
      have hlo : carry.val * 2^256 ≤ val256 x * 2^s := by
        have h1 : carry.val * 2^(64 - s) ≤ word dividend 3 := by
          rw [hcform]
          exact Nat.div_mul_le_self _ _
        have h2 : (carry.val * 2^(64 - s)) * 2^(192 + s) ≤
            word dividend 3 * 2^(192 + s) :=
          Nat.mul_le_mul_right _ h1
        have h3 : (carry.val * 2^(64 - s)) * 2^(192 + s) =
            carry.val * 2^256 := by
          have e1 : (carry.val * 2^(64 - s)) * 2^(192 + s) =
              carry.val * (2^(64 - s) * 2^(192 + s)) := by ring
          rw [e1, ← pow_add, show 64 - s + (192 + s) = 256 by omega]
        have h4 : word dividend 3 * 2^(192 + s) ≤ val256 x * 2^s := by
          rw [hvalx_eq]
          have h5 : (seg dividend 0 3 + word dividend 3 * 2^192) * 2^s =
              seg dividend 0 3 * 2^s + word dividend 3 * 2^(192 + s) := by
            rw [pow_add]; ring
          omega
        omega
      have hhi : val256 x * 2^s < (carry.val + 1) * 2^256 := by
        have h1 : word dividend 3 < (carry.val + 1) * 2^(64 - s) := by
          rw [hcform]
          have hdm := Nat.div_add_mod (word dividend 3) (2^(64 - s))
          have hmod := Nat.mod_lt (word dividend 3) hpowpos
          have hcomm : (word dividend 3 / 2^(64 - s) + 1) * 2^(64 - s) =
              2^(64 - s) * (word dividend 3 / 2^(64 - s)) + 2^(64 - s) := by
            ring
          omega
        have h2 : val256 x < (carry.val + 1) * 2^(256 - s) := by
          rw [hvalx_eq]
          have h3 : (carry.val + 1) * 2^(256 - s) =
              (carry.val + 1) * 2^(64 - s) * 2^192 := by
            rw [show 256 - s = (64 - s) + 192 by omega, pow_add]; ring
          rw [h3]
          nlinarith [hseg3, h1, pow_pos (show (0:Nat) < 2 by norm_num) 192]
        have h3 : val256 x * 2^s < ((carry.val + 1) * 2^(256 - s)) * 2^s :=
          Nat.mul_lt_mul_of_pos_right h2 (by positivity)
        have h4 : ((carry.val + 1) * 2^(256 - s)) * 2^s =
            (carry.val + 1) * 2^256 := by
          have e1 : ((carry.val + 1) * 2^(256 - s)) * 2^s =
              (carry.val + 1) * (2^(256 - s) * 2^s) := by ring
          rw [e1, ← pow_add, show 256 - s + s = 256 by omega]
        omega
      have hq : (val256 x * 2^s) / 2^256 = carry.val := by
        have hqlt : (val256 x * 2^s) / 2^256 < carry.val + 1 := by
          rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^256)]
          have h1 : (carry.val + 1) * 2^256 = 2^256 * (carry.val + 1) := by
            ring
          omega
        have hqge : carry.val ≤ (val256 x * 2^s) / 2^256 := by
          rw [Nat.le_div_iff_mul_le (by positivity : 0 < 2^256)]
          have h1 : 2^256 * carry.val = carry.val * 2^256 := by ring
          omega
        omega
      have hmod := Nat.div_add_mod (val256 x * 2^s) (2^256)
      rw [hq, mul_comm (2^256) carry.val] at hmod
      rw [hshift]
      omega
  have hremSeg : remSeg (m - n + 1) n dividend2 carry =
      val256 dividend2 + carry.val * 2^256 := by
    unfold remSeg
    rw [show m - n + 1 + n - 1 = m by omega]
    by_cases hm : m = 4
    · rw [if_pos hm, hm]
      have h1 : seg dividend2 0 4 = val256 dividend2 := by
        rw [val256_eq_seg]
      rw [h1]
    · rw [if_neg hm, hcarry0 (by omega)]
      simp only [zero_mul, add_zero]
      have h1 : val256 dividend2 = seg dividend2 0 (m + 1) :=
        val_eq_seg_of_high_zero dividend2 (m + 1) (by omega)
          (fun j hj hj4 => hdvdhigh j (by omega) hj4)
      rw [h1, seg_succ]
      simp only [zero_add]
  exact ⟨hV0, hremSeg, hdvdhigh, hcarry0⟩


/-- Generalized `DivSpec`: exact quotient/remainder for both values
of `return_remainder`, in `∀ ok` form (totality is false because of
the add-back word-4 panic in the Knuth step). -/
def DivSpecGen (x d : U256) (rr : Bool) : Prop :=
  val256 d ≠ 0 →
  ∀ (q r : U256),
    orca_whirlpool_math.math.u256_math.U256Muldiv.div x d rr = ok (q, r) →
    ∃ rem, val256 x = val256 q * val256 d + rem ∧ rem < val256 d ∧
      (rr = true → val256 r = rem) ∧ (rr = false → val256 r = 0)

set_option maxHeartbeats 6400000 in
theorem div_spec (x d : U256) (rr : Bool) : DivSpecGen x d rr := by
  intro hd q r hres
  have hdpos : 0 < val256 d := Nat.pos_of_ne_zero hd
  unfold orca_whirlpool_math.math.u256_math.U256Muldiv.div at hres
  obtain ⟨dividend, hcopy, hres⟩ := bind_eq_ok hres
  obtain ⟨hdivwords, hdivval⟩ := wp_ok (copy_spec x) hcopy
  obtain ⟨quotient, hnew, hres⟩ := bind_eq_ok hres
  obtain ⟨hqval0, hqw0, hqw1, hqw2, hqw3⟩ :=
    wp_ok (new_spec 0#u128 0#u128) hnew
  simp at hqval0 hqw0 hqw1 hqw2 hqw3
  have hqwords : ∀ t, t < 4 → word quotient t = 0 := by
    intro t ht
    have hc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases hc with h|h|h|h <;> simp [h, hqw0, hqw1, hqw2, hqw3]
  obtain ⟨ndvd, hndvdop, hres⟩ := bind_eq_ok hres
  obtain ⟨hm_eq, hm_le, hm0, hmhigh, hmtop⟩ :=
    wp_ok (num_words_spec dividend) hndvdop
  obtain ⟨ndiv, hndivop, hres⟩ := bind_eq_ok hres
  obtain ⟨hn_eq, hn_le, hn0, hnhigh, hntop⟩ :=
    wp_ok (num_words_spec d) hndivop
  obtain ⟨⟨⟩, hmassert, hres⟩ := bind_eq_ok hres
  have hndivne : ndiv ≠ 0#usize := by
    intro hc
    rw [hc] at hmassert
    simp [massert] at hmassert
  have hn_pos : 0 < ndiv.val := by
    by_contra hc
    push_neg at hc
    have h0 : ndiv.val = 0 := by omega
    exact hndivne (UScalar.eq_of_val_eq (by simp [h0]))
  have hvalx_lt : val256 x < 2^(64 * ndvd.val) := by
    have h1 : val256 dividend = seg dividend 0 ndvd.val :=
      val_eq_seg_of_high_zero dividend ndvd.val hm_le hmhigh
    have h2 := seg_lt_pow dividend 0 ndvd.val
    simp only [zero_add] at h2
    omega
  have hvald_ge : 2^(64 * (ndiv.val - 1)) ≤ val256 d := by
    have h1 := val_ge_word d (ndiv.val - 1) (by omega)
    have h2 : word d (ndiv.val - 1) ≥ 1 :=
      Nat.pos_of_ne_zero (hntop hn_pos)
    have h3 : 2^(64 * (ndiv.val - 1)) ≤
        word d (ndiv.val - 1) * 2^(64 * (ndiv.val - 1)) := by
      conv_lhs => rw [← one_mul (2^(64 * (ndiv.val - 1)))]
      exact Nat.mul_le_mul_right _ h2
    omega
  by_cases h1 : ndvd = 0#usize
  · -- dividend = 0
    rw [if_pos h1] at hres
    have hreseq := Result.ok_injective hres
    simp only [Prod.mk.injEq] at hreseq
    obtain ⟨rfl, rfl⟩ := hreseq
    have hmval0 : ndvd.val = 0 := by
      have h := congrArg UScalar.val h1
      simpa using h
    have hvalx0 : val256 x = 0 := by
      have h := (hm0).mp hmval0
      omega
    exact ⟨0, by simp [hvalx0, hqval0], hdpos,
      fun _ => hqval0, fun _ => hqval0⟩
  rw [if_neg h1] at hres
  have hm_pos : 0 < ndvd.val := by
    by_contra hc
    push_neg at hc
    have h0 : ndvd.val = 0 := by omega
    exact h1 (UScalar.eq_of_val_eq (by simp [h0]))
  by_cases h2 : ndvd < ndiv
  · -- dividend < divisor
    rw [if_pos h2] at hres
    have h2v : ndvd.val < ndiv.val := h2
    have hvalx_lt_d : val256 x < val256 d := by
      have h3 : (2:Nat)^(64 * ndvd.val) ≤ 2^(64 * (ndiv.val - 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    by_cases hrr : rr = true
    · rw [if_pos hrr] at hres
      have hreseq := Result.ok_injective hres
      simp only [Prod.mk.injEq] at hreseq
      obtain ⟨rfl, rfl⟩ := hreseq
      exact ⟨val256 x, by simp [hqval0], hvalx_lt_d,
        fun _ => hdivval, fun hf => by rw [hrr] at hf; simp at hf⟩
    · have hrrf : rr = false := by
        cases rr with
        | false => rfl
        | true => exact absurd rfl hrr
      rw [if_neg hrr] at hres
      have hreseq := Result.ok_injective hres
      simp only [Prod.mk.injEq] at hreseq
      obtain ⟨rfl, rfl⟩ := hreseq
      exact ⟨val256 x, by simp [hqval0], hvalx_lt_d,
        fun ht => by rw [hrrf] at ht; simp at ht, fun _ => hqval0⟩
  rw [if_neg h2] at hres
  have hnm : ndiv.val ≤ ndvd.val := by
    by_contra hc
    push_neg at hc
    exact h2 hc
  by_cases h3 : ndvd < 3#usize
  · -- both fit in u128
    rw [if_pos h3] at hres
    have h3v : ndvd.val < 3 := h3
    have hvalx128 : val256 x < 2^128 := by
      have h4 : (2:Nat)^(64 * ndvd.val) ≤ 2^128 :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hvald128 : val256 d < 2^128 := by
      have h4 : val256 d < 2^(64 * ndiv.val) := by
        have h5 : val256 d = seg d 0 ndiv.val :=
          val_eq_seg_of_high_zero d ndiv.val hn_le hnhigh
        have h6 := seg_lt_pow d 0 ndiv.val
        simp only [zero_add] at h6
        omega
      have h7 : (2:Nat)^(64 * ndiv.val) ≤ 2^128 :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨r1, htry1, hres⟩ := bind_eq_ok hres
    obtain ⟨dividend1, hunwrap1, hres⟩ := bind_eq_ok hres
    have hdiv1val : dividend1.val = val256 x := by
      rcases wp_ok (try_into_u128_spec dividend) htry1 with
        ⟨-, v, hv_eq, hv_val⟩ | ⟨hge, -⟩
      · rw [hv_eq] at hunwrap1
        unfold core.result.Result.unwrap at hunwrap1
        have hvv : dividend1 = v := (Result.ok_injective hunwrap1).symm
        rw [hvv, hv_val, hdivval]
      · omega
    obtain ⟨r2, htry2, hres⟩ := bind_eq_ok hres
    obtain ⟨divisor1, hunwrap2, hres⟩ := bind_eq_ok hres
    have hdivisor1val : divisor1.val = val256 d := by
      rcases wp_ok (try_into_u128_spec d) htry2 with
        ⟨-, v, hv_eq, hv_val⟩ | ⟨hge, -⟩
      · rw [hv_eq] at hunwrap2
        unfold core.result.Result.unwrap at hunwrap2
        have hvv : divisor1 = v := (Result.ok_injective hunwrap2).symm
        rw [hvv, hv_val]
      · omega
    obtain ⟨quotient1, hqop, hres⟩ := bind_eq_ok hres
    have hq1val : quotient1.val = val256 x / val256 d := by
      rw [div_ok_val hqop (by rw [hdivisor1val]; exact hd),
        hdiv1val, hdivisor1val]
    by_cases hrr : rr = true
    · rw [if_pos hrr] at hres
      obtain ⟨remainder, hremop, hres⟩ := bind_eq_ok hres
      have hremval : remainder.val = val256 x % val256 d := by
        rw [rem_ok_val hremop (by rw [hdivisor1val]; exact hd),
          hdiv1val, hdivisor1val]
      obtain ⟨um, humop, hres⟩ := bind_eq_ok hres
      obtain ⟨humval, -⟩ := wp_ok (new_spec 0#u128 quotient1) humop
      simp at humval
      obtain ⟨um1, hum1op, hres⟩ := bind_eq_ok hres
      obtain ⟨hum1val, -⟩ := wp_ok (new_spec 0#u128 remainder) hum1op
      simp at hum1val
      have hreseq := Result.ok_injective hres
      simp only [Prod.mk.injEq] at hreseq
      obtain ⟨rfl, rfl⟩ := hreseq
      refine ⟨remainder.val, ?_, ?_, fun _ => hum1val,
        fun hf => by rw [hrr] at hf; simp at hf⟩
      · rw [humval, hq1val, hremval]
        have h := Nat.div_add_mod (val256 x) (val256 d)
        rw [mul_comm (val256 d) (val256 x / val256 d)] at h
        omega
      · rw [hremval]; exact Nat.mod_lt _ hdpos
    · have hrrf : rr = false := by
        cases rr with
        | false => rfl
        | true => exact absurd rfl hrr
      rw [if_neg hrr] at hres
      obtain ⟨um, humop, hres⟩ := bind_eq_ok hres
      obtain ⟨humval, -⟩ := wp_ok (new_spec 0#u128 quotient1) humop
      simp at humval
      have hreseq := Result.ok_injective hres
      simp only [Prod.mk.injEq] at hreseq
      obtain ⟨rfl, rfl⟩ := hreseq
      refine ⟨val256 x % val256 d, ?_, Nat.mod_lt _ hdpos,
        fun ht => by rw [hrrf] at ht; simp at ht, fun _ => hqval0⟩
      rw [humval, hq1val]
      have h := Nat.div_add_mod (val256 x) (val256 d)
      rw [mul_comm (val256 d) (val256 x / val256 d)] at h
      omega
  rw [if_neg h3] at hres
  have hm3 : 3 ≤ ndvd.val := by
    by_contra hc
    push_neg at hc
    exact h3 hc
  by_cases h4 : ndiv = 1#usize
  · -- divisor is one word: div_loop0
    rw [if_pos h4] at hres
    have hn1 : ndiv.val = 1 := by
      have h := congrArg UScalar.val h4
      simpa using h
    obtain ⟨iter, hiter, hres⟩ := bind_eq_ok hres
    have hitereq : iter = { iter := { start := 0#usize, «end» := ndvd } } :=
      Result.ok_injective (show ok iter =
        ok { iter := { start := 0#usize, «end» := ndvd } } from hiter.symm)
    subst hitereq
    obtain ⟨⟨quotient1, k⟩, hloop0, hres⟩ := bind_eq_ok hres
    change (if rr = true then do
        let um ← orca_whirlpool_math.math.u256_math.U256Muldiv.new 0#u128 k
        ok (quotient1, um)
      else ok (quotient1, quotient)) = ok (q, r) at hres
    have hwordd0 : 0 < word d 0 := by
      have h := hntop hn_pos
      rw [hn1] at h
      norm_num at h
      exact Nat.pos_of_ne_zero h
    obtain ⟨hEq0, hklt, -⟩ := wp_ok
      (div_loop0_spec dividend d quotient ndvd hm_le hwordd0
        hqwords hmhigh { iter := { start := 0#usize, «end» := ndvd } }
        ⟨rfl, rfl⟩) hloop0
    dsimp only at hEq0 hklt
    have hvald_eq : val256 d = word d 0 := by
      have h5 : val256 d = seg d 0 ndiv.val :=
        val_eq_seg_of_high_zero d ndiv.val hn_le hnhigh
      rw [hn1] at h5
      rw [h5]
      simp [seg, Finset.sum_range_succ]
    by_cases hrr : rr = true
    · rw [if_pos hrr] at hres
      obtain ⟨um, humop, hres⟩ := bind_eq_ok hres
      obtain ⟨humval, -⟩ := wp_ok (new_spec 0#u128 k) humop
      simp at humval
      have hreseq := Result.ok_injective hres
      simp only [Prod.mk.injEq] at hreseq
      obtain ⟨rfl, rfl⟩ := hreseq
      refine ⟨k.val, ?_, ?_, fun _ => humval,
        fun hf => by rw [hrr] at hf; simp at hf⟩
      · rw [hvald_eq]; omega
      · rw [hvald_eq]; exact hklt
    · have hrrf : rr = false := by
        cases rr with
        | false => rfl
        | true => exact absurd rfl hrr
      rw [if_neg hrr] at hres
      have hreseq := Result.ok_injective hres
      simp only [Prod.mk.injEq] at hreseq
      obtain ⟨rfl, rfl⟩ := hreseq
      refine ⟨k.val, ?_, ?_,
        fun ht => by rw [hrrf] at ht; simp at ht, fun _ => hqval0⟩
      · rw [hvald_eq]; omega
      · rw [hvald_eq]; exact hklt
  rw [if_neg h4] at hres
  -- Knuth branch: 2 ≤ ndiv ≤ ndvd, 3 ≤ ndvd ≤ 4
  have hn2 : 2 ≤ ndiv.val := by
    by_contra hc
    push_neg at hc
    have h1v : ndiv.val = 1 := by omega
    exact h4 (UScalar.eq_of_val_eq (by simp [h1v]))
  obtain ⟨i, hiop, hres⟩ := bind_eq_ok hres
  obtain ⟨-, hival⟩ := sub_ok_val hiop
  simp only [show (1#usize).val = 1 from rfl] at hival
  obtain ⟨i1, hi1op, hres⟩ := bind_eq_ok hres
  obtain ⟨-, hi1val⟩ := get_word_ok d i i1 hi1op
  rw [hival] at hi1val
  obtain ⟨s, hsop, hres⟩ := bind_eq_ok hres
  have hs_eq : s = core.num.U64.leading_zeros i1 :=
    Result.ok_injective (show ok s =
      ok (core.num.U64.leading_zeros i1) from hsop.symm)
  obtain ⟨i2, hi2op, hres⟩ := bind_eq_ok hres
  obtain ⟨-, hi2val⟩ := sub_ok_val hi2op
  simp only [show (1#usize).val = 1 from rfl] at hi2val
  obtain ⟨i3, hi3op, hres⟩ := bind_eq_ok hres
  obtain ⟨-, hi3val⟩ := get_word_ok dividend i2 i3 hi3op
  rw [hi2val] at hi3val
  obtain ⟨b, hbop, hres⟩ := bind_eq_ok hres
  have hb_eq : b = core.num.U64.leading_zeros i3 :=
    Result.ok_injective (show ok b =
      ok (core.num.U64.leading_zeros i3) from hbop.symm)
  obtain ⟨⟨dividend1, carry⟩, hpair, hres⟩ := bind_eq_ok hres
  have htopd_ne : word d (ndiv.val - 1) ≠ 0 := hntop hn_pos
  have htopm_ne : word dividend (ndvd.val - 1) ≠ 0 := hmtop hm_pos
  obtain ⟨hs63, hs_lo, hs_hi⟩ := leading_zeros_spec i1 (by
    rw [hi1val]; exact htopd_ne)
  rw [← hs_eq] at hs63 hs_lo hs_hi
  rw [hi1val] at hs_lo hs_hi
  obtain ⟨hb63, hb_lo, hb_hi⟩ := leading_zeros_spec i3 (by
    rw [hi3val]; exact htopm_ne)
  rw [← hb_eq] at hb63 hb_lo hb_hi
  rw [hi3val] at hb_lo hb_hi
  -- analyze the carry branch
  have hpair_facts : dividend1 = dividend ∧
      ((carry.val = 0 ∧ (ndvd.val < 4 ∨ s.val ≤ b.val)) ∨
        (ndvd.val = 4 ∧ b.val < s.val ∧
          carry.val = word dividend 3 / 2^(64 - s.val))) := by
    by_cases hm4c : ndvd = orca_whirlpool_math.math.u256_math.NUM_WORDS
    · have hm4v : ndvd.val = 4 := by
        have h := congrArg UScalar.val hm4c
        simpa [orca_whirlpool_math.math.u256_math.NUM_WORDS] using h
      rw [if_pos hm4c] at hpair
      by_cases hbs : b < s
      · rw [if_pos hbs] at hpair
        obtain ⟨i4, hi4op, hpair⟩ := bind_eq_ok hpair
        obtain ⟨i5, hi5op, hpair⟩ := bind_eq_ok hpair
        obtain ⟨carry1, hcarryop, hpair⟩ := bind_eq_ok hpair
        have hreseq := Result.ok_injective hpair
        simp only [Prod.mk.injEq] at hreseq
        obtain ⟨rfl, rfl⟩ := hreseq
        have hi4val : i4.val = word dividend 3 := by
          unfold Array.index_usize at hi4op
          simp [hi2val, hm4v, items_length] at hi4op
          rw [← hi4op]
          simp [word, items_length]
        obtain ⟨-, hi5val⟩ := sub_ok_val hi5op
        have hres64 :
            orca_whirlpool_math.math.u256_math.U64_RESOLUTION.val = 64 := by
          simp [orca_whirlpool_math.math.u256_math.U64_RESOLUTION]
        rw [hres64] at hi5val
        obtain ⟨-, hcarryval⟩ := shr_ok_val hcarryop
        rw [hi5val, hi4val] at hcarryval
        exact ⟨rfl, Or.inr ⟨hm4v, hbs, hcarryval⟩⟩
      · rw [if_neg hbs] at hpair
        have hreseq := Result.ok_injective hpair
        simp only [Prod.mk.injEq] at hreseq
        obtain ⟨rfl, rfl⟩ := hreseq
        have hsb : s.val ≤ b.val := by
          by_contra hc
          push_neg at hc
          exact hbs hc
        exact ⟨rfl, Or.inl ⟨rfl, Or.inr hsb⟩⟩
    · rw [if_neg hm4c] at hpair
      have hreseq := Result.ok_injective hpair
      simp only [Prod.mk.injEq] at hreseq
      obtain ⟨rfl, rfl⟩ := hreseq
      have hm4v : ndvd.val < 4 := by
        by_contra hc
        push_neg at hc
        have : ndvd.val = 4 := by omega
        exact hm4c (UScalar.eq_of_val_eq (by
          simp [orca_whirlpool_math.math.u256_math.NUM_WORDS, this]))
      exact ⟨rfl, Or.inl ⟨rfl, Or.inl hm4v⟩⟩
  obtain ⟨hdividend1, hcarry_facts⟩ := hpair_facts
  rw [hdividend1] at hres
  change (do
      let dividend2 ←
        orca_whirlpool_math.math.u256_math.U256Muldiv.shift_left dividend s
      let divisor1 ←
        orca_whirlpool_math.math.u256_math.U256Muldiv.shift_left d s
      let i4 ← ndvd - ndiv
      let i5 ← i4 + 1#usize
      let iter ←
        core.iter.traits.iterator.Iterator.rev.trait_default
          (core.iter.traits.iterator.IteratorRange
            core.iter.range.StepUsize)
          (core.ops.range.Range.Insts.DoubleEndedIterator
            core.iter.range.StepUsize) { start := 0#usize, «end» := i5 }
      let (dividend3, quotient1) ←
        orca_whirlpool_math.math.u256_math.U256Muldiv.div_loop1 iter
          divisor1 dividend2 quotient ndiv carry
      if rr = true then
        do
        let dividend4 ←
          orca_whirlpool_math.math.u256_math.U256Muldiv.shift_right
            dividend3 s
        ok (quotient1, dividend4)
      else ok (quotient1, quotient)) = ok (q, r) at hres
  obtain ⟨dividend2, hshiftL, hres⟩ := bind_eq_ok hres
  have hdividend2val : val256 dividend2 =
      (val256 x * 2^s.val) % 2^256 := by
    have h := wp_ok (shift_left_spec dividend s) hshiftL
    rw [hdivval] at h
    exact h
  obtain ⟨divisor1, hshiftR, hres⟩ := bind_eq_ok hres
  have hdivisor1val : val256 divisor1 =
      (val256 d * 2^s.val) % 2^256 := by
    have h := wp_ok (shift_left_spec d s) hshiftR
    exact h
  obtain ⟨i4, hi4op, hres⟩ := bind_eq_ok hres
  obtain ⟨-, hi4val⟩ := sub_ok_val hi4op
  obtain ⟨i5, hi5op, hres⟩ := bind_eq_ok hres
  have hi5val : i5.val = ndvd.val - ndiv.val + 1 := by
    have hi4le : i4.val ≤ 4 := by omega
    have h := add_ok_val hi5op (by scalar_tac)
    simp only [show (1#usize).val = 1 from rfl] at h
    omega
  obtain ⟨iter, hiter, hres⟩ := bind_eq_ok hres
  have hitereq : iter = { iter := { start := 0#usize, «end» := i5 } } :=
    Result.ok_injective (show ok iter =
      ok { iter := { start := 0#usize, «end» := i5 } } from hiter.symm)
  subst hitereq
  obtain ⟨⟨dividend3, quotient1⟩, hloop1, hres⟩ := bind_eq_ok hres
  change (if rr = true then do
      let dividend4 ←
        orca_whirlpool_math.math.u256_math.U256Muldiv.shift_right dividend3 s
      ok (quotient1, dividend4)
    else ok (quotient1, quotient)) = ok (q, r) at hres
  -- normalized divisor + extended dividend facts
  have hdseg : val256 d = seg d 0 ndiv.val :=
    val_eq_seg_of_high_zero d ndiv.val hn_le hnhigh
  obtain ⟨hDd, hdnorm, -⟩ := shift_divisor_facts d divisor1 ndiv.val s.val
    hn2 hn_le hs63 hdseg hs_lo hs_hi hdivisor1val
  obtain ⟨hV0, hremSeg, hdvdhigh, hcarry0⟩ :=
    shift_dividend_facts x dividend dividend2 carry ndvd.val ndiv.val
      s.val b.val hm3 hm_le hnm hs63 hdivval hmhigh hvalx_lt hb_hi
      hdividend2val hcarry_facts
  obtain ⟨rem, hrem_eq, hrem_lt, hrem_mul⟩ :=
    knuth_finish x d dividend2 divisor1 quotient carry ndiv ndvd.val s.val
      hn2 hnm hm_le hDd hdnorm hqval0 hV0 hvalx_lt hvald_ge hremSeg
      (fun t ht => hqwords t (by omega)) hdvdhigh hcarry0
      { iter := { start := 0#usize, «end» := i5 } } rfl
      hi5val dividend3 quotient1 hloop1
  by_cases hrr : rr = true
  · rw [if_pos hrr] at hres
    obtain ⟨dividend4, hshiftRr, hres⟩ := bind_eq_ok hres
    have hdividend4val : val256 dividend4 = rem := by
      have h := wp_ok (shift_right_spec dividend3 s) hshiftRr
      rw [h, hrem_mul]
      rw [Nat.mul_comm]; exact Nat.mul_div_cancel_left rem (by positivity)
    have hreseq := Result.ok_injective hres
    simp only [Prod.mk.injEq] at hreseq
    obtain ⟨rfl, rfl⟩ := hreseq
    exact ⟨rem, hrem_eq, hrem_lt, fun _ => hdividend4val,
      fun hf => by rw [hrr] at hf; simp at hf⟩
  · have hrrf : rr = false := by
      cases rr with
      | false => rfl
      | true => exact absurd rfl hrr
    rw [if_neg hrr] at hres
    have hreseq := Result.ok_injective hres
    simp only [Prod.mk.injEq] at hreseq
    obtain ⟨rfl, rfl⟩ := hreseq
    exact ⟨rem, hrem_eq, hrem_lt,
      fun ht => by rw [hrrf] at ht; simp at ht, fun _ => hqval0⟩

/-- Original `DivSpec` (return_remainder = true) as a corollary. -/
theorem div_spec_true (x d : U256) : DivSpec x d := by
  intro hd q r hres
  obtain ⟨rem, hEq, hlt, hrem, -⟩ := div_spec x d true hd q r hres
  rw [← hrem rfl] at hEq hlt
  exact ⟨hEq, hlt⟩


-- ===== Stage 11 merge: FloorChar/CeilChar + checked_mul_div keluarga +
-- div_round_up_if_u256 dari CheckedMulDiv.lean (15 Dec 2026) =====
/-- Karakterisasi floor eksak dua sisi: `v = ⌊N / D⌋` (untuk `D > 0`;
    bila `D = 0` proposisi ini salah, jadi `D > 0` ikut terbawa). -/
def FloorChar (v N D : Nat) : Prop := v * D ≤ N ∧ N < (v + 1) * D
/-- Karakterisasi ceil eksak dua sisi: `v = ⌈N / D⌉` (untuk `D > 0`;
    `v = 0` memaksa `N = 0`; bila `D = 0` proposisi ini salah). -/
def CeilChar (v N D : Nat) : Prop := N ≤ v * D ∧ v * D < N + D

theorem floorChar_div (N D : Nat) (hD : 0 < D) : FloorChar (N / D) N D := by
  refine ⟨Nat.div_mul_le_self N D, ?_⟩
  have h : N / D * D + N % D = N := by
    rw [Nat.mul_comm (N / D) D]; exact Nat.div_add_mod N D
  have hm := Nat.mod_lt N hD
  have : (N / D + 1) * D = N / D * D + D := by ring
  omega
theorem ceilChar_div_of_mod_eq_zero (N D : Nat) (hD : 0 < D) (h : N % D = 0) :
    CeilChar (N / D) N D := by
  have h1 : N / D * D + N % D = N := by
    rw [Nat.mul_comm (N / D) D]; exact Nat.div_add_mod N D
  refine ⟨by omega, ?_⟩
  have : N / D * D ≤ N := Nat.div_mul_le_self N D
  omega
theorem ceilChar_div_succ (N D : Nat) (hD : 0 < D) (h : 0 < N % D) :
    CeilChar (N / D + 1) N D := by
  have h1 : N / D * D + N % D = N := by
    rw [Nat.mul_comm (N / D) D]; exact Nat.div_add_mod N D
  have hm := Nat.mod_lt N hD
  have he : (N / D + 1) * D = N / D * D + D := by ring
  refine ⟨by omega, by omega⟩

theorem checked_mul_div_round_up_if_spec (n0 n1 d : U128) (round_up : Bool) :
    orca_whirlpool_math.math.bit_math.checked_mul_div_round_up_if n0 n1 d round_up
    ⦃ r =>
      (d.val = 0 ∧ r = core.result.Result.Err
        orca_whirlpool_math.errors.ErrorCode.DivideByZero) ∨
      (d.val ≠ 0 ∧ 2^128 ≤ n0.val * n1.val ∧ r = core.result.Result.Err
        orca_whirlpool_math.errors.ErrorCode.MulDivOverflow) ∨
      (d.val ≠ 0 ∧ n0.val * n1.val < 2^128 ∧ ∃ v : U128,
        r = core.result.Result.Ok v ∧
        (round_up = true → CeilChar v.val (n0.val * n1.val) d.val) ∧
        (round_up = false → FloorChar v.val (n0.val * n1.val) d.val)) ⦄ := by
  unfold orca_whirlpool_math.math.bit_math.checked_mul_div_round_up_if
  by_cases hdval : d.val = 0
  · have hd : d = 0#u128 := by
      apply UScalar.eq_of_val_eq; simp [hdval]
    simp only [hd, ↓reduceIte, WP.spec_ok]
    refine Or.inl ⟨?_, ?_⟩
    · rfl
    · trivial
  · have hd : ¬ d = 0#u128 := by
      intro h; apply hdval; rw [h]; rfl
    simp only [hd, ↓reduceIte]
    step*
    cases o with
    | none =>
      simp only [core.option.Option.ok_or_none]
      step*
    | some val0 =>
      obtain ⟨hmax, hval0, -⟩ := o_post
      simp only [core.option.Option.ok_or_some]
      dsimp only [core.result.Result.Insts.CoreOpsTry.branch]
      have hdpos : 0 < d.val := Nat.pos_of_ne_zero hdval
      have hprodlt : n0.val * n1.val < 2^128 := by
        have h := hmax
        simp only [U128.max, U128.numBits, UScalarTy.numBits] at h
        omega
      step*
      · -- n + 1 tidak overflow: sisa > 0 memaksa n * d < val0 ≤ 2^128 - 1
        have hi : i > 0#u128 := by assumption
        have hi0 : 0 < i.val := hi
        have hdm : val0.val = n.val * d.val + i.val := by
          have h : val0.val / d.val * d.val + val0.val % d.val = val0.val := by
            rw [Nat.mul_comm (val0.val / d.val) d.val]
            exact Nat.div_add_mod val0.val d.val
          rw [← n_post, ← i_post] at h; omega
        have hnd : n.val ≤ n.val * d.val := Nat.le_mul_of_pos_right _ hdpos
        have hvlt : val0.val < 2^128 := by rw [hval0]; exact hprodlt
        have hmaxval : U128.max = 2^128 - 1 := by
          simp [U128.max, U128.numBits]
        rw [hmaxval, show ((1#u128) : U128).val = 1 from rfl]
        omega
      · -- round_up, sisa > 0: ceil = n + 1
        have hi : i > 0#u128 := by assumption
        have hi0 : 0 < i.val := hi
        refine Or.inr (Or.inr ⟨hdval, hprodlt, n2, rfl, ?_, ?_⟩)
        · rw [n2_post, n_post, hval0]
          exact ceilChar_div_succ _ _ hdpos (by rw [← hval0, ← i_post]; exact hi0)
        · intro h; simp at h
      · -- round_up, sisa = 0: ceil = n
        have hi : ¬ i > 0#u128 := by assumption
        have hi0 : i.val = 0 := by
          by_contra h; exact hi (Nat.pos_of_ne_zero h)
        refine Or.inr (Or.inr ⟨hdval, hprodlt, n, rfl, ?_, ?_⟩)
        · rw [n_post, hval0]
          exact ceilChar_div_of_mod_eq_zero _ _ hdpos (by rw [← hval0, ← i_post]; exact hi0)
        · intro h; simp at h
      · -- tidak round_up: floor = n
        refine Or.inr (Or.inr ⟨hdval, hprodlt, n, rfl, ?_, ?_⟩)
        · intro h; cases h
        · intro _
          rw [n_post, hval0]
          exact floorChar_div _ _ hdpos

/-- `checked_mul_div` = floor eksak, atau Err persis pada d = 0 /
    produk overflow u128. Tanpa asumsi. -/
theorem checked_mul_div_spec (n0 n1 d : U128) :
    orca_whirlpool_math.math.bit_math.checked_mul_div n0 n1 d
    ⦃ r =>
      (d.val = 0 ∧ r = core.result.Result.Err
        orca_whirlpool_math.errors.ErrorCode.DivideByZero) ∨
      (d.val ≠ 0 ∧ 2^128 ≤ n0.val * n1.val ∧ r = core.result.Result.Err
        orca_whirlpool_math.errors.ErrorCode.MulDivOverflow) ∨
      (d.val ≠ 0 ∧ n0.val * n1.val < 2^128 ∧ ∃ v : U128,
        r = core.result.Result.Ok v ∧
        FloorChar v.val (n0.val * n1.val) d.val) ⦄ := by
  unfold orca_whirlpool_math.math.bit_math.checked_mul_div
  apply WP.spec_mono (checked_mul_div_round_up_if_spec n0 n1 d false)
  rintro r (h | h | ⟨hd, hlt, v, hv, -, hfloor⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨hd, hlt, v, hv, hfloor rfl⟩)

/-- `checked_mul_div_round_up` = ceil eksak, atau Err persis pada d = 0 /
    produk overflow u128. Tanpa asumsi. -/
theorem checked_mul_div_round_up_spec (n0 n1 d : U128) :
    orca_whirlpool_math.math.bit_math.checked_mul_div_round_up n0 n1 d
    ⦃ r =>
      (d.val = 0 ∧ r = core.result.Result.Err
        orca_whirlpool_math.errors.ErrorCode.DivideByZero) ∨
      (d.val ≠ 0 ∧ 2^128 ≤ n0.val * n1.val ∧ r = core.result.Result.Err
        orca_whirlpool_math.errors.ErrorCode.MulDivOverflow) ∨
      (d.val ≠ 0 ∧ n0.val * n1.val < 2^128 ∧ ∃ v : U128,
        r = core.result.Result.Ok v ∧
        CeilChar v.val (n0.val * n1.val) d.val) ⦄ := by
  unfold orca_whirlpool_math.math.bit_math.checked_mul_div_round_up
  apply WP.spec_mono (checked_mul_div_round_up_if_spec n0 n1 d true)
  rintro r (h | h | ⟨hd, hlt, v, hv, hceil, -⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨hd, hlt, v, hv, hceil rfl⟩)

-- (DivSpecGen: pakai definisi Stage 10 di atas, identik; asumsi CheckedMulDiv
-- didischarge div_spec pada wrapper div_round_up_if_u256_spec di bawah.)
/-- `div_round_up_if_u256` eksak dua sisi, kondisional pada `DivSpecGen`
    (asumsi di atas) dan pada hasil ok (d = 0 membuat div fail, bukan Err).
    Ok v: v = ceil/floor(val256 n / val256 d) persis. Err: hanya
    NumberDownCastError, dan persis bila nilai eksak ≥ 2^128
    (floor: 2^128 * d ≤ n; ceil: (2^128 - 1) * d < n). -/
theorem div_round_up_if_u256_spec_cond (n d : U256) (round_up : Bool)
    (hdiv : DivSpecGen n d round_up) (hd : val256 d ≠ 0)
    (r : core.result.Result U128 orca_whirlpool_math.errors.ErrorCode)
    (h : orca_whirlpool_math.math.bit_math.div_round_up_if_u256 n d round_up
      = ok r) :
    (∃ v : U128, r = core.result.Result.Ok v ∧
      (round_up = true → CeilChar v.val (val256 n) (val256 d)) ∧
      (round_up = false → FloorChar v.val (val256 n) (val256 d))) ∨
    (r = core.result.Result.Err
        orca_whirlpool_math.errors.ErrorCode.NumberDownCastError ∧
      ((round_up = false ∧ 2^128 * val256 d ≤ val256 n) ∨
       (round_up = true ∧ (2^128 - 1) * val256 d < val256 n))) := by
  have hdpos : 0 < val256 d := Nat.pos_of_ne_zero hd
  unfold orca_whirlpool_math.math.bit_math.div_round_up_if_u256 at h
  obtain ⟨⟨q, remU⟩, hdiv_eq, hrest⟩ := bind_eq_ok h
  obtain ⟨rem, hN, hrem_lt, hrem_true, -⟩ := hdiv hd q remU hdiv_eq
  obtain ⟨result, hresult_eq, htry_eq⟩ := bind_eq_ok hrest
  -- nilai eksak result: ceil/floor dua sisi terhadap val256 n / val256 d
  have hchar : (round_up = true → CeilChar (val256 result) (val256 n) (val256 d)) ∧
      (round_up = false → FloorChar (val256 result) (val256 n) (val256 d)) := by
    cases hru : round_up with
    | false =>
      simp [hru] at hresult_eq
      subst hresult_eq
      refine ⟨fun h => by simp [hru] at h, fun _ => ?_⟩
      have he : (val256 q + 1) * val256 d = val256 q * val256 d + val256 d := by ring
      exact ⟨by omega, by omega⟩
    | true =>
      simp only [hru, ↓reduceIte] at hresult_eq
      obtain ⟨b, hiszero, hif⟩ := bind_eq_ok hresult_eq
      have hzero := wp_ok (is_zero_spec remU) hiszero
      have hremU : val256 remU = rem := hrem_true hru
      refine ⟨fun _ => ?_, fun h => by simp [hru] at h⟩
      cases hb : b with
      | true =>
        simp [hb] at hif
        subst hif
        have hrem0 : rem = 0 := by
          have : val256 remU = 0 := hzero.mp hb
          omega
        show CeilChar (val256 q) (val256 n) (val256 d)
        exact ⟨by omega, by omega⟩
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hif
        obtain ⟨um, hnew, hadd⟩ := bind_eq_ok hif
        have hum : val256 um = 1 := by
          have h1 := (wp_ok (new_spec 0#u128 1#u128) hnew).1
          simp at h1; exact h1
        have hrempos : 0 < rem := by
          by_contra hc
          have hrem0 : rem = 0 := by omega
          have hbtrue : b = true := hzero.mpr (by omega)
          rw [hb] at hbtrue; simp at hbtrue
        have hresult : val256 result = val256 q + 1 := by
          have h1 := wp_ok (add_spec q um) hadd
          rw [hum] at h1
          have hqD : val256 q ≤ val256 q * val256 d :=
            Nat.le_mul_of_pos_right _ hdpos
          have hlt : val256 q + 1 < 2^256 := by
            have := val256_lt n
            omega
          rw [h1, Nat.mod_eq_of_lt hlt]
        rw [hresult]
        have he : (val256 q + 1) * val256 d = val256 q * val256 d + val256 d := by ring
        exact ⟨by omega, by omega⟩
  obtain htry := wp_ok (try_into_u128_spec result) htry_eq
  rcases htry with ⟨-, v, hv, hvval⟩ | ⟨hge, hv⟩
  · refine Or.inl ⟨v, hv, fun h => ?_, fun h => ?_⟩
    · rw [hvval]; exact hchar.1 h
    · rw [hvval]; exact hchar.2 h
  · refine Or.inr ⟨hv, ?_⟩
    cases hru : round_up with
    | false =>
      refine Or.inl ⟨rfl, ?_⟩
      obtain ⟨hfloor1, hfloor2⟩ := hchar.2 hru
      have hmul : 2^128 * val256 d ≤ val256 result * val256 d :=
        Nat.mul_le_mul hge (le_refl _)
      omega
    | true =>
      refine Or.inr ⟨rfl, ?_⟩
      obtain ⟨hceil1, hceil2⟩ := hchar.1 hru
      have hmul : 2^128 * val256 d ≤ val256 result * val256 d :=
        Nat.mul_le_mul hge (le_refl _)
      have hsub : (2^128 - 1) * val256 d + val256 d = 2^128 * val256 d := by
        have h1 : ((2^128 - 1) + 1) * val256 d = 2^128 * val256 d := by
          norm_num
        rw [Nat.add_mul, one_mul] at h1
        exact h1
      omega


/-- `div_round_up_if_u256` eksak dua sisi TANPA asumsi div: `DivSpecGen`
    didischarge oleh `div_spec` Stage 10. Kondisional hanya pada hasil ok
    dan `val256 d ≠ 0` (d = 0 membuat div fail, bukan Err). -/
theorem div_round_up_if_u256_spec (n d : U256) (round_up : Bool)
    (hd : val256 d ≠ 0)
    (r : core.result.Result U128 orca_whirlpool_math.errors.ErrorCode)
    (h : orca_whirlpool_math.math.bit_math.div_round_up_if_u256 n d round_up
      = ok r) :
    (∃ v : U128, r = core.result.Result.Ok v ∧
      (round_up = true → CeilChar v.val (val256 n) (val256 d)) ∧
      (round_up = false → FloorChar v.val (val256 n) (val256 d))) ∨
    (r = core.result.Result.Err
        orca_whirlpool_math.errors.ErrorCode.NumberDownCastError ∧
      ((round_up = false ∧ 2^128 * val256 d ≤ val256 n) ∨
       (round_up = true ∧ (2^128 - 1) * val256 d < val256 n))) :=
  div_round_up_if_u256_spec_cond n d round_up (div_spec n d round_up) hd r h

-- ===== Stage 11 chunk: order, sub, lte, delta_b, delta_a, dispatcher =====
@[step]
theorem increasing_price_order_spec (p0 p1 : U128) :
    orca_whirlpool_math.math.token_math.increasing_price_order p0 p1
    ⦃ p => p.1.val = min p0.val p1.val ∧ p.2.val = max p0.val p1.val ⦄ := by
  unfold orca_whirlpool_math.math.token_math.increasing_price_order
  by_cases h : p0 > p1
  · simp only [h, ↓reduceIte, WP.spec_ok]
    have hv : p1.val < p0.val := h
    simp [min_eq_right (le_of_lt hv), max_eq_left (le_of_lt hv)]
  · simp only [h, ↓reduceIte, WP.spec_ok]
    have hv : p0.val ≤ p1.val := by
      by_contra hc
      exact h (Nat.lt_of_not_ge hc)
    simp [min_eq_left hv, max_eq_right hv]

@[step]
theorem sub_spec (x y : U256) :
    orca_whirlpool_math.math.u256_math.U256Muldiv.sub x y
    ⦃ z => ∃ b : Nat, b ≤ 1 ∧ val256 z + val256 y = val256 x + b * 2^256 ⦄ := by
  unfold orca_whirlpool_math.math.u256_math.U256Muldiv.sub
    orca_whirlpool_math.math.u256_math.U256Muldiv.sub_loop
  apply WP.spec_bind (new_spec 0#u128 0#u128)
  intro result hr
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Usize × U256 × U64 => 4 - p.1.start.val)
    (fun p : core.ops.range.Range Usize × U256 × U64 =>
      p.1.start.val ≤ 4 ∧ p.1.«end».val = 4 ∧ p.2.2.val ≤ 1 ∧
      (∀ i, p.1.start.val ≤ i → i < 4 → word p.2.1 i = 0) ∧
      val256 p.2.1 +
          (∑ i ∈ Finset.range p.1.start.val, word y i * 2^(64*i)) =
        (∑ i ∈ Finset.range p.1.start.val, word x i * 2^(64*i)) +
          p.2.2.val * 2^(64 * p.1.start.val))
  · rintro ⟨r, result, carry⟩ ⟨hle, hend, hcarry, hzero, heq⟩
    dsimp only at hle hend hcarry hzero heq
    unfold orca_whirlpool_math.math.u256_math.U256Muldiv.sub_loop.body
    apply WP.spec_bind (range_next_spec r)
    rintro ⟨o, iter1⟩ ⟨o_post, hend'⟩
    by_cases hlt : r.start.val < r.«end».val
    · simp [hlt] at o_post
      obtain ⟨ho, hstart'⟩ := o_post
      subst ho
      show (do
        let xw ← orca_whirlpool_math.math.u256_math.U256Muldiv.get_word x r.start
        let yw ← orca_whirlpool_math.math.u256_math.U256Muldiv.get_word y r.start
        let (t0, overflowing0) ← lift (core.num.U64.overflowing_sub xw yw)
        let (t1, overflowing1) ← lift (core.num.U64.overflowing_sub t0 carry)
        let result1 ← orca_whirlpool_math.math.u256_math.U256Muldiv.update_word result r.start t1
        if overflowing0 then ok (ControlFlow.cont (iter1, result1, 1#u64))
        else if overflowing1 then ok (ControlFlow.cont (iter1, result1, 1#u64))
        else ok (ControlFlow.cont (iter1, result1, 0#u64))) ⦃ _ ⦄
      step*
      · rename_i hof0
        have hsize : U64.size = 2^64 := by simp [U64.size, U64.numBits]
        have hwx : word x r.start.val < 2^64 := word_lt x _
        have hwy : word y r.start.val < 2^64 := word_lt y _
        have hzeroi : word result r.start.val = 0 :=
          hzero _ (le_refl _) (by omega)
        have hkey : t1.val + word y r.start.val + carry.val =
            word x r.start.val + 2^64 := by
          by_cases hc0 : xw.val < yw.val
          · rw [if_pos hc0] at t0_post
            by_cases hc1 : t0.val < carry.val
            · rw [if_pos hc1] at t1_post
              omega
            · rw [if_neg hc1] at t1_post
              omega
          · rw [if_neg hc0] at t0_post
            simp [t0_post.2] at hof0
        refine ⟨by omega, by rw [hend']; exact hend, by norm_num, ?_, ?_, by omega⟩
        · intro j hj hj4
          have hji : j ≠ r.start.val := by omega
          rw [result1_post j hj4 hji]
          exact hzero j (by omega) hj4
        · rw [hstart', Finset.sum_range_succ, Finset.sum_range_succ]
          have hpow : (2:Nat)^(64 * (r.start.val + 1)) =
              2^64 * 2^(64 * r.start.val) := by
            rw [show 64 * (r.start.val + 1) = 64 + 64 * r.start.val by ring,
              pow_add]
          rw [hpow]
          simp only [show ((1#u64) : U64).val = 1 from rfl, one_mul]
          rw [hzeroi] at result1_post2
          simp only [zero_mul, add_zero] at result1_post2
          linear_combination heq + result1_post2 +
            (2^(64 * r.start.val)) * hkey
      · rename_i hof0 hof1
        have hsize : U64.size = 2^64 := by simp [U64.size, U64.numBits]
        have hwx : word x r.start.val < 2^64 := word_lt x _
        have hwy : word y r.start.val < 2^64 := word_lt y _
        have hzeroi : word result r.start.val = 0 :=
          hzero _ (le_refl _) (by omega)
        have hkey : t1.val + word y r.start.val + carry.val =
            word x r.start.val + 2^64 := by
          by_cases hc0 : xw.val < yw.val
          · rw [if_pos hc0] at t0_post
            exact absurd t0_post.2 hof0
          · rw [if_neg hc0] at t0_post
            by_cases hc1 : t0.val < carry.val
            · rw [if_pos hc1] at t1_post
              omega
            · rw [if_neg hc1] at t1_post
              simp [t1_post.2] at hof1
        refine ⟨by omega, by rw [hend']; exact hend, by norm_num, ?_, ?_, by omega⟩
        · intro j hj hj4
          have hji : j ≠ r.start.val := by omega
          rw [result1_post j hj4 hji]
          exact hzero j (by omega) hj4
        · rw [hstart', Finset.sum_range_succ, Finset.sum_range_succ]
          have hpow : (2:Nat)^(64 * (r.start.val + 1)) =
              2^64 * 2^(64 * r.start.val) := by
            rw [show 64 * (r.start.val + 1) = 64 + 64 * r.start.val by ring,
              pow_add]
          rw [hpow]
          simp only [show ((1#u64) : U64).val = 1 from rfl, one_mul]
          rw [hzeroi] at result1_post2
          simp only [zero_mul, add_zero] at result1_post2
          linear_combination heq + result1_post2 +
            (2^(64 * r.start.val)) * hkey
      · rename_i hof0 hof1
        have hsize : U64.size = 2^64 := by simp [U64.size, U64.numBits]
        have hwx : word x r.start.val < 2^64 := word_lt x _
        have hwy : word y r.start.val < 2^64 := word_lt y _
        have hzeroi : word result r.start.val = 0 :=
          hzero _ (le_refl _) (by omega)
        have hkey : t1.val + word y r.start.val + carry.val =
            word x r.start.val := by
          by_cases hc0 : xw.val < yw.val
          · rw [if_pos hc0] at t0_post
            exact absurd t0_post.2 hof0
          · rw [if_neg hc0] at t0_post
            by_cases hc1 : t0.val < carry.val
            · rw [if_pos hc1] at t1_post
              exact absurd t1_post.2 hof1
            · rw [if_neg hc1] at t1_post
              omega
        refine ⟨by omega, by rw [hend']; exact hend, by norm_num, ?_, ?_, by omega⟩
        · intro j hj hj4
          have hji : j ≠ r.start.val := by omega
          rw [result1_post j hj4 hji]
          exact hzero j (by omega) hj4
        · rw [hstart', Finset.sum_range_succ, Finset.sum_range_succ]
          have hpow : (2:Nat)^(64 * (r.start.val + 1)) =
              2^64 * 2^(64 * r.start.val) := by
            rw [show 64 * (r.start.val + 1) = 64 + 64 * r.start.val by ring,
              pow_add]
          rw [hpow]
          simp only [show ((0#u64) : U64).val = 0 from rfl, zero_mul, add_zero]
          rw [hzeroi] at result1_post2
          simp only [zero_mul, add_zero] at result1_post2
          linear_combination heq + result1_post2 +
            (2^(64 * r.start.val)) * hkey
    · simp [hlt] at o_post
      obtain ⟨ho, hstart'⟩ := o_post
      subst ho
      show ok (ControlFlow.done result) ⦃ _ ⦄
      simp only [WP.spec_ok]
      have hstart : r.start.val = 4 := by omega
      rw [hstart] at heq
      have hsumy : (∑ i ∈ Finset.range 4, word y i * 2^(64*i)) = val256 y := by
        rw [val256_eq_seg]; simp [seg]
      have hsumx : (∑ i ∈ Finset.range 4, word x i * 2^(64*i)) = val256 x := by
        rw [val256_eq_seg]; simp [seg]
      rw [hsumy, hsumx] at heq
      have hpow : (2:Nat)^(64*4) = 2^256 := by norm_num
      rw [hpow] at heq
      exact ⟨carry.val, hcarry, heq⟩
  · refine ⟨by norm_num, ?_, by norm_num, ?_, by simp [hr]⟩
    · simp [orca_whirlpool_math.math.u256_math.NUM_WORDS]
    · intro i _ hi
      have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hc with h|h|h|h <;> simp [h, hr]

theorem sub_spec_of_le (x y : U256) (h : val256 y ≤ val256 x) :
    orca_whirlpool_math.math.u256_math.U256Muldiv.sub x y
    ⦃ z => val256 z = val256 x - val256 y ⦄ := by
  apply WP.spec_mono (sub_spec x y)
  rintro z ⟨b, hb, heq⟩
  have hz := val256_lt z
  have hb0 : b = 0 := by
    by_contra hc
    have hb1 : b = 1 := by omega
    rw [hb1] at heq
    simp at heq
    omega
  rw [hb0] at heq
  simp at heq
  omega

theorem val256_decomp (z : U256) (i : Nat) (hi : i < 4) :
    val256 z = seg z 0 i + word z i * 2^(64*i) + seg z (i+1) (3-i) := by
  rw [val256_eq_seg, show 4 = i + (4 - i) by omega, seg_split,
    show 4 - i = 1 + (3 - i) by omega, seg_split]
  simp [seg]
  ring

theorem val256_lt_of_word_lt (x y : U256) (i : Nat) (hi : i < 4)
    (hhigh : ∀ j, i < j → j < 4 → word x j = word y j)
    (hlt : word x i < word y i) : val256 x < val256 y := by
  have hseg : seg x (i+1) (3-i) = seg y (i+1) (3-i) :=
    seg_eq_of_words_eq y x (i+1) (3-i)
      (fun k hk => hhigh (i+1+k) (by omega) (by omega))
  have hlow : seg x 0 i < 2^(64*i) := by
    have h := seg_lt_pow x 0 i
    simpa using h
  have hmul : (word x i + 1) * 2^(64*i) ≤ word y i * 2^(64*i) :=
    Nat.mul_le_mul_right _ hlt
  have he : (word x i + 1) * 2^(64*i) = word x i * 2^(64*i) + 2^(64*i) := by
    ring
  rw [val256_decomp x i hi, val256_decomp y i hi, ← hseg]
  omega

@[step]
theorem lte_spec (x y : U256) :
    orca_whirlpool_math.math.u256_math.U256Muldiv.lte x y
    ⦃ b => b = true ↔ val256 x ≤ val256 y ⦄ := by
  unfold orca_whirlpool_math.math.u256_math.U256Muldiv.lte
    orca_whirlpool_math.math.u256_math.U256Muldiv.lte_loop
  step*
  have hlen : s.len.val = 4 := by simp [s_post]
  apply loop.spec_decr_nat (fun it => it.iter.«end».val)
    (fun it => it.iter.start.val = 0 ∧ it.iter.«end».val ≤ 4 ∧
      ∀ j, it.iter.«end».val ≤ j → j < 4 → word x j = word y j)
  · intro it hit
    obtain ⟨hs, he, heq⟩ := hit
    unfold orca_whirlpool_math.math.u256_math.U256Muldiv.lte_loop.body
    apply WP.spec_bind (rev_next_spec it hs)
    rintro ⟨o, it'⟩ hr
    dsimp only at hr
    rcases hr with ⟨hend, ho, hit'⟩ | ⟨hend, i, ho, hi, hs', he'⟩
    · subst ho; subst hit'
      show ok (ControlFlow.done true) ⦃ _ ⦄
      simp only [WP.spec_ok]
      have hall : ∀ j, j < 4 → word x j = word y j :=
        fun j hj => heq j (by omega) hj
      have hval : val256 x = val256 y := by
        rw [val256_eq_seg, val256_eq_seg]
        exact seg_eq_of_words_eq y x 0 4 (fun k hk => by simpa using hall k hk)
      simp [hval]
    · rw [ho]
      show (do
        let i1 ← Array.index_usize x.items i
        let i2 ← Array.index_usize y.items i
        let o1 ← lift (core.cmp.impls.OrdU64.cmp i1 i2)
        match o1 with
        | Ordering.lt => ok (ControlFlow.done true)
        | Ordering.eq => ok (ControlFlow.cont it')
        | Ordering.gt => ok (ControlFlow.done false)) ⦃ _ ⦄
      step*
      have hi1 : i1.val = word x i.val := by
        simp [word, i1_post, show i.val < 4 by omega]
      have hi2 : i2.val = word y i.val := by
        simp [word, i2_post, show i.val < 4 by omega]
      have hhigh : ∀ j, i.val < j → j < 4 → word x j = word y j :=
        fun j hj hj4 => heq j (by omega) hj4
      by_cases hlt : word x i.val < word y i.val
      · have hcmp : core.cmp.impls.OrdU64.cmp i1 i2 = Ordering.lt := by
          simp [hi1, hi2, compare, compareOfLessAndEq, hlt]
        simp [lift, hcmp, WP.spec_ok]
        have hlt2 := val256_lt_of_word_lt x y i.val (by omega) hhigh hlt
        simp [le_of_lt hlt2]
      by_cases heqw : word x i.val = word y i.val
      · have hcmp : core.cmp.impls.OrdU64.cmp i1 i2 = Ordering.eq := by
          simp [hi1, hi2, heqw]
        apply WP.spec_bind (show lift (core.cmp.impls.OrdU64.cmp i1 i2)
            ⦃ o1 => o1 = Ordering.eq ⦄ from by simp [lift, hcmp])
        intro o1 ho1
        rw [ho1]
        simp only [WP.spec_ok]
        refine ⟨hs', by omega, ?_, by omega⟩
        intro j hj hj4
        by_cases hji : j = i.val
        · subst hji; exact heqw
        · exact heq j (by omega) hj4
      · have hgt : word y i.val < word x i.val := by omega
        have hcmp : core.cmp.impls.OrdU64.cmp i1 i2 = Ordering.gt := by
          simp [hi1, hi2, compare, compareOfLessAndEq, show ¬ word x i.val < word y i.val by omega, show word x i.val ≠ word y i.val by omega]
        have hlt2 := val256_lt_of_word_lt y x i.val (by omega)
          (fun j hj hj4 => (hhigh j hj hj4).symm) hgt
        simp [lift, hcmp, WP.spec_ok, hlt2]
  · refine ⟨?_, ?_, ?_⟩ <;> simp [iter_post, hlen] <;> omega

theorem shr128_ok_val {x : U128} {s : U8} {z : U128}
    (h : x >>> s = ok z) : s.val < 128 ∧ z.val = x.val / 2^s.val := by
  have h' : UScalar.shiftRight_UScalar x s = ok z := h
  unfold UScalar.shiftRight_UScalar UScalar.shiftRight at h'
  by_cases hs : s.val < 128
  · rw [if_pos (by simpa using hs)] at h'
    have hz : z.val = x.val / 2^s.val := by
      have hv := congrArg UScalar.val (Result.ok_injective h')
      rw [← hv]
      show (x.bv.ushiftRight s.val).toNat = x.val / 2^s.val
      simp [Nat.shiftRight_eq_div_pow]
    exact ⟨hs, hz⟩
  · rw [if_neg (by simpa using hs)] at h'
    simp at h'

/-- `try_get_amount_delta_b` eksak dua sisi (RECON 4a): Valid v =
    ceil/floor(L * (hi-lo) / 2^64); ExceedsMax hanya bila nilai eksak
    > U64.MAX. Tidak pernah Err (kedua cabang hasil `Ok`). -/
theorem try_get_amount_delta_b_spec (p0 p1 L : U128) (round_up : Bool)
    (r : core.result.Result
      orca_whirlpool_math.math.token_math.AmountDeltaU64
      orca_whirlpool_math.errors.ErrorCode)
    (h : orca_whirlpool_math.math.token_math.try_get_amount_delta_b
      p0 p1 L round_up = ok r) :
    (∃ v : U64, r = core.result.Result.Ok
        (orca_whirlpool_math.math.token_math.AmountDeltaU64.Valid v) ∧
      (round_up = true →
        CeilChar v.val (L.val * (max p0.val p1.val - min p0.val p1.val))
          (2^64)) ∧
      (round_up = false →
        FloorChar v.val (L.val * (max p0.val p1.val - min p0.val p1.val))
          (2^64))) ∨
    (∃ e, r = core.result.Result.Ok
        (orca_whirlpool_math.math.token_math.AmountDeltaU64.ExceedsMax e) ∧
      (round_up = true →
        (2^64 - 1) * 2^64 <
          L.val * (max p0.val p1.val - min p0.val p1.val)) ∧
      (round_up = false →
        2^64 * 2^64 ≤
          L.val * (max p0.val p1.val - min p0.val p1.val))) := by
  unfold orca_whirlpool_math.math.token_math.try_get_amount_delta_b at h
  obtain ⟨⟨lo, hi⟩, horder, h⟩ := bind_eq_ok h
  obtain ⟨hlo, hhi⟩ := wp_ok (increasing_price_order_spec p0 p1) horder
  obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
  obtain ⟨-, hn1val⟩ := sub_ok_val hn1
  have hdiff : n1.val = max p0.val p1.val - min p0.val p1.val := by
    simp only [] at hlo hhi
    omega
  by_cases hL : L = 0#u128
  · rw [if_pos hL] at h
    have hr : r = core.result.Result.Ok
        (orca_whirlpool_math.math.token_math.AmountDeltaU64.Valid 0#u64) :=
      (Result.ok_injective h).symm
    have hLv : L.val = 0 := by rw [hL]; rfl
    refine Or.inl ⟨0#u64, hr, fun _ => ?_, fun _ => ?_⟩ <;>
      simp [CeilChar, FloorChar, hLv]
  by_cases hn1z : n1 = 0#u128
  · rw [if_neg hL, if_pos hn1z] at h
    have hr : r = core.result.Result.Ok
        (orca_whirlpool_math.math.token_math.AmountDeltaU64.Valid 0#u64) :=
      (Result.ok_injective h).symm
    have hdiff0 : max p0.val p1.val - min p0.val p1.val = 0 := by
      have : n1.val = 0 := by rw [hn1z]; rfl
      omega
    refine Or.inl ⟨0#u64, hr, fun _ => ?_, fun _ => ?_⟩ <;>
      simp [CeilChar, FloorChar, hdiff0]
  rw [if_neg hL, if_neg hn1z] at h
  obtain ⟨o, hchecked, h⟩ := bind_eq_ok h
  have ho : U128.checked_mul L n1 = o := Result.ok_injective hchecked
  have hspec := U128.checked_mul_bv_spec L n1
  rw [ho] at hspec
  cases o with
  | none =>
    simp only [] at h
    have hr : r = core.result.Result.Ok
        (orca_whirlpool_math.math.token_math.AmountDeltaU64.ExceedsMax
          orca_whirlpool_math.errors.ErrorCode.MultiplicationShiftRightOverflow) :=
      (Result.ok_injective h).symm
    have hmax : U128.max = 2^128 - 1 := by simp [U128.max, U128.numBits]
    rw [hmax] at hspec
    have hN : L.val * (max p0.val p1.val - min p0.val p1.val) =
        L.val * n1.val := by rw [hdiff]
    refine Or.inr ⟨_, hr, fun _ => ?_, fun _ => ?_⟩ <;> omega
  | some p =>
    obtain ⟨-, hpval, -⟩ := hspec
    obtain ⟨i, hshr, h⟩ := bind_eq_ok h
    unfold orca_whirlpool_math.math.bit_math.Q64_RESOLUTION at hshr
    obtain ⟨-, hival⟩ := shr128_ok_val hshr
    simp only [show ((64#u8) : U8).val = 64 from rfl] at hival
    obtain ⟨result, hcast, h⟩ := bind_eq_ok h
    have hresult : result.val = p.val / 2^64 := by
      have hcast' : UScalar.cast .U64 i = result :=
        Result.ok_injective hcast
      have h1 : result.val = i.val % 2^64 := by
        rw [← hcast']
        simp [UScalar.cast_val_eq]
      have hplt : p.val < 2^128 := p.hmax
      have hilt : i.val < 2^64 := by
        rw [hival]
        exact Nat.div_lt_of_lt_mul (by
          have : p.val < 2^64 * 2^64 := by
            have e : (2:Nat)^128 = 2^64 * 2^64 := by norm_num
            omega
          exact this)
      rw [h1, Nat.mod_eq_of_lt hilt, hival]
    obtain ⟨should_round, hsr, h⟩ := bind_eq_ok h
    have hsr_spec : should_round = true ↔
        round_up = true ∧ p.val % 2^64 ≠ 0 := by
      cases hru : round_up with
      | false =>
        simp only [hru, Bool.false_eq_true, ↓reduceIte] at hsr
        have : should_round = false := (Result.ok_injective hsr).symm
        simp [this]
      | true =>
        simp only [hru, ↓reduceIte] at hsr
        obtain ⟨i1, hand, hsr⟩ := bind_eq_ok hsr
        have hi1 : i1.val = p.val % 2^64 := by
          have hand' : (p &&& orca_whirlpool_math.math.bit_math.Q64_MASK) = i1 :=
            Result.ok_injective hand
          have hmask : orca_whirlpool_math.math.bit_math.Q64_MASK.val =
              2^64 - 1 := by
            unfold orca_whirlpool_math.math.bit_math.Q64_MASK
            norm_num
          have h1 : i1.val = p.val &&& (2^64 - 1) := by
            rw [← hand']
            simp [UScalar.val_and, hmask]
          rw [h1, land_mask]
        have hsr' : should_round = decide (0 < i1.val) := by
          have := (Result.ok_injective hsr).symm
          simpa using this
        simp [hsr', hi1]
        omega
    have hN : L.val * (max p0.val p1.val - min p0.val p1.val) = p.val := by
      rw [← hdiff, hpval]
    cases hsreq : should_round with
    | false =>
      simp only [hsreq, Bool.false_eq_true, ↓reduceIte] at h
      have hr : r = core.result.Result.Ok
          (orca_whirlpool_math.math.token_math.AmountDeltaU64.Valid result) :=
        (Result.ok_injective h).symm
      refine Or.inl ⟨result, hr, fun hru => ?_, fun _ => ?_⟩
      · rw [hN, hresult]
        apply ceilChar_div_of_mod_eq_zero _ _ (by norm_num)
        by_contra hc
        have : should_round = true := hsr_spec.mpr ⟨hru, hc⟩
        rw [hsreq] at this
        simp at this
      · rw [hN, hresult]
        exact floorChar_div _ _ (by norm_num)
    | true =>
      obtain ⟨hru, hmod⟩ := hsr_spec.mp hsreq
      simp only [hsreq, ↓reduceIte] at h
      by_cases hmax : result = core.num.U64.MAX
      · rw [if_pos hmax] at h
        have hr : r = core.result.Result.Ok
            (orca_whirlpool_math.math.token_math.AmountDeltaU64.ExceedsMax
              orca_whirlpool_math.errors.ErrorCode.MultiplicationOverflow) :=
          (Result.ok_injective h).symm
        have hresultval : result.val = 2^64 - 1 := by
          rw [hmax]
          simp [core.num.U64.MAX, U64.rMax, U64.max, U64.numBits]
        refine Or.inr ⟨_, hr, fun _ => ?_, fun hf => by simp [hru] at hf⟩
        have hdivmod := Nat.div_add_mod p.val (2^64)
        omega
      · rw [if_neg hmax] at h
        obtain ⟨result1, hadd, h⟩ := bind_eq_ok h
        have hr : r = core.result.Result.Ok
            (orca_whirlpool_math.math.token_math.AmountDeltaU64.Valid result1) :=
          (Result.ok_injective h).symm
        have hresult1 : result1.val = result.val + 1 := by
          apply add_ok_val hadd
          have hlt : result.val < 2^64 - 1 := by
            have hle : result.val ≤ 2^64 - 1 := by
              have := result.hmax
              simp only [U64.max, U64.numBits, UScalarTy.numBits] at this
              omega
            by_contra hc
            apply hmax
            apply UScalar.eq_of_val_eq
            simp [core.num.U64.MAX, U64.rMax, U64.max, U64.numBits]
            omega
          simp only [UScalar.max, U64.max, U64.numBits, UScalarTy.numBits,
            show ((1#u64) : U64).val = 1 from rfl]
          omega
        refine Or.inl ⟨result1, hr, fun _ => ?_,
          fun hf => by simp [hru] at hf⟩
        rw [hN, hresult1, hresult]
        exact ceilChar_div_succ _ _ (by norm_num) (Nat.pos_of_ne_zero hmod)

theorem exceeds_of_ceil_ge {qv N D : Nat} (hq : 2^64 ≤ qv)
    (hceil : CeilChar qv N D) : (2^64 - 1) * D < N := by
  obtain ⟨h1, h2⟩ := hceil
  have hm : (2^64 - 1) * D ≤ (qv - 1) * D :=
    Nat.mul_le_mul_right D (by omega)
  have he : (qv - 1) * D + D = qv * D := by
    have h3 : (qv - 1 + 1) * D = qv * D := by
      rw [Nat.sub_add_cancel (by omega)]
    rwa [Nat.add_mul, one_mul] at h3
  omega

theorem exceeds_of_floor_ge {qv N D : Nat} (hq : 2^64 ≤ qv)
    (hfloor : FloorChar qv N D) : 2^64 * D ≤ N :=
  le_trans (Nat.mul_le_mul_right D hq) hfloor.1

/-- `try_get_amount_delta_a` eksak dua sisi (RECON 4b), kondisional pada
    `DivSpecGen` untuk semua pembilang/penyebut (didischage `div_spec`
    Stage 10 di wrapper) dan `lo > 0`. Valid v = ceil/floor(
    L*(hi-lo)*2^64 / (hi*lo)); ExceedsMax hanya bila eksak > U64.MAX;
    Err hanya MultiplicationOverflow bila L*(hi-lo) ≥ 2^192. -/
theorem try_get_amount_delta_a_spec_cond (p0 p1 L : U128) (round_up : Bool)
    (hdiv : ∀ n d : U256, DivSpecGen n d round_up)
    (hlo : 0 < min p0.val p1.val)
    (r : core.result.Result
      orca_whirlpool_math.math.token_math.AmountDeltaU64
      orca_whirlpool_math.errors.ErrorCode)
    (h : orca_whirlpool_math.math.token_math.try_get_amount_delta_a
      p0 p1 L round_up = ok r) :
    (∃ v : U64, r = core.result.Result.Ok
        (orca_whirlpool_math.math.token_math.AmountDeltaU64.Valid v) ∧
      (round_up = true →
        CeilChar v.val
          (L.val * (max p0.val p1.val - min p0.val p1.val) * 2^64)
          (max p0.val p1.val * min p0.val p1.val)) ∧
      (round_up = false →
        FloorChar v.val
          (L.val * (max p0.val p1.val - min p0.val p1.val) * 2^64)
          (max p0.val p1.val * min p0.val p1.val))) ∨
    (∃ e, r = core.result.Result.Ok
        (orca_whirlpool_math.math.token_math.AmountDeltaU64.ExceedsMax e) ∧
      (round_up = true →
        (2^64 - 1) * (max p0.val p1.val * min p0.val p1.val) <
          L.val * (max p0.val p1.val - min p0.val p1.val) * 2^64) ∧
      (round_up = false →
        2^64 * (max p0.val p1.val * min p0.val p1.val) ≤
          L.val * (max p0.val p1.val - min p0.val p1.val) * 2^64)) ∨
    (r = core.result.Result.Err
        orca_whirlpool_math.errors.ErrorCode.MultiplicationOverflow ∧
      2^192 ≤ L.val * (max p0.val p1.val - min p0.val p1.val)) := by
  unfold orca_whirlpool_math.math.token_math.try_get_amount_delta_a at h
  obtain ⟨⟨lo, hi⟩, horder, h⟩ := bind_eq_ok h
  obtain ⟨hlo', hhi'⟩ := wp_ok (increasing_price_order_spec p0 p1) horder
  obtain ⟨diffU, hdiffU, h⟩ := bind_eq_ok h
  obtain ⟨-, hdiffUval⟩ := sub_ok_val hdiffU
  simp only [] at hlo' hhi'
  have hdiff : diffU.val = max p0.val p1.val - min p0.val p1.val := by
    omega
  obtain ⟨um, hum, h⟩ := bind_eq_ok h
  have humval := wp_ok (mul_u256_spec L diffU) hum
  obtain ⟨o, hchecked, h⟩ := bind_eq_ok h
  have hchecked' := wp_ok (checked_shift_word_left_spec um) hchecked
  obtain ⟨rres, hokor, h⟩ := bind_eq_ok h
  obtain ⟨cf, hbranch, h⟩ := bind_eq_ok h
  rcases hchecked' with ⟨-, val, ho_eq, hval'⟩ | ⟨hw3, ho_eq⟩
  · rw [ho_eq] at hokor
    simp only [core.option.Option.ok_or_some] at hokor
    have hrres : rres = core.result.Result.Ok val :=
      (Result.ok_injective hokor).symm
    rw [hrres] at hbranch
    dsimp only [core.result.Result.Insts.CoreOpsTry.branch] at hbranch
    have hcf : cf = core.ops.control_flow.ControlFlow.Continue val :=
      (Result.ok_injective hbranch).symm
    rw [hcf] at h
    obtain ⟨denominator, hden, h⟩ := bind_eq_ok h
    have hdenval := wp_ok (mul_u256_spec hi lo) hden
    have hD : val256 denominator =
        max p0.val p1.val * min p0.val p1.val := by
      rw [hdenval, hhi', hlo']
    have hDpos : 0 < val256 denominator := by
      rw [hD]
      exact Nat.mul_pos (by omega) hlo
    obtain ⟨⟨quotient, remainder⟩, hdiv_eq, h⟩ := bind_eq_ok h
    obtain ⟨rem, hN, hrem_lt, hrem_true, -⟩ :=
      hdiv val denominator (Nat.pos_iff_ne_zero.mp hDpos) quotient remainder
        hdiv_eq
    have hNval : val256 val =
        L.val * (max p0.val p1.val - min p0.val p1.val) * 2^64 := by
      rw [hval', humval, hdiff]
    obtain ⟨result, hresult, h⟩ := bind_eq_ok h
    -- nilai eksak qv dan karakterisasinya, plus hasil try_into
    have htry : (∃ result1 : U128, result = core.result.Result.Ok result1 ∧
          (round_up = true →
            CeilChar result1.val (val256 val) (val256 denominator)) ∧
          (round_up = false →
            FloorChar result1.val (val256 val) (val256 denominator))) ∨
        (∃ err, result = core.result.Result.Err err ∧
          (round_up = true →
            (2^64 - 1) * val256 denominator < val256 val) ∧
          (round_up = false →
            2^64 * val256 denominator ≤ val256 val)) := by
      have hfloor : FloorChar (val256 quotient) (val256 val)
          (val256 denominator) := by
        refine ⟨by omega, ?_⟩
        have he : (val256 quotient + 1) * val256 denominator =
            val256 quotient * val256 denominator + val256 denominator := by
          ring
        omega
      cases hru : round_up with
      | false =>
        simp only [hru, Bool.false_eq_true, ↓reduceIte] at hresult
        have htry' := wp_ok (try_into_u128_spec quotient) hresult
        rcases htry' with ⟨-, v, hv, hvval⟩ | ⟨hge, hv⟩
        · refine Or.inl ⟨v, hv, fun hf => by simp [hru] at hf, fun _ => ?_⟩
          rw [hvval]; exact hfloor
        · refine Or.inr ⟨_, hv, fun hf => by simp [hru] at hf, fun _ => ?_⟩
          exact exceeds_of_floor_ge (by omega) hfloor
      | true =>
        simp only [hru, ↓reduceIte] at hresult
        obtain ⟨b, hiszero, hresult⟩ := bind_eq_ok hresult
        have hzero := wp_ok (is_zero_spec remainder) hiszero
        have hremU : val256 remainder = rem := hrem_true hru
        cases hb : b with
        | true =>
          simp only [hb, ↓reduceIte] at hresult
          have hrem0 : rem = 0 := by
            have h1 : val256 remainder = 0 := hzero.mp hb
            omega
          have hceil : CeilChar (val256 quotient) (val256 val)
              (val256 denominator) := ⟨by omega, by omega⟩
          have htry' := wp_ok (try_into_u128_spec quotient) hresult
          rcases htry' with ⟨-, v, hv, hvval⟩ | ⟨hge, hv⟩
          · refine Or.inl ⟨v, hv, fun _ => ?_, fun hf => by simp [hru] at hf⟩
            rw [hvval]; exact hceil
          · refine Or.inr ⟨_, hv, fun _ => ?_,
              fun hf => by simp [hru] at hf⟩
            exact exceeds_of_ceil_ge (by omega) hceil
        | false =>
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hresult
          have hrempos : 0 < rem := by
            by_contra hc
            have hrem0 : rem = 0 := by omega
            have hbtrue : b = true := hzero.mpr (by omega)
            rw [hb] at hbtrue
            simp at hbtrue
          obtain ⟨um1, hnew, hresult⟩ := bind_eq_ok hresult
          obtain ⟨um2, hadd, hresult⟩ := bind_eq_ok hresult
          have hum1 : val256 um1 = 1 := by
            have h1 := (wp_ok (new_spec 0#u128 1#u128) hnew).1
            simp at h1; exact h1
          have hum2 : val256 um2 = val256 quotient + 1 := by
            have h1 := wp_ok (add_spec quotient um1) hadd
            rw [hum1] at h1
            have hqD : val256 quotient ≤
                val256 quotient * val256 denominator :=
              Nat.le_mul_of_pos_right _ hDpos
            have hlt : val256 quotient + 1 < 2^256 := by
              have hv := val256_lt val
              omega
            rw [h1, Nat.mod_eq_of_lt hlt]
          have hceil : CeilChar (val256 quotient + 1) (val256 val)
              (val256 denominator) := by
            have he : (val256 quotient + 1) * val256 denominator =
                val256 quotient * val256 denominator + val256 denominator := by
              ring
            exact ⟨by omega, by omega⟩
          have htry' := wp_ok (try_into_u128_spec um2) hresult
          rcases htry' with ⟨-, v, hv, hvval⟩ | ⟨hge, hv⟩
          · refine Or.inl ⟨v, hv, fun _ => ?_, fun hf => by simp [hru] at hf⟩
            rw [hvval, hum2]; exact hceil
          · refine Or.inr ⟨_, hv, fun _ => ?_,
              fun hf => by simp [hru] at hf⟩
            rw [hum2] at hge
            exact exceeds_of_ceil_ge (by omega) hceil
    cases hresult_eq : result with
    | Err err =>
      rw [hresult_eq] at h
      have hr : r = core.result.Result.Ok
          (orca_whirlpool_math.math.token_math.AmountDeltaU64.ExceedsMax
            err) := (Result.ok_injective h).symm
      rcases htry with ⟨v, hv, -, -⟩ | ⟨err', hv, hceilb, hfloorb⟩
      · rw [hresult_eq] at hv; simp at hv
      · have herr_eq : err' = err := by
          rw [hresult_eq] at hv
          exact (core.result.Result.Err.inj hv).symm
        refine Or.inr (Or.inl ⟨err, hr, fun hru => ?_, fun hru => ?_⟩)
        · rw [← hNval, ← hD]; exact hceilb hru
        · rw [← hNval, ← hD]; exact hfloorb hru
    | Ok result1 =>
      rw [hresult_eq] at h
      rcases htry with ⟨v, hv, hceil, hfloor⟩ | ⟨err, hv, -, -⟩
      · rw [hresult_eq] at hv
        have hv_eq : result1 = v := core.result.Result.Ok.inj hv
        subst hv_eq
        obtain ⟨i, hcast, h⟩ := bind_eq_ok h
        have hi : i.val = 2^64 - 1 := by
          have hcast' : UScalar.cast .U128 core.num.U64.MAX = i :=
            Result.ok_injective hcast
          rw [← hcast']
          simp [UScalar.cast_val_eq, core.num.U64.MAX, U64.rMax, U64.max,
            U64.numBits]
        by_cases hgt : result1 > i
        · rw [if_pos hgt] at h
          have hr : r = core.result.Result.Ok
              (orca_whirlpool_math.math.token_math.AmountDeltaU64.ExceedsMax
                orca_whirlpool_math.errors.ErrorCode.TokenMaxExceeded) :=
            (Result.ok_injective h).symm
          have hge : 2^64 ≤ result1.val := by
            have : i.val < result1.val := hgt
            omega
          refine Or.inr (Or.inl ⟨_, hr, fun hru => ?_, fun hru => ?_⟩)
          · rw [← hNval, ← hD]
            exact exceeds_of_ceil_ge hge (hceil hru)
          · rw [← hNval, ← hD]
            exact exceeds_of_floor_ge hge (hfloor hru)
        · rw [if_neg hgt] at h
          obtain ⟨i1, hcast1, h⟩ := bind_eq_ok h
          have hr : r = core.result.Result.Ok
              (orca_whirlpool_math.math.token_math.AmountDeltaU64.Valid i1) :=
            (Result.ok_injective h).symm
          have hi1 : i1.val = result1.val := by
            have hcast' : UScalar.cast .U64 result1 = i1 :=
              Result.ok_injective hcast1
            have hle : result1.val ≤ 2^64 - 1 := by
              by_contra hc
              exact hgt (show i.val < result1.val by omega)
            have hlt64 : result1.val < 2^64 := by omega
            rw [← hcast']
            simp only [UScalar.cast_val_eq, U64.numBits, UScalarTy.numBits]
            exact Nat.mod_eq_of_lt hlt64
          refine Or.inl ⟨i1, hr, fun hru => ?_, fun hru => ?_⟩
          · rw [hi1, ← hNval, ← hD]; exact hceil hru
          · rw [hi1, ← hNval, ← hD]; exact hfloor hru
      · rw [hresult_eq] at hv; simp at hv
  · rw [ho_eq] at hokor
    simp only [core.option.Option.ok_or_none] at hokor
    have hrres : rres = core.result.Result.Err
        orca_whirlpool_math.errors.ErrorCode.MultiplicationOverflow :=
      (Result.ok_injective hokor).symm
    rw [hrres] at hbranch
    dsimp only [core.result.Result.Insts.CoreOpsTry.branch] at hbranch
    have hcf : cf = core.ops.control_flow.ControlFlow.Break
        (core.result.Result.Err
          orca_whirlpool_math.errors.ErrorCode.MultiplicationOverflow) :=
      (Result.ok_injective hbranch).symm
    rw [hcf] at h
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    have hv_eq : v =
        orca_whirlpool_math.errors.ErrorCode.MultiplicationOverflow :=
      (Result.ok_injective hv).symm
    rw [hv_eq] at h
    have hr : r = core.result.Result.Err
        orca_whirlpool_math.errors.ErrorCode.MultiplicationOverflow :=
      (Result.ok_injective h).symm
    refine Or.inr (Or.inr ⟨hr, ?_⟩)
    have hw3' : 1 ≤ word um 3 := Nat.pos_of_ne_zero hw3
    have hge : 2^192 ≤ word um 3 * 2^192 :=
      Nat.le_mul_of_pos_left _ hw3'
    have hval : val256 um =
        word um 0 + word um 1 * 2^64 + word um 2 * 2^128 +
          word um 3 * 2^192 := rfl
    have hLdiff : L.val * (max p0.val p1.val - min p0.val p1.val) =
        val256 um := by rw [← hdiff]; exact humval.symm
    omega

/-- Karakterisasi eksak delta_b untuk nilai Valid (RECON 4a). -/
def DeltaBChar (v : Nat) (p0 p1 L : U128) (round_up : Bool) : Prop :=
  (round_up = true →
    CeilChar v (L.val * (max p0.val p1.val - min p0.val p1.val)) (2^64)) ∧
  (round_up = false →
    FloorChar v (L.val * (max p0.val p1.val - min p0.val p1.val)) (2^64))

/-- Bound ExceedsMax delta_b: nilai eksak > U64.MAX. -/
def DeltaBExceeds (p0 p1 L : U128) (round_up : Bool) : Prop :=
  (round_up = true →
    (2^64 - 1) * 2^64 < L.val * (max p0.val p1.val - min p0.val p1.val)) ∧
  (round_up = false →
    2^64 * 2^64 ≤ L.val * (max p0.val p1.val - min p0.val p1.val))

/-- Karakterisasi eksak delta_a untuk nilai Valid (RECON 4b). -/
def DeltaAChar (v : Nat) (p0 p1 L : U128) (round_up : Bool) : Prop :=
  (round_up = true →
    CeilChar v (L.val * (max p0.val p1.val - min p0.val p1.val) * 2^64)
      (max p0.val p1.val * min p0.val p1.val)) ∧
  (round_up = false →
    FloorChar v (L.val * (max p0.val p1.val - min p0.val p1.val) * 2^64)
      (max p0.val p1.val * min p0.val p1.val))

/-- Bound ExceedsMax delta_a: nilai eksak > U64.MAX. -/
def DeltaAExceeds (p0 p1 L : U128) (round_up : Bool) : Prop :=
  (round_up = true →
    (2^64 - 1) * (max p0.val p1.val * min p0.val p1.val) <
      L.val * (max p0.val p1.val - min p0.val p1.val) * 2^64) ∧
  (round_up = false →
    2^64 * (max p0.val p1.val * min p0.val p1.val) ≤
      L.val * (max p0.val p1.val - min p0.val p1.val) * 2^64)

theorem get_amount_delta_b_spec (p0 p1 L : U128) (round_up : Bool)
    (r : core.result.Result U64 orca_whirlpool_math.errors.ErrorCode)
    (h : orca_whirlpool_math.math.token_math.get_amount_delta_b
      p0 p1 L round_up = ok r) :
    (∃ v : U64, r = core.result.Result.Ok v ∧
      DeltaBChar v.val p0 p1 L round_up) ∨
    (∃ e, r = core.result.Result.Err e ∧
      DeltaBExceeds p0 p1 L round_up) := by
  unfold orca_whirlpool_math.math.token_math.get_amount_delta_b at h
  obtain ⟨r', htry, h⟩ := bind_eq_ok h
  rcases try_get_amount_delta_b_spec p0 p1 L round_up r' htry with
    ⟨v, hv, hc, hf⟩ | ⟨e, he, hc, hf⟩
  · rw [hv] at h
    exact Or.inl ⟨v, (Result.ok_injective h).symm, hc, hf⟩
  · rw [he] at h
    exact Or.inr ⟨e, (Result.ok_injective h).symm, hc, hf⟩

theorem get_amount_delta_a_spec_cond (p0 p1 L : U128) (round_up : Bool)
    (hdiv : ∀ n d : U256, DivSpecGen n d round_up)
    (hlo : 0 < min p0.val p1.val)
    (r : core.result.Result U64 orca_whirlpool_math.errors.ErrorCode)
    (h : orca_whirlpool_math.math.token_math.get_amount_delta_a
      p0 p1 L round_up = ok r) :
    (∃ v : U64, r = core.result.Result.Ok v ∧
      DeltaAChar v.val p0 p1 L round_up) ∨
    (∃ e, r = core.result.Result.Err e ∧
      DeltaAExceeds p0 p1 L round_up) ∨
    (r = core.result.Result.Err
        orca_whirlpool_math.errors.ErrorCode.MultiplicationOverflow ∧
      2^192 ≤ L.val * (max p0.val p1.val - min p0.val p1.val)) := by
  unfold orca_whirlpool_math.math.token_math.get_amount_delta_a at h
  obtain ⟨r', htry, h⟩ := bind_eq_ok h
  rcases try_get_amount_delta_a_spec_cond p0 p1 L round_up hdiv hlo r' htry with
    ⟨v, hv, hc, hf⟩ | ⟨e, he, hc, hf⟩ | ⟨he, hbound⟩
  · rw [hv] at h
    exact Or.inl ⟨v, (Result.ok_injective h).symm, hc, hf⟩
  · rw [he] at h
    exact Or.inr (Or.inl ⟨e, (Result.ok_injective h).symm, hc, hf⟩)
  · rw [he] at h
    exact Or.inr (Or.inr ⟨(Result.ok_injective h).symm, hbound⟩)

theorem try_get_amount_fixed_delta_spec_a_cond (pc pt L : U128)
    (exact_in a_to_b : Bool) (hcond : a_to_b = exact_in)
    (hdiv : ∀ n d : U256, DivSpecGen n d exact_in)
    (hlo : 0 < min pc.val pt.val)
    (r : core.result.Result
      orca_whirlpool_math.math.token_math.AmountDeltaU64
      orca_whirlpool_math.errors.ErrorCode)
    (h : orca_whirlpool_math.math.swap_math.try_get_amount_fixed_delta
      pc pt L exact_in a_to_b = ok r) :
    (∃ v : U64, r = core.result.Result.Ok
        (orca_whirlpool_math.math.token_math.AmountDeltaU64.Valid v) ∧
      DeltaAChar v.val pc pt L exact_in) ∨
    (∃ e, r = core.result.Result.Ok
        (orca_whirlpool_math.math.token_math.AmountDeltaU64.ExceedsMax e) ∧
      DeltaAExceeds pc pt L exact_in) ∨
    (r = core.result.Result.Err
        orca_whirlpool_math.errors.ErrorCode.MultiplicationOverflow ∧
      2^192 ≤ L.val * (max pc.val pt.val - min pc.val pt.val)) := by
  unfold orca_whirlpool_math.math.swap_math.try_get_amount_fixed_delta at h
  rw [if_pos hcond] at h
  rcases try_get_amount_delta_a_spec_cond pc pt L exact_in hdiv hlo r h with
    ⟨v, hv, hc, hf⟩ | ⟨e, he, hc, hf⟩ | ⟨he, hbound⟩
  · exact Or.inl ⟨v, hv, hc, hf⟩
  · exact Or.inr (Or.inl ⟨e, he, hc, hf⟩)
  · exact Or.inr (Or.inr ⟨he, hbound⟩)

theorem try_get_amount_fixed_delta_spec_b (pc pt L : U128)
    (exact_in a_to_b : Bool) (hcond : a_to_b ≠ exact_in)
    (r : core.result.Result
      orca_whirlpool_math.math.token_math.AmountDeltaU64
      orca_whirlpool_math.errors.ErrorCode)
    (h : orca_whirlpool_math.math.swap_math.try_get_amount_fixed_delta
      pc pt L exact_in a_to_b = ok r) :
    (∃ v : U64, r = core.result.Result.Ok
        (orca_whirlpool_math.math.token_math.AmountDeltaU64.Valid v) ∧
      DeltaBChar v.val pc pt L exact_in) ∨
    (∃ e, r = core.result.Result.Ok
        (orca_whirlpool_math.math.token_math.AmountDeltaU64.ExceedsMax e) ∧
      DeltaBExceeds pc pt L exact_in) := by
  unfold orca_whirlpool_math.math.swap_math.try_get_amount_fixed_delta at h
  rw [if_neg hcond] at h
  rcases try_get_amount_delta_b_spec pc pt L exact_in r h with
    ⟨v, hv, hc, hf⟩ | ⟨e, he, hc, hf⟩
  · exact Or.inl ⟨v, hv, hc, hf⟩
  · exact Or.inr ⟨e, he, hc, hf⟩

theorem get_amount_fixed_delta_spec_a_cond (pc pt L : U128)
    (exact_in a_to_b : Bool) (hcond : a_to_b = exact_in)
    (hdiv : ∀ n d : U256, DivSpecGen n d exact_in)
    (hlo : 0 < min pc.val pt.val)
    (r : core.result.Result U64 orca_whirlpool_math.errors.ErrorCode)
    (h : orca_whirlpool_math.math.swap_math.get_amount_fixed_delta
      pc pt L exact_in a_to_b = ok r) :
    (∃ v : U64, r = core.result.Result.Ok v ∧
      DeltaAChar v.val pc pt L exact_in) ∨
    (∃ e, r = core.result.Result.Err e ∧
      DeltaAExceeds pc pt L exact_in) ∨
    (r = core.result.Result.Err
        orca_whirlpool_math.errors.ErrorCode.MultiplicationOverflow ∧
      2^192 ≤ L.val * (max pc.val pt.val - min pc.val pt.val)) := by
  unfold orca_whirlpool_math.math.swap_math.get_amount_fixed_delta at h
  rw [if_pos hcond] at h
  exact get_amount_delta_a_spec_cond pc pt L exact_in hdiv hlo r h

theorem get_amount_fixed_delta_spec_b (pc pt L : U128)
    (exact_in a_to_b : Bool) (hcond : a_to_b ≠ exact_in)
    (r : core.result.Result U64 orca_whirlpool_math.errors.ErrorCode)
    (h : orca_whirlpool_math.math.swap_math.get_amount_fixed_delta
      pc pt L exact_in a_to_b = ok r) :
    (∃ v : U64, r = core.result.Result.Ok v ∧
      DeltaBChar v.val pc pt L exact_in) ∨
    (∃ e, r = core.result.Result.Err e ∧
      DeltaBExceeds pc pt L exact_in) := by
  unfold orca_whirlpool_math.math.swap_math.get_amount_fixed_delta at h
  rw [if_neg hcond] at h
  exact get_amount_delta_b_spec pc pt L exact_in r h

theorem get_amount_unfixed_delta_spec_b (pc pt L : U128)
    (exact_in a_to_b : Bool) (hcond : a_to_b = exact_in)
    (r : core.result.Result U64 orca_whirlpool_math.errors.ErrorCode)
    (h : orca_whirlpool_math.math.swap_math.get_amount_unfixed_delta
      pc pt L exact_in a_to_b = ok r) :
    (∃ v : U64, r = core.result.Result.Ok v ∧
      DeltaBChar v.val pc pt L (¬exact_in)) ∨
    (∃ e, r = core.result.Result.Err e ∧
      DeltaBExceeds pc pt L (¬exact_in)) := by
  unfold orca_whirlpool_math.math.swap_math.get_amount_unfixed_delta at h
  rw [if_pos hcond] at h
  exact get_amount_delta_b_spec pc pt L (¬exact_in) r h

theorem get_amount_unfixed_delta_spec_a_cond (pc pt L : U128)
    (exact_in a_to_b : Bool) (hcond : a_to_b ≠ exact_in)
    (hdiv : ∀ n d : U256, DivSpecGen n d (¬exact_in))
    (hlo : 0 < min pc.val pt.val)
    (r : core.result.Result U64 orca_whirlpool_math.errors.ErrorCode)
    (h : orca_whirlpool_math.math.swap_math.get_amount_unfixed_delta
      pc pt L exact_in a_to_b = ok r) :
    (∃ v : U64, r = core.result.Result.Ok v ∧
      DeltaAChar v.val pc pt L (¬exact_in)) ∨
    (∃ e, r = core.result.Result.Err e ∧
      DeltaAExceeds pc pt L (¬exact_in)) ∨
    (r = core.result.Result.Err
        orca_whirlpool_math.errors.ErrorCode.MultiplicationOverflow ∧
      2^192 ≤ L.val * (max pc.val pt.val - min pc.val pt.val)) := by
  unfold orca_whirlpool_math.math.swap_math.get_amount_unfixed_delta at h
  rw [if_neg hcond] at h
  exact get_amount_delta_a_spec_cond pc pt L (¬exact_in) hdiv hlo r h

/-- `try_get_amount_delta_a` eksak dua sisi TANPA asumsi div:
    `DivSpecGen` didischarge oleh `div_spec` Stage 10. -/
theorem try_get_amount_delta_a_spec (p0 p1 L : U128) (round_up : Bool)
    (hlo : 0 < min p0.val p1.val)
    (r : core.result.Result
      orca_whirlpool_math.math.token_math.AmountDeltaU64
      orca_whirlpool_math.errors.ErrorCode)
    (h : orca_whirlpool_math.math.token_math.try_get_amount_delta_a
      p0 p1 L round_up = ok r) :
    (∃ v : U64, r = core.result.Result.Ok
        (orca_whirlpool_math.math.token_math.AmountDeltaU64.Valid v) ∧
      DeltaAChar v.val p0 p1 L round_up) ∨
    (∃ e, r = core.result.Result.Ok
        (orca_whirlpool_math.math.token_math.AmountDeltaU64.ExceedsMax e) ∧
      DeltaAExceeds p0 p1 L round_up) ∨
    (r = core.result.Result.Err
        orca_whirlpool_math.errors.ErrorCode.MultiplicationOverflow ∧
      2^192 ≤ L.val * (max p0.val p1.val - min p0.val p1.val)) := by
  rcases try_get_amount_delta_a_spec_cond p0 p1 L round_up
      (fun n d => div_spec n d round_up) hlo r h with
    ⟨v, hv, hc, hf⟩ | ⟨e, he, hc, hf⟩ | ⟨he, hbound⟩
  · exact Or.inl ⟨v, hv, hc, hf⟩
  · exact Or.inr (Or.inl ⟨e, he, hc, hf⟩)
  · exact Or.inr (Or.inr ⟨he, hbound⟩)

theorem get_amount_delta_a_spec (p0 p1 L : U128) (round_up : Bool)
    (hlo : 0 < min p0.val p1.val)
    (r : core.result.Result U64 orca_whirlpool_math.errors.ErrorCode)
    (h : orca_whirlpool_math.math.token_math.get_amount_delta_a
      p0 p1 L round_up = ok r) :
    (∃ v : U64, r = core.result.Result.Ok v ∧
      DeltaAChar v.val p0 p1 L round_up) ∨
    (∃ e, r = core.result.Result.Err e ∧
      DeltaAExceeds p0 p1 L round_up) ∨
    (r = core.result.Result.Err
        orca_whirlpool_math.errors.ErrorCode.MultiplicationOverflow ∧
      2^192 ≤ L.val * (max p0.val p1.val - min p0.val p1.val)) :=
  get_amount_delta_a_spec_cond p0 p1 L round_up
    (fun n d => div_spec n d round_up) hlo r h

theorem try_get_amount_fixed_delta_spec_a (pc pt L : U128)
    (exact_in a_to_b : Bool) (hcond : a_to_b = exact_in)
    (hlo : 0 < min pc.val pt.val)
    (r : core.result.Result
      orca_whirlpool_math.math.token_math.AmountDeltaU64
      orca_whirlpool_math.errors.ErrorCode)
    (h : orca_whirlpool_math.math.swap_math.try_get_amount_fixed_delta
      pc pt L exact_in a_to_b = ok r) :
    (∃ v : U64, r = core.result.Result.Ok
        (orca_whirlpool_math.math.token_math.AmountDeltaU64.Valid v) ∧
      DeltaAChar v.val pc pt L exact_in) ∨
    (∃ e, r = core.result.Result.Ok
        (orca_whirlpool_math.math.token_math.AmountDeltaU64.ExceedsMax e) ∧
      DeltaAExceeds pc pt L exact_in) ∨
    (r = core.result.Result.Err
        orca_whirlpool_math.errors.ErrorCode.MultiplicationOverflow ∧
      2^192 ≤ L.val * (max pc.val pt.val - min pc.val pt.val)) :=
  try_get_amount_fixed_delta_spec_a_cond pc pt L exact_in a_to_b hcond
    (fun n d => div_spec n d exact_in) hlo r h

theorem get_amount_fixed_delta_spec_a (pc pt L : U128)
    (exact_in a_to_b : Bool) (hcond : a_to_b = exact_in)
    (hlo : 0 < min pc.val pt.val)
    (r : core.result.Result U64 orca_whirlpool_math.errors.ErrorCode)
    (h : orca_whirlpool_math.math.swap_math.get_amount_fixed_delta
      pc pt L exact_in a_to_b = ok r) :
    (∃ v : U64, r = core.result.Result.Ok v ∧
      DeltaAChar v.val pc pt L exact_in) ∨
    (∃ e, r = core.result.Result.Err e ∧
      DeltaAExceeds pc pt L exact_in) ∨
    (r = core.result.Result.Err
        orca_whirlpool_math.errors.ErrorCode.MultiplicationOverflow ∧
      2^192 ≤ L.val * (max pc.val pt.val - min pc.val pt.val)) :=
  get_amount_fixed_delta_spec_a_cond pc pt L exact_in a_to_b hcond
    (fun n d => div_spec n d exact_in) hlo r h

theorem get_amount_unfixed_delta_spec_a (pc pt L : U128)
    (exact_in a_to_b : Bool) (hcond : a_to_b ≠ exact_in)
    (hlo : 0 < min pc.val pt.val)
    (r : core.result.Result U64 orca_whirlpool_math.errors.ErrorCode)
    (h : orca_whirlpool_math.math.swap_math.get_amount_unfixed_delta
      pc pt L exact_in a_to_b = ok r) :
    (∃ v : U64, r = core.result.Result.Ok v ∧
      DeltaAChar v.val pc pt L (¬exact_in)) ∨
    (∃ e, r = core.result.Result.Err e ∧
      DeltaAExceeds pc pt L (¬exact_in)) ∨
    (r = core.result.Result.Err
        orca_whirlpool_math.errors.ErrorCode.MultiplicationOverflow ∧
      2^192 ≤ L.val * (max pc.val pt.val - min pc.val pt.val)) :=
  get_amount_unfixed_delta_spec_a_cond pc pt L exact_in a_to_b hcond
    (fun n d => div_spec n d (¬exact_in)) hlo r h


-- ===== Stage 12 merge: get_next specs dari GetNextSpec.lean =====
-- div_round_up_if (U128), FromBChar/FromAChar, get_next_from_b/from_a,
-- dispatcher, direction, ceil/floorChar_unique. Duplikat sub_spec/lte_spec/
-- checked_shift_word_left_spec GetNextSpec dibuang (pakai Stage 11;
-- lte_spec Stage 11 satu iff, pemakaian disesuaikan). hdiv didischarge
-- div_spec Stage 10 (wrapper div_round_up_if_u256_spec tanpa asumsi).
theorem ceilChar_unique {v w N D : Nat} (hD : 0 < D)
    (hv : CeilChar v N D) (hw : CeilChar w N D) : v = w := by
  unfold CeilChar at hv hw
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · have hle : (v + 1) * D ≤ w * D := Nat.mul_le_mul h (le_refl D)
    have he : (v + 1) * D = v * D + D := by ring
    omega
  · have hle : (w + 1) * D ≤ v * D := Nat.mul_le_mul h (le_refl D)
    have he : (w + 1) * D = w * D + D := by ring
    omega

theorem floorChar_unique {v w N D : Nat} (hD : 0 < D)
    (hv : FloorChar v N D) (hw : FloorChar w N D) : v = w := by
  unfold FloorChar at hv hw
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · have hle : (v + 1) * D ≤ w * D := Nat.mul_le_mul h (le_refl D)
    omega
  · have hle : (w + 1) * D ≤ v * D := Nat.mul_le_mul h (le_refl D)
    omega

/-- `U256Muldiv.sub` eksak: `val z + val y = val x + c * 2^256`, `c ≤ 1`
    (borrow akhir). Korolari exact bila `val y ≤ val x`: `val z = val x - val y`. -/
@[step]

theorem div_round_up_if_spec (n d : U128) (round_up : Bool) :
    orca_whirlpool_math.math.bit_math.div_round_up_if n d round_up
    ⦃ r =>
      (d.val = 0 ∧ r = core.result.Result.Err
        orca_whirlpool_math.errors.ErrorCode.DivideByZero) ∨
      (d.val ≠ 0 ∧ ∃ v : U128,
        r = core.result.Result.Ok v ∧
        (round_up = true → CeilChar v.val n.val d.val) ∧
        (round_up = false → FloorChar v.val n.val d.val)) ⦄ := by
  unfold orca_whirlpool_math.math.bit_math.div_round_up_if
  by_cases hdval : d.val = 0
  · have hd : d = 0#u128 := by
      apply UScalar.eq_of_val_eq; simp [hdval]
    simp only [hd, ↓reduceIte, WP.spec_ok]
    exact Or.inl ⟨by simp, trivial⟩
  · have hd : ¬ d = 0#u128 := by
      intro h; apply hdval; rw [h]; rfl
    simp only [hd, ↓reduceIte]
    have hdpos : 0 < d.val := Nat.pos_of_ne_zero hdval
    step*
    · -- q + 1 tidak overflow: sisa > 0 memaksa q * d < n
      rename_i hi
      have hi0 : 0 < i.val := hi
      have hdm : n.val = q.val * d.val + i.val := by
        have h : n.val / d.val * d.val + n.val % d.val = n.val := by
          rw [Nat.mul_comm (n.val / d.val) d.val]
          exact Nat.div_add_mod n.val d.val
        rw [← q_post, ← i_post] at h; omega
      have hqd : q.val ≤ q.val * d.val := Nat.le_mul_of_pos_right _ hdpos
      have hnlt : n.val < 2^128 := n.hmax
      have hmaxval : U128.max = 2^128 - 1 := by simp [U128.max, U128.numBits]
      rw [hmaxval, show ((1#u128) : U128).val = 1 from rfl]
      omega
    · -- round_up, sisa > 0: ceil = q + 1
      rename_i hi
      have hi0 : 0 < i.val := hi
      refine Or.inr ⟨hdval, q1, rfl, ?_, ?_⟩
      · rw [q1_post, q_post]
        exact ceilChar_div_succ _ _ hdpos (by rw [← i_post]; exact hi0)
      · intro h; simp at h
    · -- round_up, sisa = 0: ceil = q
      rename_i hi
      have hi0 : i.val = 0 := by
        by_contra h; exact hi (Nat.pos_of_ne_zero h)
      refine Or.inr ⟨hdval, q, rfl, ?_, ?_⟩
      · rw [q_post]
        exact ceilChar_div_of_mod_eq_zero _ _ hdpos (by rw [← i_post]; exact hi0)
      · intro h; simp at h
    · -- tidak round_up: floor = q
      refine Or.inr ⟨hdval, q, rfl, ?_, ?_⟩
      · intro h; cases h
      · intro _
        rw [q_post]
        exact floorChar_div _ _ hdpos

/-- Karakterisasi eksak hasil `get_next_sqrt_price_from_b_round_down`:
    input ⇒ next = price + floor(amount·2^64 / L);
    output ⇒ next = price − ceil(amount·2^64 / L);
    Err persis pada L = 0 (DivideByZero) atau overflow/underflow U128. -/
def FromBChar (price liquidity : U128) (amount : U64) (input : Bool)
    (r : core.result.Result U128 orca_whirlpool_math.errors.ErrorCode) : Prop :=
  (liquidity.val = 0 ∧ r = core.result.Result.Err
    orca_whirlpool_math.errors.ErrorCode.DivideByZero) ∨
  (liquidity.val ≠ 0 ∧ ∃ next : U128, r = core.result.Result.Ok next ∧
    (input = true → price.val ≤ next.val ∧
      FloorChar (next.val - price.val) (amount.val * 2^64) liquidity.val) ∧
    (input = false → next.val ≤ price.val ∧
      CeilChar (price.val - next.val) (amount.val * 2^64) liquidity.val)) ∨
  (liquidity.val ≠ 0 ∧ r = core.result.Result.Err
      orca_whirlpool_math.errors.ErrorCode.SqrtPriceOutOfBounds ∧
    ((input = true ∧ ∃ v : Nat,
        FloorChar v (amount.val * 2^64) liquidity.val ∧
        2^128 ≤ price.val + v) ∨
     (input = false ∧ ∃ v : Nat,
        CeilChar v (amount.val * 2^64) liquidity.val ∧ price.val < v)))

/-- Karakterisasi eksak hasil `get_next_sqrt_price_from_a_round_up`:
    next = ceil(L·price·2^64 / (L·2^64 ± price·amount)) (+ input, − output),
    dibatasi [MIN, MAX] = [4295048016, 79226673515401279992447579055];
    Err persis pada overflow L·price ≥ 2^192, guard output
    L·2^64 ≤ price·amount, ceil ≥ 2^128, atau next di luar [MIN, MAX]. -/
def FromAChar (price liquidity : U128) (amount : U64) (input : Bool)
    (r : core.result.Result U128 orca_whirlpool_math.errors.ErrorCode) : Prop :=
  (amount.val = 0 ∧ r = core.result.Result.Ok price) ∨
  (amount.val ≠ 0 ∧ 2^192 ≤ liquidity.val * price.val ∧
    r = core.result.Result.Err
      orca_whirlpool_math.errors.ErrorCode.MultiplicationOverflow) ∨
  (amount.val ≠ 0 ∧ liquidity.val * price.val < 2^192 ∧ input = false ∧
    liquidity.val * 2^64 ≤ price.val * amount.val ∧
    r = core.result.Result.Err
      orca_whirlpool_math.errors.ErrorCode.DivideByZero) ∨
  (amount.val ≠ 0 ∧ liquidity.val * price.val < 2^192 ∧
    (input = true ∨ price.val * amount.val < liquidity.val * 2^64) ∧
    ∃ denom v : Nat,
      denom = (if input then liquidity.val * 2^64 + price.val * amount.val
               else liquidity.val * 2^64 - price.val * amount.val) ∧
      0 < denom ∧
      CeilChar v (liquidity.val * price.val * 2^64) denom ∧
      ((v < 4295048016 ∧ r = core.result.Result.Err
          orca_whirlpool_math.errors.ErrorCode.TokenMinSubceeded) ∨
       (79226673515401279992447579055 < v ∧ v < 2^128 ∧
          r = core.result.Result.Err
            orca_whirlpool_math.errors.ErrorCode.TokenMaxExceeded) ∨
       (∃ next : U128, r = core.result.Result.Ok next ∧ next.val = v ∧
          4295048016 ≤ next.val ∧
          next.val ≤ 79226673515401279992447579055 ∧
          (input = true → next.val ≤ price.val) ∧
          (input = false → price.val ≤ next.val)) ∨
       (2^128 ≤ v ∧ r = core.result.Result.Err
          orca_whirlpool_math.errors.ErrorCode.NumberDownCastError)))

theorem lift_spec {α : Type} (x : α) : (lift x : Result α) ⦃ y => y = x ⦄ := by
  simp [lift]

theorem shift_x64_spec (i : U128) (hi : i.val < 2^64) :
    (i <<< orca_whirlpool_math.math.bit_math.Q64_RESOLUTION)
    ⦃ y => y.val = i.val * 2^64 ⦄ := by
  step
  · unfold orca_whirlpool_math.math.bit_math.Q64_RESOLUTION; norm_num
  · rw [y_post]
    have hq : (orca_whirlpool_math.math.bit_math.Q64_RESOLUTION).val = 64 := by
      unfold orca_whirlpool_math.math.bit_math.Q64_RESOLUTION; rfl
    have hsize : U128.size = 2^128 := by rw [U128.size]; norm_num [U128.numBits]
    rw [hq, hsize, Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    have h := Nat.mul_lt_mul_of_pos_right hi (show 0 < 2^64 by positivity)
    norm_num at h ⊢
    omega

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

/-- `get_next_sqrt_price_from_b_round_down` eksak dua sisi (kondisional-dari-ok;
    fungsi ini total, tapi bentuk ini yang dipakai compute_swap). -/
theorem get_next_from_b_spec (price liquidity : U128) (amount : U64)
    (input : Bool)
    (r : core.result.Result U128 orca_whirlpool_math.errors.ErrorCode)
    (h : orca_whirlpool_math.math.token_math.get_next_sqrt_price_from_b_round_down
      price liquidity amount input = ok r) :
    FromBChar price liquidity amount input r := by
  unfold orca_whirlpool_math.math.token_math.get_next_sqrt_price_from_b_round_down at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  have hi_eq : i = UScalar.cast .U128 amount :=
      wp_ok (x := i) (lift_spec _) hi
  have hi_val : i.val = amount.val := by rw [hi_eq]; simp
  obtain ⟨ax64, hx, h⟩ := bind_eq_ok h
  have hx_val : ax64.val = amount.val * 2^64 := by
    have hspec := wp_ok (shift_x64_spec i (by rw [hi_val]; exact amount.hmax)) hx
    rwa [hi_val] at hspec
  obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
  have hr1spec := wp_ok (div_round_up_if_spec ax64 liquidity (!input)) hr1
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  have hcf_eq := wp_ok
    (core.result.Result.Insts.CoreOpsTry.branch.step_spec r1) hcf
  cases hr1spec with
  | inl hzero =>
    obtain ⟨hL, hr1eq⟩ := hzero
    subst hr1eq
    simp only [] at hcf_eq
    subst hcf_eq
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
    exact Or.inl ⟨hL, by simpa using h.symm⟩
  | inr hpos =>
    obtain ⟨hL, v, hr1eq, hceil, hfloor⟩ := hpos
    subst hr1eq
    simp only [] at hcf_eq
    subst hcf_eq
    dsimp only at h
    cases input with
    | true =>
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      have ho_eq : o = U128.checked_add price v := wp_ok (x := o) (lift_spec _) ho
      have hspec := U128.checked_add_bv_spec price v
      cases hoption : U128.checked_add price v with
      | none =>
        rw [hoption] at hspec ho_eq
        subst ho_eq
        simp only [core.option.Option.ok_or_none] at h
        refine Or.inr (Or.inr ⟨hL, by simpa using h.symm, Or.inl ⟨rfl, v.val, ?_, ?_⟩⟩)
        · have hf := hfloor rfl
          rwa [hx_val] at hf
        · have hmax : U128.max = 2^128 - 1 := by simp [U128.max, U128.numBits]
          omega
      | some next =>
        rw [hoption] at hspec ho_eq
        subst ho_eq
        simp only [core.option.Option.ok_or_some] at h
        refine Or.inr (Or.inl ⟨hL, next, by simpa using h.symm, fun _ => ⟨by omega, ?_⟩,
          fun hf => by simp at hf⟩)
        have hdiff : next.val - price.val = v.val := by omega
        rw [hdiff]
        have hf := hfloor rfl
        rwa [hx_val] at hf
    | false =>
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      have ho_eq : o = U128.checked_sub price v := wp_ok (x := o) (lift_spec _) ho
      have hspec := U128.checked_sub_bv_spec price v
      cases hoption : U128.checked_sub price v with
      | none =>
        rw [hoption] at hspec ho_eq
        subst ho_eq
        simp only [core.option.Option.ok_or_none] at h
        refine Or.inr (Or.inr ⟨hL, by simpa using h.symm, Or.inr ⟨rfl, v.val, ?_, hspec⟩⟩)
        have hc := hceil rfl
        rwa [hx_val] at hc
      | some next =>
        rw [hoption] at hspec ho_eq
        subst ho_eq
        simp only [core.option.Option.ok_or_some] at h
        refine Or.inr (Or.inl ⟨hL, next, by simpa using h.symm, fun hf => by simp at hf,
          fun _ => ⟨by omega, ?_⟩⟩)
        have hdiff : price.val - next.val = v.val := by omega
        rw [hdiff]
        have hc := hceil rfl
        rwa [hx_val] at hc

/-- `get_next_sqrt_price_from_a_round_up` eksak dua sisi, kondisional pada
    `0 < price` (DivSpecGen didischarge `div_spec` Stage 10 via
    wrapper `div_round_up_if_u256_spec`) dan `0 < price` (price = 0 ∧ L = 0 ∧ input membuat denominator 0 dan div
    fail; di compute_swap price ≥ MIN > 0). -/
theorem get_next_from_a_spec
    (price liquidity : U128) (amount : U64) (input : Bool)
    (hprice : 0 < price.val)
    (r : core.result.Result U128 orca_whirlpool_math.errors.ErrorCode)
    (h : orca_whirlpool_math.math.token_math.get_next_sqrt_price_from_a_round_up
      price liquidity amount input = ok r) :
    FromAChar price liquidity amount input r := by
  have hmin_val :
      (orca_whirlpool_math.math.tick_math.MIN_SQRT_PRICE_X64).val = 4295048016 := by
    unfold orca_whirlpool_math.math.tick_math.MIN_SQRT_PRICE_X64; rfl
  have hmax_val : (orca_whirlpool_math.math.tick_math.MAX_SQRT_PRICE_X64).val =
      79226673515401279992447579055 := by
    unfold orca_whirlpool_math.math.tick_math.MAX_SQRT_PRICE_X64; rfl
  have hL128 : liquidity.val < 2^128 := liquidity.hmax
  have hP128 : price.val < 2^128 := price.hmax
  have hA64 : amount.val < 2^64 := amount.hmax
  have hLA : liquidity.val * 2^64 < 2^192 := by
    have hh := Nat.mul_lt_mul_of_pos_right hL128 (show 0 < 2^64 by positivity)
    norm_num at hh ⊢; omega
  unfold orca_whirlpool_math.math.token_math.get_next_sqrt_price_from_a_round_up at h
  by_cases hamt0 : amount = 0#u64
  · simp only [hamt0, ↓reduceIte] at h
    exact Or.inl ⟨by simp [hamt0], by simpa using h.symm⟩
  · have hamt : amount.val ≠ 0 := by
      intro hc; apply hamt0; apply UScalar.eq_of_val_eq; simp [hc]
    have hamtpos : 0 < amount.val := Nat.pos_of_ne_zero hamt
    have hPA : price.val * amount.val < 2^192 := by
      have h1 : price.val * amount.val < price.val * 2^64 :=
        Nat.mul_lt_mul_of_pos_left hA64 hprice
      have h2 : price.val * 2^64 < 2^192 := by
        have hh := Nat.mul_lt_mul_of_pos_right hP128 (show 0 < 2^64 by positivity)
        norm_num at hh ⊢; omega
      omega
    simp only [hamt0, ↓reduceIte] at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    have hi_eq : i = UScalar.cast .U128 amount :=
      wp_ok (x := i) (lift_spec _) hi
    have hi_val : i.val = amount.val := by rw [hi_eq]; simp
    obtain ⟨product, hprod, h⟩ := bind_eq_ok h
    have hprod_val : val256 product = price.val * amount.val := by
      have hh := wp_ok (mul_u256_spec price i) hprod
      rwa [hi_val] at hh
    obtain ⟨um, hum, h⟩ := bind_eq_ok h
    have hum_val : val256 um = liquidity.val * price.val :=
      wp_ok (x := um) (mul_u256_spec liquidity price) hum
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have ho_spec := wp_ok (checked_shift_word_left_spec um) ho
    obtain ⟨rres, hres, h⟩ := bind_eq_ok h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    have hcf_eq := wp_ok
      (core.result.Result.Insts.CoreOpsTry.branch.step_spec rres) hcf
    cases ho_spec with
    | inr hnone =>
      obtain ⟨hw3, ho_eq⟩ := hnone
      subst ho_eq
      have hrres : rres = core.result.Result.Err
          orca_whirlpool_math.errors.ErrorCode.MultiplicationOverflow := by
        simpa [core.option.Option.ok_or_none] using hres.symm
      subst hrres
      simp only [] at hcf_eq
      subst hcf_eq
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
      refine Or.inr (Or.inl ⟨hamt, ?_, by simpa using h.symm⟩)
      have hw3pos : 0 < word um 3 := Nat.pos_of_ne_zero hw3
      have hge : 2^192 ≤ word um 3 * 2^192 :=
        Nat.le_mul_of_pos_left _ hw3pos
      unfold val256 at hum_val
      omega
    | inl hsome =>
      obtain ⟨hw3, val, ho_eq, hval_eq⟩ := hsome
      subst ho_eq
      have hrres : rres = core.result.Result.Ok val := by
        simpa [core.option.Option.ok_or_some] using hres.symm
      subst hrres
      simp only [] at hcf_eq
      subst hcf_eq
      dsimp only at h
      have hval : val256 val = liquidity.val * price.val * 2^64 := by
        rw [hval_eq, hum_val]
      have hlt192 : liquidity.val * price.val < 2^192 := by
        have hw0 := word_lt um 0
        have hw1 := word_lt um 1
        have hw2 := word_lt um 2
        have hb1 : word um 1 * 2^64 < 2^128 := by
          have hh := Nat.mul_lt_mul_of_pos_right hw1 (show 0 < 2^64 by positivity)
          norm_num at hh ⊢; omega
        have hb2 : word um 2 * 2^128 < 2^192 := by
          have hh := Nat.mul_lt_mul_of_pos_right hw2 (show 0 < 2^128 by positivity)
          norm_num at hh ⊢; omega
        unfold val256 at hum_val
        rw [hw3] at hum_val
        omega
      obtain ⟨um1, hum1, h⟩ := bind_eq_ok h
      have hum1_val : val256 um1 = liquidity.val := by
        have hh := (wp_ok (new_spec 0#u128 liquidity) hum1).1
        simpa using hh
      obtain ⟨lsl, hlsl, h⟩ := bind_eq_ok h
      have hlsl_val : val256 lsl = liquidity.val * 2^64 := by
        have hh := (wp_ok (shift_word_left_spec um1) hlsl).2.2
        rw [hum1_val] at hh
        rw [hh, Nat.mod_eq_of_lt]
        omega
      -- ekor bersama: div_round_up_if_u256 + cek MIN/MAX
      have tail : ∀ (denominator : U256) (denomNat : Nat)
          (r0 : core.result.Result U128 orca_whirlpool_math.errors.ErrorCode),
          val256 denominator = denomNat → 0 < denomNat →
          denomNat = (if input then liquidity.val * 2^64 + price.val * amount.val
                      else liquidity.val * 2^64 - price.val * amount.val) →
          (∀ v : Nat, CeilChar v (liquidity.val * price.val * 2^64) denomNat →
            (input = true → v ≤ price.val) ∧
            (input = false → price.val ≤ v)) →
          (input = true ∨ price.val * amount.val < liquidity.val * 2^64) →
          ∀ r1 : core.result.Result U128 orca_whirlpool_math.errors.ErrorCode,
          orca_whirlpool_math.math.bit_math.div_round_up_if_u256
              val denominator true = ok r1 →
          (∀ v : U128, r1 = core.result.Result.Ok v →
            r0 = if v.val < 4295048016 then core.result.Result.Err
                    orca_whirlpool_math.errors.ErrorCode.TokenMinSubceeded
                 else if 79226673515401279992447579055 < v.val then
                    core.result.Result.Err
                      orca_whirlpool_math.errors.ErrorCode.TokenMaxExceeded
                 else core.result.Result.Ok v) →
          (∀ e : orca_whirlpool_math.errors.ErrorCode,
            r1 = core.result.Result.Err e → r0 = core.result.Result.Err e) →
          FromAChar price liquidity amount input r0 := by
        intro denominator denomNat r0 hden hdenpos hdeneq hdir hguard r1 hr1 hOk hErr
        have hspec := div_round_up_if_u256_spec val denominator true
          (by rw [hden]; omega) r1 hr1
        cases hspec with
        | inl hok =>
          obtain ⟨v, hr1eq, hceil, -⟩ := hok
          have hchar := hceil rfl
          rw [hval, hden] at hchar
          rw [hOk v hr1eq]
          refine Or.inr (Or.inr (Or.inr ⟨hamt, hlt192, hguard, denomNat, v.val,
            hdeneq, hdenpos, hchar, ?_⟩))
          by_cases hmin : v.val < 4295048016
          · simp only [hmin, ↓reduceIte]
            exact Or.inl ⟨trivial, trivial⟩
          · by_cases hmax : 79226673515401279992447579055 < v.val
            · simp only [hmin, hmax, ↓reduceIte]
              exact Or.inr (Or.inl ⟨trivial, v.hmax, trivial⟩)
            · simp only [hmin, hmax, ↓reduceIte]
              exact Or.inr (Or.inr (Or.inl ⟨v, rfl, rfl, by omega, by omega,
                (hdir v.val hchar).1, (hdir v.val hchar).2⟩))
        | inr herr =>
          obtain ⟨hr1eq, hcond⟩ := herr
          rw [hErr _ hr1eq]
          have hlt : (2^128 - 1) * val256 denominator < val256 val :=
            (hcond.resolve_left (by simp)).2
          rw [hval, hden] at hlt
          by_cases hmod : (liquidity.val * price.val * 2^64) % denomNat = 0
          · refine Or.inr (Or.inr (Or.inr ⟨hamt, hlt192, hguard, denomNat,
              (liquidity.val * price.val * 2^64) / denomNat, hdeneq, hdenpos,
              ceilChar_div_of_mod_eq_zero _ _ hdenpos hmod,
              Or.inr (Or.inr (Or.inr ⟨?_, rfl⟩))⟩))
            by_contra hc
            push_neg at hc
            have hN : liquidity.val * price.val * 2^64 =
                ((liquidity.val * price.val * 2^64) / denomNat) * denomNat :=
              (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm
            have hle : ((liquidity.val * price.val * 2^64) / denomNat) * denomNat
                ≤ (2^128 - 1) * denomNat :=
              Nat.mul_le_mul (by omega) (le_refl _)
            omega
          · have hmodpos : 0 < (liquidity.val * price.val * 2^64) % denomNat :=
              Nat.pos_of_ne_zero hmod
            have hchar := ceilChar_div_succ
              (liquidity.val * price.val * 2^64) denomNat hdenpos hmodpos
            refine Or.inr (Or.inr (Or.inr ⟨hamt, hlt192, hguard, denomNat,
              (liquidity.val * price.val * 2^64) / denomNat + 1, hdeneq, hdenpos,
              hchar, Or.inr (Or.inr (Or.inr ⟨?_, rfl⟩))⟩))
            by_contra hc
            push_neg at hc
            have hle : ((liquidity.val * price.val * 2^64) / denomNat + 1) * denomNat
                ≤ (2^128 - 1) * denomNat :=
              Nat.mul_le_mul (by omega) (le_refl _)
            unfold CeilChar at hchar
            omega
      -- pembaca ekor dari hipotesis ok
      have read_tail : ∀ (r1 : core.result.Result U128
              orca_whirlpool_math.errors.ErrorCode),
          (do let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                if val1 < orca_whirlpool_math.math.tick_math.MIN_SQRT_PRICE_X64
                then ok (core.result.Result.Err
                  orca_whirlpool_math.errors.ErrorCode.TokenMinSubceeded)
                else if val1 > orca_whirlpool_math.math.tick_math.MAX_SQRT_PRICE_X64
                then ok (core.result.Result.Err
                  orca_whirlpool_math.errors.ErrorCode.TokenMaxExceeded)
                else ok (core.result.Result.Ok val1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Std.U128
                  (core.convert.FromSame orca_whirlpool_math.errors.ErrorCode)
                  residual) = ok r →
          (∀ v : U128, r1 = core.result.Result.Ok v →
            r = if v.val < 4295048016 then core.result.Result.Err
                    orca_whirlpool_math.errors.ErrorCode.TokenMinSubceeded
                 else if 79226673515401279992447579055 < v.val then
                    core.result.Result.Err
                      orca_whirlpool_math.errors.ErrorCode.TokenMaxExceeded
                 else core.result.Result.Ok v) ∧
          (∀ e : orca_whirlpool_math.errors.ErrorCode,
            r1 = core.result.Result.Err e → r = core.result.Result.Err e) := by
        intro r1 hr1
        obtain ⟨cf1, hcf1, hr1⟩ := bind_eq_ok hr1
        have hcf1_eq := wp_ok
          (core.result.Result.Insts.CoreOpsTry.branch.step_spec r1) hcf1
        constructor
        · intro v hv
          subst hv
          simp only [] at hcf1_eq
          subst hcf1_eq
          dsimp only at hr1
          by_cases hmin : v.val < 4295048016
          · have hmin' : v.val <
                (orca_whirlpool_math.math.tick_math.MIN_SQRT_PRICE_X64).val := by
              rw [hmin_val]; exact hmin
            simp [hmin'] at hr1
            simp [hmin]
            exact hr1.symm
          · have hmin' : ¬ v.val <
                (orca_whirlpool_math.math.tick_math.MIN_SQRT_PRICE_X64).val := by
              rw [hmin_val]; exact hmin
            by_cases hmax : 79226673515401279992447579055 < v.val
            · have hmax' :
                  (orca_whirlpool_math.math.tick_math.MAX_SQRT_PRICE_X64).val <
                    v.val := by
                rw [hmax_val]; exact hmax
              simp [hmin', hmax'] at hr1
              simp [hmin, hmax]
              exact hr1.symm
            · have hmax' : ¬
                  (orca_whirlpool_math.math.tick_math.MAX_SQRT_PRICE_X64).val <
                    v.val := by
                rw [hmax_val]; exact hmax
              simp [hmin', hmax'] at hr1
              simp [hmin, hmax]
              exact hr1.symm
        · intro e he
          subst he
          simp only [] at hcf1_eq
          subst hcf1_eq
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at hr1
          exact by simpa using hr1.symm
      cases input with
      | true =>
        obtain ⟨denominator, hden_bind, h⟩ := bind_eq_ok h
        change orca_whirlpool_math.math.u256_math.U256Muldiv.add lsl product =
          ok denominator at hden_bind
        have hden_val : val256 denominator =
            liquidity.val * 2^64 + price.val * amount.val := by
          have hh := wp_ok (x := denominator) (add_spec lsl product) hden_bind
          rw [hlsl_val, hprod_val] at hh
          rw [hh]
          apply Nat.mod_eq_of_lt
          exact Nat.lt_trans (Nat.add_lt_add hLA hPA) (by norm_num)
        obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
        have hread := read_tail r1 h
        refine tail denominator _ r hden_val ?_ rfl ?_ (Or.inl rfl) r1 hr1
          hread.1 hread.2
        · have hpos : 0 < price.val * amount.val := Nat.mul_pos hprice hamtpos
          omega
        · intro v hchar
          refine ⟨fun _ => ?_, fun hf => by simp at hf⟩
          by_contra hc
          push_neg at hc
          have h1 : (price.val + 1) *
                (liquidity.val * 2^64 + price.val * amount.val) ≤
              v * (liquidity.val * 2^64 + price.val * amount.val) :=
            Nat.mul_le_mul hc (le_refl _)
          have hexp : (price.val + 1) *
                (liquidity.val * 2^64 + price.val * amount.val) =
              price.val * (liquidity.val * 2^64) +
                price.val * (price.val * amount.val) +
                (liquidity.val * 2^64 + price.val * amount.val) := by ring
          have hN : liquidity.val * price.val * 2^64 =
              price.val * (liquidity.val * 2^64) := by ring
          unfold CeilChar at hchar
          omega
      | false =>
        obtain ⟨b, hb, h⟩ := bind_eq_ok h
        have hb_spec := wp_ok (lte_spec lsl product) hb
        rw [hlsl_val, hprod_val] at hb_spec
        cases hb_eq : b with
        | true =>
          simp only [hb_eq, ↓reduceIte] at h
          exact Or.inr (Or.inr (Or.inl ⟨hamt, hlt192, rfl,
            hb_spec.mp hb_eq, by simpa using h.symm⟩))
        | false =>
          simp only [hb_eq, ↓reduceIte] at h
          have hguard : price.val * amount.val < liquidity.val * 2^64 := by
            by_contra hc
            push_neg at hc
            rw [hb_spec.mpr hc] at hb_eq
            simp at hb_eq
          obtain ⟨denominator, hden_bind, h⟩ := bind_eq_ok h
          change orca_whirlpool_math.math.u256_math.U256Muldiv.sub lsl product =
            ok denominator at hden_bind
          have hden_val : val256 denominator =
              liquidity.val * 2^64 - price.val * amount.val := by
            obtain ⟨c, hc, hsub⟩ := wp_ok (x := denominator) (sub_spec lsl product) hden_bind
            rw [hlsl_val, hprod_val] at hsub
            have hden_lt := val256_lt denominator
            omega
          obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
          have hread := read_tail r1 h
          refine tail denominator _ r hden_val (by omega) rfl ?_
            (Or.inr hguard) r1 hr1 hread.1 hread.2
          intro v hchar
          refine ⟨fun hf => by simp at hf, fun _ => ?_⟩
          by_contra hc
          push_neg at hc
          have hpos : 0 < price.val * amount.val := Nat.mul_pos hprice hamtpos
          have e1 : v * (liquidity.val * 2^64 - price.val * amount.val) +
                v * (price.val * amount.val) = v * (liquidity.val * 2^64) := by
            rw [← Nat.mul_add]
            congr 1
            omega
          have e2 : (v + 1) * (liquidity.val * 2^64) ≤
              price.val * (liquidity.val * 2^64) :=
            Nat.mul_le_mul (by omega) (le_refl _)
          have e3 : (v + 1) * (liquidity.val * 2^64) =
              v * (liquidity.val * 2^64) + liquidity.val * 2^64 := by ring
          have hN : liquidity.val * price.val * 2^64 =
              price.val * (liquidity.val * 2^64) := by ring
          unfold CeilChar at hchar
          omega

/-- Dispatcher `get_next_sqrt_price`: input = a_to_b ⇒ from_a, else from_b. -/
theorem get_next_sqrt_price_spec
    (price liquidity : U128) (amount : U64) (input a_to_b : Bool)
    (hprice : 0 < price.val)
    (r : core.result.Result U128 orca_whirlpool_math.errors.ErrorCode)
    (h : orca_whirlpool_math.math.token_math.get_next_sqrt_price
      price liquidity amount input a_to_b = ok r) :
    (input = a_to_b → FromAChar price liquidity amount input r) ∧
    (input ≠ a_to_b → FromBChar price liquidity amount input r) := by
  unfold orca_whirlpool_math.math.token_math.get_next_sqrt_price at h
  constructor
  · intro hcond
    rw [if_pos hcond] at h
    exact get_next_from_a_spec price liquidity amount input hprice r h
  · intro hcond
    rw [if_neg hcond] at h
    exact get_next_from_b_spec price liquidity amount input r h

/-- Arah gabungan yang dibutuhkan theorem: a_to_b ⇒ next ≤ price,
    ¬a_to_b ⇒ price ≤ next (4 kombinasi input × a_to_b). -/
theorem get_next_direction
    (price liquidity : U128) (amount : U64) (input a_to_b : Bool)
    (hprice : 0 < price.val) (next : U128)
    (h : orca_whirlpool_math.math.token_math.get_next_sqrt_price
      price liquidity amount input a_to_b =
        ok (core.result.Result.Ok next)) :
    (a_to_b = true → next.val ≤ price.val) ∧
    (a_to_b = false → price.val ≤ next.val) := by
  have hspec := get_next_sqrt_price_spec price liquidity amount input
    a_to_b hprice (core.result.Result.Ok next) h
  by_cases hcond : input = a_to_b
  · have hA := hspec.1 hcond
    rcases hA with ⟨-, hnext⟩ | ⟨-, -, herr⟩ | ⟨-, -, -, -, herr⟩ |
      ⟨-, -, -, denom, v, -, -, -, hcases⟩
    · simp only [core.result.Result.Ok.injEq] at hnext
      subst hnext
      constructor <;> intro _ <;> omega
    · simp at herr
    · simp at herr
    · rcases hcases with ⟨-, herr⟩ | ⟨-, -, herr⟩ |
        ⟨next', hnext, -, -, -, hdir1, hdir2⟩ | ⟨-, herr⟩
      · simp at herr
      · simp at herr
      · simp only [core.result.Result.Ok.injEq] at hnext
        subst hnext
        cases input <;> cases a_to_b <;> simp_all
      · simp at herr
  · have hB := hspec.2 hcond
    rcases hB with ⟨-, herr⟩ | ⟨-, next', hnext, hdir1, hdir2⟩ |
      ⟨-, herr, -⟩
    · simp at herr
    · simp only [core.result.Result.Ok.injEq] at hnext
      subst hnext
      cases input <;> cases a_to_b <;> simp_all
    · simp at herr


-- ===== Stage 12 chunk: AmountDeltaU64 value/exceeds_max/lte (RECON §2) =====
theorem amountDelta_value_valid (v : U64) :
    orca_whirlpool_math.math.token_math.AmountDeltaU64.value
      (orca_whirlpool_math.math.token_math.AmountDeltaU64.Valid v) = ok v := rfl

theorem amountDelta_value_exceeds
    (e : orca_whirlpool_math.errors.ErrorCode) :
    orca_whirlpool_math.math.token_math.AmountDeltaU64.value
      (orca_whirlpool_math.math.token_math.AmountDeltaU64.ExceedsMax e)
      = fail Aeneas.Std.Error.panic := rfl

/-- `value` ok persis pada `Valid`, dan hasilnya nilai itu. -/
theorem amountDelta_value_spec
    (self : orca_whirlpool_math.math.token_math.AmountDeltaU64) (v : U64) :
    orca_whirlpool_math.math.token_math.AmountDeltaU64.value self = ok v ↔
      self = orca_whirlpool_math.math.token_math.AmountDeltaU64.Valid v := by
  cases self with
  | Valid w =>
    constructor
    · intro h
      have : w = v := Result.ok_injective h
      rw [this]
    · intro h
      cases h
      rfl
  | ExceedsMax e =>
    constructor
    · intro h
      simp [orca_whirlpool_math.math.token_math.AmountDeltaU64.value] at h
    · intro h
      cases h

theorem amountDelta_exceeds_max_valid (v : U64) :
    orca_whirlpool_math.math.token_math.AmountDeltaU64.exceeds_max
      (orca_whirlpool_math.math.token_math.AmountDeltaU64.Valid v)
      = ok false := rfl

theorem amountDelta_exceeds_max_exceeds
    (e : orca_whirlpool_math.errors.ErrorCode) :
    orca_whirlpool_math.math.token_math.AmountDeltaU64.exceeds_max
      (orca_whirlpool_math.math.token_math.AmountDeltaU64.ExceedsMax e)
      = ok true := rfl

/-- `exceeds_max` dua arah persis konstruktor. -/
theorem amountDelta_exceeds_max_spec
    (self : orca_whirlpool_math.math.token_math.AmountDeltaU64) :
    (orca_whirlpool_math.math.token_math.AmountDeltaU64.exceeds_max self
        = ok true ↔
      ∃ e, self =
        orca_whirlpool_math.math.token_math.AmountDeltaU64.ExceedsMax e) ∧
    (orca_whirlpool_math.math.token_math.AmountDeltaU64.exceeds_max self
        = ok false ↔
      ∃ v, self =
        orca_whirlpool_math.math.token_math.AmountDeltaU64.Valid v) := by
  cases self with
  | Valid v =>
    constructor
    · constructor
      · intro h; have h' := Result.ok_injective h; cases h'
      · rintro ⟨e, h⟩; cases h
    · constructor
      · intro _; exact ⟨v, rfl⟩
      · intro _; rfl
  | ExceedsMax e =>
    constructor
    · constructor
      · intro _; exact ⟨e, rfl⟩
      · intro _; rfl
    · constructor
      · intro h; have h' := Result.ok_injective h; cases h'
      · rintro ⟨v, h⟩; cases h

theorem amountDelta_lte_valid (v other : U64) :
    orca_whirlpool_math.math.token_math.AmountDeltaU64.lte
      (orca_whirlpool_math.math.token_math.AmountDeltaU64.Valid v) other
      = ok (decide (v.val ≤ other.val)) := rfl

theorem amountDelta_lte_exceeds
    (e : orca_whirlpool_math.errors.ErrorCode) (other : U64) :
    orca_whirlpool_math.math.token_math.AmountDeltaU64.lte
      (orca_whirlpool_math.math.token_math.AmountDeltaU64.ExceedsMax e) other
      = ok false := rfl

/-- `lte` dua arah: true persis `Valid v` dengan `v ≤ other`;
    false persis `ExceedsMax` atau `Valid v` dengan `other < v`.
    Ini bentuk yang dipakai compute_swap (cabang dapat / tidak dapat). -/
theorem amountDelta_lte_spec
    (self : orca_whirlpool_math.math.token_math.AmountDeltaU64)
    (other : U64) :
    (orca_whirlpool_math.math.token_math.AmountDeltaU64.lte self other
        = ok true ↔
      ∃ v, self =
          orca_whirlpool_math.math.token_math.AmountDeltaU64.Valid v ∧
        v.val ≤ other.val) ∧
    (orca_whirlpool_math.math.token_math.AmountDeltaU64.lte self other
        = ok false ↔
      (∃ e, self =
          orca_whirlpool_math.math.token_math.AmountDeltaU64.ExceedsMax e) ∨
      ∃ v, self =
          orca_whirlpool_math.math.token_math.AmountDeltaU64.Valid v ∧
        other.val < v.val) := by
  cases self with
  | Valid v =>
    rw [amountDelta_lte_valid]
    constructor
    · constructor
      · intro h
        have hv : decide (v.val ≤ other.val) = true := Result.ok_injective h
        exact ⟨v, rfl, of_decide_eq_true hv⟩
      · rintro ⟨w, h, hle⟩
        injection h with h'
        subst h'
        simp [hle]
    · constructor
      · intro h
        have hv : decide (v.val ≤ other.val) = false := Result.ok_injective h
        refine Or.inr ⟨v, rfl, ?_⟩
        by_contra hc
        push_neg at hc
        simp [hc] at hv
      · rintro (⟨e, h⟩ | ⟨w, h, hlt⟩)
        · cases h
        · injection h with h'
          subst h'
          simp [show ¬ v.val ≤ other.val by omega]
  | ExceedsMax e =>
    rw [amountDelta_lte_exceeds]
    constructor
    · constructor
      · intro h; have h' := Result.ok_injective h; cases h'
      · rintro ⟨v, h, -⟩; cases h
    · constructor
      · intro _
        exact Or.inl ⟨e, rfl⟩
      · intro _
        rfl

-- ===== Stage 12 chunk: monotonisitas + invers delta↔get_next (RECON §6d) =====
-- Semua lemma Nat murni atas FloorChar/CeilChar. Q digeneralisasi
-- (pemakai: Q = 2^64). Bentuk hipotesis target "exceeds" (A*D < N untuk
-- ceil, (A+1)*D ≤ N untuk floor) mencakup Valid v > A maupun ExceedsMax
-- (A ≤ 2^64-1 di compute_swap), lihat ceilChar_gt_iff/floorChar_gt_iff.

/-- CeilChar: `A < v` persis `A * D < N`. -/
theorem ceilChar_gt_iff {v A N D : Nat} (hD : 0 < D)
    (hv : CeilChar v N D) : A < v ↔ A * D < N := by
  unfold CeilChar at hv
  constructor
  · intro h
    have hle : (A + 1) * D ≤ v * D := Nat.mul_le_mul h (le_refl D)
    have he : (A + 1) * D = A * D + D := by ring
    omega
  · intro h
    by_contra hc
    push_neg at hc
    have hle : v * D ≤ A * D := Nat.mul_le_mul hc (le_refl D)
    omega

/-- FloorChar: `A < v` persis `(A + 1) * D ≤ N`. -/
theorem floorChar_gt_iff {v A N D : Nat} (hD : 0 < D)
    (hv : FloorChar v N D) : A < v ↔ (A + 1) * D ≤ N := by
  unfold FloorChar at hv
  constructor
  · intro h
    have hle : (A + 1) * D ≤ v * D := Nat.mul_le_mul h (le_refl D)
    omega
  · intro h
    by_contra hc
    push_neg at hc
    have hle : (v + 1) * D ≤ (A + 1) * D :=
      Nat.mul_le_mul (by omega) (le_refl D)
    omega

/-- Monotonisitas ceil terhadap pembilang (penyebut sama). -/
theorem ceilChar_mono_N {v w N M D : Nat} (hD : 0 < D)
    (hv : CeilChar v N D) (hw : CeilChar w M D) (hNM : N ≤ M) : v ≤ w := by
  unfold CeilChar at hv hw
  by_contra hc
  push_neg at hc
  have hle : (w + 1) * D ≤ v * D := Nat.mul_le_mul hc (le_refl D)
  have he : (w + 1) * D = w * D + D := by ring
  omega

/-- Monotonisitas floor terhadap pembilang (penyebut sama). -/
theorem floorChar_mono_N {v w N M D : Nat} (hD : 0 < D)
    (hv : FloorChar v N D) (hw : FloorChar w M D) (hNM : N ≤ M) : v ≤ w := by
  unfold FloorChar at hv hw
  by_contra hc
  push_neg at hc
  have hle : (w + 1) * D ≤ v * D := Nat.mul_le_mul hc (le_refl D)
  omega

/-- Monotonisitas ceil lintas penyebut via perkalian silang
    `N * D' ≤ M * D` (rasio N/D ≤ M/D'). -/
theorem ceilChar_mono_cross {v w N M D E : Nat} (hD : 0 < D) (hE : 0 < E)
    (hv : CeilChar v N D) (hw : CeilChar w M E)
    (hcross : N * E ≤ M * D) : v ≤ w := by
  unfold CeilChar at hv hw
  by_contra hc
  push_neg at hc
  -- v * D < N + D, kali E; M ≤ w * E, kali D; (w+1) * D * E ≤ v * D * E
  have h1 : (v * D) * E < (N + D) * E :=
    Nat.mul_lt_mul_of_pos_right hv.2 hE
  have h2 : M * D ≤ (w * E) * D := Nat.mul_le_mul_right D hw.1
  have h3 : ((w + 1) * D) * E ≤ (v * D) * E :=
    Nat.mul_le_mul_right E (Nat.mul_le_mul hc (le_refl D))
  have e1 : (N + D) * E = N * E + D * E := by ring
  have e2 : (w * E) * D = w * D * E := by ring
  have e3 : ((w + 1) * D) * E = w * D * E + D * E := by ring
  have hDE : 0 < D * E := Nat.mul_pos hD hE
  omega

/-- Monotonisitas floor lintas penyebut via perkalian silang. -/
theorem floorChar_mono_cross {v w N M D E : Nat} (hD : 0 < D) (hE : 0 < E)
    (hv : FloorChar v N D) (hw : FloorChar w M E)
    (hcross : N * E ≤ M * D) : v ≤ w := by
  unfold FloorChar at hv hw
  by_contra hc
  push_neg at hc
  have h1 : (v * D) * E ≤ N * E := Nat.mul_le_mul_right E hv.1
  have h2 : M * D < ((w + 1) * E) * D :=
    Nat.mul_lt_mul_of_pos_right hw.2 hD
  have h3 : ((w + 1) * D) * E ≤ (v * D) * E :=
    Nat.mul_le_mul_right E (Nat.mul_le_mul hc (le_refl D))
  have e2 : ((w + 1) * E) * D = (w + 1) * D * E := by ring
  have e3 : ((w + 1) * D) * E = (w + 1) * D * E := by ring
  omega

/-- Monotonisitas delta_b ceil: interval melebar (diff naik) ⇒ nilai naik. -/
theorem deltaB_ceil_mono {v w L d1 d2 Q : Nat} (hQ : 0 < Q) (hd : d1 ≤ d2)
    (hv : CeilChar v (L * d1) Q) (hw : CeilChar w (L * d2) Q) : v ≤ w :=
  ceilChar_mono_N hQ hv hw (Nat.mul_le_mul_left L hd)

/-- Monotonisitas delta_b floor: interval melebar (diff naik) ⇒ nilai naik. -/
theorem deltaB_floor_mono {v w L d1 d2 Q : Nat} (hQ : 0 < Q) (hd : d1 ≤ d2)
    (hv : FloorChar v (L * d1) Q) (hw : FloorChar w (L * d2) Q) : v ≤ w :=
  floorChar_mono_N hQ hv hw (Nat.mul_le_mul_left L hd)

/-- Monotonisitas delta_a sisi hi (lo tetap, hi naik), ceil. -/
theorem deltaA_ceil_mono_hi {v w L lo hi1 hi2 Q : Nat}
    (hlo : 0 < lo) (h1 : lo ≤ hi1) (h2 : hi1 ≤ hi2)
    (hv : CeilChar v (L * (hi1 - lo) * Q) (hi1 * lo))
    (hw : CeilChar w (L * (hi2 - lo) * Q) (hi2 * lo)) : v ≤ w := by
  obtain ⟨d1, rfl⟩ : ∃ d, hi1 = lo + d := ⟨hi1 - lo, by omega⟩
  obtain ⟨d2, rfl⟩ : ∃ d, hi2 = lo + d1 + d := ⟨hi2 - (lo + d1), by omega⟩
  apply ceilChar_mono_cross (by positivity) (by positivity) hv hw
  have e1 : (lo + d1) - lo = d1 := by omega
  have e2 : (lo + d1 + d2) - lo = d1 + d2 := by omega
  rw [e1, e2]
  -- L*d1*Q * ((lo+d1+d2)*lo) ≤ L*(d1+d2)*Q * ((lo+d1)*lo):
  -- selisih = L*Q*lo*d2*(lo) ... buktikan via nlinarith-free: faktor bersama
  have hfact : L * d1 * Q * ((lo + d1 + d2) * lo) + L * Q * lo * lo * d2 =
      L * (d1 + d2) * Q * ((lo + d1) * lo) := by ring
  omega

/-- Monotonisitas delta_a sisi hi (lo tetap, hi naik), floor. -/
theorem deltaA_floor_mono_hi {v w L lo hi1 hi2 Q : Nat}
    (hlo : 0 < lo) (h1 : lo ≤ hi1) (h2 : hi1 ≤ hi2)
    (hv : FloorChar v (L * (hi1 - lo) * Q) (hi1 * lo))
    (hw : FloorChar w (L * (hi2 - lo) * Q) (hi2 * lo)) : v ≤ w := by
  obtain ⟨d1, rfl⟩ : ∃ d, hi1 = lo + d := ⟨hi1 - lo, by omega⟩
  obtain ⟨d2, rfl⟩ : ∃ d, hi2 = lo + d1 + d := ⟨hi2 - (lo + d1), by omega⟩
  apply floorChar_mono_cross (by positivity) (by positivity) hv hw
  have e1 : (lo + d1) - lo = d1 := by omega
  have e2 : (lo + d1 + d2) - lo = d1 + d2 := by omega
  rw [e1, e2]
  have hfact : L * d1 * Q * ((lo + d1 + d2) * lo) + L * Q * lo * lo * d2 =
      L * (d1 + d2) * Q * ((lo + d1) * lo) := by ring
  omega

/-- Monotonisitas delta_a sisi lo (hi tetap, lo turun), ceil. -/
theorem deltaA_ceil_mono_lo {v w L hi lo1 lo2 Q : Nat}
    (hlo : 0 < lo2) (h1 : lo2 ≤ lo1) (h2 : lo1 ≤ hi)
    (hv : CeilChar v (L * (hi - lo1) * Q) (hi * lo1))
    (hw : CeilChar w (L * (hi - lo2) * Q) (hi * lo2)) : v ≤ w := by
  obtain ⟨d1, rfl⟩ : ∃ d, lo1 = lo2 + d := ⟨lo1 - lo2, by omega⟩
  obtain ⟨d2, rfl⟩ : ∃ d, hi = lo2 + d1 + d := ⟨hi - (lo2 + d1), by omega⟩
  apply ceilChar_mono_cross (by positivity) (by positivity) hv hw
  have e1 : (lo2 + d1 + d2) - (lo2 + d1) = d2 := by omega
  have e2 : (lo2 + d1 + d2) - lo2 = d1 + d2 := by omega
  rw [e1, e2]
  have hfact : L * d2 * Q * ((lo2 + d1 + d2) * lo2) + L * Q * (lo2 + d1 + d2) * d1 * (lo2 + d1 + d2) =
      L * (d1 + d2) * Q * ((lo2 + d1 + d2) * (lo2 + d1)) := by ring
  omega

/-- Monotonisitas delta_a sisi lo (hi tetap, lo turun), floor. -/
theorem deltaA_floor_mono_lo {v w L hi lo1 lo2 Q : Nat}
    (hlo : 0 < lo2) (h1 : lo2 ≤ lo1) (h2 : lo1 ≤ hi)
    (hv : FloorChar v (L * (hi - lo1) * Q) (hi * lo1))
    (hw : FloorChar w (L * (hi - lo2) * Q) (hi * lo2)) : v ≤ w := by
  obtain ⟨d1, rfl⟩ : ∃ d, lo1 = lo2 + d := ⟨lo1 - lo2, by omega⟩
  obtain ⟨d2, rfl⟩ : ∃ d, hi = lo2 + d1 + d := ⟨hi - (lo2 + d1), by omega⟩
  apply floorChar_mono_cross (by positivity) (by positivity) hv hw
  have e1 : (lo2 + d1 + d2) - (lo2 + d1) = d2 := by omega
  have e2 : (lo2 + d1 + d2) - lo2 = d1 + d2 := by omega
  rw [e1, e2]
  have hfact : L * d2 * Q * ((lo2 + d1 + d2) * lo2) + L * Q * (lo2 + d1 + d2) * d1 * (lo2 + d1 + d2) =
      L * (d1 + d2) * Q * ((lo2 + d1 + d2) * (lo2 + d1)) := by ring
  omega

-- Invers recompute: exact_in ⇒ delta_fixed(price,next) ≤ amount;
-- exact_out ⇒ delta_fixed(price,next) ≥ amount.

/-- Invers B-in (¬a_to_b, exact_in): from_b input + delta_b ceil ⇒ v ≤ A. -/
theorem inv_b_in {d v A L Q : Nat} (hQ : 0 < Q)
    (hnext : FloorChar d (A * Q) L)
    (hv : CeilChar v (L * d) Q) : v ≤ A := by
  unfold FloorChar at hnext
  unfold CeilChar at hv
  by_contra hc
  push_neg at hc
  have hle : (A + 1) * Q ≤ v * Q := Nat.mul_le_mul hc (le_refl Q)
  have he : (A + 1) * Q = A * Q + Q := by ring
  have hcomm : d * L = L * d := by ring
  omega

/-- Invers B-out (a_to_b, exact_out): from_b output + delta_b floor ⇒ A ≤ v. -/
theorem inv_b_out {d v A L Q : Nat} (hQ : 0 < Q)
    (hnext : CeilChar d (A * Q) L)
    (hv : FloorChar v (L * d) Q) : A ≤ v := by
  unfold CeilChar at hnext
  unfold FloorChar at hv
  by_contra hc
  push_neg at hc
  have hle : (v + 1) * Q ≤ A * Q := Nat.mul_le_mul hc (le_refl Q)
  have he : (v + 1) * Q = v * Q + Q := by ring
  have hcomm : d * L = L * d := by ring
  omega

/-- Invers A-in (a_to_b, exact_in): from_a input + delta_a ceil ⇒ v ≤ A.
    `next ≤ P`, delta antara next (lo) dan P (hi). -/
theorem inv_a_in {next v A L P Q : Nat} (hQ : 0 < Q) (hP : 0 < P)
    (hnext_le : next ≤ P)
    (hnext : CeilChar next (L * P * Q) (L * Q + P * A))
    (hv : CeilChar v (L * (P - next) * Q) (P * next)) : v ≤ A := by
  unfold CeilChar at hnext hv
  obtain ⟨d, rfl⟩ : ∃ d, P = next + d := ⟨P - next, by omega⟩
  have e1 : (next + d) - next = d := by omega
  rw [e1] at hv
  by_contra hc
  push_neg at hc
  have hle : (A + 1) * ((next + d) * next) ≤ v * ((next + d) * next) :=
    Nat.mul_le_mul hc (le_refl _)
  have he : (A + 1) * ((next + d) * next) =
      A * ((next + d) * next) + (next + d) * next := by ring
  have hid1 : L * d * Q + next * (L * Q) = L * (next + d) * Q := by ring
  have hid2 : next * (L * Q + (next + d) * A) =
      next * (L * Q) + A * ((next + d) * next) := by ring
  omega

/-- Invers A-out (¬a_to_b, exact_out): from_a output + delta_a floor ⇒ A ≤ v.
    `P ≤ next`, delta antara P (lo) dan next (hi), `P * A < L * Q`. -/
theorem inv_a_out {next v A L P Q : Nat} (hQ : 0 < Q) (hP : 0 < P)
    (hP_le : P ≤ next) (hden : P * A < L * Q)
    (hnext : CeilChar next (L * P * Q) (L * Q - P * A))
    (hv : FloorChar v (L * (next - P) * Q) (next * P)) : A ≤ v := by
  unfold CeilChar at hnext
  unfold FloorChar at hv
  obtain ⟨e, he⟩ : ∃ e, L * Q = P * A + e ∧ 0 < e :=
    ⟨L * Q - P * A, by omega, by omega⟩
  have hden_eq : L * Q - P * A = e := by omega
  rw [hden_eq] at hnext
  obtain ⟨d, rfl⟩ : ∃ d, next = P + d := ⟨next - P, by omega⟩
  have e1 : (P + d) - P = d := by omega
  rw [e1] at hv
  by_contra hc
  push_neg at hc
  have hle : (v + 1) * ((P + d) * P) ≤ A * ((P + d) * P) :=
    Nat.mul_le_mul hc (le_refl _)
  have hid1 : L * d * Q + L * P * Q = (P + d) * (L * Q) := by ring
  have hid2 : (P + d) * (L * Q) = (P + d) * e + A * ((P + d) * P) := by
    rw [he.1]; ring
  omega

-- Target tidak terlewati: delta_fixed(price,target) > A (bentuk exceeds)
-- ⇒ next tidak melewati target. Empat kombinasi.

/-- Target B-in (¬a_to_b, exact_in): delta_b ceil target > A ⇒ next ≤ T. -/
theorem target_b_in {next T A L P Q : Nat} (hQ : 0 < Q)
    (hP_le : P ≤ next) (hP_T : P ≤ T)
    (hnext : FloorChar (next - P) (A * Q) L)
    (htarget : A * Q < L * (T - P)) : next ≤ T := by
  unfold FloorChar at hnext
  have hL : 0 < L := by
    by_contra hc
    push_neg at hc
    have hL0 : L = 0 := by omega
    rw [hL0] at htarget
    simp at htarget
  by_contra hc
  push_neg at hc
  obtain ⟨d, rfl⟩ : ∃ d, T = P + d := ⟨T - P, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, next = P + d + 1 + u := ⟨next - (P + d + 1), by omega⟩
  have e1 : (P + d) - P = d := by omega
  have e2 : (P + d + 1 + u) - P = d + 1 + u := by omega
  rw [e1] at htarget
  rw [e2] at hnext
  have hmul : L * d + L ≤ L * (d + 1 + u) := by
    have h : L * (d + 1) ≤ L * (d + 1 + u) :=
      Nat.mul_le_mul_left L (by omega)
    have he : L * (d + 1) = L * d + L := by ring
    omega
  have hcomm : (d + 1 + u) * L = L * (d + 1 + u) := by ring
  omega

/-- Target B-out (a_to_b, exact_out): delta_b floor target > A ⇒ T ≤ next. -/
theorem target_b_out {next T A L P Q : Nat} (hQ : 0 < Q)
    (hnext_le : next ≤ P) (hT_P : T ≤ P)
    (hnext : CeilChar (P - next) (A * Q) L)
    (htarget : (A + 1) * Q ≤ L * (P - T)) : T ≤ next := by
  unfold CeilChar at hnext
  by_contra hc
  push_neg at hc
  obtain ⟨d, rfl⟩ : ∃ d, P = T + d := ⟨P - T, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, T = next + 1 + u := ⟨T - (next + 1), by omega⟩
  have e1 : (next + 1 + u + d) - (next + 1 + u) = d := by omega
  have e2 : (next + 1 + u + d) - next = 1 + u + d := by omega
  rw [e1] at htarget
  rw [e2] at hnext
  have hmul : L * d + L ≤ L * (1 + u + d) := by
    have h : L * (d + 1) ≤ L * (1 + u + d) :=
      Nat.mul_le_mul_left L (by omega)
    have he : L * (d + 1) = L * d + L := by ring
    omega
  have hcomm : (1 + u + d) * L = L * (1 + u + d) := by ring
  have he : (A + 1) * Q = A * Q + Q := by ring
  omega

/-- Target A-in (a_to_b, exact_in): delta_a ceil target > A ⇒ T ≤ next. -/
theorem target_a_in {next T A L P Q : Nat} (hQ : 0 < Q) (hT : 0 < T)
    (hnext_le : next ≤ P) (hT_P : T ≤ P)
    (hnext : CeilChar next (L * P * Q) (L * Q + P * A))
    (htarget : A * (P * T) < L * (P - T) * Q) : T ≤ next := by
  unfold CeilChar at hnext
  have hL : 0 < L := by
    by_contra hc
    push_neg at hc
    have hL0 : L = 0 := by omega
    rw [hL0] at htarget
    simp at htarget
  by_contra hc
  push_neg at hc
  obtain ⟨u, rfl⟩ : ∃ u, T = next + 1 + u := ⟨T - (next + 1), by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, P = next + 1 + u + d :=
    ⟨P - (next + 1 + u), by omega⟩
  have e1 : (next + 1 + u + d) - (next + 1 + u) = d := by omega
  rw [e1] at htarget
  have hid1 : L * d * Q + L * (1 + u) * Q + next * (L * Q) =
      L * (next + 1 + u + d) * Q := by ring
  have hid2 : next * (L * Q + (next + 1 + u + d) * A) =
      next * (L * Q) + A * ((next + 1 + u + d) * next) := by ring
  have hpos : 0 < L * (1 + u) * Q := by positivity
  have hAPT : A * ((next + 1 + u + d) * next) ≤
      A * ((next + 1 + u + d) * (next + 1 + u)) :=
    Nat.mul_le_mul_left A (Nat.mul_le_mul_left _ (by omega))
  omega

/-- Target A-out (¬a_to_b, exact_out): delta_a floor target > A ⇒ next ≤ T. -/
theorem target_a_out {next T A L P Q : Nat} (hQ : 0 < Q) (hP : 0 < P)
    (hP_le : P ≤ next) (hP_T : P ≤ T) (hden : P * A < L * Q)
    (hnext : CeilChar next (L * P * Q) (L * Q - P * A))
    (htarget : (A + 1) * (T * P) ≤ L * (T - P) * Q) : next ≤ T := by
  unfold CeilChar at hnext
  obtain ⟨e, he⟩ : ∃ e, L * Q = P * A + e ∧ 0 < e :=
    ⟨L * Q - P * A, by omega, by omega⟩
  have hden_eq : L * Q - P * A = e := by omega
  rw [hden_eq] at hnext
  by_contra hc
  push_neg at hc
  obtain ⟨d, rfl⟩ : ∃ d, T = P + d := ⟨T - P, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, next = P + d + 1 + u :=
    ⟨next - (P + d + 1), by omega⟩
  have e1 : (P + d) - P = d := by omega
  rw [e1] at htarget
  -- (T+1) * e ≤ next * e < L*P*Q + e ⇒ T * e < L*P*Q
  have hTe : (P + d) * e < L * P * Q := by
    have h1 : (P + d + 1) * e ≤ (P + d + 1 + u) * e :=
      Nat.mul_le_mul_right e (by omega)
    have he1 : (P + d + 1) * e = (P + d) * e + e := by ring
    omega
  have hid1 : L * d * Q + L * P * Q = (P + d) * (L * Q) := by ring
  have hid2 : (P + d) * (L * Q) = (P + d) * e + A * ((P + d) * P) := by
    rw [he.1]; ring
  have he2 : (A + 1) * ((P + d) * P) = A * ((P + d) * P) + (P + d) * P := by ring
  have hpos : 0 < (P + d) * P := by positivity
  omega


-- ===== Stage 13: compute_swap finish (COMPUTE-SWAP-PLAN §5 langkah 2-7) =====
-- Micro spec: branch/from_residual/try_from/FEE, fee finish 3 mode,
-- karakterisasi compute_swap 4 kuadran (ekstraksi raw equations),
-- theorem final di luar namespace B033.

/-- `branch r = ok cf`: cf Continue dengan r = Ok, atau Break dengan
    r = Err. -/
theorem branch_ok {T E : Type} {r : core.result.Result T E}
    {cf : core.ops.control_flow.ControlFlow (core.result.Result Never E) T}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = ok cf) :
    (∃ v, r = core.result.Result.Ok v ∧
      cf = core.ops.control_flow.ControlFlow.Continue v) ∨
    (∃ e, r = core.result.Result.Err e ∧
      cf = core.ops.control_flow.ControlFlow.Break
        (core.result.Result.Err e)) := by
  cases r with
  | Ok v =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    exact Or.inl ⟨v, rfl, (Result.ok_injective h).symm⟩
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    exact Or.inr ⟨e, rfl, (Result.ok_injective h).symm⟩

/-- Leaf Break `from_residual` tidak pernah menghasilkan Ok. -/
theorem from_residual_ne_ok {T E F : Type} {inst : core.convert.From F E}
    {residual : core.result.Result Never E} {s : T}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      T inst residual = ok (core.result.Result.Ok s)) : False := by
  cases residual with
  | Ok x => cases x
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    obtain ⟨v, -, h⟩ := bind_eq_ok h
    simp at h

/-- Cast U128 ke U64: Ok persis bila nilai < 2^64, nilai awet. -/
theorem try_from_u128_u64_spec (w : U128)
    (r : core.result.Result U64 core.num.error.TryFromIntError)
    (h : U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from w = ok r) :
    (∃ v : U64, r = core.result.Result.Ok v ∧ v.val = w.val ∧
      w.val < 2^64) ∨
    (∃ e, r = core.result.Result.Err e ∧ 2^64 ≤ w.val) := by
  unfold U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
    core.num.tryFromUScalar at h
  by_cases hw : w.val ≤ UScalar.max UScalarTy.U64
  · simp only [hw, ↓reduceIte] at h
    have hr : r = core.result.Result.Ok (UScalar.cast UScalarTy.U64 w) :=
      (Result.ok_injective h).symm
    have hmax : UScalar.max UScalarTy.U64 = 2^64 - 1 := by
      simp [UScalar.max, U64.max, U64.numBits]
    refine Or.inl ⟨UScalar.cast UScalarTy.U64 w, hr, ?_, by omega⟩
    simp only [UScalar.cast_val_eq, UScalarTy.numBits]
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [hw, ↓reduceIte] at h
    have hr : r = core.result.Result.Err () := (Result.ok_injective h).symm
    have hmax : UScalar.max UScalarTy.U64 = 2^64 - 1 := by
      simp [UScalar.max, U64.max, U64.numBits]
    exact Or.inr ⟨(), hr, by omega⟩

theorem fee_rate_mul_val :
    orca_whirlpool_math.math.token_math.FEE_RATE_MUL_VALUE.val = 1000000 := by
  unfold orca_whirlpool_math.math.token_math.FEE_RATE_MUL_VALUE
  rfl

theorem u64_val_lt (x : U64) : x.val < 2^64 := by
  have h := x.hmax
  simp only [UScalarTy.numBits] at h
  exact h

theorem u16_val_lt (x : U16) : x.val < 2^16 := by
  have h := x.hmax
  simp only [UScalarTy.numBits] at h
  exact h

/-- Cast ke U128 awet untuk nilai < 2^128 (amount/fee_rate/in). -/
theorem cast_u128_val {ty : UScalarTy} (x : UScalar ty)
    (hx : x.val < 2^128) :
    (UScalar.cast UScalarTy.U128 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  simp only [UScalarTy.numBits]
  exact Nat.mod_eq_of_lt hx

theorem lift_cast_u128_val {ty : UScalarTy} (x : UScalar ty)
    (hx : x.val < 2^128) (i : U128)
    (h : lift (UScalar.cast UScalarTy.U128 x) = ok i) : i.val = x.val := by
  have h1 : UScalar.cast UScalarTy.U128 x = i := Result.ok_injective h
  rw [← h1]
  exact cast_u128_val x hx

/-- Ekstraksi satu bind dari hipotesis ok, hipotesis lama dibersihkan. -/
macro "bind_step" h:ident x:ident hx:ident : tactic => `(tactic|
  (have key := bind_eq_ok $h
   clear $h
   obtain ⟨$x, $hx, $h⟩ := key))

-- ===== Fee finish 3 mode (COMPUTE-SWAP-PLAN §4c, Nat murni) =====

/-- Mode ceil saja: kesimpulan (4) langsung sisi atas CeilChar. -/
theorem fee_ceil_imp {inn fee f : Nat}
    (h : CeilChar fee (inn * f) (1000000 - f)) :
    inn * f ≤ fee * (1000000 - f) := by
  obtain ⟨h1, -⟩ := h
  exact h1

/-- Kunci fee: inn ≤ calc = floor(A*(M-f)/M) ⇒ inn*f ≤ (A-inn)*(M-f). -/
theorem fee_key {inn A f calcAmt : Nat} (hf : f < 1000000)
    (hcalc : FloorChar calcAmt (A * (1000000 - f)) 1000000)
    (hinn : inn ≤ calcAmt) :
    inn ≤ A ∧ inn * f ≤ (A - inn) * (1000000 - f) := by
  obtain ⟨g, hg⟩ : ∃ g, 1000000 = f + g ∧ 0 < g :=
    ⟨1000000 - f, by omega, by omega⟩
  have hg' : 1000000 - f = g := by omega
  rw [hg'] at hcalc ⊢
  obtain ⟨d, hd⟩ : ∃ d, A = inn + d ∨ A < inn :=
    ⟨A - inn, by omega⟩
  rcases hd with rfl | hlt
  · obtain ⟨hcalc1, -⟩ := hcalc
    rw [hg.1] at hcalc1
    refine ⟨by omega, ?_⟩
    have hid1 : inn * (f + g) = inn * f + inn * g := by ring
    have hid2 : (inn + d) * g = inn * g + d * g := by ring
    have hmul : inn * (f + g) ≤ calcAmt * (f + g) :=
      Nat.mul_le_mul_right _ hinn
    have he : inn + d - inn = d := by omega
    rw [he]
    omega
  · exfalso
    obtain ⟨hcalc1, -⟩ := hcalc
    rw [hg.1] at hcalc1
    have h1 : inn * (f + g) ≤ calcAmt * (f + g) :=
      Nat.mul_le_mul_right _ hinn
    have h2 : A * g ≤ A * (f + g) :=
      Nat.mul_le_mul_left A (by omega)
    have h3 : A * (f + g) < inn * (f + g) :=
      Nat.mul_lt_mul_of_pos_right hlt (by omega)
    omega

/-- Mode ceil + inn ≤ calc: kesimpulan (3) dan (4) exact_in. -/
theorem fee_finish_ceil {inn fee A f calcAmt : Nat} (hf : f < 1000000)
    (hcalc : FloorChar calcAmt (A * (1000000 - f)) 1000000)
    (hinn : inn ≤ calcAmt)
    (hfee : CeilChar fee (inn * f) (1000000 - f)) :
    inn + fee ≤ A ∧ inn * f ≤ fee * (1000000 - f) := by
  obtain ⟨hinnA, hkey⟩ := fee_key hf hcalc hinn
  obtain ⟨hfee1, hfee2⟩ := hfee
  refine ⟨?_, hfee1⟩
  by_contra hc
  push_neg at hc
  have hfee_ge : A - inn + 1 ≤ fee := by omega
  have hmul : (A - inn + 1) * (1000000 - f) ≤ fee * (1000000 - f) :=
    Nat.mul_le_mul_right _ hfee_ge
  have hid : (A - inn + 1) * (1000000 - f) =
      (A - inn) * (1000000 - f) + (1000000 - f) := by ring
  omega

/-- Mode sub fee = A - inn + inn ≤ calc: kesimpulan (3) dan (4). -/
theorem fee_finish_sub {inn fee A f calcAmt : Nat} (hf : f < 1000000)
    (hcalc : FloorChar calcAmt (A * (1000000 - f)) 1000000)
    (hinn : inn ≤ calcAmt) (hfee : fee = A - inn) :
    inn + fee ≤ A ∧ inn * f ≤ fee * (1000000 - f) := by
  obtain ⟨hinnA, hkey⟩ := fee_key hf hcalc hinn
  rw [hfee]
  exact ⟨by omega, hkey⟩

/-- calc exact_in: checked_mul_div floor + try_from ⇒ FloorChar spend. -/
theorem calc_floorChar {amount : U64} {fee_rate : U16}
    {iAmt iFee iSub calc128 : U128} {spendU : U64}
    (hiAmt : lift (UScalar.cast UScalarTy.U128 amount) = ok iAmt)
    (hiFee : lift (UScalar.cast UScalarTy.U128 fee_rate) = ok iFee)
    (hiSub : orca_whirlpool_math.math.token_math.FEE_RATE_MUL_VALUE - iFee
      = ok iSub)
    (hrCalc : orca_whirlpool_math.math.bit_math.checked_mul_div iAmt iSub
      orca_whirlpool_math.math.token_math.FEE_RATE_MUL_VALUE
      = ok (core.result.Result.Ok calc128))
    (hrTry : U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from calc128
      = ok (core.result.Result.Ok spendU)) :
    FloorChar spendU.val (amount.val * (1000000 - fee_rate.val)) 1000000 := by
  have hf : fee_rate.val < 1000000 := by
    have h := u16_val_lt fee_rate
    omega
  have hiAmtVal : iAmt.val = amount.val :=
    lift_cast_u128_val amount (by have h := u64_val_lt amount; omega) iAmt hiAmt
  have hiFeeVal : iFee.val = fee_rate.val :=
    lift_cast_u128_val fee_rate (by have h := u16_val_lt fee_rate; omega) iFee hiFee
  obtain ⟨-, hiSubVal⟩ := sub_ok_val hiSub
  rw [fee_rate_mul_val, hiFeeVal] at hiSubVal
  have hspec := wp_ok (checked_mul_div_spec iAmt iSub
    orca_whirlpool_math.math.token_math.FEE_RATE_MUL_VALUE) hrCalc
  rcases hspec with ⟨hd0, -⟩ | ⟨-, hprod, -⟩ |
    ⟨-, -, v, hv, hfloor⟩
  · rw [fee_rate_mul_val] at hd0
    omega
  · rw [hiAmtVal, hiSubVal] at hprod
    have h1 : amount.val ≤ 2^64 - 1 := by
      have h := u64_val_lt amount
      omega
    have h2 : 1000000 - fee_rate.val ≤ 1000000 := by omega
    have hmul : amount.val * (1000000 - fee_rate.val) ≤
        (2^64 - 1) * 1000000 := Nat.mul_le_mul h1 h2
    norm_num at hmul
    omega
  · have hv_eq : calc128 = v := core.result.Result.Ok.inj hv
    subst hv_eq
    rw [hiAmtVal, hiSubVal, fee_rate_mul_val] at hfloor
    rcases try_from_u128_u64_spec calc128
        (core.result.Result.Ok spendU) hrTry with
      ⟨w, hw, hwval, -⟩ | ⟨e, hw, -⟩
    · have hw_eq : spendU = w := core.result.Result.Ok.inj hw
      subst hw_eq
      rw [hwval]
      exact hfloor
    · simp at hw

/-- Fee ceil: checked_mul_div_round_up + try_from ⇒ CeilChar fee. -/
theorem fee_ceilChar {inU : U64} {fee_rate : U16}
    {iIn iFee iSub fee128 : U128} {feeU : U64}
    (hiIn : lift (UScalar.cast UScalarTy.U128 inU) = ok iIn)
    (hiFee : lift (UScalar.cast UScalarTy.U128 fee_rate) = ok iFee)
    (hiSub : orca_whirlpool_math.math.token_math.FEE_RATE_MUL_VALUE - iFee
      = ok iSub)
    (hrFee : orca_whirlpool_math.math.bit_math.checked_mul_div_round_up
      iIn iFee iSub = ok (core.result.Result.Ok fee128))
    (hrTry : U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from fee128
      = ok (core.result.Result.Ok feeU)) :
    CeilChar feeU.val (inU.val * fee_rate.val) (1000000 - fee_rate.val) := by
  have hf : fee_rate.val < 1000000 := by
    have h := u16_val_lt fee_rate
    omega
  have hiInVal : iIn.val = inU.val :=
    lift_cast_u128_val inU (by have h := u64_val_lt inU; omega) iIn hiIn
  have hiFeeVal : iFee.val = fee_rate.val :=
    lift_cast_u128_val fee_rate (by have h := u16_val_lt fee_rate; omega) iFee hiFee
  obtain ⟨-, hiSubVal⟩ := sub_ok_val hiSub
  rw [fee_rate_mul_val, hiFeeVal] at hiSubVal
  have hspec := wp_ok (checked_mul_div_round_up_spec iIn iFee iSub) hrFee
  rcases hspec with ⟨hd0, -⟩ | ⟨-, hprod, -⟩ |
    ⟨-, -, v, hv, hceil⟩
  · rw [hiSubVal] at hd0
    omega
  · rw [hiInVal, hiFeeVal] at hprod
    have h1 : inU.val ≤ 2^64 - 1 := by
      have h := u64_val_lt inU
      omega
    have h2 : fee_rate.val ≤ 65535 := by
      have h := u16_val_lt fee_rate
      omega
    have hmul : inU.val * fee_rate.val ≤ (2^64 - 1) * 65535 :=
      Nat.mul_le_mul h1 h2
    norm_num at hmul
    omega
  · have hv_eq : fee128 = v := core.result.Result.Ok.inj hv
    subst hv_eq
    rw [hiInVal, hiFeeVal, hiSubVal] at hceil
    rcases try_from_u128_u64_spec fee128
        (core.result.Result.Ok feeU) hrTry with
      ⟨w, hw, hwval, -⟩ | ⟨e, hw, -⟩
    · have hw_eq : feeU = w := core.result.Result.Ok.inj hw
      subst hw_eq
      rw [hwval]
      exact hceil
    · simp at hw

-- ===== Karakterisasi fixed/unfixed/in/out =====

/-- Fixed delta char: delta_a bila a_to_b = exact_in, else delta_b,
    round_up = exact_in. -/
def FixedChar (v : Nat) (p0 p1 L : U128) (exact_in a_to_b : Bool) : Prop :=
  (a_to_b = exact_in → DeltaAChar v p0 p1 L exact_in) ∧
  (a_to_b ≠ exact_in → DeltaBChar v p0 p1 L exact_in)

def FixedExceeds (p0 p1 L : U128) (exact_in a_to_b : Bool) : Prop :=
  (a_to_b = exact_in → DeltaAExceeds p0 p1 L exact_in) ∧
  (a_to_b ≠ exact_in → DeltaBExceeds p0 p1 L exact_in)

/-- Unfixed delta char: sisi lawan, round_up = ¬exact_in. -/
def UnfixedChar (v : Nat) (p0 p1 L : U128) (exact_in a_to_b : Bool) : Prop :=
  (a_to_b = exact_in → DeltaBChar v p0 p1 L (¬exact_in)) ∧
  (a_to_b ≠ exact_in → DeltaAChar v p0 p1 L (¬exact_in))

/-- amount_in selalu ceil: delta_a bila a_to_b, else delta_b. -/
def InChar (v : Nat) (p0 p1 L : U128) (a_to_b : Bool) : Prop :=
  (a_to_b = true → DeltaAChar v p0 p1 L true) ∧
  (a_to_b = false → DeltaBChar v p0 p1 L true)

/-- amount_out selalu floor: delta_b bila a_to_b, else delta_a. -/
def OutChar (v : Nat) (p0 p1 L : U128) (a_to_b : Bool) : Prop :=
  (a_to_b = true → DeltaBChar v p0 p1 L false) ∧
  (a_to_b = false → DeltaAChar v p0 p1 L false)

theorem try_fixed_char {price target liquidity : U128}
    {exact_in a_to_b : Bool}
    {valDelta : orca_whirlpool_math.math.token_math.AmountDeltaU64}
    (hlo : 0 < min price.val target.val)
    (h : orca_whirlpool_math.math.swap_math.try_get_amount_fixed_delta
      price target liquidity exact_in a_to_b
      = ok (core.result.Result.Ok valDelta)) :
    (∃ v : U64, valDelta =
        orca_whirlpool_math.math.token_math.AmountDeltaU64.Valid v ∧
      FixedChar v.val price target liquidity exact_in a_to_b) ∨
    (∃ e, valDelta =
        orca_whirlpool_math.math.token_math.AmountDeltaU64.ExceedsMax e ∧
      FixedExceeds price target liquidity exact_in a_to_b) := by
  by_cases hcond : a_to_b = exact_in
  · rcases try_get_amount_fixed_delta_spec_a price target liquidity
        exact_in a_to_b hcond hlo (core.result.Result.Ok valDelta) h with
      ⟨v, hv, hchar⟩ | ⟨e, he, hexc⟩ | ⟨herr, -⟩
    · exact Or.inl ⟨v, core.result.Result.Ok.inj hv,
        fun _ => hchar, fun hne => absurd hcond hne⟩
    · exact Or.inr ⟨e, core.result.Result.Ok.inj he,
        fun _ => hexc, fun hne => absurd hcond hne⟩
    · simp at herr
  · rcases try_get_amount_fixed_delta_spec_b price target liquidity
        exact_in a_to_b hcond (core.result.Result.Ok valDelta) h with
      ⟨v, hv, hchar⟩ | ⟨e, he, hexc⟩
    · exact Or.inl ⟨v, core.result.Result.Ok.inj hv,
        fun heq => absurd heq hcond, fun _ => hchar⟩
    · exact Or.inr ⟨e, core.result.Result.Ok.inj he,
        fun heq => absurd heq hcond, fun _ => hexc⟩

theorem get_fixed_char {price next liquidity : U128}
    {exact_in a_to_b : Bool} {fixedU : U64}
    (hlo : 0 < min price.val next.val)
    (h : orca_whirlpool_math.math.swap_math.get_amount_fixed_delta
      price next liquidity exact_in a_to_b
      = ok (core.result.Result.Ok fixedU)) :
    FixedChar fixedU.val price next liquidity exact_in a_to_b := by
  by_cases hcond : a_to_b = exact_in
  · rcases get_amount_fixed_delta_spec_a price next liquidity
        exact_in a_to_b hcond hlo (core.result.Result.Ok fixedU) h with
      ⟨v, hv, hchar⟩ | ⟨e, he, -⟩ | ⟨herr, -⟩
    · have hv_eq : fixedU = v := core.result.Result.Ok.inj hv
      subst hv_eq
      exact ⟨fun _ => hchar, fun hne => absurd hcond hne⟩
    · simp at he
    · simp at herr
  · rcases get_amount_fixed_delta_spec_b price next liquidity
        exact_in a_to_b hcond (core.result.Result.Ok fixedU) h with
      ⟨v, hv, hchar⟩ | ⟨e, he, -⟩
    · have hv_eq : fixedU = v := core.result.Result.Ok.inj hv
      subst hv_eq
      exact ⟨fun heq => absurd heq hcond, fun _ => hchar⟩
    · simp at he

theorem get_unfixed_char {price next liquidity : U128}
    {exact_in a_to_b : Bool} {unfixedU : U64}
    (hlo : 0 < min price.val next.val)
    (h : orca_whirlpool_math.math.swap_math.get_amount_unfixed_delta
      price next liquidity exact_in a_to_b
      = ok (core.result.Result.Ok unfixedU)) :
    UnfixedChar unfixedU.val price next liquidity exact_in a_to_b := by
  by_cases hcond : a_to_b = exact_in
  · rcases get_amount_unfixed_delta_spec_b price next liquidity
        exact_in a_to_b hcond (core.result.Result.Ok unfixedU) h with
      ⟨v, hv, hchar⟩ | ⟨e, he, -⟩
    · have hv_eq : unfixedU = v := core.result.Result.Ok.inj hv
      subst hv_eq
      exact ⟨fun _ => hchar, fun hne => absurd hcond hne⟩
    · simp at he
  · rcases get_amount_unfixed_delta_spec_a price next liquidity
        exact_in a_to_b hcond hlo (core.result.Result.Ok unfixedU) h with
      ⟨v, hv, hchar⟩ | ⟨e, he, -⟩ | ⟨herr, -⟩
    · have hv_eq : unfixedU = v := core.result.Result.Ok.inj hv
      subst hv_eq
      exact ⟨fun heq => absurd heq hcond, fun _ => hchar⟩
    · simp at he
    · simp at herr

/-- Char dan Exceeds di titik yang sama kontradiksi (v < 2^64). -/
theorem fixedChar_not_exceeds {v : Nat} {p0 p1 L : U128}
    {exact_in a_to_b : Bool} (hv : v < 2^64)
    (hchar : FixedChar v p0 p1 L exact_in a_to_b)
    (hexc : FixedExceeds p0 p1 L exact_in a_to_b) : False := by
  by_cases hcond : a_to_b = exact_in
  · have hc := hchar.1 hcond
    have he := hexc.1 hcond
    cases exact_in with
    | true =>
      have h1 := (hc.1 rfl).1
      have h2 := he.1 rfl
      have hmul : v * (max p0.val p1.val * min p0.val p1.val) ≤
          (2^64 - 1) * (max p0.val p1.val * min p0.val p1.val) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    | false =>
      have h1 := (hc.2 rfl).2
      have h2 := he.2 rfl
      have hmul : (v + 1) * (max p0.val p1.val * min p0.val p1.val) ≤
          2^64 * (max p0.val p1.val * min p0.val p1.val) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  · have hc := hchar.2 hcond
    have he := hexc.2 hcond
    cases exact_in with
    | true =>
      have h1 := (hc.1 rfl).1
      have h2 := he.1 rfl
      have hmul : v * 2^64 ≤ (2^64 - 1) * 2^64 :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    | false =>
      have h1 := (hc.2 rfl).2
      have h2 := he.2 rfl
      have hmul : (v + 1) * 2^64 ≤ 2^64 * 2^64 :=
        Nat.mul_le_mul_right _ (by omega)
      omega

theorem inChar_of_fixed_true {v : Nat} {p0 p1 L : U128} {a_to_b : Bool}
    (h : FixedChar v p0 p1 L true a_to_b) : InChar v p0 p1 L a_to_b := by
  cases a_to_b with
  | true => exact ⟨fun _ => h.1 rfl, fun h' => by simp at h'⟩
  | false => exact ⟨fun h' => by simp at h', fun _ => h.2 (by simp)⟩

theorem inChar_of_unfixed_false {v : Nat} {p0 p1 L : U128} {a_to_b : Bool}
    (h : UnfixedChar v p0 p1 L false a_to_b) : InChar v p0 p1 L a_to_b := by
  cases a_to_b with
  | true =>
    have hc := h.2 (by simp)
    change DeltaAChar v p0 p1 L true at hc
    exact ⟨fun _ => hc, fun h' => by simp at h'⟩
  | false =>
    have hc := h.1 rfl
    change DeltaBChar v p0 p1 L true at hc
    exact ⟨fun h' => by simp at h', fun _ => hc⟩

theorem outChar_of_unfixed_true {v : Nat} {p0 p1 L : U128} {a_to_b : Bool}
    (h : UnfixedChar v p0 p1 L true a_to_b) : OutChar v p0 p1 L a_to_b := by
  cases a_to_b with
  | true =>
    have hc := h.1 rfl
    change DeltaBChar v p0 p1 L false at hc
    exact ⟨fun _ => hc, fun h' => by simp at h'⟩
  | false =>
    have hc := h.2 (by simp)
    change DeltaAChar v p0 p1 L false at hc
    exact ⟨fun h' => by simp at h', fun _ => hc⟩

theorem outChar_of_fixed_false {v : Nat} {p0 p1 L : U128} {a_to_b : Bool}
    (h : FixedChar v p0 p1 L false a_to_b) : OutChar v p0 p1 L a_to_b := by
  cases a_to_b with
  | true => exact ⟨fun _ => h.2 (by simp), fun h' => by simp at h'⟩
  | false => exact ⟨fun h' => by simp at h', fun _ => h.1 rfl⟩

set_option maxRecDepth 10000 in
/-- Kesimpulan (2) dari InChar/OutChar (sisi atas char). -/
theorem in_out_ineq {inn out : Nat} {price next liquidity : U128}
    {a_to_b : Bool}
    (hin : InChar inn price next liquidity a_to_b)
    (hout : OutChar out price next liquidity a_to_b) :
    (if a_to_b then
      liquidity.val * (max price.val next.val - min price.val next.val)
          * 2^64 ≤ inn * max price.val next.val * min price.val next.val ∧
        out * 2^64 ≤ liquidity.val *
          (max price.val next.val - min price.val next.val)
    else
      liquidity.val * (max price.val next.val - min price.val next.val)
          ≤ inn * 2^64 ∧
        out * max price.val next.val * min price.val next.val ≤
          liquidity.val * (max price.val next.val - min price.val next.val)
            * 2^64) := by
  cases a_to_b with
  | true =>
    simp only [reduceCtorEq, ↓reduceIte]
    have h1 := ((hin.1 rfl).1 rfl).1
    have h2 := ((hout.1 rfl).2 rfl).1
    have he1 : inn * (max price.val next.val * min price.val next.val) =
        inn * max price.val next.val * min price.val next.val := by ring
    rw [he1] at h1
    exact ⟨h1, h2⟩
  | false =>
    simp only [reduceCtorEq, ↓reduceIte]
    have h1 := ((hin.2 rfl).1 rfl).1
    have h2 := ((hout.2 rfl).2 rfl).1
    have he2 : out * (max price.val next.val * min price.val next.val) =
        out * max price.val next.val * min price.val next.val := by ring
    rw [he2] at h2
    exact ⟨h1, h2⟩

-- ===== Ekstraksi FromAChar/FromBChar pada hasil Ok =====

theorem fromB_ok {price liquidity : U128} {spendU : U64}
    {exact_in : Bool} {nextU : U128}
    (h : FromBChar price liquidity spendU exact_in
      (core.result.Result.Ok nextU)) :
    liquidity.val ≠ 0 ∧
    (exact_in = true → price.val ≤ nextU.val ∧
      FloorChar (nextU.val - price.val) (spendU.val * 2^64)
        liquidity.val) ∧
    (exact_in = false → nextU.val ≤ price.val ∧
      CeilChar (price.val - nextU.val) (spendU.val * 2^64)
        liquidity.val) := by
  rcases h with ⟨-, herr⟩ | ⟨hL, next', hnext, h1, h2⟩ | ⟨-, herr, -⟩
  · simp at herr
  · have hnext_eq : nextU = next' := core.result.Result.Ok.inj hnext
    subst hnext_eq
    exact ⟨hL, h1, h2⟩
  · simp at herr

theorem fromA_ok {price liquidity : U128} {spendU : U64}
    {exact_in : Bool} {nextU : U128}
    (h : FromAChar price liquidity spendU exact_in
      (core.result.Result.Ok nextU)) :
    (spendU.val = 0 ∧ nextU = price) ∨
    (∃ denom : Nat,
      denom = (if exact_in then liquidity.val * 2^64 + price.val * spendU.val
               else liquidity.val * 2^64 - price.val * spendU.val) ∧
      0 < denom ∧
      CeilChar nextU.val (liquidity.val * price.val * 2^64) denom ∧
      4295048016 ≤ nextU.val ∧
      nextU.val ≤ 79226673515401279992447579055 ∧
      (exact_in = true → nextU.val ≤ price.val) ∧
      (exact_in = false → price.val ≤ nextU.val)) := by
  rcases h with ⟨h0, hnext⟩ | ⟨-, -, herr⟩ | ⟨-, -, -, -, herr⟩ |
    ⟨-, -, -, denom, v, hdenom, hdenpos, hceil, hcases⟩
  · exact Or.inl ⟨h0, core.result.Result.Ok.inj hnext⟩
  · simp at herr
  · simp at herr
  · rcases hcases with ⟨-, herr⟩ | ⟨-, -, herr⟩ |
      ⟨next', hnext, hv, hmin, hmax, h1, h2⟩ | ⟨-, herr⟩
    · simp at herr
    · simp at herr
    · have hnext_eq : nextU = next' := core.result.Result.Ok.inj hnext
      subst hnext_eq
      rw [← hv] at hceil
      exact Or.inr ⟨denom, hdenom, hdenpos, hceil, hmin, hmax, h1, h2⟩
    · simp at herr

/-- Transport FixedChar sepanjang kesamaan nilai dan harga ujung. -/
theorem fixedChar_transport {v w : Nat} {p0 p1 p1' L : U128}
    {exact_in a_to_b : Bool} (hv : v = w) (hp : p1 = p1')
    (h : FixedChar v p0 p1 L exact_in a_to_b) :
    FixedChar w p0 p1' L exact_in a_to_b := by
  subst hv
  subst hp
  exact h

/-- Bound "fixed delta target melebihi spend" (cabang tidak dapat):
    bentuk exceeds yang dimakan lemma target_* Stage 12. -/
def FixedBound (spend : Nat) (p0 p1 L : U128) (exact_in a_to_b : Bool) :
    Prop :=
  (a_to_b = exact_in →
    (exact_in = true → spend * (max p0.val p1.val * min p0.val p1.val) <
      L.val * (max p0.val p1.val - min p0.val p1.val) * 2^64) ∧
    (exact_in = false → (spend + 1) * (max p0.val p1.val * min p0.val p1.val) ≤
      L.val * (max p0.val p1.val - min p0.val p1.val) * 2^64)) ∧
  (a_to_b ≠ exact_in →
    (exact_in = true → spend * 2^64 <
      L.val * (max p0.val p1.val - min p0.val p1.val)) ∧
    (exact_in = false → (spend + 1) * 2^64 ≤
      L.val * (max p0.val p1.val - min p0.val p1.val)))

set_option maxRecDepth 10000 in
theorem fixedBound_of_try {price target liquidity : U128}
    {exact_in a_to_b : Bool} {spendU : U64}
    {valDelta : orca_whirlpool_math.math.token_math.AmountDeltaU64}
    (hlo : 0 < min price.val target.val)
    (htry : orca_whirlpool_math.math.swap_math.try_get_amount_fixed_delta
      price target liquidity exact_in a_to_b
      = ok (core.result.Result.Ok valDelta))
    (hlte : orca_whirlpool_math.math.token_math.AmountDeltaU64.lte
      valDelta spendU = ok false) :
    FixedBound spendU.val price target liquidity exact_in a_to_b := by
  have hspend64 : spendU.val < 2^64 := u64_val_lt spendU
  have hDpos : 0 < max price.val target.val * min price.val target.val :=
    Nat.mul_pos (by omega) hlo
  cases exact_in with
  | true =>
    unfold FixedBound
    constructor
    · intro hcond
      refine ⟨fun _ => ?_, fun h' => by simp at h'⟩
      rcases try_fixed_char hlo htry with ⟨v, hval, hchar⟩ |
        ⟨e, hval, hexc⟩
      · have hlt : spendU.val < v.val := by
          rcases (amountDelta_lte_spec valDelta spendU).2.mp hlte with
            ⟨e', he'⟩ | ⟨v', hv', hlt⟩
          · rw [hval] at he'
            cases he'
          · rw [hval] at hv'
            injection hv' with hv''
            subst hv''
            exact hlt
        have hc := ((hchar.1 hcond).1 rfl)
        exact (ceilChar_gt_iff hDpos hc).mp hlt
      · have he := (hexc.1 hcond).1 rfl
        have hmul : spendU.val *
            (max price.val target.val * min price.val target.val) ≤
            (2^64 - 1) * (max price.val target.val * min price.val target.val) :=
          Nat.mul_le_mul_right _ (by omega)
        exact lt_of_le_of_lt hmul he
    · intro hcond
      refine ⟨fun _ => ?_, fun h' => by simp at h'⟩
      rcases try_fixed_char hlo htry with ⟨v, hval, hchar⟩ |
        ⟨e, hval, hexc⟩
      · have hlt : spendU.val < v.val := by
          rcases (amountDelta_lte_spec valDelta spendU).2.mp hlte with
            ⟨e', he'⟩ | ⟨v', hv', hlt⟩
          · rw [hval] at he'
            cases he'
          · rw [hval] at hv'
            injection hv' with hv''
            subst hv''
            exact hlt
        have hc := ((hchar.2 hcond).1 rfl)
        exact (ceilChar_gt_iff (by positivity) hc).mp hlt
      · have he := (hexc.2 hcond).1 rfl
        have hmul : spendU.val * 2^64 ≤ (2^64 - 1) * 2^64 :=
          Nat.mul_le_mul_right _ (by omega)
        exact lt_of_le_of_lt hmul he
  | false =>
    unfold FixedBound
    constructor
    · intro hcond
      refine ⟨fun h' => by simp at h', fun _ => ?_⟩
      rcases try_fixed_char hlo htry with ⟨v, hval, hchar⟩ |
        ⟨e, hval, hexc⟩
      · have hlt : spendU.val < v.val := by
          rcases (amountDelta_lte_spec valDelta spendU).2.mp hlte with
            ⟨e', he'⟩ | ⟨v', hv', hlt⟩
          · rw [hval] at he'
            cases he'
          · rw [hval] at hv'
            injection hv' with hv''
            subst hv''
            exact hlt
        have hc := ((hchar.1 hcond).2 rfl)
        exact (floorChar_gt_iff hDpos hc).mp hlt
      · have he := (hexc.1 hcond).2 rfl
        have hmul : (spendU.val + 1) *
            (max price.val target.val * min price.val target.val) ≤
            2^64 * (max price.val target.val * min price.val target.val) :=
          Nat.mul_le_mul_right _ (by omega)
        exact le_trans hmul he
    · intro hcond
      refine ⟨fun h' => by simp at h', fun _ => ?_⟩
      rcases try_fixed_char hlo htry with ⟨v, hval, hchar⟩ |
        ⟨e, hval, hexc⟩
      · have hlt : spendU.val < v.val := by
          rcases (amountDelta_lte_spec valDelta spendU).2.mp hlte with
            ⟨e', he'⟩ | ⟨v', hv', hlt⟩
          · rw [hval] at he'
            cases he'
          · rw [hval] at hv'
            injection hv' with hv''
            subst hv''
            exact hlt
        have hc := ((hchar.2 hcond).2 rfl)
        exact (floorChar_gt_iff (by positivity) hc).mp hlt
      · have he := (hexc.2 hcond).2 rfl
        have hmul : (spendU.val + 1) * 2^64 ≤ 2^64 * 2^64 :=
          Nat.mul_le_mul_right _ (by omega)
        exact le_trans hmul he

/-- next dari get_next tidak melewati target (cabang tidak dapat). -/
theorem next_between_of_getnext {price target liquidity : U128}
    {spendU : U64} {nextU : U128} {exact_in a_to_b : Bool}
    (hPpos : 0 < price.val) (hTpos : 0 < target.val)
    (hdir : if a_to_b then target.val ≤ price.val
            else price.val ≤ target.val)
    (hbound : FixedBound spendU.val price target liquidity exact_in a_to_b)
    (hgetnext : orca_whirlpool_math.math.token_math.get_next_sqrt_price
      price liquidity spendU exact_in a_to_b
      = ok (core.result.Result.Ok nextU)) :
    (if a_to_b then target.val ≤ nextU.val ∧ nextU.val ≤ price.val
     else price.val ≤ nextU.val ∧ nextU.val ≤ target.val) := by
  have hdirection := get_next_direction price liquidity spendU exact_in
    a_to_b hPpos nextU hgetnext
  have hgn := get_next_sqrt_price_spec price liquidity spendU exact_in
    a_to_b hPpos (core.result.Result.Ok nextU) hgetnext
  cases exact_in with
  | true =>
    cases a_to_b with
    | true =>
      simp only [reduceCtorEq, ↓reduceIte] at hdir ⊢
      refine ⟨?_, hdirection.1 rfl⟩
      have hb := (hbound.1 rfl).1 rfl
      rw [max_eq_left hdir, min_eq_right hdir] at hb
      rcases fromA_ok (hgn.1 rfl) with ⟨-, hnext_eq⟩ |
        ⟨denom, hdenom, -, hceil, -, -, hnext_le, -⟩
      · rw [hnext_eq]
        exact hdir
      · simp only [reduceCtorEq, ↓reduceIte] at hdenom
        rw [hdenom] at hceil
        exact target_a_in (by positivity) hTpos (hnext_le rfl) hdir
          hceil hb
    | false =>
      simp only [reduceCtorEq, ↓reduceIte] at hdir ⊢
      refine ⟨hdirection.2 rfl, ?_⟩
      have hb := (hbound.2 (by simp)).1 rfl
      rw [max_eq_right hdir, min_eq_left hdir] at hb
      obtain ⟨-, hfrom, -⟩ := fromB_ok (hgn.2 (by simp))
      obtain ⟨hnext_ge, hfloor⟩ := hfrom rfl
      exact target_b_in (by positivity) hnext_ge hdir hfloor hb
  | false =>
    cases a_to_b with
    | true =>
      simp only [reduceCtorEq, ↓reduceIte] at hdir ⊢
      refine ⟨?_, hdirection.1 rfl⟩
      have hb := (hbound.2 (by simp)).2 rfl
      rw [max_eq_left hdir, min_eq_right hdir] at hb
      obtain ⟨-, -, hfrom⟩ := fromB_ok (hgn.2 (by simp))
      obtain ⟨hnext_le, hceil⟩ := hfrom rfl
      exact target_b_out (by positivity) hnext_le hdir hceil hb
    | false =>
      simp only [reduceCtorEq, ↓reduceIte] at hdir ⊢
      refine ⟨hdirection.2 rfl, ?_⟩
      have hb := (hbound.1 rfl).2 rfl
      rw [max_eq_right hdir, min_eq_left hdir] at hb
      rcases fromA_ok (hgn.1 rfl) with ⟨-, hnext_eq⟩ |
        ⟨denom, hdenom, hdenpos, hceil, -, -, -, hnext_ge⟩
      · rw [hnext_eq]
        exact hdir
      · simp only [reduceCtorEq, ↓reduceIte] at hdenom
        rw [hdenom] at hceil hdenpos
        have hden : price.val * spendU.val < liquidity.val * 2^64 := by
          omega
        exact target_a_out (by positivity) hPpos (hnext_ge rfl) hdir
          hden hceil hb

/-- Invers exact_in tidak dapat: fixed delta di next ≤ spend. -/
theorem fixed_le_spend_of_getnext {price liquidity : U128}
    {spendU fixedU : U64} {nextU : U128} {a_to_b : Bool}
    (hPpos : 0 < price.val)
    (hbetween : if a_to_b then nextU.val ≤ price.val
                else price.val ≤ nextU.val)
    (hgetnext : orca_whirlpool_math.math.token_math.get_next_sqrt_price
      price liquidity spendU true a_to_b
      = ok (core.result.Result.Ok nextU))
    (hfixedChar : FixedChar fixedU.val price nextU liquidity true a_to_b) :
    fixedU.val ≤ spendU.val := by
  have hgn := get_next_sqrt_price_spec price liquidity spendU true
    a_to_b hPpos (core.result.Result.Ok nextU) hgetnext
  cases a_to_b with
  | true =>
    simp only [reduceCtorEq, ↓reduceIte] at hbetween
    have hc := (hfixedChar.1 rfl).1 rfl
    rw [max_eq_left hbetween, min_eq_right hbetween] at hc
    rcases fromA_ok (hgn.1 rfl) with ⟨hspend0, hnext_eq⟩ |
      ⟨denom, hdenom, -, hceil, -, -, -, -⟩
    · rw [hnext_eq] at hc
      simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_mul] at hc
      obtain ⟨-, hc2⟩ := hc
      by_contra hgt
      push_neg at hgt
      have h1le : 1 ≤ fixedU.val := by omega
      have hmul : 1 * (price.val * price.val) ≤
          fixedU.val * (price.val * price.val) :=
        Nat.mul_le_mul_right _ h1le
      have hpos : 0 < price.val * price.val := Nat.mul_pos hPpos hPpos
      omega
    · simp only [reduceCtorEq, ↓reduceIte] at hdenom
      rw [hdenom] at hceil
      exact inv_a_in (by positivity) hPpos hbetween hceil hc
  | false =>
    simp only [reduceCtorEq, ↓reduceIte] at hbetween
    have hc := (hfixedChar.2 (by simp)).1 rfl
    rw [max_eq_right hbetween, min_eq_left hbetween] at hc
    obtain ⟨-, hfrom, -⟩ := fromB_ok (hgn.2 (by simp))
    obtain ⟨-, hfloor⟩ := hfrom rfl
    exact inv_b_in (by positivity) hfloor hc

/-- FixedChar ceil unik (dapat: fixed recompute = val.value). -/
theorem fixedChar_unique_true {v w : Nat} {p0 p1 L : U128} {a_to_b : Bool}
    (hlo : 0 < min p0.val p1.val)
    (hv : FixedChar v p0 p1 L true a_to_b)
    (hw : FixedChar w p0 p1 L true a_to_b) : v = w := by
  cases a_to_b with
  | true =>
    exact ceilChar_unique
      (Nat.mul_pos (by omega) hlo) ((hv.1 rfl).1 rfl) ((hw.1 rfl).1 rfl)
  | false =>
    exact ceilChar_unique (by positivity) ((hv.2 (by simp)).1 rfl)
      ((hw.2 (by simp)).1 rfl)

/-- Karakterisasi raw compute_swap: persamaan sub-fungsi per kuadran,
    tanpa spec delta/get_next (itu diterapkan di swap_finish setelah
    next terbukti di antara price dan target). -/
def SwapChar (amount : U64) (fee_rate : U16)
    (liquidity price target : U128) (exact_in a_to_b : Bool)
    (s : orca_whirlpool_math.math.swap_math.SwapStepComputation) : Prop :=
  ∃ (valDelta : orca_whirlpool_math.math.token_math.AmountDeltaU64)
    (spendU : U64) (nextU : U128)
    (fixedU unfixedU inU outRawU outU feeU : U64) (dapat : Bool),
    orca_whirlpool_math.math.swap_math.try_get_amount_fixed_delta
        price target liquidity exact_in a_to_b
        = ok (core.result.Result.Ok valDelta) ∧
    orca_whirlpool_math.math.token_math.AmountDeltaU64.lte valDelta spendU
        = ok dapat ∧
    (exact_in = true → FloorChar spendU.val
        (amount.val * (1000000 - fee_rate.val)) 1000000) ∧
    (exact_in = false → spendU = amount) ∧
    ((dapat = true ∧ nextU = target) ∨
      (dapat = false ∧
        orca_whirlpool_math.math.token_math.get_next_sqrt_price
          price liquidity spendU exact_in a_to_b
          = ok (core.result.Result.Ok nextU))) ∧
    orca_whirlpool_math.math.swap_math.get_amount_unfixed_delta
        price nextU liquidity exact_in a_to_b
        = ok (core.result.Result.Ok unfixedU) ∧
    ((nextU = target ∧
        orca_whirlpool_math.math.token_math.AmountDeltaU64.value valDelta
          = ok fixedU) ∨
      orca_whirlpool_math.math.swap_math.get_amount_fixed_delta
          price nextU liquidity exact_in a_to_b
          = ok (core.result.Result.Ok fixedU)) ∧
    ((exact_in = true ∧ inU = fixedU ∧ outRawU = unfixedU) ∨
      (exact_in = false ∧ inU = unfixedU ∧ outRawU = fixedU)) ∧
    ((exact_in = true ∧ outU = outRawU) ∨
      (exact_in = false ∧ outU.val = min outRawU.val amount.val)) ∧
    (((exact_in = true ∧ nextU ≠ target) ∧ amount - inU = ok feeU) ∨
      (¬(exact_in = true ∧ nextU ≠ target) ∧
        ∃ iIn iFee iSub fee128 : U128,
          lift (UScalar.cast UScalarTy.U128 inU) = ok iIn ∧
          lift (UScalar.cast UScalarTy.U128 fee_rate) = ok iFee ∧
          orca_whirlpool_math.math.token_math.FEE_RATE_MUL_VALUE - iFee
            = ok iSub ∧
          orca_whirlpool_math.math.bit_math.checked_mul_div_round_up
              iIn iFee iSub = ok (core.result.Result.Ok fee128) ∧
          U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from fee128
            = ok (core.result.Result.Ok feeU))) ∧
    s = { amount_in := inU, amount_out := outU,
          next_price := nextU, fee_amount := feeU }

set_option maxRecDepth 100000 in
/-- Finish: SwapChar + batas harga/target ⇒ 4 kesimpulan theorem. -/
theorem swap_finish {amount : U64} {fee_rate : U16}
    {liquidity price target : U128} {exact_in a_to_b : Bool}
    {s : orca_whirlpool_math.math.swap_math.SwapStepComputation}
    (hprice : 4295048016 ≤ price.val ∧
      price.val ≤ 79226673515401279992447579055)
    (htarget : 4295048016 ≤ target.val ∧
      target.val ≤ 79226673515401279992447579055)
    (hdir : if a_to_b then target.val ≤ price.val
            else price.val ≤ target.val)
    (hchar : SwapChar amount fee_rate liquidity price target exact_in
      a_to_b s) :
    let lo := min price.val s.next_price.val
    let hi := max price.val s.next_price.val
    (if a_to_b then target.val ≤ s.next_price.val ∧
        s.next_price.val ≤ price.val
      else price.val ≤ s.next_price.val ∧
        s.next_price.val ≤ target.val) ∧
    (if a_to_b then
      liquidity.val * (hi - lo) * 2 ^ 64 ≤ s.amount_in.val * hi * lo ∧
        s.amount_out.val * 2 ^ 64 ≤ liquidity.val * (hi - lo)
    else
      liquidity.val * (hi - lo) ≤ s.amount_in.val * 2 ^ 64 ∧
        s.amount_out.val * hi * lo ≤ liquidity.val * (hi - lo) * 2 ^ 64) ∧
    (if exact_in then s.amount_in.val + s.fee_amount.val ≤ amount.val
      else s.amount_out.val ≤ amount.val) ∧
    s.amount_in.val * fee_rate.val ≤
      s.fee_amount.val * (1000000 - fee_rate.val) := by
  obtain ⟨valDelta, spendU, nextU, fixedU, unfixedU, inU, outRawU, outU,
    feeU, dapat, htry, hlte, hspend, hspend_out, hnext, hunfixed, hfixed,
    hinout, hout, hfee, hs⟩ := hchar
  subst hs
  dsimp only
  have hf : fee_rate.val < 1000000 := by
    have h := u16_val_lt fee_rate
    omega
  have hPpos : 0 < price.val := by omega
  have hTpos : 0 < target.val := by omega
  have hloPT : 0 < min price.val target.val := by omega
  -- Fakta kunci per kuadran dapat / tidak dapat.
  have key : (if a_to_b then target.val ≤ nextU.val ∧
        nextU.val ≤ price.val
      else price.val ≤ nextU.val ∧ nextU.val ≤ target.val) ∧
      FixedChar fixedU.val price nextU liquidity exact_in a_to_b ∧
      UnfixedChar unfixedU.val price nextU liquidity exact_in a_to_b ∧
      (exact_in = true → inU.val ≤ spendU.val) := by
    rcases hnext with ⟨hdapat, hnext_eq⟩ | ⟨hdapat, hgetnext⟩
    · -- dapat: next = target, fixed Valid ≤ spend
      have hbetween : (if a_to_b then target.val ≤ nextU.val ∧
            nextU.val ≤ price.val
          else price.val ≤ nextU.val ∧ nextU.val ≤ target.val) := by
        rw [hnext_eq]
        cases a_to_b with
        | true =>
          simp only [reduceCtorEq, ↓reduceIte] at hdir ⊢
          exact ⟨le_refl _, hdir⟩
        | false =>
          simp only [reduceCtorEq, ↓reduceIte] at hdir ⊢
          exact ⟨hdir, le_refl _⟩
      have hloPN : 0 < min price.val nextU.val := by
        rw [hnext_eq]
        exact hloPT
      obtain ⟨vT, hvalDelta, hvT_le⟩ :
          ∃ v : U64, valDelta =
              orca_whirlpool_math.math.token_math.AmountDeltaU64.Valid v ∧
            v.val ≤ spendU.val := by
        have hlte' : orca_whirlpool_math.math.token_math.AmountDeltaU64.lte
            valDelta spendU = ok true := by
          rw [← hdapat]
          exact hlte
        exact (amountDelta_lte_spec valDelta spendU).1.mp hlte'
      have hvTChar : FixedChar vT.val price target liquidity exact_in
          a_to_b := by
        rcases try_fixed_char hloPT htry with ⟨v', hval', hchar⟩ |
          ⟨e, hval', -⟩
        · rw [hvalDelta] at hval'
          injection hval' with hv''
          subst hv''
          exact hchar
        · rw [hvalDelta] at hval'
          cases hval'
      have hfixedChar : FixedChar fixedU.val price nextU liquidity
          exact_in a_to_b := by
        rcases hfixed with ⟨-, hvalue⟩ | hfixed_eq
        · have hval_eq : valDelta =
              orca_whirlpool_math.math.token_math.AmountDeltaU64.Valid
                fixedU :=
            (amountDelta_value_spec valDelta fixedU).mp hvalue
          rw [hvalDelta] at hval_eq
          have hv'' : vT = fixedU :=
            orca_whirlpool_math.math.token_math.AmountDeltaU64.Valid.inj
              hval_eq
          exact fixedChar_transport
            (congrArg (fun u : U64 => u.val) hv'') hnext_eq.symm hvTChar
        · exact get_fixed_char hloPN hfixed_eq
      refine ⟨hbetween, hfixedChar, get_unfixed_char hloPN hunfixed, ?_⟩
      intro hexact
      subst hexact
      rcases hinout with ⟨-, hinU_eq, -⟩ | ⟨hcontra, -, -⟩
      · rw [hinU_eq]
        have hfixedT : FixedChar fixedU.val price target liquidity true
            a_to_b := by
          rw [← hnext_eq]
          exact hfixedChar
        have heq : fixedU.val = vT.val :=
          fixedChar_unique_true hloPT hfixedT hvTChar
        omega
      · simp at hcontra
    · -- tidak dapat: get_next, target tidak terlewati, invers
      have hbound : FixedBound spendU.val price target liquidity
          exact_in a_to_b := by
        have hlte' : orca_whirlpool_math.math.token_math.AmountDeltaU64.lte
            valDelta spendU = ok false := by
          rw [← hdapat]
          exact hlte
        exact fixedBound_of_try hloPT htry hlte'
      have hbetween := next_between_of_getnext hPpos hTpos hdir hbound
        hgetnext
      have hloPN : 0 < min price.val nextU.val := by
        cases a_to_b with
        | true =>
          simp only [reduceCtorEq, ↓reduceIte] at hbetween
          omega
        | false =>
          simp only [reduceCtorEq, ↓reduceIte] at hbetween
          omega
      have hfixedChar : FixedChar fixedU.val price nextU liquidity
          exact_in a_to_b := by
        rcases hfixed with ⟨hnext_eq, hvalue⟩ | hfixed_eq
        · have hval_eq : valDelta =
              orca_whirlpool_math.math.token_math.AmountDeltaU64.Valid
                fixedU :=
            (amountDelta_value_spec valDelta fixedU).mp hvalue
          rw [hnext_eq]
          rcases try_fixed_char hloPT htry with ⟨v', hval', hchar⟩ |
            ⟨e, hval', -⟩
          · rw [hval_eq] at hval'
            injection hval' with hv''
            subst hv''
            exact hchar
          · rw [hval_eq] at hval'
            cases hval'
        · exact get_fixed_char hloPN hfixed_eq
      refine ⟨hbetween, hfixedChar, get_unfixed_char hloPN hunfixed, ?_⟩
      intro hexact
      subst hexact
      rcases hinout with ⟨-, hinU_eq, -⟩ | ⟨hcontra, -, -⟩
      · rw [hinU_eq]
        have hbetween' : (if a_to_b then nextU.val ≤ price.val
            else price.val ≤ nextU.val) := by
          cases a_to_b with
          | true =>
            simp only [reduceCtorEq, ↓reduceIte] at hbetween ⊢
            exact hbetween.2
          | false =>
            simp only [reduceCtorEq, ↓reduceIte] at hbetween ⊢
            exact hbetween.1
        exact fixed_le_spend_of_getnext hPpos hbetween' hgetnext
          hfixedChar
      · simp at hcontra
  obtain ⟨hbetween, hfixedChar, hunfixedChar, hinn_le⟩ := key
  -- amount_in ceil / amount_out floor di (price, next)
  have hinoutChar : InChar inU.val price nextU liquidity a_to_b ∧
      OutChar outRawU.val price nextU liquidity a_to_b := by
    cases exact_in with
    | true =>
      rcases hinout with ⟨-, rfl, rfl⟩ | ⟨hcontra, -, -⟩
      · exact ⟨inChar_of_fixed_true hfixedChar,
          outChar_of_unfixed_true hunfixedChar⟩
      · simp at hcontra
    | false =>
      rcases hinout with ⟨hcontra, -, -⟩ | ⟨-, rfl, rfl⟩
      · simp at hcontra
      · exact ⟨inChar_of_unfixed_false hunfixedChar,
          outChar_of_fixed_false hfixedChar⟩
  -- Kesimpulan (2) + cap exact_out
  have hout_le : outU.val ≤ outRawU.val := by
    rcases hout with ⟨-, rfl⟩ | ⟨-, hout_eq⟩
    · exact le_refl _
    · rw [hout_eq]
      exact min_le_left _ _
  have h2raw := in_out_ineq hinoutChar.1 hinoutChar.2
  have h2 : (if a_to_b then
        liquidity.val * (max price.val nextU.val - min price.val nextU.val)
            * 2^64 ≤ inU.val * max price.val nextU.val *
              min price.val nextU.val ∧
          outU.val * 2^64 ≤ liquidity.val *
            (max price.val nextU.val - min price.val nextU.val)
      else
        liquidity.val * (max price.val nextU.val - min price.val nextU.val)
            ≤ inU.val * 2^64 ∧
          outU.val * max price.val nextU.val * min price.val nextU.val ≤
            liquidity.val *
              (max price.val nextU.val - min price.val nextU.val)
              * 2^64) := by
    cases a_to_b with
    | true =>
      simp only [reduceCtorEq, ↓reduceIte] at h2raw ⊢
      exact ⟨h2raw.1, le_trans (Nat.mul_le_mul_right _ hout_le) h2raw.2⟩
    | false =>
      simp only [reduceCtorEq, ↓reduceIte] at h2raw ⊢
      refine ⟨h2raw.1, le_trans ?_ h2raw.2⟩
      have hmul := Nat.mul_le_mul_right
        (max price.val nextU.val * min price.val nextU.val) hout_le
      have he1 : outU.val * max price.val nextU.val *
          min price.val nextU.val =
          outU.val * (max price.val nextU.val * min price.val nextU.val) := by
        ring
      have he2 : outRawU.val * max price.val nextU.val *
          min price.val nextU.val =
          outRawU.val * (max price.val nextU.val *
            min price.val nextU.val) := by
        ring
      omega
  -- Kesimpulan (3) dan (4): fee 3 mode
  have hfee_concl : (if exact_in then inU.val + feeU.val ≤ amount.val
        else outU.val ≤ amount.val) ∧
      inU.val * fee_rate.val ≤ feeU.val * (1000000 - fee_rate.val) := by
    rcases hfee with ⟨⟨hexact, -⟩, hsub⟩ |
      ⟨-, iIn, iFee, iSub, fee128, hiIn, hiFee, hiSub, hrFee, hrTry⟩
    · subst hexact
      simp only [reduceCtorEq, ↓reduceIte]
      obtain ⟨-, hfee_eq⟩ := sub_ok_val hsub
      exact fee_finish_sub hf (hspend rfl) (hinn_le rfl) hfee_eq
    · have hceil := fee_ceilChar hiIn hiFee hiSub hrFee hrTry
      cases exact_in with
      | true =>
        simp only [reduceCtorEq, ↓reduceIte]
        exact fee_finish_ceil hf (hspend rfl) (hinn_le rfl) hceil
      | false =>
        simp only [reduceCtorEq, ↓reduceIte]
        refine ⟨?_, fee_ceil_imp hceil⟩
        rcases hout with ⟨hcontra, -⟩ | ⟨-, hout_eq⟩
        · simp at hcontra
        · rw [hout_eq]
          exact min_le_right _ _
  exact ⟨hbetween, h2, hfee_concl.1, hfee_concl.2⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 10000 in
/-- Karakterisasi compute_swap 4 kuadran exact_in × dapat:
    ekstraksi persamaan raw dari 1276 baris Aeneas, leaf mati
    (Break, retest exact_in, target = target) dibunuh simp/branch_ok. -/
theorem compute_swap_char {amount : U64} {fee_rate : U16}
    {liquidity price target : U128} {exact_in a_to_b : Bool}
    {s : orca_whirlpool_math.math.swap_math.SwapStepComputation}
    (h : orca_whirlpool_math.math.swap_math.compute_swap amount fee_rate
      liquidity price target exact_in a_to_b
      = ok (core.result.Result.Ok s)) :
    SwapChar amount fee_rate liquidity price target exact_in a_to_b s := by
  cases exact_in with
  | true =>
    unfold SwapChar
    unfold orca_whirlpool_math.math.swap_math.compute_swap at h
    bind_step h r hr
    bind_step h cf hcf
    rcases branch_ok hcf with ⟨valDelta, htryEq, rfl⟩ | ⟨e, -, rfl⟩
    swap
    · try dsimp only at h
      exact (from_residual_ne_ok h).elim
    try dsimp only at h
    rw [htryEq] at hr
    simp only [reduceCtorEq, ↓reduceIte] at h
    bind_step h iAmt hiAmt
    bind_step h iFee hiFee
    bind_step h iSub hiSub
    bind_step h rCalc hrCalc
    bind_step h cf hcf
    rcases branch_ok hcf with ⟨calc128, hcalcEq, rfl⟩ | ⟨e, -, rfl⟩
    swap
    · try dsimp only at h
      exact (from_residual_ne_ok h).elim
    try dsimp only at h
    rw [hcalcEq] at hrCalc
    bind_step h rTry hrTry
    bind_step h cf hcf
    rcases branch_ok hcf with ⟨spendU, hspendEq, rfl⟩ | ⟨e, -, rfl⟩
    swap
    · try dsimp only at h
      exact (from_residual_ne_ok h).elim
    try dsimp only at h
    rw [hspendEq] at hrTry
    have hspend : (true = true → FloorChar spendU.val
        (amount.val * (1000000 - fee_rate.val)) 1000000) :=
      fun _ => calc_floorChar hiAmt hiFee hiSub hrCalc hrTry
    have hspend_out : (true = false → spendU = amount) :=
      fun h' => by simp at h'
    bind_step h b hlte
    cases hb : b with
    | true =>
      rw [hb] at hlte
      simp only [hb, reduceCtorEq, ↓reduceIte] at h
      bind_step h rUnf hrUnf
      bind_step h cf hcf
      rcases branch_ok hcf with ⟨unfixedU, hunfixedEq, rfl⟩ | ⟨e, -, rfl⟩
      swap
      · try dsimp only at h
        exact (from_residual_ne_ok h).elim
      try dsimp only at h
      rw [hunfixedEq] at hrUnf
      bind_step h b1 hexceeds
      cases hb1 : b1 with
      | true =>
        simp only [hb1, reduceCtorEq, ↓reduceIte] at h
        bind_step h rFixed hrFixed
        bind_step h cf hcf
        rcases branch_ok hcf with ⟨fixedU, hfixedEq, rfl⟩ | ⟨e, -, rfl⟩
        swap
        · try dsimp only at h
          exact (from_residual_ne_ok h).elim
        try dsimp only at h
        rw [hfixedEq] at hrFixed
        have hnext_fact : ((true = true ∧ target = target) ∨
            (true = false ∧ orca_whirlpool_math.math.token_math.get_next_sqrt_price
              price liquidity spendU true a_to_b
              = ok (core.result.Result.Ok target))) :=
          Or.inl ⟨rfl, rfl⟩
        have hfixed_fact : ((target = target ∧
            orca_whirlpool_math.math.token_math.AmountDeltaU64.value valDelta = ok fixedU) ∨
            orca_whirlpool_math.math.swap_math.get_amount_fixed_delta price target liquidity true a_to_b
              = ok (core.result.Result.Ok fixedU)) :=
          Or.inr hrFixed
        bind_step h inout hinout
        bind_step h outU hout
        have hinout_eq : inout = (fixedU, unfixedU) :=
          (Result.ok_injective hinout).symm
        subst hinout_eq
        have hout_eq : outU = unfixedU := by
          dsimp only at hout
          exact (Result.ok_injective hout).symm
        have hinout_fact : (true = true ∧ fixedU = fixedU ∧
            unfixedU = unfixedU) ∨ (true = false ∧ fixedU = unfixedU ∧
            unfixedU = fixedU) := Or.inl ⟨rfl, rfl, rfl⟩
        have hout_fact : (true = true ∧ outU = unfixedU) ∨
            (true = false ∧ outU.val = min unfixedU.val amount.val) :=
          Or.inl ⟨rfl, hout_eq⟩
        bind_step h iIn hiIn
        bind_step h iFee2 hiFee2
        bind_step h iFee3 hiFee3
        bind_step h iSub2 hiSub2
        bind_step h rFee hrFee
        bind_step h cf hcf
        rcases branch_ok hcf with ⟨fee128, hfeeEq, rfl⟩ | ⟨e, -, rfl⟩
        swap
        · try dsimp only at h
          exact (from_residual_ne_ok h).elim
        try dsimp only at h
        rw [hfeeEq] at hrFee
        bind_step h rFeeTry hrFeeTry
        bind_step h cf hcf
        rcases branch_ok hcf with ⟨feeU, hfeeTryEq, rfl⟩ | ⟨e, -, rfl⟩
        swap
        · try dsimp only at h
          exact (from_residual_ne_ok h).elim
        try dsimp only at h
        rw [hfeeTryEq] at hrFeeTry
        have hiFee_eq : iFee3 = iFee2 := by
          have h1 : UScalar.cast UScalarTy.U128 fee_rate = iFee3 :=
            Result.ok_injective hiFee3
          have h2 : UScalar.cast UScalarTy.U128 fee_rate = iFee2 :=
            Result.ok_injective hiFee2
          rw [← h1, ← h2]
        rw [hiFee_eq] at hiSub2
        have hfee_fact : (((true = true ∧ target ≠ target) ∧
            amount - fixedU = ok feeU) ∨
            (¬(true = true ∧ target ≠ target) ∧
              ∃ iIn iFee iSub fee128 : U128,
                lift (UScalar.cast UScalarTy.U128 fixedU) = ok iIn ∧
                lift (UScalar.cast UScalarTy.U128 fee_rate) = ok iFee ∧
                orca_whirlpool_math.math.token_math.FEE_RATE_MUL_VALUE - iFee = ok iSub ∧
                orca_whirlpool_math.math.bit_math.checked_mul_div_round_up iIn iFee iSub
                  = ok (core.result.Result.Ok fee128) ∧
                U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from fee128
                  = ok (core.result.Result.Ok feeU))) :=
          Or.inr ⟨by simp, iIn, iFee2, iSub2, fee128,
            hiIn, hiFee2, hiSub2, hrFee, hrFeeTry⟩
        try dsimp only at h
        have hs : s = { amount_in := fixedU, amount_out := outU,
                        next_price := target, fee_amount := feeU } :=
          (core.result.Result.Ok.inj (Result.ok_injective h)).symm
        exact ⟨valDelta, spendU, target, fixedU, unfixedU, fixedU,
          unfixedU, outU, feeU, true, hr, hlte, hspend,
          hspend_out, hnext_fact, hrUnf, hfixed_fact, hinout_fact,
          hout_fact, hfee_fact, hs⟩
      | false =>
        simp only [hb1, reduceCtorEq, ↓reduceIte] at h
        bind_step h fixedU hvalue
        have hnext_fact : ((true = true ∧ target = target) ∨
            (true = false ∧ orca_whirlpool_math.math.token_math.get_next_sqrt_price
              price liquidity spendU true a_to_b
              = ok (core.result.Result.Ok target))) :=
          Or.inl ⟨rfl, rfl⟩
        have hfixed_fact : ((target = target ∧
            orca_whirlpool_math.math.token_math.AmountDeltaU64.value valDelta = ok fixedU) ∨
            orca_whirlpool_math.math.swap_math.get_amount_fixed_delta price target liquidity true a_to_b
              = ok (core.result.Result.Ok fixedU)) :=
          Or.inl ⟨rfl, hvalue⟩
        bind_step h inout hinout
        bind_step h outU hout
        have hinout_eq : inout = (fixedU, unfixedU) :=
          (Result.ok_injective hinout).symm
        subst hinout_eq
        have hout_eq : outU = unfixedU := by
          dsimp only at hout
          exact (Result.ok_injective hout).symm
        have hinout_fact : (true = true ∧ fixedU = fixedU ∧
            unfixedU = unfixedU) ∨ (true = false ∧ fixedU = unfixedU ∧
            unfixedU = fixedU) := Or.inl ⟨rfl, rfl, rfl⟩
        have hout_fact : (true = true ∧ outU = unfixedU) ∨
            (true = false ∧ outU.val = min unfixedU.val amount.val) :=
          Or.inl ⟨rfl, hout_eq⟩
        bind_step h iIn hiIn
        bind_step h iFee2 hiFee2
        bind_step h iFee3 hiFee3
        bind_step h iSub2 hiSub2
        bind_step h rFee hrFee
        bind_step h cf hcf
        rcases branch_ok hcf with ⟨fee128, hfeeEq, rfl⟩ | ⟨e, -, rfl⟩
        swap
        · try dsimp only at h
          exact (from_residual_ne_ok h).elim
        try dsimp only at h
        rw [hfeeEq] at hrFee
        bind_step h rFeeTry hrFeeTry
        bind_step h cf hcf
        rcases branch_ok hcf with ⟨feeU, hfeeTryEq, rfl⟩ | ⟨e, -, rfl⟩
        swap
        · try dsimp only at h
          exact (from_residual_ne_ok h).elim
        try dsimp only at h
        rw [hfeeTryEq] at hrFeeTry
        have hiFee_eq : iFee3 = iFee2 := by
          have h1 : UScalar.cast UScalarTy.U128 fee_rate = iFee3 :=
            Result.ok_injective hiFee3
          have h2 : UScalar.cast UScalarTy.U128 fee_rate = iFee2 :=
            Result.ok_injective hiFee2
          rw [← h1, ← h2]
        rw [hiFee_eq] at hiSub2
        have hfee_fact : (((true = true ∧ target ≠ target) ∧
            amount - fixedU = ok feeU) ∨
            (¬(true = true ∧ target ≠ target) ∧
              ∃ iIn iFee iSub fee128 : U128,
                lift (UScalar.cast UScalarTy.U128 fixedU) = ok iIn ∧
                lift (UScalar.cast UScalarTy.U128 fee_rate) = ok iFee ∧
                orca_whirlpool_math.math.token_math.FEE_RATE_MUL_VALUE - iFee = ok iSub ∧
                orca_whirlpool_math.math.bit_math.checked_mul_div_round_up iIn iFee iSub
                  = ok (core.result.Result.Ok fee128) ∧
                U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from fee128
                  = ok (core.result.Result.Ok feeU))) :=
          Or.inr ⟨by simp, iIn, iFee2, iSub2, fee128,
            hiIn, hiFee2, hiSub2, hrFee, hrFeeTry⟩
        try dsimp only at h
        have hs : s = { amount_in := fixedU, amount_out := outU,
                        next_price := target, fee_amount := feeU } :=
          (core.result.Result.Ok.inj (Result.ok_injective h)).symm
        exact ⟨valDelta, spendU, target, fixedU, unfixedU, fixedU,
          unfixedU, outU, feeU, true, hr, hlte, hspend,
          hspend_out, hnext_fact, hrUnf, hfixed_fact, hinout_fact,
          hout_fact, hfee_fact, hs⟩
    | false =>
      rw [hb] at hlte
      simp only [hb, reduceCtorEq, ↓reduceIte] at h
      bind_step h rNext hrNext
      bind_step h cf hcf
      rcases branch_ok hcf with ⟨nextU, hnextEq, rfl⟩ | ⟨e, -, rfl⟩
      swap
      · try dsimp only at h
        exact (from_residual_ne_ok h).elim
      try dsimp only at h
      rw [hnextEq] at hrNext
      bind_step h rUnf hrUnf
      bind_step h cf hcf
      rcases branch_ok hcf with ⟨unfixedU, hunfixedEq, rfl⟩ | ⟨e, -, rfl⟩
      swap
      · try dsimp only at h
        exact (from_residual_ne_ok h).elim
      try dsimp only at h
      rw [hunfixedEq] at hrUnf
      by_cases hnext_target : nextU = target
      · repeat rw [if_pos hnext_target] at h
        bind_step h b1 hexceeds
        cases hb1 : b1 with
        | true =>
          simp only [hb1, reduceCtorEq, ↓reduceIte] at h
          bind_step h rFixed hrFixed
          bind_step h cf hcf
          rcases branch_ok hcf with ⟨fixedU, hfixedEq, rfl⟩ | ⟨e, -, rfl⟩
          swap
          · try dsimp only at h
            exact (from_residual_ne_ok h).elim
          try dsimp only at h
          rw [hfixedEq] at hrFixed
          have hnext_fact : ((false = true ∧ nextU = target) ∨
              (false = false ∧ orca_whirlpool_math.math.token_math.get_next_sqrt_price
                price liquidity spendU true a_to_b
                = ok (core.result.Result.Ok nextU))) :=
            Or.inr ⟨rfl, hrNext⟩
          have hfixed_fact : ((nextU = target ∧
              orca_whirlpool_math.math.token_math.AmountDeltaU64.value valDelta = ok fixedU) ∨
              orca_whirlpool_math.math.swap_math.get_amount_fixed_delta price nextU liquidity true a_to_b
                = ok (core.result.Result.Ok fixedU)) :=
            Or.inr hrFixed
          bind_step h inout hinout
          bind_step h outU hout
          have hinout_eq : inout = (fixedU, unfixedU) :=
            (Result.ok_injective hinout).symm
          subst hinout_eq
          have hout_eq : outU = unfixedU := by
            dsimp only at hout
            exact (Result.ok_injective hout).symm
          have hinout_fact : (true = true ∧ fixedU = fixedU ∧
              unfixedU = unfixedU) ∨ (true = false ∧ fixedU = unfixedU ∧
              unfixedU = fixedU) := Or.inl ⟨rfl, rfl, rfl⟩
          have hout_fact : (true = true ∧ outU = unfixedU) ∨
              (true = false ∧ outU.val = min unfixedU.val amount.val) :=
            Or.inl ⟨rfl, hout_eq⟩
          try repeat rw [if_pos hnext_target] at h
          bind_step h iIn hiIn
          bind_step h iFee2 hiFee2
          bind_step h iFee3 hiFee3
          bind_step h iSub2 hiSub2
          bind_step h rFee hrFee
          bind_step h cf hcf
          rcases branch_ok hcf with ⟨fee128, hfeeEq, rfl⟩ | ⟨e, -, rfl⟩
          swap
          · try dsimp only at h
            exact (from_residual_ne_ok h).elim
          try dsimp only at h
          rw [hfeeEq] at hrFee
          bind_step h rFeeTry hrFeeTry
          bind_step h cf hcf
          rcases branch_ok hcf with ⟨feeU, hfeeTryEq, rfl⟩ | ⟨e, -, rfl⟩
          swap
          · try dsimp only at h
            exact (from_residual_ne_ok h).elim
          try dsimp only at h
          rw [hfeeTryEq] at hrFeeTry
          have hiFee_eq : iFee3 = iFee2 := by
            have h1 : UScalar.cast UScalarTy.U128 fee_rate = iFee3 :=
              Result.ok_injective hiFee3
            have h2 : UScalar.cast UScalarTy.U128 fee_rate = iFee2 :=
              Result.ok_injective hiFee2
            rw [← h1, ← h2]
          rw [hiFee_eq] at hiSub2
          have hfee_fact : (((true = true ∧ nextU ≠ target) ∧
              amount - fixedU = ok feeU) ∨
              (¬(true = true ∧ nextU ≠ target) ∧
                ∃ iIn iFee iSub fee128 : U128,
                  lift (UScalar.cast UScalarTy.U128 fixedU) = ok iIn ∧
                  lift (UScalar.cast UScalarTy.U128 fee_rate) = ok iFee ∧
                  orca_whirlpool_math.math.token_math.FEE_RATE_MUL_VALUE - iFee = ok iSub ∧
                  orca_whirlpool_math.math.bit_math.checked_mul_div_round_up iIn iFee iSub
                    = ok (core.result.Result.Ok fee128) ∧
                  U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from fee128
                    = ok (core.result.Result.Ok feeU))) :=
            Or.inr ⟨by simp [hnext_target], iIn, iFee2, iSub2, fee128,
              hiIn, hiFee2, hiSub2, hrFee, hrFeeTry⟩
          try dsimp only at h
          have hs : s = { amount_in := fixedU, amount_out := outU,
                          next_price := nextU, fee_amount := feeU } :=
            (core.result.Result.Ok.inj (Result.ok_injective h)).symm
          exact ⟨valDelta, spendU, nextU, fixedU, unfixedU, fixedU,
            unfixedU, outU, feeU, false, hr, hlte, hspend,
            hspend_out, hnext_fact, hrUnf, hfixed_fact, hinout_fact,
            hout_fact, hfee_fact, hs⟩
        | false =>
          simp only [hb1, reduceCtorEq, ↓reduceIte] at h
          bind_step h fixedU hvalue
          have hnext_fact : ((false = true ∧ nextU = target) ∨
              (false = false ∧ orca_whirlpool_math.math.token_math.get_next_sqrt_price
                price liquidity spendU true a_to_b
                = ok (core.result.Result.Ok nextU))) :=
            Or.inr ⟨rfl, hrNext⟩
          have hfixed_fact : ((nextU = target ∧
              orca_whirlpool_math.math.token_math.AmountDeltaU64.value valDelta = ok fixedU) ∨
              orca_whirlpool_math.math.swap_math.get_amount_fixed_delta price nextU liquidity true a_to_b
                = ok (core.result.Result.Ok fixedU)) :=
            Or.inl ⟨hnext_target, hvalue⟩
          bind_step h inout hinout
          bind_step h outU hout
          have hinout_eq : inout = (fixedU, unfixedU) :=
            (Result.ok_injective hinout).symm
          subst hinout_eq
          have hout_eq : outU = unfixedU := by
            dsimp only at hout
            exact (Result.ok_injective hout).symm
          have hinout_fact : (true = true ∧ fixedU = fixedU ∧
              unfixedU = unfixedU) ∨ (true = false ∧ fixedU = unfixedU ∧
              unfixedU = fixedU) := Or.inl ⟨rfl, rfl, rfl⟩
          have hout_fact : (true = true ∧ outU = unfixedU) ∨
              (true = false ∧ outU.val = min unfixedU.val amount.val) :=
            Or.inl ⟨rfl, hout_eq⟩
          try repeat rw [if_pos hnext_target] at h
          bind_step h iIn hiIn
          bind_step h iFee2 hiFee2
          bind_step h iFee3 hiFee3
          bind_step h iSub2 hiSub2
          bind_step h rFee hrFee
          bind_step h cf hcf
          rcases branch_ok hcf with ⟨fee128, hfeeEq, rfl⟩ | ⟨e, -, rfl⟩
          swap
          · try dsimp only at h
            exact (from_residual_ne_ok h).elim
          try dsimp only at h
          rw [hfeeEq] at hrFee
          bind_step h rFeeTry hrFeeTry
          bind_step h cf hcf
          rcases branch_ok hcf with ⟨feeU, hfeeTryEq, rfl⟩ | ⟨e, -, rfl⟩
          swap
          · try dsimp only at h
            exact (from_residual_ne_ok h).elim
          try dsimp only at h
          rw [hfeeTryEq] at hrFeeTry
          have hiFee_eq : iFee3 = iFee2 := by
            have h1 : UScalar.cast UScalarTy.U128 fee_rate = iFee3 :=
              Result.ok_injective hiFee3
            have h2 : UScalar.cast UScalarTy.U128 fee_rate = iFee2 :=
              Result.ok_injective hiFee2
            rw [← h1, ← h2]
          rw [hiFee_eq] at hiSub2
          have hfee_fact : (((true = true ∧ nextU ≠ target) ∧
              amount - fixedU = ok feeU) ∨
              (¬(true = true ∧ nextU ≠ target) ∧
                ∃ iIn iFee iSub fee128 : U128,
                  lift (UScalar.cast UScalarTy.U128 fixedU) = ok iIn ∧
                  lift (UScalar.cast UScalarTy.U128 fee_rate) = ok iFee ∧
                  orca_whirlpool_math.math.token_math.FEE_RATE_MUL_VALUE - iFee = ok iSub ∧
                  orca_whirlpool_math.math.bit_math.checked_mul_div_round_up iIn iFee iSub
                    = ok (core.result.Result.Ok fee128) ∧
                  U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from fee128
                    = ok (core.result.Result.Ok feeU))) :=
            Or.inr ⟨by simp [hnext_target], iIn, iFee2, iSub2, fee128,
              hiIn, hiFee2, hiSub2, hrFee, hrFeeTry⟩
          try dsimp only at h
          have hs : s = { amount_in := fixedU, amount_out := outU,
                          next_price := nextU, fee_amount := feeU } :=
            (core.result.Result.Ok.inj (Result.ok_injective h)).symm
          exact ⟨valDelta, spendU, nextU, fixedU, unfixedU, fixedU,
            unfixedU, outU, feeU, false, hr, hlte, hspend,
            hspend_out, hnext_fact, hrUnf, hfixed_fact, hinout_fact,
            hout_fact, hfee_fact, hs⟩
      · repeat rw [if_neg hnext_target] at h
        bind_step h rFixed hrFixed
        bind_step h cf hcf
        rcases branch_ok hcf with ⟨fixedU, hfixedEq, rfl⟩ | ⟨e, -, rfl⟩
        swap
        · try dsimp only at h
          exact (from_residual_ne_ok h).elim
        try dsimp only at h
        rw [hfixedEq] at hrFixed
        have hnext_fact : ((false = true ∧ nextU = target) ∨
            (false = false ∧ orca_whirlpool_math.math.token_math.get_next_sqrt_price
              price liquidity spendU true a_to_b
              = ok (core.result.Result.Ok nextU))) :=
          Or.inr ⟨rfl, hrNext⟩
        have hfixed_fact : ((nextU = target ∧
            orca_whirlpool_math.math.token_math.AmountDeltaU64.value valDelta = ok fixedU) ∨
            orca_whirlpool_math.math.swap_math.get_amount_fixed_delta price nextU liquidity true a_to_b
              = ok (core.result.Result.Ok fixedU)) :=
          Or.inr hrFixed
        bind_step h inout hinout
        bind_step h outU hout
        have hinout_eq : inout = (fixedU, unfixedU) :=
          (Result.ok_injective hinout).symm
        subst hinout_eq
        have hout_eq : outU = unfixedU := by
          dsimp only at hout
          exact (Result.ok_injective hout).symm
        have hinout_fact : (true = true ∧ fixedU = fixedU ∧
            unfixedU = unfixedU) ∨ (true = false ∧ fixedU = unfixedU ∧
            unfixedU = fixedU) := Or.inl ⟨rfl, rfl, rfl⟩
        have hout_fact : (true = true ∧ outU = unfixedU) ∨
            (true = false ∧ outU.val = min unfixedU.val amount.val) :=
          Or.inl ⟨rfl, hout_eq⟩
        try repeat rw [if_neg hnext_target] at h
        bind_step h feeU hfee_sub
        have hfee_fact : (((true = true ∧ nextU ≠ target) ∧
            amount - fixedU = ok feeU) ∨
            (¬(true = true ∧ nextU ≠ target) ∧
              ∃ iIn iFee iSub fee128 : U128,
                lift (UScalar.cast UScalarTy.U128 fixedU) = ok iIn ∧
                lift (UScalar.cast UScalarTy.U128 fee_rate) = ok iFee ∧
                orca_whirlpool_math.math.token_math.FEE_RATE_MUL_VALUE - iFee = ok iSub ∧
                orca_whirlpool_math.math.bit_math.checked_mul_div_round_up iIn iFee iSub
                  = ok (core.result.Result.Ok fee128) ∧
                U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from fee128
                  = ok (core.result.Result.Ok feeU))) :=
          Or.inl ⟨⟨rfl, hnext_target⟩, hfee_sub⟩
        try dsimp only at h
        have hs : s = { amount_in := fixedU, amount_out := outU,
                        next_price := nextU, fee_amount := feeU } :=
          (core.result.Result.Ok.inj (Result.ok_injective h)).symm
        exact ⟨valDelta, spendU, nextU, fixedU, unfixedU, fixedU,
          unfixedU, outU, feeU, false, hr, hlte, hspend,
          hspend_out, hnext_fact, hrUnf, hfixed_fact, hinout_fact,
          hout_fact, hfee_fact, hs⟩
  | false =>
    unfold SwapChar
    unfold orca_whirlpool_math.math.swap_math.compute_swap at h
    bind_step h r hr
    bind_step h cf hcf
    rcases branch_ok hcf with ⟨valDelta, htryEq, rfl⟩ | ⟨e, -, rfl⟩
    swap
    · try dsimp only at h
      exact (from_residual_ne_ok h).elim
    try dsimp only at h
    rw [htryEq] at hr
    simp only [reduceCtorEq, ↓reduceIte] at h
    have hspend : (false = true → FloorChar amount.val
        (amount.val * (1000000 - fee_rate.val)) 1000000) :=
      fun h' => by simp at h'
    have hspend_out : (false = false → amount = amount) :=
      fun _ => rfl
    bind_step h b hlte
    cases hb : b with
    | true =>
      rw [hb] at hlte
      simp only [hb, reduceCtorEq, ↓reduceIte] at h
      bind_step h rUnf hrUnf
      bind_step h cf hcf
      rcases branch_ok hcf with ⟨unfixedU, hunfixedEq, rfl⟩ | ⟨e, -, rfl⟩
      swap
      · try dsimp only at h
        exact (from_residual_ne_ok h).elim
      try dsimp only at h
      rw [hunfixedEq] at hrUnf
      bind_step h b1 hexceeds
      cases hb1 : b1 with
      | true =>
        simp only [hb1, reduceCtorEq, ↓reduceIte] at h
        bind_step h rFixed hrFixed
        bind_step h cf hcf
        rcases branch_ok hcf with ⟨fixedU, hfixedEq, rfl⟩ | ⟨e, -, rfl⟩
        swap
        · try dsimp only at h
          exact (from_residual_ne_ok h).elim
        try dsimp only at h
        rw [hfixedEq] at hrFixed
        have hnext_fact : ((true = true ∧ target = target) ∨
            (true = false ∧ orca_whirlpool_math.math.token_math.get_next_sqrt_price
              price liquidity amount false a_to_b
              = ok (core.result.Result.Ok target))) :=
          Or.inl ⟨rfl, rfl⟩
        have hfixed_fact : ((target = target ∧
            orca_whirlpool_math.math.token_math.AmountDeltaU64.value valDelta = ok fixedU) ∨
            orca_whirlpool_math.math.swap_math.get_amount_fixed_delta price target liquidity false a_to_b
              = ok (core.result.Result.Ok fixedU)) :=
          Or.inr hrFixed
        bind_step h inout hinout
        bind_step h outU hout
        have hinout_eq : inout = (unfixedU, fixedU) :=
          (Result.ok_injective hinout).symm
        subst hinout_eq
        have hinout_fact : (false = true ∧ unfixedU = fixedU ∧
            fixedU = unfixedU) ∨ (false = false ∧ unfixedU = unfixedU ∧
            fixedU = fixedU) := Or.inr ⟨rfl, rfl, rfl⟩
        have hout_fact : (false = true ∧ outU = fixedU) ∨
            (false = false ∧ outU.val = min fixedU.val amount.val) := by
          dsimp only at hout
          by_cases hcap : fixedU > amount
          · simp only [hcap, ↓reduceIte] at hout
            have hout_eq : outU = amount :=
              (Result.ok_injective hout).symm
            refine Or.inr ⟨rfl, ?_⟩
            rw [hout_eq]
            exact (min_eq_right (le_of_lt (show amount.val < fixedU.val from hcap))).symm
          · simp only [hcap, ↓reduceIte] at hout
            have hout_eq : outU = fixedU :=
              (Result.ok_injective hout).symm
            refine Or.inr ⟨rfl, ?_⟩
            rw [hout_eq]
            exact (min_eq_left (show fixedU.val ≤ amount.val from le_of_not_gt hcap)).symm
        bind_step h iIn hiIn
        bind_step h iFee2 hiFee2
        bind_step h iFee3 hiFee3
        bind_step h iSub2 hiSub2
        bind_step h rFee hrFee
        bind_step h cf hcf
        rcases branch_ok hcf with ⟨fee128, hfeeEq, rfl⟩ | ⟨e, -, rfl⟩
        swap
        · try dsimp only at h
          exact (from_residual_ne_ok h).elim
        try dsimp only at h
        rw [hfeeEq] at hrFee
        bind_step h rFeeTry hrFeeTry
        bind_step h cf hcf
        rcases branch_ok hcf with ⟨feeU, hfeeTryEq, rfl⟩ | ⟨e, -, rfl⟩
        swap
        · try dsimp only at h
          exact (from_residual_ne_ok h).elim
        try dsimp only at h
        rw [hfeeTryEq] at hrFeeTry
        have hiFee_eq : iFee3 = iFee2 := by
          have h1 : UScalar.cast UScalarTy.U128 fee_rate = iFee3 :=
            Result.ok_injective hiFee3
          have h2 : UScalar.cast UScalarTy.U128 fee_rate = iFee2 :=
            Result.ok_injective hiFee2
          rw [← h1, ← h2]
        rw [hiFee_eq] at hiSub2
        have hfee_fact : (((false = true ∧ target ≠ target) ∧
            amount - unfixedU = ok feeU) ∨
            (¬(false = true ∧ target ≠ target) ∧
              ∃ iIn iFee iSub fee128 : U128,
                lift (UScalar.cast UScalarTy.U128 unfixedU) = ok iIn ∧
                lift (UScalar.cast UScalarTy.U128 fee_rate) = ok iFee ∧
                orca_whirlpool_math.math.token_math.FEE_RATE_MUL_VALUE - iFee = ok iSub ∧
                orca_whirlpool_math.math.bit_math.checked_mul_div_round_up iIn iFee iSub
                  = ok (core.result.Result.Ok fee128) ∧
                U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from fee128
                  = ok (core.result.Result.Ok feeU))) :=
          Or.inr ⟨by simp, iIn, iFee2, iSub2, fee128,
            hiIn, hiFee2, hiSub2, hrFee, hrFeeTry⟩
        try dsimp only at h
        have hs : s = { amount_in := unfixedU, amount_out := outU,
                        next_price := target, fee_amount := feeU } :=
          (core.result.Result.Ok.inj (Result.ok_injective h)).symm
        exact ⟨valDelta, amount, target, fixedU, unfixedU, unfixedU,
          fixedU, outU, feeU, true, hr, hlte, hspend,
          hspend_out, hnext_fact, hrUnf, hfixed_fact, hinout_fact,
          hout_fact, hfee_fact, hs⟩
      | false =>
        simp only [hb1, reduceCtorEq, ↓reduceIte] at h
        bind_step h fixedU hvalue
        have hnext_fact : ((true = true ∧ target = target) ∨
            (true = false ∧ orca_whirlpool_math.math.token_math.get_next_sqrt_price
              price liquidity amount false a_to_b
              = ok (core.result.Result.Ok target))) :=
          Or.inl ⟨rfl, rfl⟩
        have hfixed_fact : ((target = target ∧
            orca_whirlpool_math.math.token_math.AmountDeltaU64.value valDelta = ok fixedU) ∨
            orca_whirlpool_math.math.swap_math.get_amount_fixed_delta price target liquidity false a_to_b
              = ok (core.result.Result.Ok fixedU)) :=
          Or.inl ⟨rfl, hvalue⟩
        bind_step h inout hinout
        bind_step h outU hout
        have hinout_eq : inout = (unfixedU, fixedU) :=
          (Result.ok_injective hinout).symm
        subst hinout_eq
        have hinout_fact : (false = true ∧ unfixedU = fixedU ∧
            fixedU = unfixedU) ∨ (false = false ∧ unfixedU = unfixedU ∧
            fixedU = fixedU) := Or.inr ⟨rfl, rfl, rfl⟩
        have hout_fact : (false = true ∧ outU = fixedU) ∨
            (false = false ∧ outU.val = min fixedU.val amount.val) := by
          dsimp only at hout
          by_cases hcap : fixedU > amount
          · simp only [hcap, ↓reduceIte] at hout
            have hout_eq : outU = amount :=
              (Result.ok_injective hout).symm
            refine Or.inr ⟨rfl, ?_⟩
            rw [hout_eq]
            exact (min_eq_right (le_of_lt (show amount.val < fixedU.val from hcap))).symm
          · simp only [hcap, ↓reduceIte] at hout
            have hout_eq : outU = fixedU :=
              (Result.ok_injective hout).symm
            refine Or.inr ⟨rfl, ?_⟩
            rw [hout_eq]
            exact (min_eq_left (show fixedU.val ≤ amount.val from le_of_not_gt hcap)).symm
        bind_step h iIn hiIn
        bind_step h iFee2 hiFee2
        bind_step h iFee3 hiFee3
        bind_step h iSub2 hiSub2
        bind_step h rFee hrFee
        bind_step h cf hcf
        rcases branch_ok hcf with ⟨fee128, hfeeEq, rfl⟩ | ⟨e, -, rfl⟩
        swap
        · try dsimp only at h
          exact (from_residual_ne_ok h).elim
        try dsimp only at h
        rw [hfeeEq] at hrFee
        bind_step h rFeeTry hrFeeTry
        bind_step h cf hcf
        rcases branch_ok hcf with ⟨feeU, hfeeTryEq, rfl⟩ | ⟨e, -, rfl⟩
        swap
        · try dsimp only at h
          exact (from_residual_ne_ok h).elim
        try dsimp only at h
        rw [hfeeTryEq] at hrFeeTry
        have hiFee_eq : iFee3 = iFee2 := by
          have h1 : UScalar.cast UScalarTy.U128 fee_rate = iFee3 :=
            Result.ok_injective hiFee3
          have h2 : UScalar.cast UScalarTy.U128 fee_rate = iFee2 :=
            Result.ok_injective hiFee2
          rw [← h1, ← h2]
        rw [hiFee_eq] at hiSub2
        have hfee_fact : (((false = true ∧ target ≠ target) ∧
            amount - unfixedU = ok feeU) ∨
            (¬(false = true ∧ target ≠ target) ∧
              ∃ iIn iFee iSub fee128 : U128,
                lift (UScalar.cast UScalarTy.U128 unfixedU) = ok iIn ∧
                lift (UScalar.cast UScalarTy.U128 fee_rate) = ok iFee ∧
                orca_whirlpool_math.math.token_math.FEE_RATE_MUL_VALUE - iFee = ok iSub ∧
                orca_whirlpool_math.math.bit_math.checked_mul_div_round_up iIn iFee iSub
                  = ok (core.result.Result.Ok fee128) ∧
                U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from fee128
                  = ok (core.result.Result.Ok feeU))) :=
          Or.inr ⟨by simp, iIn, iFee2, iSub2, fee128,
            hiIn, hiFee2, hiSub2, hrFee, hrFeeTry⟩
        try dsimp only at h
        have hs : s = { amount_in := unfixedU, amount_out := outU,
                        next_price := target, fee_amount := feeU } :=
          (core.result.Result.Ok.inj (Result.ok_injective h)).symm
        exact ⟨valDelta, amount, target, fixedU, unfixedU, unfixedU,
          fixedU, outU, feeU, true, hr, hlte, hspend,
          hspend_out, hnext_fact, hrUnf, hfixed_fact, hinout_fact,
          hout_fact, hfee_fact, hs⟩
    | false =>
      rw [hb] at hlte
      simp only [hb, reduceCtorEq, ↓reduceIte] at h
      bind_step h rNext hrNext
      bind_step h cf hcf
      rcases branch_ok hcf with ⟨nextU, hnextEq, rfl⟩ | ⟨e, -, rfl⟩
      swap
      · try dsimp only at h
        exact (from_residual_ne_ok h).elim
      try dsimp only at h
      rw [hnextEq] at hrNext
      bind_step h rUnf hrUnf
      bind_step h cf hcf
      rcases branch_ok hcf with ⟨unfixedU, hunfixedEq, rfl⟩ | ⟨e, -, rfl⟩
      swap
      · try dsimp only at h
        exact (from_residual_ne_ok h).elim
      try dsimp only at h
      rw [hunfixedEq] at hrUnf
      by_cases hnext_target : nextU = target
      · repeat rw [if_pos hnext_target] at h
        bind_step h b1 hexceeds
        cases hb1 : b1 with
        | true =>
          simp only [hb1, reduceCtorEq, ↓reduceIte] at h
          bind_step h rFixed hrFixed
          bind_step h cf hcf
          rcases branch_ok hcf with ⟨fixedU, hfixedEq, rfl⟩ | ⟨e, -, rfl⟩
          swap
          · try dsimp only at h
            exact (from_residual_ne_ok h).elim
          try dsimp only at h
          rw [hfixedEq] at hrFixed
          have hnext_fact : ((false = true ∧ nextU = target) ∨
              (false = false ∧ orca_whirlpool_math.math.token_math.get_next_sqrt_price
                price liquidity amount false a_to_b
                = ok (core.result.Result.Ok nextU))) :=
            Or.inr ⟨rfl, hrNext⟩
          have hfixed_fact : ((nextU = target ∧
              orca_whirlpool_math.math.token_math.AmountDeltaU64.value valDelta = ok fixedU) ∨
              orca_whirlpool_math.math.swap_math.get_amount_fixed_delta price nextU liquidity false a_to_b
                = ok (core.result.Result.Ok fixedU)) :=
            Or.inr hrFixed
          bind_step h inout hinout
          bind_step h outU hout
          have hinout_eq : inout = (unfixedU, fixedU) :=
            (Result.ok_injective hinout).symm
          subst hinout_eq
          have hinout_fact : (false = true ∧ unfixedU = fixedU ∧
              fixedU = unfixedU) ∨ (false = false ∧ unfixedU = unfixedU ∧
              fixedU = fixedU) := Or.inr ⟨rfl, rfl, rfl⟩
          have hout_fact : (false = true ∧ outU = fixedU) ∨
              (false = false ∧ outU.val = min fixedU.val amount.val) := by
            dsimp only at hout
            by_cases hcap : fixedU > amount
            · simp only [hcap, ↓reduceIte] at hout
              have hout_eq : outU = amount :=
                (Result.ok_injective hout).symm
              refine Or.inr ⟨rfl, ?_⟩
              rw [hout_eq]
              exact (min_eq_right (le_of_lt (show amount.val < fixedU.val from hcap))).symm
            · simp only [hcap, ↓reduceIte] at hout
              have hout_eq : outU = fixedU :=
                (Result.ok_injective hout).symm
              refine Or.inr ⟨rfl, ?_⟩
              rw [hout_eq]
              exact (min_eq_left (show fixedU.val ≤ amount.val from le_of_not_gt hcap)).symm
          bind_step h iIn hiIn
          bind_step h iFee2 hiFee2
          bind_step h iFee3 hiFee3
          bind_step h iSub2 hiSub2
          bind_step h rFee hrFee
          bind_step h cf hcf
          rcases branch_ok hcf with ⟨fee128, hfeeEq, rfl⟩ | ⟨e, -, rfl⟩
          swap
          · try dsimp only at h
            exact (from_residual_ne_ok h).elim
          try dsimp only at h
          rw [hfeeEq] at hrFee
          bind_step h rFeeTry hrFeeTry
          bind_step h cf hcf
          rcases branch_ok hcf with ⟨feeU, hfeeTryEq, rfl⟩ | ⟨e, -, rfl⟩
          swap
          · try dsimp only at h
            exact (from_residual_ne_ok h).elim
          try dsimp only at h
          rw [hfeeTryEq] at hrFeeTry
          have hiFee_eq : iFee3 = iFee2 := by
            have h1 : UScalar.cast UScalarTy.U128 fee_rate = iFee3 :=
              Result.ok_injective hiFee3
            have h2 : UScalar.cast UScalarTy.U128 fee_rate = iFee2 :=
              Result.ok_injective hiFee2
            rw [← h1, ← h2]
          rw [hiFee_eq] at hiSub2
          have hfee_fact : (((false = true ∧ nextU ≠ target) ∧
              amount - unfixedU = ok feeU) ∨
              (¬(false = true ∧ nextU ≠ target) ∧
                ∃ iIn iFee iSub fee128 : U128,
                  lift (UScalar.cast UScalarTy.U128 unfixedU) = ok iIn ∧
                  lift (UScalar.cast UScalarTy.U128 fee_rate) = ok iFee ∧
                  orca_whirlpool_math.math.token_math.FEE_RATE_MUL_VALUE - iFee = ok iSub ∧
                  orca_whirlpool_math.math.bit_math.checked_mul_div_round_up iIn iFee iSub
                    = ok (core.result.Result.Ok fee128) ∧
                  U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from fee128
                    = ok (core.result.Result.Ok feeU))) :=
            Or.inr ⟨by simp [hnext_target], iIn, iFee2, iSub2, fee128,
              hiIn, hiFee2, hiSub2, hrFee, hrFeeTry⟩
          try dsimp only at h
          have hs : s = { amount_in := unfixedU, amount_out := outU,
                          next_price := nextU, fee_amount := feeU } :=
            (core.result.Result.Ok.inj (Result.ok_injective h)).symm
          exact ⟨valDelta, amount, nextU, fixedU, unfixedU, unfixedU,
            fixedU, outU, feeU, false, hr, hlte, hspend,
            hspend_out, hnext_fact, hrUnf, hfixed_fact, hinout_fact,
            hout_fact, hfee_fact, hs⟩
        | false =>
          simp only [hb1, reduceCtorEq, ↓reduceIte] at h
          bind_step h fixedU hvalue
          have hnext_fact : ((false = true ∧ nextU = target) ∨
              (false = false ∧ orca_whirlpool_math.math.token_math.get_next_sqrt_price
                price liquidity amount false a_to_b
                = ok (core.result.Result.Ok nextU))) :=
            Or.inr ⟨rfl, hrNext⟩
          have hfixed_fact : ((nextU = target ∧
              orca_whirlpool_math.math.token_math.AmountDeltaU64.value valDelta = ok fixedU) ∨
              orca_whirlpool_math.math.swap_math.get_amount_fixed_delta price nextU liquidity false a_to_b
                = ok (core.result.Result.Ok fixedU)) :=
            Or.inl ⟨hnext_target, hvalue⟩
          bind_step h inout hinout
          bind_step h outU hout
          have hinout_eq : inout = (unfixedU, fixedU) :=
            (Result.ok_injective hinout).symm
          subst hinout_eq
          have hinout_fact : (false = true ∧ unfixedU = fixedU ∧
              fixedU = unfixedU) ∨ (false = false ∧ unfixedU = unfixedU ∧
              fixedU = fixedU) := Or.inr ⟨rfl, rfl, rfl⟩
          have hout_fact : (false = true ∧ outU = fixedU) ∨
              (false = false ∧ outU.val = min fixedU.val amount.val) := by
            dsimp only at hout
            by_cases hcap : fixedU > amount
            · simp only [hcap, ↓reduceIte] at hout
              have hout_eq : outU = amount :=
                (Result.ok_injective hout).symm
              refine Or.inr ⟨rfl, ?_⟩
              rw [hout_eq]
              exact (min_eq_right (le_of_lt (show amount.val < fixedU.val from hcap))).symm
            · simp only [hcap, ↓reduceIte] at hout
              have hout_eq : outU = fixedU :=
                (Result.ok_injective hout).symm
              refine Or.inr ⟨rfl, ?_⟩
              rw [hout_eq]
              exact (min_eq_left (show fixedU.val ≤ amount.val from le_of_not_gt hcap)).symm
          bind_step h iIn hiIn
          bind_step h iFee2 hiFee2
          bind_step h iFee3 hiFee3
          bind_step h iSub2 hiSub2
          bind_step h rFee hrFee
          bind_step h cf hcf
          rcases branch_ok hcf with ⟨fee128, hfeeEq, rfl⟩ | ⟨e, -, rfl⟩
          swap
          · try dsimp only at h
            exact (from_residual_ne_ok h).elim
          try dsimp only at h
          rw [hfeeEq] at hrFee
          bind_step h rFeeTry hrFeeTry
          bind_step h cf hcf
          rcases branch_ok hcf with ⟨feeU, hfeeTryEq, rfl⟩ | ⟨e, -, rfl⟩
          swap
          · try dsimp only at h
            exact (from_residual_ne_ok h).elim
          try dsimp only at h
          rw [hfeeTryEq] at hrFeeTry
          have hiFee_eq : iFee3 = iFee2 := by
            have h1 : UScalar.cast UScalarTy.U128 fee_rate = iFee3 :=
              Result.ok_injective hiFee3
            have h2 : UScalar.cast UScalarTy.U128 fee_rate = iFee2 :=
              Result.ok_injective hiFee2
            rw [← h1, ← h2]
          rw [hiFee_eq] at hiSub2
          have hfee_fact : (((false = true ∧ nextU ≠ target) ∧
              amount - unfixedU = ok feeU) ∨
              (¬(false = true ∧ nextU ≠ target) ∧
                ∃ iIn iFee iSub fee128 : U128,
                  lift (UScalar.cast UScalarTy.U128 unfixedU) = ok iIn ∧
                  lift (UScalar.cast UScalarTy.U128 fee_rate) = ok iFee ∧
                  orca_whirlpool_math.math.token_math.FEE_RATE_MUL_VALUE - iFee = ok iSub ∧
                  orca_whirlpool_math.math.bit_math.checked_mul_div_round_up iIn iFee iSub
                    = ok (core.result.Result.Ok fee128) ∧
                  U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from fee128
                    = ok (core.result.Result.Ok feeU))) :=
            Or.inr ⟨by simp [hnext_target], iIn, iFee2, iSub2, fee128,
              hiIn, hiFee2, hiSub2, hrFee, hrFeeTry⟩
          try dsimp only at h
          have hs : s = { amount_in := unfixedU, amount_out := outU,
                          next_price := nextU, fee_amount := feeU } :=
            (core.result.Result.Ok.inj (Result.ok_injective h)).symm
          exact ⟨valDelta, amount, nextU, fixedU, unfixedU, unfixedU,
            fixedU, outU, feeU, false, hr, hlte, hspend,
            hspend_out, hnext_fact, hrUnf, hfixed_fact, hinout_fact,
            hout_fact, hfee_fact, hs⟩
      · repeat rw [if_neg hnext_target] at h
        bind_step h rFixed hrFixed
        bind_step h cf hcf
        rcases branch_ok hcf with ⟨fixedU, hfixedEq, rfl⟩ | ⟨e, -, rfl⟩
        swap
        · try dsimp only at h
          exact (from_residual_ne_ok h).elim
        try dsimp only at h
        rw [hfixedEq] at hrFixed
        have hnext_fact : ((false = true ∧ nextU = target) ∨
            (false = false ∧ orca_whirlpool_math.math.token_math.get_next_sqrt_price
              price liquidity amount false a_to_b
              = ok (core.result.Result.Ok nextU))) :=
          Or.inr ⟨rfl, hrNext⟩
        have hfixed_fact : ((nextU = target ∧
            orca_whirlpool_math.math.token_math.AmountDeltaU64.value valDelta = ok fixedU) ∨
            orca_whirlpool_math.math.swap_math.get_amount_fixed_delta price nextU liquidity false a_to_b
              = ok (core.result.Result.Ok fixedU)) :=
          Or.inr hrFixed
        bind_step h inout hinout
        bind_step h outU hout
        have hinout_eq : inout = (unfixedU, fixedU) :=
          (Result.ok_injective hinout).symm
        subst hinout_eq
        have hinout_fact : (false = true ∧ unfixedU = fixedU ∧
            fixedU = unfixedU) ∨ (false = false ∧ unfixedU = unfixedU ∧
            fixedU = fixedU) := Or.inr ⟨rfl, rfl, rfl⟩
        have hout_fact : (false = true ∧ outU = fixedU) ∨
            (false = false ∧ outU.val = min fixedU.val amount.val) := by
          dsimp only at hout
          by_cases hcap : fixedU > amount
          · simp only [hcap, ↓reduceIte] at hout
            have hout_eq : outU = amount :=
              (Result.ok_injective hout).symm
            refine Or.inr ⟨rfl, ?_⟩
            rw [hout_eq]
            exact (min_eq_right (le_of_lt (show amount.val < fixedU.val from hcap))).symm
          · simp only [hcap, ↓reduceIte] at hout
            have hout_eq : outU = fixedU :=
              (Result.ok_injective hout).symm
            refine Or.inr ⟨rfl, ?_⟩
            rw [hout_eq]
            exact (min_eq_left (show fixedU.val ≤ amount.val from le_of_not_gt hcap)).symm
        bind_step h iIn hiIn
        bind_step h iFee2 hiFee2
        bind_step h iFee3 hiFee3
        bind_step h iSub2 hiSub2
        bind_step h rFee hrFee
        bind_step h cf hcf
        rcases branch_ok hcf with ⟨fee128, hfeeEq, rfl⟩ | ⟨e, -, rfl⟩
        swap
        · try dsimp only at h
          exact (from_residual_ne_ok h).elim
        try dsimp only at h
        rw [hfeeEq] at hrFee
        bind_step h rFeeTry hrFeeTry
        bind_step h cf hcf
        rcases branch_ok hcf with ⟨feeU, hfeeTryEq, rfl⟩ | ⟨e, -, rfl⟩
        swap
        · try dsimp only at h
          exact (from_residual_ne_ok h).elim
        try dsimp only at h
        rw [hfeeTryEq] at hrFeeTry
        have hiFee_eq : iFee3 = iFee2 := by
          have h1 : UScalar.cast UScalarTy.U128 fee_rate = iFee3 :=
            Result.ok_injective hiFee3
          have h2 : UScalar.cast UScalarTy.U128 fee_rate = iFee2 :=
            Result.ok_injective hiFee2
          rw [← h1, ← h2]
        rw [hiFee_eq] at hiSub2
        have hfee_fact : (((false = true ∧ nextU ≠ target) ∧
            amount - unfixedU = ok feeU) ∨
            (¬(false = true ∧ nextU ≠ target) ∧
              ∃ iIn iFee iSub fee128 : U128,
                lift (UScalar.cast UScalarTy.U128 unfixedU) = ok iIn ∧
                lift (UScalar.cast UScalarTy.U128 fee_rate) = ok iFee ∧
                orca_whirlpool_math.math.token_math.FEE_RATE_MUL_VALUE - iFee = ok iSub ∧
                orca_whirlpool_math.math.bit_math.checked_mul_div_round_up iIn iFee iSub
                  = ok (core.result.Result.Ok fee128) ∧
                U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from fee128
                  = ok (core.result.Result.Ok feeU))) :=
          Or.inr ⟨by simp, iIn, iFee2, iSub2, fee128,
            hiIn, hiFee2, hiSub2, hrFee, hrFeeTry⟩
        try dsimp only at h
        have hs : s = { amount_in := unfixedU, amount_out := outU,
                        next_price := nextU, fee_amount := feeU } :=
          (core.result.Result.Ok.inj (Result.ok_injective h)).symm
        exact ⟨valDelta, amount, nextU, fixedU, unfixedU, unfixedU,
          fixedU, outU, feeU, false, hr, hlte, hspend,
          hspend_out, hnext_fact, hrUnf, hfixed_fact, hinout_fact,
          hout_fact, hfee_fact, hs⟩

end B033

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
    s.amount_in.val * fee_rate.val ≤ s.fee_amount.val * (1000000 - fee_rate.val) :=
  B033.swap_finish hprice htarget hdir (B033.compute_swap_char h)

