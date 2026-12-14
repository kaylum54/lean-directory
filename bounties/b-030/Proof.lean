import OrcaWhirlpoolMath
import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.IntervalCases

open Aeneas Aeneas.Std Result orca_whirlpool_math

namespace B030

abbrev U256 := math.u256_math.U256Muldiv

/-- Value of a 4-word little-endian number. -/
def val256 (w : U256) : ℕ :=
  (w.items.val.map UScalar.val).getD 0 0 +
  (w.items.val.map UScalar.val).getD 1 0 * 2^64 +
  (w.items.val.map UScalar.val).getD 2 0 * 2^128 +
  (w.items.val.map UScalar.val).getD 3 0 * 2^192

/-- The `i`-th word value (0 outside the array). -/
def word (w : U256) (i : ℕ) : ℕ := (w.items.val.map UScalar.val).getD i 0

lemma val256_eq (w : U256) :
    val256 w = word w 0 + word w 1 * 2^64 + word w 2 * 2^128 + word w 3 * 2^192 := rfl

lemma words4 (w : U256) : ∃ a b c d : U64, w.items.val = [a,b,c,d] := by
  have hlen : w.items.val.length = 4 := w.items.property
  exact List.length_eq_four.mp hlen

lemma word_lt (w : U256) (i : ℕ) (hi : i < 4) : word w i < 2^64 := by
  obtain ⟨a,b,c,d,hw⟩ := words4 w
  interval_cases i <;> simp [word, hw] <;> scalar_tac

lemma val256_lt (w : U256) : val256 w < 2^256 := by
  rw [val256_eq]
  have h0 := word_lt w 0 (by norm_num)
  have h1 := word_lt w 1 (by norm_num)
  have h2 := word_lt w 2 (by norm_num)
  have h3 := word_lt w 3 (by norm_num)
  omega

lemma word_eq_div_mod (w : U256) (i : ℕ) (hi : i < 4) :
    word w i = val256 w / 2^(64*i) % 2^64 := by
  rw [val256_eq]
  have h0 := word_lt w 0 (by norm_num)
  have h1 := word_lt w 1 (by norm_num)
  have h2 := word_lt w 2 (by norm_num)
  have h3 := word_lt w 3 (by norm_num)
  interval_cases i <;> omega

lemma val256_eq_of_words {w : U256} {a b c d : U64}
    (hw : w.items.val = [a,b,c,d]) :
    val256 w = a.val + b.val * 2^64 + c.val * 2^128 + d.val * 2^192 := by
  simp [val256, hw]

lemma spec_exists_eq {α : Type} {m : Result α} {p : α → Prop}
    (h : m ⦃ z => p z ⦄) : ∃ z, m = ok z ∧ p z := by
  cases m with
  | ret z => exact ⟨z, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

lemma and_mod_pow (x n : ℕ) : x &&& (2^n - 1) = x % 2^n := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp

theorem lo_u128_spec (x : U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 x ⦃ z => z.val = x.val % 2^64 ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128
  simp only [math.u256_math.U64_MAX, bind_ok]
  simp [U64.rMax]
  rw [show (18446744073709551615 : ℕ) = 2^64 - 1 by norm_num, and_mod_pow]
  norm_num

theorem lo_spec (x : U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo x ⦃ z => z.val = x.val % 2^64 ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo
  simp only [math.u256_math.U64_MAX, bind_ok, lift]
  simp [U64.rMax]
  rw [show (18446744073709551615 : ℕ) = 2^64 - 1 by norm_num, and_mod_pow]
  norm_num

theorem hi_spec (x : U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi x ⦃ z => z.val = x.val / 2^64 ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi
  simp only [math.u256_math.U64_RESOLUTION]
  have hstep1_lo_u128_spec := @lo_u128_spec
  have hstep1_lo_spec := @lo_spec
  step
  have hx : x.val < 2^128 := by scalar_tac
  simp [Nat.shiftRight_eq_div_pow] at i_post ⊢
  omega

theorem hi_lo_spec (hi lo : U64) :
    math.u256_math.hi_lo hi lo ⦃ z => z.val = hi.val * 2^64 + lo.val ⦄ := by
  unfold math.u256_math.hi_lo
  simp only [math.u256_math.U64_RESOLUTION]
  have hstep2_lo_u128_spec := @lo_u128_spec
  have hstep2_lo_spec := @lo_spec
  have hstep2_hi_spec := @hi_spec
  step*
  have hhi : hi.val < 2^64 := by scalar_tac
  have hlo : lo.val < 2^64 := by scalar_tac
  simp [i_post, i2_post, i1_post, Nat.shiftLeft_eq, U128.size, U128.numBits]
  have hlt : hi.val * 18446744073709551616 < 2^128 := by
    have h := (Nat.mul_lt_mul_right (show 0 < 18446744073709551616 by norm_num)).mpr hhi
    norm_num at h ⊢
    omega
  norm_num at hlt
  rw [Nat.mod_eq_of_lt hlt]
  have h2 : (18446744073709551616 : ℕ) = 2^64 := by norm_num
  rw [h2, mul_comm hi.val (2^64)]
  exact (Nat.two_pow_add_eq_or_of_lt hlo hi.val).symm

theorem new_words_spec (h l : U128) :
    math.u256_math.U256Muldiv.new h l ⦃ w =>
      (w.items.val.map UScalar.val) =
        [l.val % 2^64, l.val / 2^64, h.val % 2^64, h.val / 2^64] ⦄ := by
  unfold math.u256_math.U256Muldiv.new
  have hstep3_lo_u128_spec := @lo_u128_spec
  have hstep3_lo_spec := @lo_spec
  have hstep3_hi_spec := @hi_spec
  have hstep3_hi_lo_spec := @hi_lo_spec
  step*
  simp [i_post, i1_post, i2_post, i3_post]

theorem new_spec (h l : U128) :
    math.u256_math.U256Muldiv.new h l ⦃ w => val256 w = h.val * 2^128 + l.val ⦄ := by
  apply Aeneas.Std.WP.spec_mono (new_words_spec h l)
  intro w hw
  have hl : l.val < 2^128 := by scalar_tac
  have hh : h.val < 2^128 := by scalar_tac
  simp [val256, hw]
  omega

theorem copy_spec (w : U256) : math.u256_math.U256Muldiv.copy w ⦃ w' => w' = w ⦄ := by
  unfold math.u256_math.U256Muldiv.copy
  have hstep4_lo_u128_spec := @lo_u128_spec
  have hstep4_lo_spec := @lo_spec
  have hstep4_hi_spec := @hi_spec
  have hstep4_hi_lo_spec := @hi_lo_spec
  have hstep4_new_spec := @new_spec
  step*
  rw [s2_post, s1_post, to_slice_mut_back_post]
  cases w
  simp [Array.from_slice, Array.to_slice]

theorem get_word_spec (w : U256) (i : Usize) (hi : i.val < 4) :
    math.u256_math.U256Muldiv.get_word w i ⦃ z => z.val = word w i.val ⦄ := by
  unfold math.u256_math.U256Muldiv.get_word
  have hstep5_lo_u128_spec := @lo_u128_spec
  have hstep5_lo_spec := @lo_spec
  have hstep5_hi_spec := @hi_spec
  have hstep5_hi_lo_spec := @hi_lo_spec
  have hstep5_new_spec := @new_spec
  have hstep5_copy_spec := @copy_spec
  step*
  obtain ⟨a,b,c,d,hw⟩ := words4 w
  set k := i.val with hk
  interval_cases k <;> simp [word, hw, z_post, ← hk]

theorem get_word_u128_spec (w : U256) (idx : Usize) (hi : idx.val < 4) :
    math.u256_math.U256Muldiv.get_word_u128 w idx ⦃ z => z.val = word w idx.val ⦄ := by
  have hi' := hi
  unfold math.u256_math.U256Muldiv.get_word_u128
  have hstep6_lo_u128_spec := @lo_u128_spec
  have hstep6_lo_spec := @lo_spec
  have hstep6_hi_spec := @hi_spec
  have hstep6_hi_lo_spec := @hi_lo_spec
  have hstep6_new_spec := @new_spec
  have hstep6_copy_spec := @copy_spec
  have hstep6_get_word_spec := @get_word_spec
  step*
  obtain ⟨a,b,c,d,hw⟩ := words4 w
  set k := idx.val with hk
  have hk4 : k < 4 := hi'
  interval_cases k <;> simp [word, hw, i_post, ← hk]

lemma word_set {w w' : U256} {i : Usize} {x : U64}
    (hw' : w'.items.val = w.items.val.set i.val x) (hi : i.val < 4)
    (idx : ℕ) (hidx : idx < 4) :
    word w' idx = if idx = i.val then x.val else word w idx := by
  obtain ⟨a,b,c,d,hw⟩ := words4 w
  interval_cases h1 : idx <;> interval_cases h2 : i.val <;>
    simp [word, hw, hw']

theorem update_word_spec (w : U256) (i : Usize) (x : U64) (hi : i.val < 4) :
    math.u256_math.U256Muldiv.update_word w i x ⦃ w' =>
      val256 w' + word w i.val * 2^(64*i.val) = val256 w + x.val * 2^(64*i.val) ∧
      (∀ j : ℕ, j < 4 → j ≠ i.val → word w' j = word w j) ∧
      word w' i.val = x.val ⦄ := by
  unfold math.u256_math.U256Muldiv.update_word
  have hstep7_lo_u128_spec := @lo_u128_spec
  have hstep7_lo_spec := @lo_spec
  have hstep7_hi_spec := @hi_spec
  have hstep7_hi_lo_spec := @hi_lo_spec
  have hstep7_new_spec := @new_spec
  have hstep7_copy_spec := @copy_spec
  have hstep7_get_word_spec := @get_word_spec
  have hstep7_get_word_u128_spec := @get_word_u128_spec
  step*
  have hw' : ({ items := a } : U256).items.val = w.items.val.set i.val x := by
    simp [a_post]
  have hword : ∀ idx : ℕ, idx < 4 →
      word { items := a } idx = if idx = i.val then x.val else word w idx :=
    fun idx hidx => word_set hw' hi idx hidx
  refine ⟨?_, fun j hj hjne => by rw [hword j hj, if_neg hjne],
    by rw [hword i.val hi, if_pos rfl]⟩
  have h0 := hword 0 (by norm_num)
  have h1 := hword 1 (by norm_num)
  have h2 := hword 2 (by norm_num)
  have h3 := hword 3 (by norm_num)
  rw [val256_eq, val256_eq, h0, h1, h2, h3]
  interval_cases h : i.val <;> simp <;> omega

theorem rev_range_next_spec
    (s : core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) s
      ⦃ p => if s.iter.start.val < s.iter.end.val then
          ∃ e : Usize, p.1 = some e ∧ e.val = s.iter.end.val - 1 ∧
            p.2.iter = ⟨s.iter.start, e⟩
        else p.1 = none ∧ p.2.iter = s.iter ⦄ := by
  cases s with
  | mk r =>
    unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
    simp only [core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back]
    by_cases hlt : r.start.val < r.end.val
    · have hlt' : core.iter.range.StepUsize.partialOrdInst.lt r.start r.end = ok true := by
        show ok (decide (r.start.val < r.end.val)) = ok true
        simp [hlt]
      rw [hlt']
      simp only [bind_ok, ↓reduceIte]
      have hstep8_lo_u128_spec := @lo_u128_spec
      have hstep8_lo_spec := @lo_spec
      have hstep8_hi_spec := @hi_spec
      have hstep8_hi_lo_spec := @hi_lo_spec
      have hstep8_new_spec := @new_spec
      have hstep8_copy_spec := @copy_spec
      have hstep8_get_word_spec := @get_word_spec
      have hstep8_get_word_u128_spec := @get_word_u128_spec
      have hstep8_update_word_spec := @update_word_spec
      have hb : core.iter.range.Step.backward_checked core.iter.range.StepUsize r.end 1#usize =
          ok (some (UScalar.ofNatCore (r.end.val - 1)
            (by have := r.end.hBounds; omega))) := by
        show core.iter.range.UScalarStep.backward_checked r.end 1#usize = _
        unfold core.iter.range.UScalarStep.backward_checked
        rw [dif_pos (show (1#usize).val ≤ r.end.val by simp; omega)]
        simp
      have hb_spec : core.iter.range.Step.backward_checked core.iter.range.StepUsize r.end 1#usize
          ⦃ b => ∃ e : Usize, b = some e ∧ e.val = r.end.val - 1 ⦄ := by
        rw [hb]
        simp
      step*
      simp [x_post, x_post1, hlt]
    · have hlt' : core.iter.range.StepUsize.partialOrdInst.lt r.start r.end = ok false := by
        show ok (decide (r.start.val < r.end.val)) = ok false
        simp [hlt]
      rw [hlt']
      simp [hlt]

/-- Word of a raw array. -/
def aword (a : Std.Array U64 4#usize) (i : ℕ) : ℕ :=
  (a.val.map UScalar.val).getD i 0

lemma word_eq_aword (w : U256) (i : ℕ) : word w i = aword w.items i := rfl

theorem num_words_loop_spec (arr : Std.Array U64 4#usize)
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
    (hstart : iter.iter.start.val = 0) (hend : iter.iter.end.val ≤ 4)
    (hzero : ∀ i : ℕ, iter.iter.end.val ≤ i → i < 4 → aword arr i = 0) :
    math.u256_math.U256Muldiv.num_words_loop iter arr ⦃ t =>
      t.val ≤ 4 ∧ (∀ i : ℕ, t.val ≤ i → i < 4 → aword arr i = 0) ∧
      (t.val = 0 ∨ aword arr (t.val - 1) ≠ 0) ⦄ := by
  unfold math.u256_math.U256Muldiv.num_words_loop
  apply Aeneas.Std.loop.spec_decr_nat
    (measure := fun s : core.iter.adapters.rev.Rev (core.ops.range.Range Usize) =>
      s.iter.end.val)
    (inv := fun s => s.iter.start.val = 0 ∧ s.iter.end.val ≤ 4 ∧
      ∀ i : ℕ, s.iter.end.val ≤ i → i < 4 → aword arr i = 0)
    (post := fun t : Usize => t.val ≤ 4 ∧
      (∀ i : ℕ, t.val ≤ i → i < 4 → aword arr i = 0) ∧
      (t.val = 0 ∨ aword arr (t.val - 1) ≠ 0))
    (body := fun s => math.u256_math.U256Muldiv.num_words_loop.body arr s)
    (x := iter)
  · intro s hinv
    obtain ⟨hs, he4, hz⟩ := hinv
    unfold math.u256_math.U256Muldiv.num_words_loop.body
    apply Aeneas.Std.WP.spec_bind (rev_range_next_spec s)
    intro ⟨o, iter1⟩ o_post
    by_cases hk : 0 < s.iter.end.val
    · rw [if_pos (show s.iter.start.val < s.iter.end.val by omega)] at o_post
      obtain ⟨e, hoe, heval, hiter⟩ := o_post
      subst hoe
      have hev : e.val ≤ 3 := by omega
      obtain ⟨a,b,c,d,harr⟩ : ∃ a b c d : U64, arr.val = [a,b,c,d] :=
        List.length_eq_four.mp arr.property
      apply Aeneas.Std.WP.spec_bind
        (Array.index_usize_spec arr e (by simp [Array.length, harr]; omega))
      intro i1 i1_post
      have hi1 : i1.val = aword arr e.val := by
        set k := e.val with hk_e
        have hk4 : k ≤ 3 := hev
        interval_cases k <;> simp [aword, harr, i1_post, ← hk_e]
      by_cases hi1z : i1 = 0#u64
      · have hne : ¬ ((i1 != 0#u64) = true) := by simp [hi1z]
        rw [if_neg hne]
        simp only [WP.spec_ok]
        have hend1 : iter1.iter.end.val = e.val := by rw [hiter]
        refine ⟨⟨by rw [hiter]; exact hs, by omega, ?_⟩, by
          have : iter1.iter.end.val = e.val := by rw [hiter]
          omega⟩
        intro i hi hi4
        by_cases hie : i = e.val
        · subst hie
          rw [← hi1, hi1z]
          rfl
        · apply hz i _ hi4
          have : iter1.iter.end.val = e.val := by rw [hiter]
          omega
      · have hne : (i1 != 0#u64) = true := by simp [hi1z]
        rw [if_pos hne]
        have hmax : e.val + (1#usize).val ≤ Usize.max := by
          cases System.Platform.numBits_eq with
          | inl hnb => simp [Usize.max, Usize.numBits, hnb]; omega
          | inr hnb => simp [Usize.max, Usize.numBits, hnb]; omega
        apply Aeneas.Std.WP.spec_bind (Usize.add_spec hmax)
        intro i2 hi2_post
        simp only [WP.spec_ok]
        simp at hi2_post
        refine ⟨by omega, ?_, Or.inr ?_⟩
        · intro i hi hi4
          apply hz i _ hi4
          omega
        · have : i2.val - 1 = e.val := by omega
          rw [this, ← hi1]
          intro hcon
          apply hi1z
          apply UScalar.eq_of_val_eq
          simp [hcon]
    · rw [if_neg (show ¬ s.iter.start.val < s.iter.end.val by omega)] at o_post
      obtain ⟨ho, hiter⟩ := o_post
      subst ho
      change (ok (ControlFlow.done (0#usize))) ⦃ _ ⦄
      simp only [WP.spec_ok]
      refine ⟨by decide, ?_, Or.inl rfl⟩
      intro i _ hi4
      exact hz i (by omega) hi4
  · exact ⟨hstart, hend, hzero⟩

theorem num_words_spec (w : U256) :
    math.u256_math.U256Muldiv.num_words w ⦃ t =>
      t.val ≤ 4 ∧ val256 w < 2^(64*t.val) ∧
      (t.val = 0 → val256 w = 0) ∧
      (0 < t.val → 2^(64*(t.val-1)) ≤ val256 w) ⦄ := by
  unfold math.u256_math.U256Muldiv.num_words
  have hstep9_lo_u128_spec := @lo_u128_spec
  have hstep9_lo_spec := @lo_spec
  have hstep9_hi_spec := @hi_spec
  have hstep9_hi_lo_spec := @hi_lo_spec
  have hstep9_new_spec := @new_spec
  have hstep9_copy_spec := @copy_spec
  have hstep9_get_word_spec := @get_word_spec
  have hstep9_get_word_u128_spec := @get_word_u128_spec
  have hstep9_update_word_spec := @update_word_spec
  have hstep9_rev_range_next_spec := @rev_range_next_spec
  step*
  have hstart : iter.iter.start.val = 0 := by simp [iter_post]
  have hend : iter.iter.end.val = 4 := by simp [iter_post, s_post]
  apply Aeneas.Std.WP.spec_mono
    (num_words_loop_spec w.items iter hstart (by omega)
      (fun i hi hi4 => by omega))
  intro t ht
  obtain ⟨ht4, hz, htop⟩ := ht
  have hw0 : word w 0 < 2^64 := word_lt w 0 (by norm_num)
  have hw1 : word w 1 < 2^64 := word_lt w 1 (by norm_num)
  have hw2 : word w 2 < 2^64 := word_lt w 2 (by norm_num)
  have hw3 : word w 3 < 2^64 := word_lt w 3 (by norm_num)
  have hz' : ∀ i : ℕ, t.val ≤ i → i < 4 → word w i = 0 := hz
  have htop' : t.val = 0 ∨ word w (t.val - 1) ≠ 0 := htop
  have hz0 : t.val ≤ 0 → word w 0 = 0 := fun h => hz' 0 h (by norm_num)
  have hz1 : t.val ≤ 1 → word w 1 = 0 := fun h => hz' 1 h (by norm_num)
  have hz2 : t.val ≤ 2 → word w 2 = 0 := fun h => hz' 2 h (by norm_num)
  have hz3 : t.val ≤ 3 → word w 3 = 0 := fun h => hz' 3 h (by norm_num)
  have htop1 : t.val = 1 → word w 0 ≠ 0 := by
    intro h; rw [h] at htop'; simpa using htop'
  have htop2 : t.val = 2 → word w 1 ≠ 0 := by
    intro h; rw [h] at htop'; simpa using htop'
  have htop3 : t.val = 3 → word w 2 ≠ 0 := by
    intro h; rw [h] at htop'; simpa using htop'
  have htop4 : t.val = 4 → word w 3 ≠ 0 := by
    intro h; rw [h] at htop'; simpa using htop'
  refine ⟨ht4, ?_, ?_, ?_⟩
  · interval_cases h : t.val <;> rw [val256_eq] <;> omega
  · intro ht0
    have h0 := hz' 0 (by omega) (by norm_num)
    have h1 := hz' 1 (by omega) (by norm_num)
    have h2 := hz' 2 (by omega) (by norm_num)
    have h3 := hz' 3 (by omega) (by norm_num)
    simp [val256_eq, h0, h1, h2, h3]
  · intro ht0
    interval_cases h : t.val <;> rw [val256_eq] <;> omega

theorem try_into_u128_spec (w : U256) (hw : val256 w < 2^128) :
    math.u256_math.U256Muldiv.try_into_u128 w
      ⦃ r => ∃ u : U128, r = core.result.Result.Ok u ∧ u.val = val256 w ⦄ := by
  unfold math.u256_math.U256Muldiv.try_into_u128
  apply Aeneas.Std.WP.spec_bind (num_words_spec w)
  intro i i_post
  obtain ⟨hi4, hi_lt, hi0, hi_ge⟩ := i_post
  have hi2 : i.val ≤ 2 := by
    by_contra hcon
    push Not at hcon
    have hge := hi_ge (by omega)
    interval_cases h : i.val <;> norm_num at hge hw <;> omega
  have hnot : ¬ (i > 2#usize) := by scalar_tac
  rw [if_neg hnot]
  have hstep10_lo_u128_spec := @lo_u128_spec
  have hstep10_lo_spec := @lo_spec
  have hstep10_hi_spec := @hi_spec
  have hstep10_hi_lo_spec := @hi_lo_spec
  have hstep10_new_spec := @new_spec
  have hstep10_copy_spec := @copy_spec
  have hstep10_get_word_spec := @get_word_spec
  have hstep10_get_word_u128_spec := @get_word_u128_spec
  have hstep10_update_word_spec := @update_word_spec
  have hstep10_rev_range_next_spec := @rev_range_next_spec
  have hstep10_num_words_spec := @num_words_spec
  step*
  · simp [math.u256_math.U64_RESOLUTION]
  refine ⟨i6, rfl, ?_⟩
  have hw0 : word w 0 < 2^64 := word_lt w 0 (by norm_num)
  have hw1 : word w 1 < 2^64 := word_lt w 1 (by norm_num)
  have hw2 : word w 2 < 2^64 := word_lt w 2 (by norm_num)
  have hw3 : word w 3 < 2^64 := word_lt w 3 (by norm_num)
  have hi1 : i1.val = word w 1 := by
    obtain ⟨a,b,c,d,hw'⟩ := words4 w
    simp [word, hw', i1_post]
  have hi4' : i4.val = word w 0 := by
    obtain ⟨a,b,c,d,hw'⟩ := words4 w
    simp [word, hw', i4_post]
  have hi3 : i3.val = word w 1 * 2^64 := by
    simp [i3_post, i2_post, hi1, math.u256_math.U64_RESOLUTION,
      Nat.shiftLeft_eq, U128.size, U128.numBits]
    have hlt : word w 1 * 18446744073709551616 < 2^128 := by omega
    norm_num at hlt ⊢
    omega
  have hi5 : i5.val = word w 0 := by simp [i5_post, hi4']
  have hi6 : i6.val = i3.val ||| i5.val := by simp [i6_post]
  rw [hi6, hi3, hi5, mul_comm (word w 1) (2^64)]
  rw [val256_eq] at hw ⊢
  have h23 : word w 2 = 0 ∧ word w 3 = 0 := by omega
  rw [h23.1, h23.2]
  simp only [zero_mul, add_zero]
  rw [add_comm, mul_comm (word w 1) (2^64)]
  exact (Nat.two_pow_add_eq_or_of_lt hw0 (word w 1)).symm

theorem leading_zeros_spec (x : U64) (hx : x.val ≠ 0) :
    (lift (core.num.U64.leading_zeros x) : Result U32) ⦃ s =>
      s.val < 64 ∧ 2^(63 - s.val) ≤ x.val ∧ x.val < 2^(64 - s.val) ⦄ := by
  have hx64 : x.val < 2^64 := by scalar_tac
  have hlog_le : Nat.log 2 x.val ≤ 63 := by
    by_contra h
    push_neg at h
    have h1 : 2^64 ≤ 2^(Nat.log 2 x.val) :=
      Nat.pow_le_pow_right (by norm_num) h
    have h2 : 2^(Nat.log 2 x.val) ≤ x.val := Nat.pow_log_le_self 2 hx
    omega
  have hpow_le : 2^(Nat.log 2 x.val) ≤ x.val := Nat.pow_log_le_self 2 hx
  have hlt_pow : x.val < 2^(Nat.log 2 x.val + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) x.val
  simp only [lift, WP.spec_ok]
  show (core.num.U64.leading_zeros x).val < 64 ∧ _
  have hbv : x.bv ≠ 0 := by
    intro hcon
    apply hx
    have h := congrArg BitVec.toNat hcon
    simpa using h
  have hval : (core.num.U64.leading_zeros x).val = 64 - Nat.log 2 x.val - 1 := by
    simp only [core.num.U64.leading_zeros, Aeneas.Std.BitVec.leadingZeros, hbv,
      if_false]
    show (BitVec.ofNat 32 (64 - Nat.log 2 x.val - 1)).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by norm_num; omega)
  rw [hval]
  refine ⟨by omega, ?_, ?_⟩
  · have : 63 - (64 - Nat.log 2 x.val - 1) = Nat.log 2 x.val := by omega
    rw [this]; exact hpow_le
  · have : 64 - (64 - Nat.log 2 x.val - 1) = Nat.log 2 x.val + 1 := by omega
    rw [this]; exact hlt_pow


lemma or_eq_add_of_mod {a b s : ℕ} (ha : a % 2^s = 0) (hb : b < 2^s) :
    a ||| b = a + b := by
  have ha2 : a = 2^s * (a / 2^s) := by
    have h := Nat.div_add_mod a (2^s)
    omega
  conv_lhs => rw [ha2]
  conv_rhs => rw [ha2]
  exact (Nat.two_pow_add_eq_or_of_lt hb (a / 2^s)).symm

lemma shl_word_val {x y s : ℕ} (hx : x < 2^64) (hy : y < 2^64)
    (hs : 0 < s) (hs64 : s < 64) :
    (x * 2^s) % 2^64 ||| y / 2^(64-s) = (x * 2^s) % 2^64 + y / 2^(64-s) := by
  apply or_eq_add_of_mod (s := s)
  · have h1 : (x * 2^s) % 2^s = 0 := by
      rw [mul_comm]; exact Nat.mul_mod_right _ _
    have h2 : ((x * 2^s) % 2^64) % 2^s = (x * 2^s) % 2^s := by
      apply Nat.mod_mod_of_dvd
      exact ⟨2^(64-s), by rw [← pow_add]; congr 1; omega⟩
    rw [h2, h1]
  · have hy' : y < 2^64 := hy
    have hT : 0 < 2^(64-s) := by positivity
    rw [Nat.div_lt_iff_lt_mul hT]
    calc y < 2^64 := hy'
      _ = 2^s * 2^(64-s) := by rw [← pow_add]; congr 1; omega

lemma shr_word_val {x y s : ℕ} (hx : x < 2^64) (hy : y < 2^64)
    (hs : 0 < s) (hs64 : s < 64) :
    x / 2^s ||| (y * 2^(64-s)) % 2^64 = x / 2^s + (y % 2^s) * 2^(64-s) := by
  have hmod : (y * 2^(64-s)) % 2^64 = (y % 2^s) * 2^(64-s) := by
    have hdecomp : y = 2^s * (y / 2^s) + y % 2^s := (Nat.div_add_mod y (2^s)).symm
    have hlt : (y % 2^s) * 2^(64-s) < 2^64 := by
      have h1 : y % 2^s < 2^s := Nat.mod_lt _ (by positivity)
      have h2 : (y % 2^s) * 2^(64-s) < 2^s * 2^(64-s) :=
        Nat.mul_lt_mul_right (by positivity) |>.mpr h1
      have h3 : 2^s * 2^(64-s) = 2^64 := by rw [← pow_add]; congr 1; omega
      omega
    have hfirst : 2^s * (y / 2^s) * 2^(64-s) = 2^64 * (y / 2^s) := by
      rw [mul_comm (2^s) (y / 2^s), mul_assoc,
        show 2^s * 2^(64-s) = 2^64 by rw [← pow_add]; congr 1; omega, mul_comm]
    conv_lhs => rw [hdecomp, add_mul, hfirst, add_comm]
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hlt
  rw [hmod, Nat.or_comm, add_comm]
  apply or_eq_add_of_mod (s := 64 - s)
  · rw [mul_comm]; exact Nat.mul_mod_right _ _
  · have hT : 0 < 2^s := by positivity
    rw [Nat.div_lt_iff_lt_mul hT]
    calc x < 2^64 := hx
      _ = 2^(64-s) * 2^s := by rw [← pow_add]; congr 1; omega

theorem shift_left_loop0_spec (s : U32) (w : U256) (hs : s.val < 64) :
    math.u256_math.U256Muldiv.shift_left_loop0 s w ⦃ p => p.1 = s ∧ p.2 = w ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_left_loop0
  apply Aeneas.Std.loop.spec_decr_nat
    (measure := fun p : U32 × U256 => p.1.val)
    (inv := fun p => p.1 = s ∧ p.2 = w)
    (post := fun p : U32 × U256 => p.1 = s ∧ p.2 = w)
    (body := fun p => math.u256_math.U256Muldiv.shift_left_loop0.body p.1 p.2)
    (x := (s, w))
  · intro p hinv
    obtain ⟨rfl, rfl⟩ := hinv
    unfold math.u256_math.U256Muldiv.shift_left_loop0.body
    simp only [math.u256_math.U64_RESOLUTION]
    have hlt : ¬ (p.1 >= 64#u32) := by scalar_tac
    rw [if_neg hlt]
    simp
  · exact ⟨rfl, rfl⟩

theorem shift_right_loop0_spec (s : U32) (w : U256) (hs : s.val < 64) :
    math.u256_math.U256Muldiv.shift_right_loop0 s w ⦃ p => p.1 = s ∧ p.2 = w ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_right_loop0
  apply Aeneas.Std.loop.spec_decr_nat
    (measure := fun p : U32 × U256 => p.1.val)
    (inv := fun p => p.1 = s ∧ p.2 = w)
    (post := fun p : U32 × U256 => p.1 = s ∧ p.2 = w)
    (body := fun p => math.u256_math.U256Muldiv.shift_right_loop0.body p.1 p.2)
    (x := (s, w))
  · intro p hinv
    obtain ⟨rfl, rfl⟩ := hinv
    unfold math.u256_math.U256Muldiv.shift_right_loop0.body
    simp only [math.u256_math.U64_RESOLUTION]
    have hlt : ¬ (p.1 >= 64#u32) := by scalar_tac
    rw [if_neg hlt]
    simp
  · exact ⟨rfl, rfl⟩

/-- Word after shifting left by `s`: own bits plus carry from lower word. -/
def shlWord (s x y : ℕ) : ℕ := (x * 2^s) % 2^64 + y / 2^(64-s)

/-- Word after shifting right by `s`: own bits plus carry from upper word. -/
def shrWord (s x y : ℕ) : ℕ := x / 2^s + (y % 2^s) * 2^(64-s)

theorem shift_left_loop1_spec (s : U32) (w : U256)
    (hs : 0 < s.val) (hs64 : s.val < 64)
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
    (hstart : iter.iter.start.val = 1) (hend : iter.iter.end.val = 4) :
    math.u256_math.U256Muldiv.shift_left_loop1 iter s w ⦃ w' =>
      word w' 0 = word w 0 ∧
      ∀ i : ℕ, 1 ≤ i → i < 4 →
        word w' i = shlWord s.val (word w i) (word w (i-1)) ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_left_loop1
  apply Aeneas.Std.loop.spec_decr_nat
    (measure := fun p : core.iter.adapters.rev.Rev (core.ops.range.Range Usize) × U256 =>
      p.1.iter.end.val)
    (inv := fun p => p.1.iter.start.val = 1 ∧ 1 ≤ p.1.iter.end.val ∧
      p.1.iter.end.val ≤ 4 ∧
      (∀ i : ℕ, i < p.1.iter.end.val → i < 4 → word p.2 i = word w i) ∧
      (∀ i : ℕ, p.1.iter.end.val ≤ i → i < 4 →
        word p.2 i = shlWord s.val (word w i) (word w (i-1))))
    (post := fun w' : U256 => word w' 0 = word w 0 ∧
      ∀ i : ℕ, 1 ≤ i → i < 4 →
        word w' i = shlWord s.val (word w i) (word w (i-1)))
    (body := fun p => math.u256_math.U256Muldiv.shift_left_loop1.body s p.1 p.2)
    (x := (iter, w))
  · intro p hinv
    obtain ⟨hstart, hk1, hk4, hlow, hhigh⟩ := hinv
    unfold math.u256_math.U256Muldiv.shift_left_loop1.body
    apply Aeneas.Std.WP.spec_bind (rev_range_next_spec p.1)
    intro ⟨o, iter1⟩ o_post
    by_cases hk : 1 < p.1.iter.end.val
    · rw [if_pos (show p.1.iter.start.val < p.1.iter.end.val by omega)] at o_post
      obtain ⟨e, hoe, heval, hiter⟩ := o_post
      subst hoe
      have he1 : 1 ≤ e.val := by omega
      have he3 : e.val ≤ 3 := by omega
      have hend1 : iter1.iter.end.val = e.val := by rw [hiter]
      have hstart1 : iter1.iter.start.val = 1 := by rw [hiter]; exact hstart
      have hstep11_lo_u128_spec := @lo_u128_spec
      have hstep11_lo_spec := @lo_spec
      have hstep11_hi_spec := @hi_spec
      have hstep11_hi_lo_spec := @hi_lo_spec
      have hstep11_new_spec := @new_spec
      have hstep11_copy_spec := @copy_spec
      have hstep11_get_word_spec := @get_word_spec
      have hstep11_get_word_u128_spec := @get_word_u128_spec
      have hstep11_update_word_spec := @update_word_spec
      have hstep11_rev_range_next_spec := @rev_range_next_spec
      have hstep11_num_words_spec := @num_words_spec
      step*
      · simp [math.u256_math.U64_RESOLUTION]; omega
      have hstep12_lo_u128_spec := @lo_u128_spec
      have hstep12_lo_spec := @lo_spec
      have hstep12_hi_spec := @hi_spec
      have hstep12_hi_lo_spec := @hi_lo_spec
      have hstep12_new_spec := @new_spec
      have hstep12_copy_spec := @copy_spec
      have hstep12_get_word_spec := @get_word_spec
      have hstep12_get_word_u128_spec := @get_word_u128_spec
      have hstep12_update_word_spec := @update_word_spec
      have hstep12_rev_range_next_spec := @rev_range_next_spec
      have hstep12_num_words_spec := @num_words_spec
      step*
      · simp [math.u256_math.U64_RESOLUTION] at i5_post ⊢; omega
      have hstep13_lo_u128_spec := @lo_u128_spec
      have hstep13_lo_spec := @lo_spec
      have hstep13_hi_spec := @hi_spec
      have hstep13_hi_lo_spec := @hi_lo_spec
      have hstep13_new_spec := @new_spec
      have hstep13_copy_spec := @copy_spec
      have hstep13_get_word_spec := @get_word_spec
      have hstep13_get_word_u128_spec := @get_word_u128_spec
      have hstep13_update_word_spec := @update_word_spec
      have hstep13_rev_range_next_spec := @rev_range_next_spec
      have hstep13_num_words_spec := @num_words_spec
      step*
      have hi1 : i1.val = word w e.val := by
        have h1 : i1.val = word p.2 e.val := by
          obtain ⟨a0,b0,c0,d0,hw'⟩ := words4 p.2
          set k := e.val with hk_e
          have hk4' : k ≤ 3 := he3
          interval_cases k <;> simp [word, hw', i1_post, ← hk_e]
        rw [h1, hlow e.val (by omega) (by omega)]
      have hi3 : i3.val = e.val - 1 := i3_post
      have hi4 : i4.val = word w (e.val - 1) := by
        have h1 : i4.val = word p.2 i3.val := by
          obtain ⟨a0,b0,c0,d0,hw'⟩ := words4 p.2
          set k := i3.val with hk_i3
          have hk4' : k ≤ 3 := by omega
          interval_cases k <;> simp [word, hw', i4_post, ← hk_i3]
        rw [h1, hi3, hlow (e.val - 1) (by omega) (by omega)]
      have hi7 : i7.val = shlWord s.val (word w e.val) (word w (e.val - 1)) := by
        have hx : word w e.val < 2^64 := word_lt w e.val (by omega)
        have hy : word w (e.val - 1) < 2^64 := word_lt w (e.val - 1) (by omega)
        have h2 : i2.val = (word w e.val * 2^s.val) % 2^64 := by
          simp [i2_post, hi1, Nat.shiftLeft_eq, U64.size, U64.numBits]
        have h6 : i6.val = word w (e.val - 1) / 2^(64 - s.val) := by
          have hi5 : i5.val = 64 - s.val := by
            simp [math.u256_math.U64_RESOLUTION] at i5_post
            omega
          simp [i6_post, hi4, hi5, Nat.shiftRight_eq_div_pow]
        have h7 : i7.val = i2.val ||| i6.val := by simp [i7_post]
        rw [h7, h2, h6, shl_word_val hx hy hs hs64]
        rfl
      have hupd : ({ items := a } : U256).items.val =
          p.2.items.val.set e.val i7 := by simp [a_post]
      have hword : ∀ idx : ℕ, idx < 4 →
          word { items := a } idx =
            if idx = e.val then i7.val else word p.2 idx :=
        fun idx hidx => word_set hupd (by omega) idx hidx
      refine ⟨hstart1, by omega, by omega, ?_, ?_, by omega⟩
      · intro i hi hi4
        rw [hword i hi4, if_neg (by omega)]
        exact hlow i (by omega) hi4
      · intro i hi hi4
        by_cases hie : i = e.val
        · subst hie
          rw [hword e.val hi4, if_pos rfl, hi7]
        · rw [hword i hi4, if_neg hie]
          exact hhigh i (by omega) hi4
    · rw [if_neg (show ¬ p.1.iter.start.val < p.1.iter.end.val by omega)] at o_post
      obtain ⟨ho, hiter⟩ := o_post
      subst ho
      change (ok (ControlFlow.done p.2)) ⦃ _ ⦄
      simp only [WP.spec_ok]
      constructor
      · exact hlow 0 (by omega) (by norm_num)
      · intro i hi hi4
        exact hhigh i (by omega) hi4
  · show iter.iter.start.val = 1 ∧ 1 ≤ iter.iter.end.val ∧
      iter.iter.end.val ≤ 4 ∧
      (∀ i : ℕ, i < iter.iter.end.val → i < 4 → word w i = word w i) ∧
      (∀ i : ℕ, iter.iter.end.val ≤ i → i < 4 →
        word w i = shlWord s.val (word w i) (word w (i-1)))
    exact ⟨hstart, by omega, by omega,
      fun i _ _ => rfl, fun i hi hi4 => by omega⟩

theorem shift_right_loop1_spec (s : U32) (w : U256)
    (hs : 0 < s.val) (hs64 : s.val < 64)
    (iter : core.ops.range.Range Usize)
    (hstart : iter.start.val = 0) (hend : iter.end.val = 3) :
    math.u256_math.U256Muldiv.shift_right_loop1 iter s w ⦃ w' =>
      word w' 3 = word w 3 ∧
      ∀ i : ℕ, i < 3 →
        word w' i = shrWord s.val (word w i) (word w (i+1)) ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_right_loop1
  apply Aeneas.Std.loop.spec_decr_nat
    (measure := fun p : core.ops.range.Range Usize × U256 => 3 - p.1.start.val)
    (inv := fun p => p.1.end.val = 3 ∧ p.1.start.val ≤ 3 ∧
      (∀ i : ℕ, i < p.1.start.val → i < 3 →
        word p.2 i = shrWord s.val (word w i) (word w (i+1))) ∧
      (∀ i : ℕ, p.1.start.val ≤ i → i < 4 → word p.2 i = word w i))
    (post := fun w' : U256 => word w' 3 = word w 3 ∧
      ∀ i : ℕ, i < 3 →
        word w' i = shrWord s.val (word w i) (word w (i+1)))
    (body := fun p => math.u256_math.U256Muldiv.shift_right_loop1.body s p.1 p.2)
    (x := (iter, w))
  · intro p hinv
    obtain ⟨hend, hk3, hlow, hhigh⟩ := hinv
    unfold math.u256_math.U256Muldiv.shift_right_loop1.body
    apply Aeneas.Std.WP.spec_bind
      (core.iter.range.IteratorRange.next_Usize_spec p.1)
    intro ⟨o, iter1⟩ o_post
    obtain ⟨o_post, hend1⟩ := o_post
    by_cases hk : p.1.start.val < 3
    · rw [if_pos (show p.1.start.val < p.1.end.val by omega)] at o_post
      obtain ⟨ho, hstart1⟩ := o_post
      subst ho
      set e := p.1.start with he_def
      have he2 : e.val ≤ 2 := by omega
      have hstep14_lo_u128_spec := @lo_u128_spec
      have hstep14_lo_spec := @lo_spec
      have hstep14_hi_spec := @hi_spec
      have hstep14_hi_lo_spec := @hi_lo_spec
      have hstep14_new_spec := @new_spec
      have hstep14_copy_spec := @copy_spec
      have hstep14_get_word_spec := @get_word_spec
      have hstep14_get_word_u128_spec := @get_word_u128_spec
      have hstep14_update_word_spec := @update_word_spec
      have hstep14_rev_range_next_spec := @rev_range_next_spec
      have hstep14_num_words_spec := @num_words_spec
      step*
      · simp [math.u256_math.U64_RESOLUTION]; omega
      have hstep15_lo_u128_spec := @lo_u128_spec
      have hstep15_lo_spec := @lo_spec
      have hstep15_hi_spec := @hi_spec
      have hstep15_hi_lo_spec := @hi_lo_spec
      have hstep15_new_spec := @new_spec
      have hstep15_copy_spec := @copy_spec
      have hstep15_get_word_spec := @get_word_spec
      have hstep15_get_word_u128_spec := @get_word_u128_spec
      have hstep15_update_word_spec := @update_word_spec
      have hstep15_rev_range_next_spec := @rev_range_next_spec
      have hstep15_num_words_spec := @num_words_spec
      step*
      · simp [math.u256_math.U64_RESOLUTION] at i5_post ⊢; omega
      have hstep16_lo_u128_spec := @lo_u128_spec
      have hstep16_lo_spec := @lo_spec
      have hstep16_hi_spec := @hi_spec
      have hstep16_hi_lo_spec := @hi_lo_spec
      have hstep16_new_spec := @new_spec
      have hstep16_copy_spec := @copy_spec
      have hstep16_get_word_spec := @get_word_spec
      have hstep16_get_word_u128_spec := @get_word_u128_spec
      have hstep16_update_word_spec := @update_word_spec
      have hstep16_rev_range_next_spec := @rev_range_next_spec
      have hstep16_num_words_spec := @num_words_spec
      step*
      have hi1 : i1.val = word w e.val := by
        have h1 : i1.val = word p.2 e.val := by
          obtain ⟨a0,b0,c0,d0,hw'⟩ := words4 p.2
          set k := e.val with hk_e
          have hk4' : k ≤ 3 := by omega
          interval_cases k <;> simp [word, hw', i1_post, ← hk_e]
        rw [h1, hhigh e.val (by omega) (by omega)]
      have hi3 : i3.val = e.val + 1 := i3_post
      have hi4 : i4.val = word w (e.val + 1) := by
        have h1 : i4.val = word p.2 i3.val := by
          obtain ⟨a0,b0,c0,d0,hw'⟩ := words4 p.2
          set k := i3.val with hk_i3
          have hk4' : k ≤ 3 := by omega
          interval_cases k <;> simp [word, hw', i4_post, ← hk_i3]
        rw [h1, hi3, hhigh (e.val + 1) (by omega) (by omega)]
      have hi7 : i7.val = shrWord s.val (word w e.val) (word w (e.val + 1)) := by
        have hx : word w e.val < 2^64 := word_lt w e.val (by omega)
        have hy : word w (e.val + 1) < 2^64 := word_lt w (e.val + 1) (by omega)
        have h2 : i2.val = word w e.val / 2^s.val := by
          simp [i2_post, hi1, Nat.shiftRight_eq_div_pow]
        have h6 : i6.val = (word w (e.val + 1) * 2^(64 - s.val)) % 2^64 := by
          have hi5 : i5.val = 64 - s.val := by
            simp [math.u256_math.U64_RESOLUTION] at i5_post
            omega
          simp [i6_post, hi4, hi5, Nat.shiftLeft_eq, U64.size, U64.numBits]
        have h7 : i7.val = i2.val ||| i6.val := by simp [i7_post]
        rw [h7, h2, h6, shr_word_val hx hy hs hs64]
        rfl
      have hupd : ({ items := a } : U256).items.val =
          p.2.items.val.set e.val i7 := by simp [a_post]
      have hword : ∀ idx : ℕ, idx < 4 →
          word { items := a } idx =
            if idx = e.val then i7.val else word p.2 idx :=
        fun idx hidx => word_set hupd (by omega) idx hidx
      have hend1' : iter1.end.val = 3 := by rw [hend1]; exact hend
      refine ⟨hend1', by omega, ?_, ?_, by omega⟩
      · intro j hj hj3
        by_cases hje : j = e.val
        · subst hje
          rw [hword e.val (by omega), if_pos rfl, hi7]
        · rw [hword j (by omega), if_neg hje]
          exact hlow j (by omega) hj3
      · intro j hj hj4
        rw [hword j hj4, if_neg (by omega)]
        exact hhigh j (by omega) hj4
    · rw [if_neg (show ¬ p.1.start.val < p.1.end.val by omega)] at o_post
      obtain ⟨ho, hstart1⟩ := o_post
      subst ho
      change (ok (ControlFlow.done p.2)) ⦃ _ ⦄
      simp only [WP.spec_ok]
      constructor
      · exact hhigh 3 (by omega) (by norm_num)
      · intro i hi
        exact hlow i (by omega) hi
  · show iter.end.val = 3 ∧ iter.start.val ≤ 3 ∧
      (∀ i : ℕ, i < iter.start.val → i < 3 →
        word w i = shrWord s.val (word w i) (word w (i+1))) ∧
      (∀ i : ℕ, iter.start.val ≤ i → i < 4 → word w i = word w i)
    exact ⟨hend, by omega, fun i hi _ => by omega, fun i _ _ => rfl⟩

lemma shl_mod_eq {x s : ℕ} (hs : s < 64) :
    (x * 2^s) % 2^64 + (x / 2^(64-s)) * 2^64 = x * 2^s := by
  set S := 2^s with hS
  set T := 2^(64-s) with hT
  have hST : S * T = 2^64 := by
    rw [hS, hT, ← pow_add]; congr 1; omega
  have hdecomp : x = T * (x / T) + x % T := (Nat.div_add_mod x T).symm
  have hprod : x * S = (x / T) * 2^64 + (x % T) * S := by
    conv_lhs => rw [hdecomp]
    rw [add_mul]
    congr 1
    rw [mul_comm T (x / T), mul_assoc, mul_comm T S, hST]
  have hlt : (x % T) * S < 2^64 := by
    have h1 : x % T < T := Nat.mod_lt _ (by positivity)
    have h2 : (x % T) * S < T * S :=
      (Nat.mul_lt_mul_right (by positivity : 0 < S)).mpr h1
    rw [mul_comm T S, hST] at h2
    exact h2
  have hmod : (x * S) % 2^64 = (x % T) * S := by
    rw [hprod, add_comm, mul_comm (x / T) (2^64), Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hlt
  rw [hmod, hprod]
  ring

lemma val_shl_eq {w0 w1 w2 w3 s : ℕ} (hs : 0 < s) (hs64 : s < 64) :
    (w0 + w1 * 2^64 + w2 * 2^128 + w3 * 2^192) * 2^s =
    ((w0 * 2^s) % 2^64 + shlWord s w1 w0 * 2^64 +
     shlWord s w2 w1 * 2^128 + shlWord s w3 w2 * 2^192) +
    (w3 / 2^(64-s)) * 2^256 := by
  have e0 := shl_mod_eq (x := w0) hs64
  have e1 := shl_mod_eq (x := w1) hs64
  have e2 := shl_mod_eq (x := w2) hs64
  have e3 := shl_mod_eq (x := w3) hs64
  simp only [shlWord]
  have e1' := congrArg (· * 2^64) e1
  have e2' := congrArg (· * 2^128) e2
  have e3' := congrArg (· * 2^192) e3
  simp only [add_mul] at e1' e2' e3'
  have hexpand : (w0 + w1 * 2^64 + w2 * 2^128 + w3 * 2^192) * 2^s =
      w0 * 2^s + (w1 * 2^s) * 2^64 + (w2 * 2^s) * 2^128 +
      (w3 * 2^s) * 2^192 := by ring
  omega

lemma val_shr_eq {w0 w1 w2 w3 s : ℕ} (hs : 0 < s) (hs64 : s < 64) :
    w0 + w1 * 2^64 + w2 * 2^128 + w3 * 2^192 =
    2^s * (shrWord s w0 w1 + shrWord s w1 w2 * 2^64 +
           shrWord s w2 w3 * 2^128 + (w3 / 2^s) * 2^192) + w0 % 2^s := by
  set S := 2^s with hS
  set T := 2^(64-s) with hT
  have hST : S * T = 2^64 := by
    rw [hS, hT, ← pow_add]; congr 1; omega
  have e0 : w0 = S * (w0 / S) + w0 % S := by
    have h := Nat.div_add_mod w0 S
    omega
  have e1 : w1 = S * (w1 / S) + w1 % S := by
    have h := Nat.div_add_mod w1 S
    omega
  have e2 : w2 = S * (w2 / S) + w2 % S := by
    have h := Nat.div_add_mod w2 S
    omega
  have e3 : w3 = S * (w3 / S) + w3 % S := by
    have h := Nat.div_add_mod w3 S
    omega
  have f0 : S * shrWord s w0 w1 = S * (w0 / S) + (w1 % S) * 2^64 := by
    simp only [shrWord, ← hS, ← hT]
    rw [mul_add, ← mul_assoc, mul_comm S ((w1 % S)), mul_assoc, hST]
  have f1 : S * (shrWord s w1 w2 * 2^64) =
      S * (w1 / S) * 2^64 + (w2 % S) * 2^128 := by
    have h : S * shrWord s w1 w2 = S * (w1 / S) + (w2 % S) * 2^64 := by
      simp only [shrWord, ← hS, ← hT]
      rw [mul_add, ← mul_assoc, mul_comm S ((w2 % S)), mul_assoc, hST]
    have h' := congrArg (· * 2^64) h
    simp only [add_mul] at h'
    have hassoc : S * (shrWord s w1 w2 * 2^64) = (S * shrWord s w1 w2) * 2^64 := by
      ring
    rw [hassoc, h']; ring
  have f2 : S * (shrWord s w2 w3 * 2^128) =
      S * (w2 / S) * 2^128 + (w3 % S) * 2^192 := by
    have h : S * shrWord s w2 w3 = S * (w2 / S) + (w3 % S) * 2^64 := by
      simp only [shrWord, ← hS, ← hT]
      rw [mul_add, ← mul_assoc, mul_comm S ((w3 % S)), mul_assoc, hST]
    have h' := congrArg (· * 2^128) h
    simp only [add_mul] at h'
    have hassoc : S * (shrWord s w2 w3 * 2^128) = (S * shrWord s w2 w3) * 2^128 := by
      ring
    rw [hassoc, h']; ring
  have e1' := congrArg (· * 2^64) e1
  have e2' := congrArg (· * 2^128) e2
  have e3' := congrArg (· * 2^192) e3
  simp only [add_mul] at e1' e2' e3'
  have hexpand : S * (shrWord s w0 w1 + shrWord s w1 w2 * 2^64 +
        shrWord s w2 w3 * 2^128 + (w3 / S) * 2^192) =
      S * shrWord s w0 w1 + S * (shrWord s w1 w2 * 2^64) +
      S * (shrWord s w2 w3 * 2^128) + S * ((w3 / S) * 2^192) := by ring
  have hassoc3 : S * ((w3 / S) * 2^192) = (S * (w3 / S)) * 2^192 := by ring
  omega

theorem shift_left_spec (w : U256) (s : U32) (hs : s.val < 64) :
    math.u256_math.U256Muldiv.shift_left w s
      ⦃ w' => val256 w' = (val256 w * 2^s.val) % 2^256 ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_left
  simp only [math.u256_math.NUM_WORDS, math.u256_math.U64_RESOLUTION]
  have hloop0 : ∀ result : U256,
      math.u256_math.U256Muldiv.shift_left_loop0 s result
        ⦃ p => p.1 = s ∧ p.2 = result ⦄ :=
    fun result => shift_left_loop0_spec s result hs
  by_cases hs0 : s.val = 0
  · have hstep17_lo_u128_spec := @lo_u128_spec
    have hstep17_lo_spec := @lo_spec
    have hstep17_hi_spec := @hi_spec
    have hstep17_hi_lo_spec := @hi_lo_spec
    have hstep17_new_spec := @new_spec
    have hstep17_copy_spec := @copy_spec
    have hstep17_get_word_spec := @get_word_spec
    have hstep17_get_word_u128_spec := @get_word_u128_spec
    have hstep17_update_word_spec := @update_word_spec
    have hstep17_rev_range_next_spec := @rev_range_next_spec
    have hstep17_num_words_spec := @num_words_spec
    step*
    simp [hs0]
    rw [result1_post, result_post]
    exact (Nat.mod_eq_of_lt (val256_lt w)).symm
  · have hspos : 0 < s.val := by omega
    have hstep18_lo_u128_spec := @lo_u128_spec
    have hstep18_lo_spec := @lo_spec
    have hstep18_hi_spec := @hi_spec
    have hstep18_hi_lo_spec := @hi_lo_spec
    have hstep18_new_spec := @new_spec
    have hstep18_copy_spec := @copy_spec
    have hstep18_get_word_spec := @get_word_spec
    have hstep18_get_word_u128_spec := @get_word_u128_spec
    have hstep18_update_word_spec := @update_word_spec
    have hstep18_rev_range_next_spec := @rev_range_next_spec
    have hstep18_num_words_spec := @num_words_spec
    have hloop1 : ∀ (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
        (result : U256), iter.iter.start.val = 1 → iter.iter.end.val = 4 →
        math.u256_math.U256Muldiv.shift_left_loop1 iter s result
          ⦃ w' => word w' 0 = word result 0 ∧
            ∀ i : ℕ, 1 ≤ i → i < 4 →
              word w' i = shlWord s.val (word result i) (word result (i-1)) ⦄ :=
      fun iter result h1 h2 => shift_left_loop1_spec s result hspos hs iter h1 h2
    step*
    rw [shift_amount1_post, result1_post, result_post]
    apply Aeneas.Std.WP.spec_bind
      (hloop1 iter w (by simp [iter_post]) (by simp [iter_post]))
    intro result2 result2_post
    have hstep19_lo_u128_spec := @lo_u128_spec
    have hstep19_lo_spec := @lo_spec
    have hstep19_hi_spec := @hi_spec
    have hstep19_hi_lo_spec := @hi_lo_spec
    have hstep19_new_spec := @new_spec
    have hstep19_copy_spec := @copy_spec
    have hstep19_get_word_spec := @get_word_spec
    have hstep19_get_word_u128_spec := @get_word_u128_spec
    have hstep19_update_word_spec := @update_word_spec
    have hstep19_rev_range_next_spec := @rev_range_next_spec
    have hstep19_num_words_spec := @num_words_spec
    step*
    obtain ⟨hw0, hwords⟩ := result2_post
    have hw1 := hwords 1 (by norm_num) (by norm_num)
    have hw2 := hwords 2 (by norm_num) (by norm_num)
    have hw3 := hwords 3 (by norm_num) (by norm_num)
    simp only [Nat.reduceSub] at hw1 hw2 hw3
    have hi2 : i2.val = word w 0 := by
      have h1 : i2.val = word result2 0 := by
        obtain ⟨a0,b0,c0,d0,hw'⟩ := words4 result2
        simp [word, hw', i2_post]
      rw [h1, hw0]
    have hi3 : i3.val = (word w 0 * 2^s.val) % 2^64 := by
      simp [i3_post, hi2, shift_amount1_post, Nat.shiftLeft_eq, U64.size, U64.numBits]
    have hval' : val256 { items := a } =
        (word w 0 * 2^s.val) % 2^64 + shlWord s.val (word w 1) (word w 0) * 2^64 +
        shlWord s.val (word w 2) (word w 1) * 2^128 +
        shlWord s.val (word w 3) (word w 2) * 2^192 := by
      have hword0 : word { items := a } 0 = i3.val := by
        obtain ⟨a0,b0,c0,d0,hw'⟩ := words4 result2
        simp [word, hw', a_post]
      have hword1 : word { items := a } 1 = word result2 1 := by
        obtain ⟨a0,b0,c0,d0,hw'⟩ := words4 result2
        simp [word, hw', a_post]
      have hword2 : word { items := a } 2 = word result2 2 := by
        obtain ⟨a0,b0,c0,d0,hw'⟩ := words4 result2
        simp [word, hw', a_post]
      have hword3 : word { items := a } 3 = word result2 3 := by
        obtain ⟨a0,b0,c0,d0,hw'⟩ := words4 result2
        simp [word, hw', a_post]
      rw [val256_eq, hword0, hword1, hword2, hword3, hi3, hw1, hw2, hw3]
    have heq := val_shl_eq (w0 := word w 0) (w1 := word w 1)
      (w2 := word w 2) (w3 := word w 3) hspos hs
    conv_rhs => rw [val256_eq]
    have hlt : val256 { items := a } < 2^256 := val256_lt _
    rw [hval'] at hlt ⊢
    omega

theorem shift_right_spec (w : U256) (s : U32) (hs : s.val < 64) :
    math.u256_math.U256Muldiv.shift_right w s
      ⦃ w' => val256 w' = val256 w / 2^s.val ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_right
  simp only [math.u256_math.NUM_WORDS, math.u256_math.U64_RESOLUTION]
  have hloop0 : ∀ result : U256,
      math.u256_math.U256Muldiv.shift_right_loop0 s result
        ⦃ p => p.1 = s ∧ p.2 = result ⦄ :=
    fun result => shift_right_loop0_spec s result hs
  by_cases hs0 : s.val = 0
  · have hstep20_lo_u128_spec := @lo_u128_spec
    have hstep20_lo_spec := @lo_spec
    have hstep20_hi_spec := @hi_spec
    have hstep20_hi_lo_spec := @hi_lo_spec
    have hstep20_new_spec := @new_spec
    have hstep20_copy_spec := @copy_spec
    have hstep20_get_word_spec := @get_word_spec
    have hstep20_get_word_u128_spec := @get_word_u128_spec
    have hstep20_update_word_spec := @update_word_spec
    have hstep20_rev_range_next_spec := @rev_range_next_spec
    have hstep20_num_words_spec := @num_words_spec
    step*
  · have hspos : 0 < s.val := by omega
    have hstep21_lo_u128_spec := @lo_u128_spec
    have hstep21_lo_spec := @lo_spec
    have hstep21_hi_spec := @hi_spec
    have hstep21_hi_lo_spec := @hi_lo_spec
    have hstep21_new_spec := @new_spec
    have hstep21_copy_spec := @copy_spec
    have hstep21_get_word_spec := @get_word_spec
    have hstep21_get_word_u128_spec := @get_word_u128_spec
    have hstep21_update_word_spec := @update_word_spec
    have hstep21_rev_range_next_spec := @rev_range_next_spec
    have hstep21_num_words_spec := @num_words_spec
    have hloop1 : ∀ (iter : core.ops.range.Range Usize) (result : U256),
        iter.start.val = 0 → iter.end.val = 3 →
        math.u256_math.U256Muldiv.shift_right_loop1 iter s result
          ⦃ w' => word w' 3 = word result 3 ∧
            ∀ i : ℕ, i < 3 →
              word w' i = shrWord s.val (word result i) (word result (i+1)) ⦄ :=
      fun iter result h1 h2 => shift_right_loop1_spec s result hspos hs iter h1 h2
    step*
    rw [shift_amount1_post, result1_post, result_post]
    apply Aeneas.Std.WP.spec_bind
      (hloop1 ⟨0#usize, i2⟩ w (by simp) (by simp [i2_post]))
    intro result2 result2_post
    have hstep22_lo_u128_spec := @lo_u128_spec
    have hstep22_lo_spec := @lo_spec
    have hstep22_hi_spec := @hi_spec
    have hstep22_hi_lo_spec := @hi_lo_spec
    have hstep22_new_spec := @new_spec
    have hstep22_copy_spec := @copy_spec
    have hstep22_get_word_spec := @get_word_spec
    have hstep22_get_word_u128_spec := @get_word_u128_spec
    have hstep22_update_word_spec := @update_word_spec
    have hstep22_rev_range_next_spec := @rev_range_next_spec
    have hstep22_num_words_spec := @num_words_spec
    step*
    obtain ⟨hw3, hwords⟩ := result2_post
    have hw0 := hwords 0 (by norm_num)
    have hw1 := hwords 1 (by norm_num)
    have hw2 := hwords 2 (by norm_num)
    have hi3 : i3.val = word w 3 := by
      have h1 : i3.val = word result2 3 := by
        obtain ⟨a0,b0,c0,d0,hw'⟩ := words4 result2
        simp [word, hw', i3_post]
      rw [h1, hw3]
    have hi4 : i4.val = word w 3 / 2^s.val := by
      simp [i4_post, hi3, shift_amount1_post, Nat.shiftRight_eq_div_pow]
    have hval' : val256 { items := a } =
        shrWord s.val (word w 0) (word w 1) +
        shrWord s.val (word w 1) (word w 2) * 2^64 +
        shrWord s.val (word w 2) (word w 3) * 2^128 +
        (word w 3 / 2^s.val) * 2^192 := by
      have hword0 : word { items := a } 0 = word result2 0 := by
        obtain ⟨a0,b0,c0,d0,hw'⟩ := words4 result2
        simp [word, hw', a_post]
      have hword1 : word { items := a } 1 = word result2 1 := by
        obtain ⟨a0,b0,c0,d0,hw'⟩ := words4 result2
        simp [word, hw', a_post]
      have hword2 : word { items := a } 2 = word result2 2 := by
        obtain ⟨a0,b0,c0,d0,hw'⟩ := words4 result2
        simp [word, hw', a_post]
      have hword3 : word { items := a } 3 = i4.val := by
        obtain ⟨a0,b0,c0,d0,hw'⟩ := words4 result2
        simp [word, hw', a_post]
      rw [val256_eq, hword0, hword1, hword2, hword3, hi4, hw0, hw1, hw2]
    have heq := val_shr_eq (w0 := word w 0) (w1 := word w 1)
      (w2 := word w 2) (w3 := word w 3) hspos hs
    rw [← hval'] at heq
    conv_rhs => rw [val256_eq]
    have hS : 0 < 2^s.val := by positivity
    have hmod : word w 0 % 2^s.val < 2^s.val := Nat.mod_lt _ hS
    symm
    apply Nat.div_eq_of_lt_le
    · have hcomm : val256 { items := a } * 2^s.val =
          2^s.val * val256 { items := a } := by ring
      omega
    · have : (val256 { items := a } + 1) * 2^s.val =
          2^s.val * val256 { items := a } + 2^s.val := by ring
      omega


lemma pow64_add (a b : ℕ) : 2^(64*(a+b)) = 2^(64*a) * 2^(64*b) := by
  rw [← pow_add]
  congr 1
  ring

lemma pow64_succ (a : ℕ) : 2^(64*(a+1)) = 2^(64*a) * 2^64 := by
  rw [pow64_add]

lemma mod_mul_decomp {x A B : ℕ} (hA : 0 < A) (hB : 0 < B) :
    x % (A * B) = x % A + ((x / A) % B) * A := by
  have h1 : x = A * (x / A) + x % A := (Nat.div_add_mod x A).symm
  have h2 : x / A = B * ((x / A) / B) + (x / A) % B := (Nat.div_add_mod (x / A) B).symm
  have h3 : (x / A) / B = x / (A * B) := Nat.div_div_eq_div_mul x A B
  have hlt : x % A + ((x / A) % B) * A < A * B := by
    have ha : x % A < A := Nat.mod_lt _ hA
    have hb : (x / A) % B < B := Nat.mod_lt _ hB
    have hb2 : ((x / A) % B) * A ≤ (B - 1) * A :=
      Nat.mul_le_mul_right A (by omega)
    have hAB : (B - 1) * A + A = A * B := by
      cases B with
      | zero => omega
      | succ b => simp only [Nat.add_sub_cancel]; ring
    omega
  have heq : x = (x / (A * B)) * (A * B) + (x % A + ((x / A) % B) * A) := by
    rw [h3] at h2
    rw [h2] at h1
    have hexp : A * (B * (x / (A * B)) + (x / A) % B) =
        (x / (A * B)) * (A * B) + ((x / A) % B) * A := by ring
    omega
  conv_lhs => rw [heq]
  rw [mul_comm (x / (A * B)) (A * B), add_comm, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hlt]

lemma word_decomp (V i : ℕ) :
    V % 2^(64*(i+1)) = V % 2^(64*i) + ((V / 2^(64*i)) % 2^64) * 2^(64*i) := by
  rw [pow64_succ]
  exact mod_mul_decomp (by positivity) (by positivity)

/-- Knuth qhat correction loop. -/
theorem div_loop_loop0_spec
    (d1 qhat rhat d1_2 cmp1 cmp2 : U128) (H V d0 vtop v2 u : ℕ)
    (hd1 : d1.val = vtop) (hd12 : d1_2.val = v2)
    (hvtop : 2^63 ≤ vtop) (hvtopB : vtop < 2^64) (hv2 : v2 < 2^64) (hu : u < 2^64)
    (hq : qhat.val ≤ 2^64 + 1)
    (hd0 : d0 = vtop * qhat.val + rhat.val) (hr : rhat.val < vtop)
    (hcmp1 : cmp1.val = rhat.val * 2^64 + u)
    (hcmp2 : cmp2.val = (qhat.val * v2) % 2^128)
    (hH : H < (qhat.val + 1) * V) (hHV : H < 2^64 * V) (hV : 0 < V)
    (htest : ∀ q r : ℕ, d0 = vtop * q + r → q * v2 > r * 2^64 + u → H < q * V) :
    math.u256_math.div_loop_loop0 d1 qhat rhat d1_2 cmp1 cmp2 ⦃ q =>
      q.val ≤ 2^64 ∧ H < (q.val + 1) * V ∧
      ∃ r : ℕ, d0 = vtop * q.val + r ∧ r < 2^64 + vtop ∧
        ((q.val < 2^64 ∧ q.val * v2 ≤ r * 2^64 + u) ∨ 2^64 ≤ r) ⦄ := by
  unfold math.u256_math.div_loop_loop0
  apply Aeneas.Std.loop.spec_decr_nat
    (measure := fun s : U128 × U128 × U128 × U128 => s.1.val)
    (inv := fun s => d0 = vtop * s.1.val + s.2.1.val ∧ s.2.1.val < 2^64 ∧
      s.2.2.1.val = s.2.1.val * 2^64 + u ∧
      s.2.2.2.val = (s.1.val * v2) % 2^128 ∧
      s.1.val ≤ 2^64 + 1 ∧ H < (s.1.val + 1) * V)
    (post := fun q : U128 => q.val ≤ 2^64 ∧ H < (q.val + 1) * V ∧
      ∃ r : ℕ, d0 = vtop * q.val + r ∧ r < 2^64 + vtop ∧
        ((q.val < 2^64 ∧ q.val * v2 ≤ r * 2^64 + u) ∨ 2^64 ≤ r))
    (body := fun s => math.u256_math.div_loop_loop0.body d1 d1_2 s.1 s.2.1 s.2.2.1 s.2.2.2)
    (x := (qhat, rhat, cmp1, cmp2))
  · intro s hinv
    obtain ⟨q, r, c1, c2⟩ := s
    obtain ⟨hd0', hrB, hc1, hc2, hqB, hH'⟩ := hinv
    simp only [] at hd0' hrB hc1 hc2 hqB hH' ⊢
    unfold math.u256_math.div_loop_loop0.body
    have hstep23_lo_u128_spec := @lo_u128_spec
    have hstep23_lo_spec := @lo_spec
    have hstep23_hi_spec := @hi_spec
    have hstep23_hi_lo_spec := @hi_lo_spec
    have hstep23_new_spec := @new_spec
    have hstep23_copy_spec := @copy_spec
    have hstep23_get_word_spec := @get_word_spec
    have hstep23_get_word_u128_spec := @get_word_u128_spec
    have hstep23_update_word_spec := @update_word_spec
    have hstep23_rev_range_next_spec := @rev_range_next_spec
    have hstep23_num_words_spec := @num_words_spec
    step
    -- i = hi q
    have hi_val : i.val = q.val / 2^64 := i_post
    by_cases hqge : 2^64 ≤ q.val
    · have hi_ne : (i != 0#u64) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro hcon
        have : i.val = 0 := by rw [hcon]; rfl
        omega
      rw [if_pos hi_ne]
      have hq1 : 1 ≤ q.val := by omega
      have hr1lt : r.val + vtop < 2^128 := by omega
      have hstep24_lo_u128_spec := @lo_u128_spec
      have hstep24_lo_spec := @lo_spec
      have hstep24_hi_spec := @hi_spec
      have hstep24_hi_lo_spec := @hi_lo_spec
      have hstep24_new_spec := @new_spec
      have hstep24_copy_spec := @copy_spec
      have hstep24_get_word_spec := @get_word_spec
      have hstep24_get_word_u128_spec := @get_word_u128_spec
      have hstep24_update_word_spec := @update_word_spec
      have hstep24_rev_range_next_spec := @rev_range_next_spec
      have hstep24_num_words_spec := @num_words_spec
      step*
      · have hqhat1 : qhat1.val = q.val - 1 := by simp [qhat1_post]
        have hrhat1 : rhat1.val = r.val + vtop := by
          rw [rhat1_post, hd1]
        have hd0'' : d0 = vtop * qhat1.val + rhat1.val := by
          have hmul : vtop * q.val = vtop * qhat1.val + vtop := by
            have hqq : q.val = qhat1.val + 1 := by omega
            rw [hqq]; ring
          omega
        have hHq : H < (qhat1.val + 1) * V := by
          have hle : 2^64 * V ≤ q.val * V := Nat.mul_le_mul_right V hqge
          have hqq : qhat1.val + 1 = q.val := by omega
          rw [hqq]; omega
        have hrge : 2^64 ≤ rhat1.val := by
          by_contra hcon
          push_neg at hcon
          have hi1z : i1.val = 0 := by omega
          simp_all
        exact ⟨by omega, hHq, rhat1.val, hd0'', by omega, Or.inr hrge⟩
      · have hlt : q.val * v2 < 2^128 := by
          have h1 : q.val * v2 ≤ (2^64 + 1) * (2^64 - 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          have h2 : (2^64 + 1) * (2^64 - 1) < 2^128 := by norm_num
          omega
        have hle : v2 ≤ c2.val := by
          rw [hc2, Nat.mod_eq_of_lt hlt]
          exact Nat.le_mul_of_pos_left v2 (by omega)
        omega
      · have hqhat1 : qhat1.val = q.val - 1 := by simp [qhat1_post]
        have hrhat1 : rhat1.val = r.val + vtop := by
          rw [rhat1_post, hd1]
        have hd0'' : d0 = vtop * qhat1.val + rhat1.val := by
          have hmul : vtop * q.val = vtop * qhat1.val + vtop := by
            have hqq : q.val = qhat1.val + 1 := by omega
            rw [hqq]; ring
          omega
        have hHq : H < (qhat1.val + 1) * V := by
          have hle : 2^64 * V ≤ q.val * V := Nat.mul_le_mul_right V hqge
          have hqq : qhat1.val + 1 = q.val := by omega
          rw [hqq]; omega
        have hrlt : rhat1.val < 2^64 := by
          by_contra hcon
          push_neg at hcon
          have hi1ne : i1.val ≠ 0 := by omega
          simp_all
        have hcmp11 : cmp11.val = rhat1.val * 2^64 + u := by
          have h1 : i2.val = rhat1.val % 2^64 := i2_post
          have h2 : i3.val = c1.val % 2^64 := i3_post
          rw [cmp11_post, h1, h2, hc1]
          have e1 : rhat1.val % 2^64 = rhat1.val := Nat.mod_eq_of_lt hrlt
          have e2 : (r.val * 2^64 + u) % 2^64 = u := by
            rw [add_comm, mul_comm r.val (2^64), Nat.add_mul_mod_self_left]
            exact Nat.mod_eq_of_lt hu
          rw [e1, e2]
        have hcmp21 : cmp21.val = (qhat1.val * v2) % 2^128 := by
          have h1 : cmp21.val = c2.val - v2 := by
            rw [cmp21_post, hd12]
          rw [h1, hc2]
          have hmul : q.val * v2 = qhat1.val * v2 + v2 := by
            have hqq : q.val = qhat1.val + 1 := by omega
            rw [hqq]; ring
          have hlt : q.val * v2 < 2^128 := by
            have hb : q.val * v2 ≤ (2^64 + 1) * (2^64 - 1) :=
              Nat.mul_le_mul (by omega) (by omega)
            have h2 : (2^64 + 1) * (2^64 - 1) < 2^128 := by norm_num
            omega
          have hle : qhat1.val * v2 ≤ q.val * v2 :=
            Nat.mul_le_mul_right v2 (by omega)
          omega
        refine ⟨hd0'', by omega, hcmp11, hcmp21, by omega, hHq, by omega⟩
    · have hqB' : q.val < 2^64 := by omega
      have hi_eq : ¬ ((i != 0#u64) = true) := by
        simp only [bne_iff_ne, ne_eq, not_not]
        apply UScalar.eq_of_val_eq
        simp [hi_val]
        omega
      rw [if_neg hi_eq]
      by_cases hcmp : c1.val < c2.val
      · have hgt : c2 > c1 := by scalar_tac
        rw [if_pos hgt]
        have hq1 : 1 ≤ q.val := by
          by_contra hcon
          push_neg at hcon
          interval_cases h : q.val
          simp [hc2] at hcmp
        have hr1lt : r.val + vtop < 2^128 := by omega
        have htest' : q.val * v2 > r.val * 2^64 + u := by
          have hmod : (q.val * v2) % 2^128 = q.val * v2 := by
            apply Nat.mod_eq_of_lt
            have h1 : q.val * v2 ≤ (2^64 - 1) * (2^64 - 1) :=
              Nat.mul_le_mul (by omega) (by omega)
            have h2 : (2^64 - 1) * (2^64 - 1) < 2^128 := by norm_num
            omega
          omega
        have hHq0 : H < q.val * V := htest q.val r.val hd0' htest'
        have hstep25_lo_u128_spec := @lo_u128_spec
        have hstep25_lo_spec := @lo_spec
        have hstep25_hi_spec := @hi_spec
        have hstep25_hi_lo_spec := @hi_lo_spec
        have hstep25_new_spec := @new_spec
        have hstep25_copy_spec := @copy_spec
        have hstep25_get_word_spec := @get_word_spec
        have hstep25_get_word_u128_spec := @get_word_u128_spec
        have hstep25_update_word_spec := @update_word_spec
        have hstep25_rev_range_next_spec := @rev_range_next_spec
        have hstep25_num_words_spec := @num_words_spec
        step*
        · have hqhat1 : qhat1.val = q.val - 1 := by simp [qhat1_post]
          have hrhat1 : rhat1.val = r.val + vtop := by
            rw [rhat1_post, hd1]
          have hd0'' : d0 = vtop * qhat1.val + rhat1.val := by
            have hmul : vtop * q.val = vtop * qhat1.val + vtop := by
              have hqq : q.val = qhat1.val + 1 := by omega
              rw [hqq]; ring
            omega
          have hHq : H < (qhat1.val + 1) * V := by
            have hqq : qhat1.val + 1 = q.val := by omega
            rw [hqq]; exact hHq0
          have hrge : 2^64 ≤ rhat1.val := by
            by_contra hcon
            push_neg at hcon
            have hi1z : i1.val = 0 := by omega
            simp_all
          exact ⟨by omega, hHq, rhat1.val, hd0'', by omega, Or.inr hrge⟩
        · have hlt : q.val * v2 < 2^128 := by
            have h1 : q.val * v2 ≤ (2^64 + 1) * (2^64 - 1) :=
              Nat.mul_le_mul (by omega) (by omega)
            have h2 : (2^64 + 1) * (2^64 - 1) < 2^128 := by norm_num
            omega
          have hle : v2 ≤ c2.val := by
            rw [hc2, Nat.mod_eq_of_lt hlt]
            exact Nat.le_mul_of_pos_left v2 (by omega)
          omega
        · have hqhat1 : qhat1.val = q.val - 1 := by simp [qhat1_post]
          have hrhat1 : rhat1.val = r.val + vtop := by
            rw [rhat1_post, hd1]
          have hd0'' : d0 = vtop * qhat1.val + rhat1.val := by
            have hmul : vtop * q.val = vtop * qhat1.val + vtop := by
              have hqq : q.val = qhat1.val + 1 := by omega
              rw [hqq]; ring
            omega
          have hHq : H < (qhat1.val + 1) * V := by
            have hqq : qhat1.val + 1 = q.val := by omega
            rw [hqq]; exact hHq0
          have hrlt : rhat1.val < 2^64 := by
            by_contra hcon
            push_neg at hcon
            have hi1ne : i1.val ≠ 0 := by omega
            simp_all
          have hcmp11 : cmp11.val = rhat1.val * 2^64 + u := by
            have h1 : i2.val = rhat1.val % 2^64 := i2_post
            have h2 : i3.val = c1.val % 2^64 := i3_post
            rw [cmp11_post, h1, h2, hc1]
            have e1 : rhat1.val % 2^64 = rhat1.val := Nat.mod_eq_of_lt hrlt
            have e2 : (r.val * 2^64 + u) % 2^64 = u := by
              rw [add_comm, mul_comm r.val (2^64), Nat.add_mul_mod_self_left]
              exact Nat.mod_eq_of_lt hu
            rw [e1, e2]
          have hcmp21 : cmp21.val = (qhat1.val * v2) % 2^128 := by
            have h1 : cmp21.val = c2.val - v2 := by
              rw [cmp21_post, hd12]
            rw [h1, hc2]
            have hmul : q.val * v2 = qhat1.val * v2 + v2 := by
              have hqq : q.val = qhat1.val + 1 := by omega
              rw [hqq]; ring
            have hlt : q.val * v2 < 2^128 := by
              have hb : q.val * v2 ≤ (2^64 + 1) * (2^64 - 1) :=
                Nat.mul_le_mul (by omega) (by omega)
              have h2 : (2^64 + 1) * (2^64 - 1) < 2^128 := by norm_num
              omega
            have hle : qhat1.val * v2 ≤ q.val * v2 :=
              Nat.mul_le_mul_right v2 (by omega)
            omega
          refine ⟨hd0'', by omega, hcmp11, hcmp21, by omega, hHq, by omega⟩
      · have hgt : ¬ (c2 > c1) := by scalar_tac
        rw [if_neg hgt]
        simp only [WP.spec_ok]
        refine ⟨by omega, hH', r.val, hd0', by omega, Or.inl ⟨hqB', ?_⟩⟩
        have hmod : (q.val * v2) % 2^128 = q.val * v2 := by
          apply Nat.mod_eq_of_lt
          have h1 : q.val * v2 ≤ (2^64 - 1) * (2^64 - 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          have h2 : (2^64 - 1) * (2^64 - 1) < 2^128 := by norm_num
          omega
        omega
  · show d0 = vtop * qhat.val + rhat.val ∧ rhat.val < 2^64 ∧
      cmp1.val = rhat.val * 2^64 + u ∧
      cmp2.val = (qhat.val * v2) % 2^128 ∧
      qhat.val ≤ 2^64 + 1 ∧ H < (qhat.val + 1) * V
    exact ⟨hd0, by omega, hcmp1, hcmp2, hq, hH⟩


/-- Multiply-subtract loop of Knuth step. -/
theorem div_loop_loop1_spec (index : Usize) (j t : ℕ) (hj : index.val = j)
    (dividend divisor : U256) (qhat : U128) (hq : qhat.val < 2^64)
    (hjt : j + t ≤ 4)
    (iter : core.ops.range.Range Usize)
    (hstart : iter.start.val = 0) (hend : iter.end.val = t) :
    math.u256_math.div_loop_loop1 iter index dividend divisor qhat 0#u128
      ⦃ p => ∃ K : ℕ, K ≤ qhat.val ∧ K < 2^64 ∧
        val256 p.1 + qhat.val * (val256 divisor % 2^(64*t)) * 2^(64*j) =
          val256 dividend + K * 2^(64*(j+t)) ∧
        p.2.val = K ∧
        ∀ idx : ℕ, idx < 4 → idx < j ∨ j + t ≤ idx →
          word p.1 idx = word dividend idx ⦄ := by
  unfold math.u256_math.div_loop_loop1
  apply Aeneas.Std.loop.spec_decr_nat
    (measure := fun s : core.ops.range.Range Usize × U256 × U128 => t - s.1.start.val)
    (inv := fun s => s.1.end.val = t ∧ s.1.start.val ≤ t ∧
      ∃ K : ℕ, K ≤ qhat.val ∧ K < 2^64 ∧
        val256 s.2.1 + qhat.val * (val256 divisor % 2^(64*s.1.start.val)) * 2^(64*j) =
          val256 dividend + K * 2^(64*(j+s.1.start.val)) ∧
        s.2.2.val = K ∧
        ∀ idx : ℕ, idx < 4 → idx < j ∨ j + s.1.start.val ≤ idx →
          word s.2.1 idx = word dividend idx)
    (post := fun p : U256 × U128 => ∃ K : ℕ, K ≤ qhat.val ∧ K < 2^64 ∧
        val256 p.1 + qhat.val * (val256 divisor % 2^(64*t)) * 2^(64*j) =
          val256 dividend + K * 2^(64*(j+t)) ∧
        p.2.val = K ∧
        ∀ idx : ℕ, idx < 4 → idx < j ∨ j + t ≤ idx →
          word p.1 idx = word dividend idx)
    (body := fun s => math.u256_math.div_loop_loop1.body index divisor qhat s.1 s.2.1 s.2.2)
    (x := (iter, dividend, 0#u128))
  · intro s hinv
    obtain ⟨it, cur, k⟩ := s
    obtain ⟨hend', hi_le, K, hKq, hKB, heq, hk, hwords⟩ := hinv
    simp only [] at hend' hi_le heq hk hwords ⊢
    set i := it.start.val with hi_def
    unfold math.u256_math.div_loop_loop1.body
    apply Aeneas.Std.WP.spec_bind
      (core.iter.range.IteratorRange.next_Usize_spec it)
    intro ⟨o, iter1⟩ o_post
    obtain ⟨o_post, hend1⟩ := o_post
    by_cases hit : i < t
    · rw [if_pos (show it.start.val < it.end.val by omega)] at o_post
      obtain ⟨ho, hstart1⟩ := o_post
      subst ho
      have hiter_start : iter1.start.val = i + 1 := hstart1
      have hiter_end : iter1.end.val = t := by rw [hend1]; exact hend'
      set a := word cur (j + i) with ha_def
      set v := word divisor i with hv_def
      have haB : a < 2^64 := word_lt cur (j+i) (by omega)
      have hvB : v < 2^64 := word_lt divisor i (by omega)
      have hstep26_lo_u128_spec := @lo_u128_spec
      have hstep26_lo_spec := @lo_spec
      have hstep26_hi_spec := @hi_spec
      have hstep26_hi_lo_spec := @hi_lo_spec
      have hstep26_new_spec := @new_spec
      have hstep26_copy_spec := @copy_spec
      have hstep26_get_word_spec := @get_word_spec
      have hstep26_get_word_u128_spec := @get_word_u128_spec
      have hstep26_update_word_spec := @update_word_spec
      have hstep26_rev_range_next_spec := @rev_range_next_spec
      have hstep26_num_words_spec := @num_words_spec
      step*
      · simp [math.u256_math.U64_RESOLUTION]
      have hstep27_lo_u128_spec := @lo_u128_spec
      have hstep27_lo_spec := @lo_spec
      have hstep27_hi_spec := @hi_spec
      have hstep27_hi_lo_spec := @hi_lo_spec
      have hstep27_new_spec := @new_spec
      have hstep27_copy_spec := @copy_spec
      have hstep27_get_word_spec := @get_word_spec
      have hstep27_get_word_u128_spec := @get_word_u128_spec
      have hstep27_update_word_spec := @update_word_spec
      have hstep27_rev_range_next_spec := @rev_range_next_spec
      have hstep27_num_words_spec := @num_words_spec
      step*
      · simp [math.u256_math.U64_RESOLUTION]
      have hi1v : i1.val = v := i1_post
      have hp : p.val = qhat.val * v := by rw [p_post, hi1v]
      have hi2 : i2.val = j + i := by
        have h := i2_post
        simp [hj] at h ⊢
        omega
      have hi3 : i3.val = a := by rw [i3_post, hi2]
      have hi4 : i4.val = (a + 2^128 - k.val) % 2^128 := by
        have hkB : k.val < 2^64 := by omega
        simp [i4_post, hi3, U128.size, U128.numBits]
        omega
      have hi5 : i5.val = p.val % 2^64 := i5_post
      have ht_val : t.val =
          ((a + 2^128 - k.val) % 2^128 + 2^128 - p.val % 2^64) % 2^128 := by
        have hi5B : i5.val < 2^64 := by omega
        simp [t_post, hi4, hi5, U128.size, U128.numBits]
        omega
      have hi6 : i6.val = t.val % 2^64 := i6_post
      have hup_val := dividend1_post
      have hup_words := dividend1_post1
      have hup_word := dividend1_post2
      rw [hi2] at hup_val hup_words hup_word
      have hi7 : i7.val = p.val / 2^64 := by
        simp [i7_post, math.u256_math.U64_RESOLUTION, Nat.shiftRight_eq_div_pow]
      have hi8 : i8.val = i7.val % 2^64 := by simp [i8_post]
      have hi9 : i9.val = t.val / 2^64 := by
        simp [i9_post, math.u256_math.U64_RESOLUTION, Nat.shiftRight_eq_div_pow]
      have hi10 : i10.val = i9.val % 2^64 := by simp [i10_post]
      have hi11 : i11.val = (i8.val + 2^64 - i10.val) % 2^64 := by
        have hi8B : i8.val < 2^64 := by omega
        have hi10B : i10.val < 2^64 := by omega
        simp [i11_post, U64.size, U64.numBits]
        omega
      have hk1 : k1.val = i11.val := by simp [k1_post]
      have hpp_bound : p.val + qhat.val ≤ qhat.val * 2^64 := by
        rw [hp]
        have h1 : qhat.val * (v + 1) ≤ qhat.val * 2^64 :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : qhat.val * (v + 1) = qhat.val * v + qhat.val := by ring
        omega
      have hex : ∃ K' : ℕ, K' ≤ qhat.val ∧
          K + i6.val + p.val = a + K' * 2^64 ∧ k1.val = K' := by
        have hpB : p.val < 2^128 := by
          rw [hp]
          have h1 : qhat.val * v ≤ 2^64 * (2^64 - 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          have h2 : 2^64 * (2^64 - 1) < 2^128 := by norm_num
          omega
        have hk_cases : k.val = K ∨ (K = 2^64 ∧ k.val = 0) := by omega
        have hp_decomp : p.val = (p.val / 2^64) * 2^64 + p.val % 2^64 := by
          have h := Nat.div_add_mod p.val (2^64)
          omega
        have ht_decomp : t.val = (t.val / 2^64) * 2^64 + t.val % 2^64 := by
          have h := Nat.div_add_mod t.val (2^64)
          omega
        have ht_cases : t.val = i6.val ∨
            t.val = i6.val + (2^64 - 1) * 2^64 ∨
            t.val = i6.val + (2^64 - 2) * 2^64 := by omega
        have hp_hi : p.val / 2^64 < 2^64 := by omega
        refine ⟨k1.val, by omega, by omega, rfl⟩
      obtain ⟨K', hK'q, hK'eq, hk1'⟩ := hex
      refine ⟨hiter_end, by omega, ⟨K', hK'q, by omega, ?_, hk1', ?_⟩, by omega⟩
      · have hV : val256 divisor % 2^(64*(i+1)) =
            val256 divisor % 2^(64*i) + v * 2^(64*i) := by
          rw [word_decomp]
          have hv_eq : v = (val256 divisor / 2^(64*i)) % 2^64 := by
            rw [hv_def, word_eq_div_mod divisor i (by omega)]
          rw [hv_eq]
        have hterm : qhat.val * (val256 divisor % 2^(64*(i+1))) * 2^(64*j) =
            qhat.val * (val256 divisor % 2^(64*i)) * 2^(64*j) +
            p.val * 2^(64*(j+i)) := by
          rw [hV, hp, pow64_add j i]
          ring
        have hKscaled : a * 2^(64*(j+i)) + K' * 2^(64*(j+(i+1))) =
            (K + i6.val + p.val) * 2^(64*(j+i)) := by
          have hpow : 2^(64*(j+(i+1))) = 2^(64*(j+i)) * 2^64 := by
            have hji : j + (i + 1) = (j + i) + 1 := by ring
            rw [hji, pow64_succ]
          rw [hpow]
          have hfactor : a * 2^(64*(j+i)) + K' * (2^(64*(j+i)) * 2^64) =
              (a + K' * 2^64) * 2^(64*(j+i)) := by ring
          rw [hfactor, ← hK'eq]
        rw [hiter_start]
        rw [← ha_def] at hup_val
        have hexpand : (K + i6.val + p.val) * 2^(64*(j+i)) =
            K * 2^(64*(j+i)) + i6.val * 2^(64*(j+i)) +
            p.val * 2^(64*(j+i)) := by ring
        omega
      · intro idx hidx hidx2
        by_cases hidx_eq : idx = j + i
        · subst hidx_eq
          omega
        · rw [hup_words idx hidx (by omega)]
          exact hwords idx hidx (by omega)
    · rw [if_neg (show ¬ it.start.val < it.end.val by omega)] at o_post
      obtain ⟨ho, hstart1⟩ := o_post
      subst ho
      change (ok (ControlFlow.done (cur, k))) ⦃ _ ⦄
      simp only [WP.spec_ok]
      have hit_eq : i = t := by omega
      refine ⟨K, hKq, hKB, ?_, hk, ?_⟩
      · rw [← hit_eq]
        exact heq
      · intro idx hidx hidx2
        exact hwords idx hidx (by omega)
  · show iter.end.val = t ∧ iter.start.val ≤ t ∧
      ∃ K : ℕ, K ≤ qhat.val ∧ K < 2^64 ∧
        val256 dividend + qhat.val * (val256 divisor % 2^(64*iter.start.val)) *
            2^(64*j) =
          val256 dividend + K * 2^(64*(j+iter.start.val)) ∧
        (0#u128).val = K ∧
        ∀ idx : ℕ, idx < 4 → idx < j ∨ j + iter.start.val ≤ idx →
          word dividend idx = word dividend idx
    refine ⟨hend, by omega, ⟨0, by omega, by norm_num, ?_, rfl, fun idx _ _ => rfl⟩⟩
    rw [hstart]
    simp only [Nat.mul_zero, pow_zero, Nat.mod_one, mul_zero, add_zero, zero_mul]

/-- Add-back loop of Knuth step. -/
theorem div_loop_loop2_spec (index : Usize) (j t : ℕ) (hj : index.val = j)
    (dividend divisor : U256) (t0 : U128)
    (hjt : j + t ≤ 4)
    (iter : core.ops.range.Range Usize)
    (hstart : iter.start.val = 0) (hend : iter.end.val = t) :
    math.u256_math.div_loop_loop2 iter index dividend divisor 0#u128 t0
      ⦃ p => ∃ c : ℕ, c ≤ 1 ∧
        val256 p.1 + c * 2^(64*(j+t)) =
          val256 dividend + (val256 divisor % 2^(64*t)) * 2^(64*j) ∧
        p.2.val = c ∧
        ∀ idx : ℕ, idx < 4 → idx < j ∨ j + t ≤ idx →
          word p.1 idx = word dividend idx ⦄ := by
  unfold math.u256_math.div_loop_loop2
  apply Aeneas.Std.loop.spec_decr_nat
    (measure := fun s : core.ops.range.Range Usize × U256 × U128 × U128 =>
      t - s.1.start.val)
    (inv := fun s => s.1.end.val = t ∧ s.1.start.val ≤ t ∧
      ∃ c : ℕ, c ≤ 1 ∧
        val256 s.2.1 + c * 2^(64*(j+s.1.start.val)) =
          val256 dividend + (val256 divisor % 2^(64*s.1.start.val)) * 2^(64*j) ∧
        s.2.2.1.val = c ∧
        ∀ idx : ℕ, idx < 4 → idx < j ∨ j + s.1.start.val ≤ idx →
          word s.2.1 idx = word dividend idx)
    (post := fun p : U256 × U128 => ∃ c : ℕ, c ≤ 1 ∧
        val256 p.1 + c * 2^(64*(j+t)) =
          val256 dividend + (val256 divisor % 2^(64*t)) * 2^(64*j) ∧
        p.2.val = c ∧
        ∀ idx : ℕ, idx < 4 → idx < j ∨ j + t ≤ idx →
          word p.1 idx = word dividend idx)
    (body := fun s => math.u256_math.div_loop_loop2.body index divisor s.1 s.2.1 s.2.2.1 s.2.2.2)
    (x := (iter, dividend, 0#u128, t0))
  · intro s hinv
    obtain ⟨it, cur, k, tt⟩ := s
    obtain ⟨hend', hi_le, c, hc1, heq, hk, hwords⟩ := hinv
    simp only [] at hend' hi_le heq hk hwords ⊢
    set i := it.start.val with hi_def
    unfold math.u256_math.div_loop_loop2.body
    apply Aeneas.Std.WP.spec_bind
      (core.iter.range.IteratorRange.next_Usize_spec it)
    intro ⟨o, iter1⟩ o_post
    obtain ⟨o_post, hend1⟩ := o_post
    by_cases hit : i < t
    · rw [if_pos (show it.start.val < it.end.val by omega)] at o_post
      obtain ⟨ho, hstart1⟩ := o_post
      subst ho
      have hiter_start : iter1.start.val = i + 1 := hstart1
      have hiter_end : iter1.end.val = t := by rw [hend1]; exact hend'
      set a := word cur (j + i) with ha_def
      set v := word divisor i with hv_def
      have haB : a < 2^64 := word_lt cur (j+i) (by omega)
      have hvB : v < 2^64 := word_lt divisor i (by omega)
      have hstep28_lo_u128_spec := @lo_u128_spec
      have hstep28_lo_spec := @lo_spec
      have hstep28_hi_spec := @hi_spec
      have hstep28_hi_lo_spec := @hi_lo_spec
      have hstep28_new_spec := @new_spec
      have hstep28_copy_spec := @copy_spec
      have hstep28_get_word_spec := @get_word_spec
      have hstep28_get_word_u128_spec := @get_word_u128_spec
      have hstep28_update_word_spec := @update_word_spec
      have hstep28_rev_range_next_spec := @rev_range_next_spec
      have hstep28_num_words_spec := @num_words_spec
      step*
      · simp [math.u256_math.U64_RESOLUTION]
      have hi1v : i1.val = j + i := by
        have h := i1_post
        simp [hj] at h ⊢
        omega
      have hi2 : i2.val = a := by rw [i2_post, hi1v]
      have hi3 : i3.val = v := i3_post
      have hi4 : i4.val = (a + v) % 2^128 := by
        simp [i4_post, hi2, hi3, U128.size, U128.numBits]
      have ht1 : t1.val = a + v + c := by
        have h1 : t1.val = (i4.val + k.val) % 2^128 := by
          simp [t1_post, U128.size, U128.numBits]
        rw [h1, hi4, hk]
        have h2 : (a + v) % 2^128 = a + v := Nat.mod_eq_of_lt (by omega)
        rw [h2]
        exact Nat.mod_eq_of_lt (by omega)
      have hi5 : i5.val = t1.val % 2^64 := i5_post
      have hup_val := dividend1_post
      have hup_words := dividend1_post1
      have hup_word := dividend1_post2
      rw [hi1v] at hup_val hup_words hup_word
      have hk1 : k1.val = t1.val / 2^64 := by
        simp [k1_post, math.u256_math.U64_RESOLUTION, Nat.shiftRight_eq_div_pow]
      set c' := (a + v + c) / 2^64 with hc'_def
      have hc'1 : c' ≤ 1 := by
        rw [hc'_def]
        omega
      refine ⟨hiter_end, by omega, ⟨c', hc'1, ?_, by rw [hk1, ht1], ?_⟩, by omega⟩
      · have hV : val256 divisor % 2^(64*(i+1)) =
            val256 divisor % 2^(64*i) + v * 2^(64*i) := by
          rw [word_decomp]
          have hv_eq : v = (val256 divisor / 2^(64*i)) % 2^64 := by
            rw [hv_def, word_eq_div_mod divisor i (by omega)]
          rw [hv_eq]
        have hterm : (val256 divisor % 2^(64*(i+1))) * 2^(64*j) =
            (val256 divisor % 2^(64*i)) * 2^(64*j) + v * 2^(64*(j+i)) := by
          rw [hV, pow64_add j i]
          ring
        have hscaled : i5.val * 2^(64*(j+i)) + c' * 2^(64*(j+(i+1))) =
            (a + v + c) * 2^(64*(j+i)) := by
          have hpow : 2^(64*(j+(i+1))) = 2^(64*(j+i)) * 2^64 := by
            have hji : j + (i + 1) = (j + i) + 1 := by ring
            rw [hji, pow64_succ]
          rw [hpow, hi5, ht1, hc'_def]
          have hdm := Nat.mod_add_div (a + v + c) (2^64)
          have hmul := congrArg (· * 2^(64*(j+i))) hdm
          simp only [add_mul] at hmul
          have hassoc : ((a + v + c) / 2^64) * (2^(64*(j+i)) * 2^64) =
              (((a + v + c) / 2^64) * 2^64) * 2^(64*(j+i)) := by ring
          rw [hassoc]
          have hcomm : ((a + v + c) / 2^64) * 2^64 * 2^(64*(j+i)) =
              2^64 * ((a + v + c) / 2^64) * 2^(64*(j+i)) := by ring
          have hexpand : (a + v + c) * 2^(64*(j+i)) =
              a * 2^(64*(j+i)) + v * 2^(64*(j+i)) + c * 2^(64*(j+i)) := by ring
          omega
        rw [hiter_start]
        rw [← ha_def] at hup_val
        have hexpand : (a + v + c) * 2^(64*(j+i)) =
            a * 2^(64*(j+i)) + v * 2^(64*(j+i)) + c * 2^(64*(j+i)) := by ring
        omega
      · intro idx hidx hidx2
        by_cases hidx_eq : idx = j + i
        · subst hidx_eq
          omega
        · rw [hup_words idx hidx (by omega)]
          exact hwords idx hidx (by omega)
    · rw [if_neg (show ¬ it.start.val < it.end.val by omega)] at o_post
      obtain ⟨ho, hstart1⟩ := o_post
      subst ho
      change (ok (ControlFlow.done (cur, k))) ⦃ _ ⦄
      simp only [WP.spec_ok]
      have hit_eq : i = t := by omega
      refine ⟨c, hc1, ?_, hk, ?_⟩
      · rw [← hit_eq]
        exact heq
      · intro idx hidx hidx2
        exact hwords idx hidx (by omega)
  · show iter.end.val = t ∧ iter.start.val ≤ t ∧
      ∃ c : ℕ, c ≤ 1 ∧
        val256 dividend + c * 2^(64*(j+iter.start.val)) =
          val256 dividend + (val256 divisor % 2^(64*iter.start.val)) * 2^(64*j) ∧
        (0#u128).val = c ∧
        ∀ idx : ℕ, idx < 4 → idx < j ∨ j + iter.start.val ≤ idx →
          word dividend idx = word dividend idx
    refine ⟨hend, by omega, ⟨0, by norm_num, ?_, rfl, fun idx _ _ => rfl⟩⟩
    rw [hstart]
    simp only [Nat.mul_zero, pow_zero, Nat.mod_one, mul_zero, add_zero, zero_mul]

/-- Schoolbook division by a single word. -/

lemma schoolbook_key (A C Vv wjv kv qv k1v : ℕ)
    (hA : A = C * Vv + kv) (hdmv : kv * 2^64 + wjv = Vv * qv + k1v) :
    A * 2^64 + wjv = (C * 2^64 + qv) * Vv + k1v := by
  calc A * 2^64 + wjv = C * Vv * 2^64 + (kv * 2^64 + wjv) := by
        rw [hA]; ring
    _ = C * Vv * 2^64 + (Vv * qv + k1v) := by rw [hdmv]
    _ = (C * 2^64 + qv) * Vv + k1v := by ring

set_option maxRecDepth 8192 in
theorem div_loop0_spec (dividend divisor quotient : U256) (e : ℕ)
    (hV : 0 < word divisor 0) (hVlt : word divisor 0 < 2^64)
    (hN : val256 dividend < 2^(64*e)) (he : e ≤ 4)
    (hQval : val256 quotient = 0)
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
    (hstart : iter.iter.start.val = 0) (hend : iter.iter.end.val = e) :
    math.u256_math.U256Muldiv.div_loop0 iter divisor dividend quotient 0#u128
      ⦃ p => val256 dividend = val256 p.1 * word divisor 0 + p.2.val ∧
        p.2.val < word divisor 0 ⦄ := by
  unfold math.u256_math.U256Muldiv.div_loop0
  apply Aeneas.Std.loop.spec_decr_nat
    (measure := fun s : core.iter.adapters.rev.Rev (core.ops.range.Range Usize) ×
      U256 × U128 => s.1.iter.end.val)
    (inv := fun s => s.1.iter.start.val = 0 ∧ s.1.iter.end.val ≤ e ∧
      val256 dividend / 2^(64*s.1.iter.end.val) =
        (val256 s.2.1 / 2^(64*s.1.iter.end.val)) * word divisor 0 + s.2.2.val ∧
      s.2.2.val < word divisor 0 ∧
      val256 s.2.1 % 2^(64*s.1.iter.end.val) = 0)
    (post := fun p : U256 × U128 =>
      val256 dividend = val256 p.1 * word divisor 0 + p.2.val ∧
      p.2.val < word divisor 0)
    (body := fun s => math.u256_math.U256Muldiv.div_loop0.body divisor dividend s.1 s.2.1 s.2.2)
    (x := (iter, quotient, 0#u128))
  · intro s hinv
    obtain ⟨it, quo, k⟩ := s
    obtain ⟨hstart', he_le, heq, hkV, hQmod⟩ := hinv
    simp only [] at hstart' he_le heq hkV hQmod ⊢
    set e' := it.iter.end.val with he'_def
    unfold math.u256_math.U256Muldiv.div_loop0.body
    apply Aeneas.Std.WP.spec_bind (rev_range_next_spec it)
    intro ⟨o, iter1⟩ o_post
    by_cases he'pos : 0 < e'
    · rw [if_pos (show it.iter.start.val < it.iter.end.val by omega)] at o_post
      obtain ⟨j, hoj, hjval, hiter⟩ := o_post
      subst hoj
      have hj : j.val = e' - 1 := hjval
      have hj4 : j.val < 4 := by omega
      have hstep29_lo_u128_spec := @lo_u128_spec
      have hstep29_lo_spec := @lo_spec
      have hstep29_hi_spec := @hi_spec
      have hstep29_hi_lo_spec := @hi_lo_spec
      have hstep29_new_spec := @new_spec
      have hstep29_copy_spec := @copy_spec
      have hstep29_get_word_spec := @get_word_spec
      have hstep29_get_word_u128_spec := @get_word_u128_spec
      have hstep29_update_word_spec := @update_word_spec
      have hstep29_rev_range_next_spec := @rev_range_next_spec
      have hstep29_num_words_spec := @num_words_spec
      step*
      · have hd2 : d2.val = word divisor 0 := d2_post
        have hq_val : q.val = d1.val / word divisor 0 := by
          simp [q_post, hd2]
        have hd1B : d1.val < 2^128 := by scalar_tac
        have hle : word divisor 0 * q.val ≤ d1.val := by
          rw [hq_val]
          exact Nat.mul_div_le _ _
        have hmax : U128.max = 2^128 - 1 := by simp [U128.max, U128.numBits]
        have hr_eq : d2.val * q.val = word divisor 0 * q.val := by rw [hd2]
        omega
      have hstep30_lo_u128_spec := @lo_u128_spec
      have hstep30_lo_spec := @lo_spec
      have hstep30_hi_spec := @hi_spec
      have hstep30_hi_lo_spec := @hi_lo_spec
      have hstep30_new_spec := @new_spec
      have hstep30_copy_spec := @copy_spec
      have hstep30_get_word_spec := @get_word_spec
      have hstep30_get_word_u128_spec := @get_word_u128_spec
      have hstep30_update_word_spec := @update_word_spec
      have hstep30_rev_range_next_spec := @rev_range_next_spec
      have hstep30_num_words_spec := @num_words_spec
      step*
      · have hd2 : d2.val = word divisor 0 := d2_post
        have hq_val : q.val = d1.val / word divisor 0 := by
          simp [q_post, hd2]
        have hle : word divisor 0 * q.val ≤ d1.val := by
          rw [hq_val]
          exact Nat.mul_div_le _ _
        have hi2 : i2.val = word divisor 0 * q.val := by
          simp [i2_post, hd2]
        omega
      set V := word divisor 0 with hV_def
      set wj := word dividend j.val with hwj_def
      have hwjB : wj < 2^64 := word_lt dividend j.val hj4
      have hi_val : i.val = k.val % 2^64 := i_post
      have hik : i.val = k.val := by
        rw [hi_val]
        exact Nat.mod_eq_of_lt (by omega)
      have hi1 : i1.val = wj := by rw [i1_post]
      have hd1 : d1.val = k.val * 2^64 + wj := by
        rw [d1_post, hik, hi1]
      have hd2 : d2.val = V := by rw [d2_post]
      have hq_val : q.val = d1.val / V := by
        simp [q_post, hd2]
      have hqB : q.val < 2^64 := by
        rw [hq_val, hd1]
        apply Nat.div_lt_of_lt_mul
        have h1 : k.val * 2^64 + wj < V * 2^64 := by
          have h2 : (k.val + 1) * 2^64 ≤ V * 2^64 :=
            Nat.mul_le_mul_right _ (by omega)
          have h3 : (k.val + 1) * 2^64 = k.val * 2^64 + 2^64 := by ring
          omega
        have h4 : V * 2^64 = 2^64 * V := by ring
        omega
      have hk1 : k1.val = d1.val - V * q.val := by
        have h1 : k1.val = d1.val - i2.val := by
          simp [k1_post]
        have h2 : i2.val = V * q.val := by
          simp [i2_post, hd2]
        omega
      have hk1V : k1.val < V := by
        rw [hk1, hq_val]
        have h := Nat.div_add_mod d1.val V
        have hmod : d1.val % V < V := Nat.mod_lt _ hV
        omega
      have hi3 : i3.val = q.val := by
        rw [i3_post]
        exact Nat.mod_eq_of_lt hqB
      have hup_val := quotient1_post
      have hup_words := quotient1_post1
      have hup_word := quotient1_post2
      -- word quo j = 0 from Q % 2^(64e') = 0
      have hword_qo : word quo j.val = 0 := by
        have h1 : word quo j.val = val256 quo / 2^(64*j.val) % 2^64 :=
          word_eq_div_mod quo j.val hj4
        have h2 : val256 quo / 2^(64*j.val) % 2^64 = 0 := by
          have h3 : val256 quo = (val256 quo / 2^(64*e')) * 2^(64*e') := by
            have h := Nat.div_add_mod (val256 quo) (2^(64*e'))
            have hcomm : (val256 quo / 2^(64*e')) * 2^(64*e') =
                2^(64*e') * (val256 quo / 2^(64*e')) := by ring
            omega
          have h4 : 2^(64*e') = 2^(64*j.val) * 2^64 := by
            have : e' = j.val + 1 := by omega
            rw [this, pow64_succ]
          rw [h3]
          nth_rewrite 2 [h4]
          have h5 : (val256 quo / 2^(64*e')) * (2^(64*j.val) * 2^64) =
              ((val256 quo / 2^(64*e')) * 2^64) * 2^(64*j.val) := by ring
          rw [h5, Nat.mul_div_cancel _ (by positivity : 0 < 2^(64*j.val))]
          rw [mul_comm]
          exact Nat.mul_mod_right _ _
        rw [h1, h2]
      have hstart1 : iter1.iter.start.val = 0 := by rw [hiter]; exact hstart'
      have hend1 : iter1.iter.end.val = j.val := by rw [hiter]
      refine ⟨hstart1, by omega, ?_, hk1V, ?_, by omega⟩
      · -- main equation at e'-1 = j
        have hiter_end : iter1.iter.end.val = j.val := by rw [hiter]
        rw [hiter_end]
        have hNdecomp : val256 dividend / 2^(64*j.val) =
            (val256 dividend / 2^(64*e')) * 2^64 + wj := by
          have h1 : val256 dividend / 2^(64*j.val) =
              2^64 * (val256 dividend / 2^(64*j.val) / 2^64) +
              (val256 dividend / 2^(64*j.val)) % 2^64 :=
            (Nat.div_add_mod _ _).symm
          have h2 : val256 dividend / 2^(64*j.val) / 2^64 =
              val256 dividend / 2^(64*e') := by
            rw [Nat.div_div_eq_div_mul]
            congr 2
            have : e' = j.val + 1 := by omega
            rw [this, pow64_succ]
          have h3 : (val256 dividend / 2^(64*j.val)) % 2^64 = wj := by
            rw [hwj_def, word_eq_div_mod dividend j.val hj4]
          have hcomm : 2^64 * (val256 dividend / 2^(64*e')) =
              (val256 dividend / 2^(64*e')) * 2^64 := by ring
          rw [h1, h2, h3, hcomm]
        have hQdecomp : val256 quotient1 / 2^(64*j.val) =
            (val256 quo / 2^(64*e')) * 2^64 + q.val := by
          have hval1 : val256 quotient1 = val256 quo + q.val * 2^(64*j.val) := by
            simp only [hword_qo, hi3, zero_mul, add_zero] at hup_val
            omega
          have hQo : val256 quo = (val256 quo / 2^(64*e')) * 2^(64*e') := by
            have h := Nat.div_add_mod (val256 quo) (2^(64*e'))
            have hcomm : (val256 quo / 2^(64*e')) * 2^(64*e') =
                2^(64*e') * (val256 quo / 2^(64*e')) := by ring
            omega
          have h4 : 2^(64*e') = 2^(64*j.val) * 2^64 := by
            have : e' = j.val + 1 := by omega
            rw [this, pow64_succ]
          conv_lhs => rw [hval1, hQo]
          nth_rewrite 2 [h4]
          have h5 : (val256 quo / 2^(64*e')) * (2^(64*j.val) * 2^64) +
              q.val * 2^(64*j.val) =
              ((val256 quo / 2^(64*e')) * 2^64 + q.val) * 2^(64*j.val) := by ring
          rw [h5, Nat.mul_div_cancel _ (by positivity : 0 < 2^(64*j.val))]
        rw [hNdecomp, hQdecomp]
        have hdm : d1.val = V * q.val + k1.val := by
          have hle : V * q.val ≤ d1.val := by
            rw [hq_val]
            exact Nat.mul_div_le _ _
          omega
        rw [hd1] at hdm
        clear_value V wj e'
        have hexp : ((val256 dividend / 2^(64*e'))) * 2^64 + wj =
            ((val256 quo / 2^(64*e')) * 2^64 + q.val) * V + k1.val :=
          schoolbook_key (val256 dividend / 2^(64*e'))
            (val256 quo / 2^(64*e')) V wj k.val q.val k1.val heq hdm
        exact hexp
      · have hiter_end : iter1.iter.end.val = j.val := by rw [hiter]
        rw [hiter_end]
        have hval1 : val256 quotient1 = val256 quo + q.val * 2^(64*j.val) := by
          simp only [hword_qo, hi3, zero_mul, add_zero] at hup_val
          omega
        rw [hval1]
        have hQo : val256 quo % 2^(64*j.val) = 0 := by
          apply Nat.mod_eq_zero_of_dvd
          have h1 : 2^(64*j.val) ∣ 2^(64*e') := by
            apply pow_dvd_pow
            omega
          have h2 : 2^(64*e') ∣ val256 quo := Nat.dvd_of_mod_eq_zero hQmod
          exact dvd_trans h1 h2
        rw [add_comm, mul_comm q.val (2^(64*j.val)),
          add_comm (2^(64*j.val) * q.val) (val256 quo),
          Nat.add_mul_mod_self_left]
        exact hQo
    · rw [if_neg (show ¬ it.iter.start.val < it.iter.end.val by omega)] at o_post
      obtain ⟨ho, hiter⟩ := o_post
      subst ho
      change (ok (ControlFlow.done (quo, k))) ⦃ _ ⦄
      simp only [WP.spec_ok]
      have he'0 : e' = 0 := by omega
      refine ⟨?_, hkV⟩
      rw [he'0] at heq
      have hpow : (2:ℕ)^(64*0) = 1 := by norm_num
      rw [hpow, Nat.div_one, Nat.div_one] at heq
      exact heq
  · show iter.iter.start.val = 0 ∧ iter.iter.end.val ≤ e ∧
      val256 dividend / 2^(64*iter.iter.end.val) =
        (val256 quotient / 2^(64*iter.iter.end.val)) * word divisor 0 +
          (0#u128).val ∧
      (0#u128).val < word divisor 0 ∧
      val256 quotient % 2^(64*iter.iter.end.val) = 0
    refine ⟨hstart, by omega, ?_, by simpa using hV, ?_⟩
    · rw [hend, hQval]
      have hdiv : val256 dividend / 2^(64*e) = 0 :=
        Nat.div_eq_of_lt hN
      simp [hdiv]
    · rw [hend, hQval]
      simp


lemma spec_bind_ok {α β : Type} {m : Result α} {p : α → Prop}
    {f : α → Result β} {r : β} (hm : m ⦃ p ⦄) (h : (m >>= f) = ok r) :
    ∃ a, p a ∧ f a = ok r := by
  obtain ⟨a, ha, hpa⟩ := spec_exists_eq hm
  rw [ha] at h
  simp only [Bind.bind, bind_ok] at h
  exact ⟨a, hpa, h⟩

lemma usize_max_ge {a b : Usize} (ha : a.val ≤ 4) (hb : b.val ≤ 4) :
    a.val + b.val ≤ Usize.max := by
  cases System.Platform.numBits_eq with
  | inl hnb => simp [Usize.max, Usize.numBits, hnb]; omega
  | inr hnb => simp [Usize.max, Usize.numBits, hnb]; omega

theorem usize_add_spec' {a b : Usize} (h : a.val + b.val ≤ 4) :
    (a + b) ⦃ c => c.val = a.val + b.val ⦄ :=
  Usize.add_spec (usize_max_ge (by omega) (by omega))

theorem usize_sub_spec' {a b : Usize} (h : b.val ≤ a.val) :
    (a - b) ⦃ c => c.val = a.val - b.val ⦄ := by
  obtain ⟨z, hz, hpost⟩ := spec_exists_eq (Usize.sub_spec h)
  rw [hz]
  simp only [WP.spec_ok]
  exact hpost.1

theorem u128_div_spec' {a b : U128} (h : b.val ≠ 0) :
    (a / b) ⦃ c => c.val = a.val / b.val ⦄ :=
  U128.div_spec a h

theorem u128_mul_spec' {a b : U128} (h : a.val * b.val < 2^128) :
    (a * b) ⦃ c => c.val = a.val * b.val ⦄ :=
  U128.mul_spec (by
    have hmax : U128.max = 2^128 - 1 := by simp [U128.max, U128.numBits]
    omega)

theorem u128_sub_spec' {a b : U128} (h : b.val ≤ a.val) :
    (a - b) ⦃ c => c.val = a.val - b.val ⦄ := by
  obtain ⟨z, hz, hpost⟩ := spec_exists_eq (U128.sub_spec h)
  rw [hz]
  simp only [WP.spec_ok]
  exact hpost.1

lemma word_eq_ext_div_mod (w : U256) (carry : U64) (idx : ℕ) (hidx : idx < 4) :
    word w idx = ((carry.val * 2^256 + val256 w) / 2^(64*idx)) % 2^64 := by
  have h0 : word w 0 < 2^64 := word_lt w 0 (by norm_num)
  have h1 : word w 1 < 2^64 := word_lt w 1 (by norm_num)
  have h2 : word w 2 < 2^64 := word_lt w 2 (by norm_num)
  have h3 : word w 3 < 2^64 := word_lt w 3 (by norm_num)
  rw [val256_eq]
  interval_cases idx <;> omega

lemma div_div_pow64 (E j t : ℕ) :
    (E / 2^(64*j)) / 2^(64*t) = E / 2^(64*(j+t)) := by
  rw [Nat.div_div_eq_div_mul, pow64_add]

lemma carry_eq_zero_of_lt {carry : U64} {w : U256}
    (h : carry.val * 2^256 + val256 w < 2^256) : carry.val = 0 := by
  by_contra hcon
  have h1 : 1 ≤ carry.val := by omega
  have h2 : 2^256 ≤ carry.val * 2^256 :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

lemma val_lt_of_words_zero {w : U256} {m : ℕ} (hm : m ≤ 3)
    (hz : ∀ idx : ℕ, m < idx → idx < 4 → word w idx = 0) :
    val256 w < 2^(64*(m+1)) := by
  have h0 : word w 0 < 2^64 := word_lt w 0 (by norm_num)
  have h1 : word w 1 < 2^64 := word_lt w 1 (by norm_num)
  have h2 : word w 2 < 2^64 := word_lt w 2 (by norm_num)
  have h3 : word w 3 < 2^64 := word_lt w 3 (by norm_num)
  have hz1 :  m < 1 → word w 1 = 0 := fun h => hz 1 h (by norm_num)
  have hz2 :  m < 2 → word w 2 = 0 := fun h => hz 2 h (by norm_num)
  have hz3 :  m < 3 → word w 3 = 0 := fun h => hz 3 h (by norm_num)
  rw [val256_eq]
  interval_cases m <;> omega

lemma word_zero_of_val_lt {w : U256} {m idx : ℕ}
    (hval : val256 w < 2^(64*m)) (hm : m ≤ idx) (hidx : idx < 4) :
    word w idx = 0 := by
  rw [word_eq_div_mod w idx hidx]
  have hle : 2^(64*m) ≤ 2^(64*idx) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have : val256 w / 2^(64*idx) = 0 := Nat.div_eq_of_lt (by omega)
  simp [this]

/-- Knuth test: if `q * v2 > r * B + u` then `q` overshoots. -/
lemma knuth_test {V H d0 vtop v2 u t q r : ℕ} (ht : 2 ≤ t)
    (hV : V = vtop * 2^(64*(t-1)) + v2 * 2^(64*(t-2)) + V % 2^(64*(t-2)))
    (hH : H = d0 * 2^(64*(t-1)) + u * 2^(64*(t-2)) + H % 2^(64*(t-2)))
    (hd0 : d0 = vtop * q + r) (htest : q * v2 > r * 2^64 + u) :
    H < q * V := by
  set P := 2^(64*(t-2)) with hP_def
  set Vlow := V % P with hVlow_def
  set Hlow := H % P with hHlow_def
  have hP : 0 < P := by positivity
  have hB1 : 2^(64*(t-1)) = P * 2^64 := by
    have ht1 : t - 1 = (t - 2) + 1 := by omega
    rw [ht1, pow64_succ]
  have hqV : q * V = q * vtop * (P * 2^64) + q * v2 * P + q * Vlow := by
    conv_lhs => rw [hV, hB1]
    ring
  have hHexp : H = q * vtop * (P * 2^64) + r * 2^64 * P + u * P + Hlow := by
    conv_lhs => rw [hH, hd0, hB1]
    ring
  have hmul : (r * 2^64 + u + 1) * P ≤ (q * v2) * P :=
    Nat.mul_le_mul_right P (by omega)
  have hmul2 : (r * 2^64 + u + 1) * P = r * 2^64 * P + u * P + P := by ring
  have hlow : Hlow < P := Nat.mod_lt _ hP
  omega

/-- After correction, `q * V ≤ H + V`. -/
lemma knuth_qV_le {V H d0 vtop v2 u t q r : ℕ} (ht : 2 ≤ t)
    (hV : V = vtop * 2^(64*(t-1)) + v2 * 2^(64*(t-2)) + V % 2^(64*(t-2)))
    (hH : H = d0 * 2^(64*(t-1)) + u * 2^(64*(t-2)) + H % 2^(64*(t-2)))
    (hd0 : d0 = vtop * q + r) (hcmp : q * v2 ≤ r * 2^64 + u)
    (hq : q ≤ 2^64) (hVge : 2^(64*(t-1)) ≤ V) :
    q * V ≤ H + V := by
  set P := 2^(64*(t-2)) with hP_def
  set Vlow := V % P with hVlow_def
  set Hlow := H % P with hHlow_def
  have hP : 0 < P := by positivity
  have hB1 : 2^(64*(t-1)) = P * 2^64 := by
    have ht1 : t - 1 = (t - 2) + 1 := by omega
    rw [ht1, pow64_succ]
  have hqV : q * V = q * vtop * (P * 2^64) + q * v2 * P + q * Vlow := by
    conv_lhs => rw [hV, hB1]
    ring
  have hHexp : H = q * vtop * (P * 2^64) + r * 2^64 * P + u * P + Hlow := by
    conv_lhs => rw [hH, hd0, hB1]
    ring
  have hmul : (q * v2) * P ≤ (r * 2^64 + u) * P :=
    Nat.mul_le_mul_right P hcmp
  have hmul2 : (r * 2^64 + u) * P = r * 2^64 * P + u * P := by ring
  have hqvlow : q * Vlow < V := by
    calc q * Vlow ≤ 2^64 * Vlow := Nat.mul_le_mul_right _ hq
      _ < 2^64 * P :=
          (Nat.mul_lt_mul_left (show 0 < 2^64 by norm_num)).mpr
            (Nat.mod_lt _ hP)
      _ = 2^(64*(t-1)) := by rw [hB1]; ring
      _ ≤ V := hVge
  omega

lemma ok_bind_eq {α β : Type} {a : α} {f : α → Result β} {r : β}
    (h : (ok a >>= f) = ok r) : f a = ok r := by
  simp only [Bind.bind, bind_ok] at h
  exact h

lemma lift_bind_eq {α β : Type} {a : α} {f : α → Result β} {r : β}
    (h : (lift a >>= f) = ok r) : f a = ok r := by
  simp only [lift, Bind.bind, bind_ok] at h
  exact h

lemma get_word_u128_fail (w : U256) (idx : Usize) (hidx : idx.val = 4) :
    math.u256_math.U256Muldiv.get_word_u128 w idx = fail .arrayOutOfBounds := by
  obtain ⟨a,b,c,d,hw⟩ := words4 w
  unfold math.u256_math.U256Muldiv.get_word_u128 Array.index_usize
  simp [hw, hidx]



lemma keyA {xP v1 qcVBj E carryP valdiv KP headP : ℕ}
    (hs : xP + KP = headP) (hm : v1 + qcVBj = valdiv + KP)
    (hE : E = carryP + valdiv) (hh : headP = carryP) :
    xP + v1 + qcVBj = E + 0 := by omega

lemma keyB {xP v1 qcVBj E carryP valdiv KP headP BP : ℕ}
    (hs : xP + KP = headP + BP) (hm : v1 + qcVBj = valdiv + KP)
    (hE : E = carryP + valdiv) (hh : headP = carryP) :
    xP + v1 + qcVBj = E + BP := by omega

lemma keyC {carryP val3 qcVBj E valdiv KP headP i9P v1 : ℕ}
    (hs : i9P + KP = headP) (hu : val3 + headP = v1 + i9P)
    (hm : v1 + qcVBj = valdiv + KP) (hE : E = carryP + valdiv) :
    carryP + val3 + qcVBj = E + 0 := by omega

lemma keyD {carryP val3 qcVBj E valdiv KP headP i9P v1 BP : ℕ}
    (hs : i9P + KP = headP + BP) (hu : val3 + headP = v1 + i9P)
    (hm : v1 + qcVBj = valdiv + KP) (hE : E = carryP + valdiv) :
    carryP + val3 + qcVBj = E + BP := by omega

lemma keyBound {xP v1 P BP : ℕ} (hs : xP + P ≤ BP) (hv : v1 < P) :
    xP + v1 < BP := by omega

lemma keyCarry {E P Q carryP val : ℕ} (hE : E < Q) (hle : Q ≤ P)
    (hdef : E = carryP + val) : carryP + val < P := by omega

lemma keyFinalBound {E2 qc V Bj E H low : ℕ}
    (hE2 : E2 + qc * V * Bj = E + 0) (hE : E = H * Bj + low)
    (hlow : low < Bj) (hBj : 0 < Bj) (hH : H < (qc + 1) * V) :
    E2 < V * Bj := by
  have hHscaled : H * Bj < (qc + 1) * V * Bj :=
    (Nat.mul_lt_mul_right hBj).mpr hH
  have hfact : (qc + 1) * V * Bj = qc * V * Bj + V * Bj := by ring
  have hlt : E2 < V * Bj + low := by omega
  have hmod : E2 % Bj = low := by
    have h1 : (E2 + qc * V * Bj) % Bj = low := by
      rw [hE2, hE]
      simp [Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hlow]
    have h2 : (E2 + qc * V * Bj) % Bj = E2 % Bj := by
      simp [Nat.add_mod, Nat.mul_mod_right]
    omega
  by_contra hcon
  push Not at hcon
  have hge : V * Bj + low ≤ E2 := by
    have hdecomp : E2 = Bj * (E2 / Bj) + low := by
      have h := Nat.div_add_mod E2 Bj
      omega
    have hVle : V ≤ E2 / Bj := by
      by_contra hcon2
      push Not at hcon2
      have hmul : (E2 / Bj + 1) * Bj ≤ V * Bj :=
        Nat.mul_le_mul_right _ hcon2
      have hfact2 : (E2 / Bj + 1) * Bj = Bj * (E2 / Bj) + Bj := by ring
      omega
    have hmul : V * Bj ≤ Bj * (E2 / Bj) := by
      have h := Nat.mul_le_mul_right Bj hVle
      have hcomm : Bj * (E2 / Bj) = (E2 / Bj) * Bj := by ring
      omega
    omega
  omega


lemma keyAddback {E E2 E' qc V Bj Pjt B w c val2 val3 val5 carryP i13 : ℕ}
    (hE2 : E2 + qc * V * Bj = E + B * Pjt)
    (hadd : val3 + c * Pjt = val2 + V * Bj)
    (hupd : val5 + w * Pjt = val3 + i13 * Pjt)
    (hE2def : E2 = carryP + val2) (hE'def : E' = carryP + val5)
    (hi13 : i13 = (w + c) % B) (hw : w < B) (hc : c ≤ 1)
    (hE'lt : E' < B * Pjt) (hEge : (qc - 1) * V * Bj ≤ E)
    (hq : 1 ≤ qc) :
    E = E' + (qc - 1) * V * Bj := by
  have hqc : qc * V * Bj = (qc - 1) * V * Bj + V * Bj := by
    cases qc with
    | zero => omega
    | succ n => simp [Nat.succ_mul]; ring
  have hscaled : i13 * Pjt = w * Pjt + c * Pjt ∨
      i13 * Pjt + B * Pjt = w * Pjt + c * Pjt := by
    by_cases hcase : w + c < B
    · left
      rw [hi13, Nat.mod_eq_of_lt hcase]
      ring
    · right
      have hmod : (w + c) % B = w + c - B := by
        rw [Nat.mod_eq_sub_mod (by omega)]
        apply Nat.mod_eq_of_lt
        omega
      rw [hi13, hmod]
      have h1 : (w + c - B) * Pjt + B * Pjt = (w + c) * Pjt := by
        rw [← add_mul]
        congr 1
        omega
      rw [h1]
      ring
  rcases hscaled with hscaled | hscaled
  · omega
  · omega

lemma keyEltqc {E2 qcVBj E BP : ℕ} (hE2 : E2 + qcVBj = E + BP)
    (hE2lt : E2 < BP) : E < qcVBj := by omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem div_loop_ok (index numd : Usize) (j t : ℕ)
    (hj : index.val = j) (ht : numd.val = t)
    (ht2 : 2 ≤ t) (ht4 : t ≤ 4) (hjt : j + t ≤ 4)
    (dividend divisor quotient : U256) (carry : U64)
    (hVlo : 2^(64*t) / 2 ≤ val256 divisor)
    (hVhi : val256 divisor < 2^(64*t))
    (hE : carry.val * 2^256 + val256 dividend <
      val256 divisor * 2^(64*(j+1)))
    (hqword : word quotient j = 0)
    (quotient' dividend' : U256) (carry' : U64)
    (h : math.u256_math.div_loop index numd dividend carry divisor quotient =
      ok ((quotient', dividend'), carry')) :
    ∃ qf : ℕ, qf < 2^64 ∧
      carry.val * 2^256 + val256 dividend =
        (carry'.val * 2^256 + val256 dividend') +
          qf * val256 divisor * 2^(64*j) ∧
      carry'.val * 2^256 + val256 dividend' <
        val256 divisor * 2^(64*j) ∧
      val256 quotient' = val256 quotient + qf * 2^(64*j) := by
  set V := val256 divisor with hV_def
  set E := carry.val * 2^256 + val256 dividend with hE_def
  set H := E / 2^(64*j) with hH_def
  set vtop := word divisor (t-1) with hvtop_def
  set v2 := word divisor (t-2) with hv2_def
  set head := if j + t = 4 then carry.val else word dividend (j+t) with hhead_def
  set d0v := head * 2^64 + word dividend (j+t-1) with hd0v_def
  set u := word dividend (j+t-2) with hu_def
  have hheadB : head < 2^64 := by
    rw [hhead_def]
    split
    · scalar_tac
    · exact word_lt dividend (j+t) (by omega)
  have hvtopB : vtop < 2^64 := word_lt divisor (t-1) (by omega)
  have hv2B : v2 < 2^64 := word_lt divisor (t-2) (by omega)
  have huB : u < 2^64 := word_lt dividend (j+t-2) (by omega)
  have hVpos : 0 < V := by
    have : 0 < 2^(64*t) / 2 := by
      apply Nat.div_pos _ (by norm_num)
      have h1 : (2:ℕ)^(64*t) ≥ 2^128 := by
        apply Nat.pow_le_pow_right (by norm_num)
        omega
      omega
    omega
  unfold math.u256_math.div_loop at h
  obtain ⟨i, hi, h⟩ := spec_bind_ok
    (usize_add_spec' (a := index) (b := numd) (by omega)) h
  rw [hj, ht] at hi
  obtain ⟨div_hi, hdiv_hi, h⟩ : ∃ div_hi : U64, div_hi.val = head ∧
      (do
        let i1 ← i - 1#usize
        let i2 ← math.u256_math.U256Muldiv.get_word dividend i1
        let d0 ← math.u256_math.hi_lo div_hi i2
        let i3 ← numd - 1#usize
        let d1 ← math.u256_math.U256Muldiv.get_word_u128 divisor i3
        let qhat ← d0 / d1
        let i4 ← d1 * qhat
        let rhat ← d0 - i4
        let i5 ← i - 2#usize
        let d0_2 ← math.u256_math.U256Muldiv.get_word dividend i5
        let i6 ← numd - 2#usize
        let d1_2 ← math.u256_math.U256Muldiv.get_word_u128 divisor i6
        let i7 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo rhat
        let cmp1 ← math.u256_math.hi_lo i7 d0_2
        let cmp2 ← lift (core.num.U128.wrapping_mul qhat d1_2)
        let qhat1 ← math.u256_math.div_loop_loop0 d1 qhat rhat d1_2 cmp1 cmp2
        let (dividend1, k) ←
          math.u256_math.div_loop_loop1
            ⟨0#usize, numd⟩ index dividend divisor
            qhat1 0#u128
        let d_head ←
          if i = math.u256_math.NUM_WORDS
          then ok (UScalar.cast .U128 carry)
          else
            do
            let i8 ← index + numd
            math.u256_math.U256Muldiv.get_word_u128 dividend1 i8
        let t_1 ← lift (core.num.U128.wrapping_sub d_head k)
        let (dividend2, dividend_carry_space1) ←
          if i = math.u256_math.NUM_WORDS
          then
            do
            let dividend_carry_space2 ←
              U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo t_1
            ok (dividend1, dividend_carry_space2)
          else
            do
            let i8 ← index + numd
            let i9 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo t_1
            let dividend3 ← math.u256_math.U256Muldiv.update_word dividend1 i8 i9
            ok (dividend3, carry)
        if k > d_head
        then
          let qhat2 ← qhat1 - 1#u128
          let (dividend3, k1) ←
            math.u256_math.div_loop_loop2
              ⟨0#usize, numd⟩ index dividend2
              divisor 0#u128 t_1
          let i8 ← index + numd
          let i9 ← math.u256_math.U256Muldiv.get_word_u128 dividend3 i8
          let i10 ← lift (core.num.U128.wrapping_add i9 k1)
          let new_carry ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo i10
          let (dividend4, dividend_carry_space2) ←
            if i = math.u256_math.NUM_WORDS
            then ok (dividend3, new_carry)
            else
              do
              let i11 ← math.u256_math.U256Muldiv.get_word_u128 dividend3 i8
              let i12 ← lift (core.num.U128.wrapping_add i11 k1)
              let i13 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo i12
              let dividend5 ←
                math.u256_math.U256Muldiv.update_word dividend3 i8 i13
              ok (dividend5, dividend_carry_space1)
          let i11 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo qhat2
          let quotient1 ← math.u256_math.U256Muldiv.update_word quotient index i11
          ok ((quotient1, dividend4), dividend_carry_space2)
        else
          let i8 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo qhat1
          let quotient1 ← math.u256_math.U256Muldiv.update_word quotient index i8
          ok ((quotient1, dividend2), dividend_carry_space1)) =
        ok ((quotient', dividend'), carry') := by
    by_cases hjt4 : j + t = 4
    · have hi_eq : i = math.u256_math.NUM_WORDS := by
        apply UScalar.eq_of_val_eq
        simp [hi, hjt4, math.u256_math.NUM_WORDS]
      rw [if_pos hi_eq] at h
      obtain ⟨div_hi, hdiv_hi, h⟩ := spec_bind_ok
        (show (ok carry) ⦃ z => z = carry ⦄ by simp only [WP.spec_ok]) h
      refine ⟨div_hi, ?_, h⟩
      rw [hdiv_hi, hhead_def, if_pos hjt4]
    · have hi_ne : ¬ i = math.u256_math.NUM_WORDS := by
        intro hcon
        have hival : i.val = 4 := by
          rw [hcon]; simp [math.u256_math.NUM_WORDS]
        omega
      rw [if_neg hi_ne] at h
      obtain ⟨div_hi, hdiv_hi, h⟩ := spec_bind_ok
        (get_word_spec dividend i (by omega)) h
      refine ⟨div_hi, ?_, h⟩
      rw [hdiv_hi, hi, hhead_def, if_neg hjt4]
  have hpow_t : 2^(64*t) = 2^(64*(t-1)) * 2^64 := by
    have ht1 : t = (t-1) + 1 := by omega
    conv_lhs => rw [ht1]
    rw [pow64_succ]
  have hpow_t1 : 2^(64*(t-1)) = 2^(64*(t-2)) * 2^64 := by
    have ht1 : t - 1 = (t - 2) + 1 := by omega
    conv_lhs => rw [ht1]
    rw [pow64_succ]
  have hVdecomp : V = vtop * 2^(64*(t-1)) + v2 * 2^(64*(t-2)) +
      V % 2^(64*(t-2)) := by
    have h1 := word_decomp V (t-1)
    have ht1 : (t-1) + 1 = t := by omega
    rw [ht1] at h1
    have hvtop_eq : vtop = (V / 2^(64*(t-1))) % 2^64 := by
      rw [hvtop_def, hV_def, word_eq_div_mod divisor (t-1) (by omega)]
    have h2 := word_decomp V (t-2)
    have ht2 : (t-2) + 1 = t - 1 := by omega
    rw [ht2] at h2
    have hv2_eq : v2 = (V / 2^(64*(t-2))) % 2^64 := by
      rw [hv2_def, hV_def, word_eq_div_mod divisor (t-2) (by omega)]
    have hVmod : V % 2^(64*t) = V := Nat.mod_eq_of_lt hVhi
    rw [← hvtop_eq] at h1
    rw [← hv2_eq] at h2
    clear * - h1 h2 hVmod
    omega
  have hVlow_lt : v2 * 2^(64*(t-2)) + V % 2^(64*(t-2)) < 2^(64*(t-1)) := by
    have h1 : v2 * 2^(64*(t-2)) ≤ (2^64 - 1) * 2^(64*(t-2)) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : V % 2^(64*(t-2)) < 2^(64*(t-2)) :=
      Nat.mod_lt _ (by positivity)
    have h3 : (2^64 - 1) * 2^(64*(t-2)) + 2^(64*(t-2)) =
        2^(64*(t-1)) := by
      rw [hpow_t1]; ring
    omega
  have hvtop_ge : 2^63 ≤ vtop := by
    by_contra hcon
    push Not at hcon
    have h1 : V < 2^63 * 2^(64*(t-1)) := by
      have hmul : vtop * 2^(64*(t-1)) ≤ (2^63 - 1) * 2^(64*(t-1)) :=
        Nat.mul_le_mul_right _ (by omega)
      have hfact : (2^63 - 1) * 2^(64*(t-1)) + 2^(64*(t-1)) =
          2^63 * 2^(64*(t-1)) := by
        have hpos : 0 < 2^(64*(t-1)) := by positivity
        omega
      omega
    have h2 : 2^63 * 2^(64*(t-1)) = 2^(64*t) / 2 := by
      rw [hpow_t]
      have hpos : 0 < 2^(64*(t-1)) := by positivity
      have hdiv : (2^(64*(t-1)) * 2^64) / 2 =
          2^(64*(t-1)) * 2^63 := by
        have hfact : 2^(64*(t-1)) * 2^64 =
            (2^(64*(t-1)) * 2^63) * 2 := by ring
        rw [hfact, Nat.mul_div_cancel _ (by norm_num)]
      rw [hdiv]
      ring
    rw [h2] at h1
    exact absurd h1 (not_lt.mpr hVlo)
  have hHlt : H < V * 2^64 := by
    have hEdecomp : E = H * 2^(64*j) + E % 2^(64*j) := by
      have h := Nat.div_add_mod E (2^(64*j))
      have hcomm : H * 2^(64*j) = 2^(64*j) * H := by ring
      rw [hcomm]
      exact h.symm
    have hlow : E % 2^(64*j) < 2^(64*j) := Nat.mod_lt _ (by positivity)
    have hpow_j : 2^(64*(j+1)) = 2^(64*j) * 2^64 := pow64_succ j
    by_contra hcon
    push Not at hcon
    have hmul : V * 2^64 * 2^(64*j) ≤ H * 2^(64*j) :=
      Nat.mul_le_mul_right _ hcon
    have hmul2 : V * 2^(64*(j+1)) = V * 2^64 * 2^(64*j) := by
      rw [hpow_j]; ring
    have hle : V * 2^(64*(j+1)) ≤ E := by
      rw [hmul2, hEdecomp]
      exact le_trans hmul (Nat.le_add_right _ _)
    clear * - hE hle
    omega
  have hhead_eq : head = H / 2^(64*t) := by
    have hdiv : H / 2^(64*t) = E / 2^(64*(j+t)) := by
      rw [hH_def, div_div_pow64]
    by_cases hjt4 : j + t = 4
    · rw [hhead_def, if_pos hjt4, hdiv]
      have hjt64 : 64 * (j + t) = 256 := by omega
      rw [hjt64, hE_def]
      have hval : val256 dividend < 2^256 := val256_lt dividend
      omega
    · rw [hhead_def, if_neg hjt4, hdiv]
      have hword : word dividend (j+t) =
          E / 2^(64*(j+t)) % 2^64 := by
        rw [hE_def]
        exact word_eq_ext_div_mod dividend carry (j+t) (by omega)
      rw [hword]
      apply Nat.mod_eq_of_lt
      have hElt : E < 2^(64*(j+t+1)) := by
        have h1 : V * 2^(64*(j+1)) < 2^(64*t) * 2^(64*(j+1)) :=
          (Nat.mul_lt_mul_right (show 0 < 2^(64*(j+1)) by positivity)).mpr hVhi
        have h2 : 2^(64*t) * 2^(64*(j+1)) = 2^(64*(j+t+1)) := by
          rw [← pow64_add]
          congr 2
          omega
        omega
      have hpow : 2^(64*(j+t+1)) = 2^(64*(j+t)) * 2^64 := by
        have hji : j + t + 1 = (j + t) + 1 := by ring
        rw [hji, pow64_succ]
      by_contra hcon
      push Not at hcon
      have hmul : 2^64 * 2^(64*(j+t)) ≤
          (E / 2^(64*(j+t))) * 2^(64*(j+t)) :=
        Nat.mul_le_mul_right _ hcon
      have hdecomp : E = (E / 2^(64*(j+t))) * 2^(64*(j+t)) +
          E % 2^(64*(j+t)) := by
        have h := Nat.div_add_mod E (2^(64*(j+t)))
        have hcomm : (E / 2^(64*(j+t))) * 2^(64*(j+t)) =
            2^(64*(j+t)) * (E / 2^(64*(j+t))) := by ring
        rw [hcomm]
        exact h.symm
      omega
  have hd0v_eq : d0v = H / 2^(64*(t-1)) := by
    have hword : word dividend (j+t-1) =
        (H / 2^(64*(t-1))) % 2^64 := by
      have h1 : word dividend (j+t-1) =
          E / 2^(64*(j+t-1)) % 2^64 := by
        rw [hE_def]
        exact word_eq_ext_div_mod dividend carry (j+t-1) (by omega)
      have h2 : H / 2^(64*(t-1)) = E / 2^(64*(j+t-1)) := by
        rw [hH_def, div_div_pow64]
        congr 2
        omega
      rw [h1, ← h2]
    rw [hd0v_def, hhead_eq, hword]
    have hdiv : H / 2^(64*(t-1)) / 2^64 = H / 2^(64*t) := by
      rw [Nat.div_div_eq_div_mul, ← hpow_t]
    have hdecomp : H / 2^(64*(t-1)) =
        2^64 * (H / 2^(64*(t-1)) / 2^64) +
          (H / 2^(64*(t-1))) % 2^64 :=
      (Nat.div_add_mod _ _).symm
    conv_rhs => rw [hdecomp, hdiv]
    exact congrArg (· + (H / 2^(64*(t-1))) % 2^64)
      (mul_comm (H / 2^(64*t)) (2^64))
  have hu_eq : u = (H / 2^(64*(t-2))) % 2^64 := by
    have h1 : u = E / 2^(64*(j+t-2)) % 2^64 := by
      rw [hu_def, hE_def]
      exact word_eq_ext_div_mod dividend carry (j+t-2) (by omega)
    have h2 : H / 2^(64*(t-2)) = E / 2^(64*(j+t-2)) := by
      rw [hH_def, div_div_pow64]
      congr 2
      omega
    rw [h1, ← h2]
  have hHdecomp : H = d0v * 2^(64*(t-1)) + u * 2^(64*(t-2)) +
      H % 2^(64*(t-2)) := by
    have h2 := word_decomp H (t-2)
    have ht2 : (t-2) + 1 = t - 1 := by omega
    rw [ht2] at h2
    rw [← hu_eq] at h2
    have hdecomp : H = 2^(64*(t-1)) * (H / 2^(64*(t-1))) +
        H % 2^(64*(t-1)) :=
      (Nat.div_add_mod _ _).symm
    rw [← hd0v_eq] at hdecomp
    conv_lhs => rw [hdecomp, h2]
    clear * -
    ring
  have hd0v_lt : d0v < (vtop + 1) * 2^64 := by
    by_contra hcon
    push Not at hcon
    have hmul : (vtop + 1) * 2^64 * 2^(64*(t-1)) ≤
        d0v * 2^(64*(t-1)) :=
      Nat.mul_le_mul_right _ hcon
    have hVlt1 : V < (vtop + 1) * 2^(64*(t-1)) := by
      have hmul2 : vtop * 2^(64*(t-1)) + 2^(64*(t-1)) =
          (vtop + 1) * 2^(64*(t-1)) := by ring
      rw [hVdecomp]
      calc vtop * 2^(64*(t-1)) + v2 * 2^(64*(t-2)) + V % 2^(64*(t-2))
          = vtop * 2^(64*(t-1)) +
              (v2 * 2^(64*(t-2)) + V % 2^(64*(t-2))) := by
            rw [add_assoc]
        _ < vtop * 2^(64*(t-1)) + 2^(64*(t-1)) :=
            Nat.add_lt_add_left hVlow_lt _
        _ = (vtop + 1) * 2^(64*(t-1)) := by ring
    have hmul3 : V * 2^64 < (vtop + 1) * 2^64 * 2^(64*(t-1)) := by
      have h := (Nat.mul_lt_mul_right (show 0 < 2^64 by norm_num)).mpr hVlt1
      have hcomm : (vtop + 1) * 2^(64*(t-1)) * 2^64 =
          (vtop + 1) * 2^64 * 2^(64*(t-1)) := by ring
      clear * - h hcomm
      omega
    have hHge : d0v * 2^(64*(t-1)) ≤ H := by
      rw [hHdecomp, add_assoc]
      exact Nat.le_add_right _ _
    clear * - hHlt hHge hmul hmul3
    omega
  obtain ⟨i1, hi1, h⟩ := spec_bind_ok
    (usize_sub_spec' (a := i) (b := 1#usize) (by show (1:ℕ) ≤ i.val; omega)) h
  have hi1v : i1.val = j + t - 1 := by
    have h1v : (1#usize).val = 1 := rfl
    omega
  obtain ⟨i2, hi2, h⟩ := spec_bind_ok
    (get_word_spec dividend i1 (by omega)) h
  rw [hi1v] at hi2
  obtain ⟨d0, hd0, h⟩ := spec_bind_ok (hi_lo_spec div_hi i2) h
  rw [hdiv_hi, hi2] at hd0
  have hd0v : d0.val = d0v := hd0
  obtain ⟨i3, hi3, h⟩ := spec_bind_ok
    (usize_sub_spec' (a := numd) (b := 1#usize) (by show (1:ℕ) ≤ numd.val; omega)) h
  have hi3v : i3.val = t - 1 := by
    have h1v : (1#usize).val = 1 := rfl
    omega
  obtain ⟨d1, hd1, h⟩ := spec_bind_ok
    (get_word_u128_spec divisor i3 (by omega)) h
  rw [hi3v] at hd1
  have hd1v : d1.val = vtop := hd1
  obtain ⟨qhat, hqhat, h⟩ := spec_bind_ok
    (u128_div_spec' (a := d0) (b := d1) (by rw [hd1v]; omega)) h
  rw [hd0v, hd1v] at hqhat
  have hprod_le : vtop * qhat.val ≤ d0v := by
    rw [hqhat]
    exact Nat.mul_div_le d0v vtop
  have hprod_lt : d1.val * qhat.val < 2^128 := by
    rw [hd1v]
    have h1 : (vtop + 1) * 2^64 ≤ 2^64 * 2^64 :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (2:ℕ)^64 * 2^64 = 2^128 := by ring
    exact lt_of_le_of_lt hprod_le
      (lt_of_lt_of_le hd0v_lt (h2 ▸ h1))
  obtain ⟨i4, hi4, h⟩ := spec_bind_ok (u128_mul_spec' hprod_lt) h
  rw [hd1v] at hi4
  obtain ⟨rhat, hrhat, h⟩ := spec_bind_ok
    (u128_sub_spec' (a := d0) (b := i4) (by rw [hd0v, hi4]; exact hprod_le)) h
  rw [hd0v, hi4] at hrhat
  have hd0eq : d0v = vtop * qhat.val + rhat.val := by
    clear * - hrhat hprod_le
    omega
  have hrhat_lt : rhat.val < vtop := by
    have hmod : d0v % vtop < vtop := Nat.mod_lt _ (by omega)
    have hdecomp := Nat.div_add_mod d0v vtop
    rw [hqhat] at hrhat
    clear_value vtop d0v
    clear * - hrhat hmod hdecomp
    omega
  obtain ⟨i5, hi5, h⟩ := spec_bind_ok
    (usize_sub_spec' (a := i) (b := 2#usize) (by show (2:ℕ) ≤ i.val; omega)) h
  have hi5v : i5.val = j + t - 2 := by
    have h2v : (2#usize).val = 2 := rfl
    omega
  obtain ⟨d0_2, hd02, h⟩ := spec_bind_ok
    (get_word_spec dividend i5 (by omega)) h
  rw [hi5v] at hd02
  have hd02v : d0_2.val = u := hd02
  obtain ⟨i6, hi6, h⟩ := spec_bind_ok
    (usize_sub_spec' (a := numd) (b := 2#usize) (by show (2:ℕ) ≤ numd.val; omega)) h
  have hi6v : i6.val = t - 2 := by
    have h2v : (2#usize).val = 2 := rfl
    omega
  obtain ⟨d1_2, hd12, h⟩ := spec_bind_ok
    (get_word_u128_spec divisor i6 (by omega)) h
  rw [hi6v] at hd12
  have hd12v : d1_2.val = v2 := hd12
  obtain ⟨i7, hi7, h⟩ := spec_bind_ok (lo_spec rhat) h
  have hi7v : i7.val = rhat.val := by
    rw [hi7, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨cmp1, hcmp1, h⟩ := spec_bind_ok (hi_lo_spec i7 d0_2) h
  rw [hi7v, hd02v] at hcmp1
  obtain ⟨cmp2, hcmp2, h⟩ := spec_bind_ok
    (show (lift (core.num.U128.wrapping_mul qhat d1_2)) ⦃ z =>
        z.val = (qhat.val * v2) % 2^128 ⦄ by
      simp only [lift, WP.spec_ok]
      simp [core.num.U128.wrapping_mul, hd12v, U128.size, U128.numBits]) h
  have hqhat_le : qhat.val ≤ 2^64 + 1 := by
    have hlt : d0v < vtop * (2^64 + 2) := by
      have h1 : (vtop + 1) * 2^64 ≤ vtop * (2^64 + 2) := by
        have h2 : 2^64 ≤ 2 * vtop := by omega
        have hfact1 : (vtop + 1) * 2^64 = vtop * 2^64 + 2^64 := by ring
        have hfact2 : vtop * (2^64 + 2) = vtop * 2^64 + 2 * vtop := by ring
        clear * - h2 hfact1 hfact2
        omega
      exact lt_of_lt_of_le hd0v_lt h1
    have hdiv : d0v / vtop < 2^64 + 2 :=
      Nat.div_lt_of_lt_mul hlt
    rw [hqhat]
    exact Nat.le_of_lt_succ hdiv
  have hHq : H < (qhat.val + 1) * V := by
    have hlow : u * 2^(64*(t-2)) + H % 2^(64*(t-2)) < 2^(64*(t-1)) := by
      have h1 : u * 2^(64*(t-2)) ≤ (2^64 - 1) * 2^(64*(t-2)) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : H % 2^(64*(t-2)) < 2^(64*(t-2)) :=
        Nat.mod_lt _ (by positivity)
      have h3 : (2^64 - 1) * 2^(64*(t-2)) + 2^(64*(t-2)) =
          2^(64*(t-1)) := by
        rw [hpow_t1]; ring
      clear * - h1 h2 h3
      omega
    have hH1 : H < (d0v + 1) * 2^(64*(t-1)) := by
      have hfact : (d0v + 1) * 2^(64*(t-1)) =
          d0v * 2^(64*(t-1)) + 2^(64*(t-1)) := by ring
      clear * - hHdecomp hlow hfact
      omega
    have hle1 : (d0v + 1) * 2^(64*(t-1)) ≤
        (qhat.val + 1) * vtop * 2^(64*(t-1)) := by
      apply Nat.mul_le_mul_right
      have hfact : (qhat.val + 1) * vtop = vtop * qhat.val + vtop := by ring
      clear * - hd0eq hrhat_lt hfact
      omega
    have hle2 : (qhat.val + 1) * vtop * 2^(64*(t-1)) ≤
        (qhat.val + 1) * V := by
      have hvtop_le : vtop * 2^(64*(t-1)) ≤ V := by omega
      have h := Nat.mul_le_mul_left (qhat.val + 1) hvtop_le
      have hcomm : (qhat.val + 1) * (vtop * 2^(64*(t-1))) =
          (qhat.val + 1) * vtop * 2^(64*(t-1)) := by ring
      omega
    omega
  obtain ⟨qhat1, hqhat1, h⟩ := spec_bind_ok
    (div_loop_loop0_spec d1 qhat rhat d1_2 cmp1 cmp2 H V d0v vtop v2 u
      hd1v hd12v hvtop_ge hvtopB hv2B huB hqhat_le hd0eq hrhat_lt
      hcmp1 hcmp2 hHq (by omega) hVpos
      (fun q r hd hgt => knuth_test ht2 hVdecomp hHdecomp hd hgt)) h
  obtain ⟨hq1_le, hHq1, r, hd0eq1, hr_lt, hdisj⟩ := hqhat1
  have hq1_lt : qhat1.val < 2^64 := by
    by_contra hcon
    push Not at hcon
    have hq1_eq : qhat1.val = 2^64 := by omega
    rcases hdisj with ⟨h1, -⟩ | hr_ge
    · omega
    · have hfact : (vtop + 1) * 2^64 = vtop * 2^64 + 2^64 := by ring
      rw [hq1_eq] at hd0eq1
      clear_value vtop d0v
      clear * - hd0eq1 hr_ge hd0v_lt hfact
      omega
  have hcmp_q1 : qhat1.val * v2 ≤ r * 2^64 + u := by
    rcases hdisj with ⟨-, h1⟩ | hr_ge
    · exact h1
    · have h1 : qhat1.val * v2 ≤ 2^64 * (2^64 - 1) :=
        Nat.mul_le_mul hq1_le (by omega)
      have h2 : (2^64 : ℕ) * (2^64 - 1) ≤ r * 2^64 + u := by
        have h3 : r * 2^64 ≥ 2^64 * 2^64 :=
          Nat.mul_le_mul_right _ hr_ge
        omega
      omega
  have hVge : 2^(64*(t-1)) ≤ V := by
    have h1 : 2^63 * 2^(64*(t-1)) ≤ vtop * 2^(64*(t-1)) :=
      Nat.mul_le_mul_right _ hvtop_ge
    omega
  have hqV_le : qhat1.val * V ≤ H + V :=
    knuth_qV_le ht2 hVdecomp hHdecomp hd0eq1 hcmp_q1 hq1_le hVge
  obtain ⟨⟨dividend1, k⟩, hmulsub, h⟩ := spec_bind_ok
    (div_loop_loop1_spec index j t hj dividend divisor qhat1 hq1_lt hjt
      ⟨0#usize, numd⟩ (by simp) (by simp [ht])) h
  obtain ⟨K, hK_le, hK_lt, hmulsub_eq, hk_eq, hmulsub_words⟩ := hmulsub
  have hVmod_t : val256 divisor % 2^(64*t) = V := Nat.mod_eq_of_lt hVhi
  rw [hVmod_t] at hmulsub_eq
  have hElt : E < 2^(64*(j+t+1)) := by
    have h1 : V * 2^(64*(j+1)) < 2^(64*t) * 2^(64*(j+1)) :=
      (Nat.mul_lt_mul_right (show 0 < 2^(64*(j+1)) by positivity)).mpr hVhi
    have h2 : 2^(64*t) * 2^(64*(j+1)) = 2^(64*(j+t+1)) := by
      rw [← pow64_add]
      congr 2
      omega
    clear * - hE h1 h2
    omega
  have hEdecomp_j : E = H * 2^(64*j) + E % 2^(64*j) := by
    have h := Nat.div_add_mod E (2^(64*j))
    have hcomm : H * 2^(64*j) = 2^(64*j) * H := by ring
    rw [hcomm]
    exact h.symm
  have hElow : E % 2^(64*j) < 2^(64*j) := Nat.mod_lt _ (by positivity)
  have hdhead_spec :
      (if i = math.u256_math.NUM_WORDS
       then ok (UScalar.cast .U128 carry)
       else do
         let i8 ← index + numd
         math.u256_math.U256Muldiv.get_word_u128 dividend1 i8)
        ⦃ z => z.val = head ⦄ := by
    by_cases hjt4 : j + t = 4
    · have hi_eq : i = math.u256_math.NUM_WORDS := by
        apply UScalar.eq_of_val_eq
        simp [hi, hjt4, math.u256_math.NUM_WORDS]
      rw [if_pos hi_eq]
      simp only [WP.spec_ok]
      have hcast : (UScalar.cast .U128 carry).val = carry.val :=
        U64.cast_U128_val_eq carry
      rw [hcast, hhead_def, if_pos hjt4]
    · have hi_ne : ¬ i = math.u256_math.NUM_WORDS := by
        intro hcon
        have hival : i.val = 4 := by
          rw [hcon]; simp [math.u256_math.NUM_WORDS]
        omega
      rw [if_neg hi_ne]
      refine Aeneas.Std.WP.spec_bind
        (usize_add_spec' (a := index) (b := numd) (by omega)) ?_
      intro i8 hi8
      rw [hj, ht] at hi8
      have hstep31_lo_u128_spec := @lo_u128_spec
      have hstep31_lo_spec := @lo_spec
      have hstep31_hi_spec := @hi_spec
      have hstep31_hi_lo_spec := @hi_lo_spec
      have hstep31_new_spec := @new_spec
      have hstep31_copy_spec := @copy_spec
      have hstep31_get_word_spec := @get_word_spec
      have hstep31_get_word_u128_spec := @get_word_u128_spec
      have hstep31_update_word_spec := @update_word_spec
      have hstep31_rev_range_next_spec := @rev_range_next_spec
      have hstep31_num_words_spec := @num_words_spec
      step*



  obtain ⟨d_head, hd_head, h⟩ := spec_bind_ok hdhead_spec h
  obtain ⟨t_1, ht1, h⟩ := spec_bind_ok
    (show (lift (core.num.U128.wrapping_sub d_head k)) ⦃ z =>
        z.val % 2^64 = (head + 2^64 - K) % 2^64 ⦄ by
      simp only [lift, WP.spec_ok, core.num.U128.wrapping_sub_val_eq,
        hd_head, hk_eq, UScalar.size, show UScalarTy.U128.numBits = 128 from rfl]
      clear * - hheadB hK_lt
      omega) h
  have hdiv2_spec :
      (if i = math.u256_math.NUM_WORDS
       then do
         let dividend_carry_space2 ←
           U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo t_1
         ok (dividend1, dividend_carry_space2)
       else do
         let i8 ← index + numd
         let i9 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo t_1
         let dividend3 ← math.u256_math.U256Muldiv.update_word dividend1 i8 i9
         ok (dividend3, carry))
        ⦃ p =>
          (p.2.val * 2^256 + val256 p.1) + qhat1.val * V * 2^(64*j) =
            E + (if K ≤ head then 0 else 2^64 * 2^(64*(j+t))) ∧
          p.2.val * 2^256 + val256 p.1 < 2^(64*(j+t+1)) ∧
          (j + t < 4 → word p.1 (j+t) = (head + 2^64 - K) % 2^64 ∧
            p.2 = carry) ∧
          (j + t = 4 → p.1 = dividend1) ⦄ := by
    by_cases hjt4 : j + t = 4
    · have hi_eq : i = math.u256_math.NUM_WORDS := by
        apply UScalar.eq_of_val_eq
        simp [hi, hjt4, math.u256_math.NUM_WORDS]
      rw [if_pos hi_eq]
      refine Aeneas.Std.WP.spec_bind (lo_spec t_1) ?_
      intro x hx
      simp only [WP.spec_ok]
      have hxval : x.val = (head + 2^64 - K) % 2^64 := by rw [hx, ht1]
      have hhead_carry : head = carry.val := by
        rw [hhead_def, if_pos hjt4]
      have hP : 2^(64*(j+t)) = 2^256 := by rw [hjt4]
      show (x.val * 2^256 + val256 dividend1) + qhat1.val * V * 2^(64*j) =
          E + (if K ≤ head then 0 else 2^64 * 2^(64*(j+t))) ∧
        x.val * 2^256 + val256 dividend1 < 2^(64*(j+t+1)) ∧
        (j + t < 4 → word dividend1 (j+t) = (head + 2^64 - K) % 2^64 ∧
          x = carry) ∧
        (j + t = 4 → True)
      refine ⟨?_, ?_, fun hlt => absurd hjt4 (Nat.ne_of_lt hlt),
        fun _ => trivial⟩
      · by_cases hK : K ≤ head
        · rw [if_pos hK]
          have hx2 : x.val = head - K := by
            have hrewrite : head + 2^64 - K = (head - K) + 2^64 := by omega
            rw [hxval, hrewrite, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          have hscaled : x.val * 2^256 + K * 2^256 = head * 2^256 := by
            rw [hx2, ← add_mul]
            congr 1
            omega
          rw [hP] at hmulsub_eq
          exact keyA hscaled hmulsub_eq hE_def (by rw [hhead_carry])
        · rw [if_neg hK, hP]
          have hx2 : x.val = head + 2^64 - K := by
            rw [hxval, Nat.mod_eq_of_lt (by omega)]
          have hscaled : x.val * 2^256 + K * 2^256 =
              head * 2^256 + 2^64 * 2^256 := by
            rw [hx2]
            have h1 : (head + 2^64 - K) * 2^256 + K * 2^256 =
                (head + 2^64) * 2^256 := by
              rw [← add_mul]
              congr 1
              omega
            rw [h1]
            ring
          rw [hP] at hmulsub_eq
          exact keyB hscaled hmulsub_eq hE_def (by rw [hhead_carry])
      · have hxlt : x.val < 2^64 := by omega
        have hval1 : val256 dividend1 < 2^256 := val256_lt dividend1
        have hpow : 2^(64*(j+t+1)) = 2^64 * 2^256 := by
          have hexp : 64 * (j + t + 1) = 64 + 256 := by omega
          rw [hexp, pow_add]
        rw [hpow]
        have hscaled : x.val * 2^256 + 2^256 ≤ 2^64 * 2^256 := by
          have h1 : (x.val + 1) * 2^256 ≤ 2^64 * 2^256 :=
            Nat.mul_le_mul_right _ (by omega)
          have hfact : (x.val + 1) * 2^256 = x.val * 2^256 + 2^256 := by ring
          omega
        exact keyBound hscaled hval1
    · have hi_ne : ¬ i = math.u256_math.NUM_WORDS := by
        intro hcon
        have hival : i.val = 4 := by
          rw [hcon]; simp [math.u256_math.NUM_WORDS]
        omega
      rw [if_neg hi_ne]
      refine Aeneas.Std.WP.spec_bind
        (usize_add_spec' (a := index) (b := numd) (by omega)) ?_
      intro i8 hi8
      rw [hj, ht] at hi8
      refine Aeneas.Std.WP.spec_bind (lo_spec t_1) ?_
      intro i9 hi9
      have hi9val : i9.val = (head + 2^64 - K) % 2^64 := by rw [hi9, ht1]
      refine Aeneas.Std.WP.spec_bind
        (update_word_spec dividend1 i8 i9 (by omega)) ?_
      intro dividend3 hupd
      simp only [WP.spec_ok]
      obtain ⟨hupd_eq, hupd_words, hupd_word⟩ := hupd
      rw [hi8] at hupd_eq hupd_words hupd_word
      have hword1_head : word dividend1 (j+t) = head := by
        rw [hmulsub_words (j+t) (by omega) (Or.inr (le_refl _)),
          hhead_def, if_neg hjt4]
      rw [hword1_head] at hupd_eq
      have hcarry0 : carry.val = 0 := by
        apply carry_eq_zero_of_lt
        have hle : 2^(64*(j+t+1)) ≤ 2^256 := by
          have h1 : (2:ℕ)^(64*(j+t+1)) ≤ 2^(64*4) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          norm_num at h1 ⊢
          exact h1
        exact keyCarry hElt hle hE_def
      show (carry.val * 2^256 + val256 dividend3) +
          qhat1.val * V * 2^(64*j) =
          E + (if K ≤ head then 0 else 2^64 * 2^(64*(j+t))) ∧
        carry.val * 2^256 + val256 dividend3 < 2^(64*(j+t+1)) ∧
        (j + t < 4 → word dividend3 (j+t) = (head + 2^64 - K) % 2^64 ∧
          True) ∧
        (j + t = 4 → dividend3 = dividend1)
      refine ⟨?_, ?_, fun _ => ⟨?_, trivial⟩, fun h4 => absurd h4 hjt4⟩
      · by_cases hK : K ≤ head
        · rw [if_pos hK]
          have hi92 : i9.val = head - K := by
            have hrewrite : head + 2^64 - K = (head - K) + 2^64 := by omega
            rw [hi9val, hrewrite, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          have hscaled : i9.val * 2^(64*(j+t)) + K * 2^(64*(j+t)) =
              head * 2^(64*(j+t)) := by
            rw [hi92, ← add_mul]
            congr 1
            omega
          exact keyC hscaled hupd_eq hmulsub_eq hE_def
        · rw [if_neg hK]
          have hi92 : i9.val = head + 2^64 - K := by
            rw [hi9val, Nat.mod_eq_of_lt (by omega)]
          have hscaled : i9.val * 2^(64*(j+t)) + K * 2^(64*(j+t)) =
              head * 2^(64*(j+t)) + 2^64 * 2^(64*(j+t)) := by
            rw [hi92]
            have h1 : (head + 2^64 - K) * 2^(64*(j+t)) +
                K * 2^(64*(j+t)) = (head + 2^64) * 2^(64*(j+t)) := by
              rw [← add_mul]
              congr 1
              omega
            rw [h1]
            ring
          exact keyD hscaled hupd_eq hmulsub_eq hE_def
      · have hval3 : val256 dividend3 < 2^(64*(j+t+1)) := by
          apply val_lt_of_words_zero (m := j+t) (by omega)
          intro idx hidx_gt hidx_lt
          rw [hupd_words idx hidx_lt (by omega),
            hmulsub_words idx hidx_lt (Or.inr (by omega))]
          apply word_zero_of_val_lt (m := j+t+1) _ (by omega) hidx_lt
          have hvaldiv : val256 dividend = E := by
            rw [hE_def, hcarry0]
            simp
          rw [hvaldiv]
          exact hElt
        rw [hcarry0]
        simp
        exact hval3
      · rw [hupd_word, hi9val]
  obtain ⟨⟨dividend2, carry1⟩, hdiv2, h⟩ := spec_bind_ok hdiv2_spec h
  obtain ⟨hE2eq, hE2lt, hE2word, hE2eq4⟩ := hdiv2
  set E2 := carry1.val * 2^256 + val256 dividend2 with hE2_def
  have hcond : (k > d_head) ↔ K > head := by
    simp [hk_eq, hd_head]
  by_cases hKhead : K > head
  · simp only [hcond.mpr hKhead, ↓reduceIte] at h
    rw [if_neg (by omega : ¬ K ≤ head)] at hE2eq
    have hqc_pos : 1 ≤ qhat1.val := by omega
    obtain ⟨qhat2, hqhat2, h⟩ := spec_bind_ok
      (u128_sub_spec' (a := qhat1) (b := 1#u128)
        (by show (1:ℕ) ≤ qhat1.val; omega)) h
    have hqhat2val : qhat2.val = qhat1.val - 1 := by
      have h1v : (1#u128).val = 1 := rfl
      omega
    obtain ⟨⟨dividend3, k1⟩, haddback, h⟩ := spec_bind_ok
      (div_loop_loop2_spec index j t hj dividend2 divisor t_1 hjt
        ⟨0#usize, numd⟩ (by simp) (by simp [ht])) h
    obtain ⟨c, hc_le, hadd_eq, hk1_eq, hadd_words⟩ := haddback
    rw [hVmod_t] at hadd_eq
    obtain ⟨i8, hi8, h⟩ := spec_bind_ok
      (usize_add_spec' (a := index) (b := numd) (by omega)) h
    rw [hj, ht] at hi8
    have hjt_lt : j + t < 4 := by
      by_contra hcon
      have hjt4 : j + t = 4 := by omega
      rw [get_word_u128_fail dividend3 i8 (by omega)] at h
      simp at h
    obtain ⟨i9, hi9, h⟩ := spec_bind_ok
      (get_word_u128_spec dividend3 i8 (by omega)) h
    rw [hi8] at hi9
    have hword3_head : word dividend3 (j+t) = head + 2^64 - K := by
      rw [hadd_words (j+t) (by omega) (Or.inr (le_refl _)),
        (hE2word hjt_lt).1, Nat.mod_eq_of_lt (by omega)]
    rw [hword3_head] at hi9
    obtain ⟨i10, hi10, h⟩ := spec_bind_ok
      (show (lift (core.num.U128.wrapping_add i9 k1)) ⦃ z =>
          z.val % 2^64 = (head + 2^64 - K + c) % 2^64 ⦄ by
        simp only [lift, WP.spec_ok, core.num.U128.wrapping_add_val_eq,
          hi9, hk1_eq, UScalar.size,
          show UScalarTy.U128.numBits = 128 from rfl]
        clear * - hheadB hK_lt hc_le
        omega) h
    obtain ⟨new_carry, hnew_carry, hrest⟩ := spec_bind_ok (lo_spec i10) h
    have hi_ne : ¬ i = math.u256_math.NUM_WORDS := by
      intro hcon
      have hival : i.val = 4 := by
        rw [hcon]; simp [math.u256_math.NUM_WORDS]
      omega
    simp only [hi_ne, ↓reduceIte] at hrest
    have hinner_spec :
        (do
          let i11 ← math.u256_math.U256Muldiv.get_word_u128 dividend3 i8
          let i12 ← lift (core.num.U128.wrapping_add i11 k1)
          let i13 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo i12
          let dividend5 ← math.u256_math.U256Muldiv.update_word dividend3 i8 i13
          ok (dividend5, carry1))
          ⦃ p => ∃ dividend5 : U256, p = (dividend5, carry1) ∧
            val256 dividend5 + (head + 2^64 - K) * 2^(64*(j+t)) =
              val256 dividend3 +
                ((head + 2^64 - K + c) % 2^64) * 2^(64*(j+t)) ∧
            ∀ idx : ℕ, idx < 4 → idx ≠ j + t →
              word dividend5 idx = word dividend3 idx ⦄ := by
      refine Aeneas.Std.WP.spec_bind
        (get_word_u128_spec dividend3 i8 (by omega)) ?_
      intro i11 hi11
      rw [hi8, hword3_head] at hi11
      refine Aeneas.Std.WP.spec_bind
        (show (lift (core.num.U128.wrapping_add i11 k1)) ⦃ z =>
            z.val % 2^64 = (head + 2^64 - K + c) % 2^64 ⦄ by
          simp only [lift, WP.spec_ok, core.num.U128.wrapping_add_val_eq,
            hi11, hk1_eq, UScalar.size,
            show UScalarTy.U128.numBits = 128 from rfl]
          clear * - hheadB hK_lt hc_le
          omega) ?_
      intro i12 hi12
      refine Aeneas.Std.WP.spec_bind (lo_spec i12) ?_
      intro i13 hi13
      have hi13val : i13.val = (head + 2^64 - K + c) % 2^64 := by
        rw [hi13, hi12]
      refine Aeneas.Std.WP.spec_bind
        (update_word_spec dividend3 i8 i13 (by omega)) ?_
      intro dividend5 hupd
      obtain ⟨hupd_eq, hupd_words, hupd_word⟩ := hupd
      rw [hi8, hword3_head, hi13val] at hupd_eq
      rw [hi8] at hupd_words
      simp only [WP.spec_ok]
      exact ⟨dividend5, rfl, hupd_eq, hupd_words⟩
    obtain ⟨⟨dividend4x, carry2x⟩, hinner_eq, hinner⟩ :=
      spec_exists_eq hinner_spec
    rw [hinner_eq] at hrest
    simp only [Bind.bind, bind_ok] at hrest
    obtain ⟨dividend5, hpair, hupd_eq, hupd_words⟩ := hinner
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    obtain ⟨i14, hi14, h⟩ := spec_bind_ok (lo_spec qhat2) hrest
    have hi14val : i14.val = qhat1.val - 1 := by
      rw [hi14, hqhat2val, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨quotient1, hquot1, h⟩ := spec_bind_ok
      (update_word_spec quotient index i14 (by omega)) h
    obtain ⟨hquot1_eq, -, -⟩ := hquot1
    rw [hj, hi14val, hqword] at hquot1_eq
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨hquot', hdiv'⟩, hcarry'⟩ := h
    have hcarry2x_eq : carry2x = carry := (hE2word hjt_lt).2
    have hcarry0 : carry.val = 0 := by
      apply carry_eq_zero_of_lt
      have hle : 2^(64*(j+t+1)) ≤ 2^256 := by
        have h1 : (2:ℕ)^(64*(j+t+1)) ≤ 2^(64*4) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at h1 ⊢
        exact h1
      exact keyCarry hElt hle hE_def
    have hE'lt : carry2x.val * 2^256 + val256 dividend4x <
        2^64 * 2^(64*(j+t)) := by
      have hval5 : val256 dividend4x < 2^(64*(j+t+1)) := by
        apply val_lt_of_words_zero (m := j+t) (by omega)
        intro idx hidx_gt hidx_lt
        rw [hupd_words idx hidx_lt (by omega),
          hadd_words idx hidx_lt (Or.inr (by omega))]
        apply word_zero_of_val_lt (m := j+t+1) _ (by omega) hidx_lt
        omega
      have hpow : 2^(64*(j+t+1)) = 2^64 * 2^(64*(j+t)) := by
        have hji : j + t + 1 = (j + t) + 1 := by ring
        rw [hji, pow64_succ]
        ring
      rw [hcarry2x_eq, hcarry0]
      simp
      omega
    have hEge : (qhat1.val - 1) * V * 2^(64*j) ≤ E := by
      have hle1 : (qhat1.val - 1) * V ≤ H := by
        have hfact : qhat1.val * V = (qhat1.val - 1) * V + V := by
          cases hqc : qhat1.val with
          | zero => omega
          | succ n => simp [Nat.succ_mul]
        omega
      have hle2 : (qhat1.val - 1) * V * 2^(64*j) ≤ H * 2^(64*j) :=
        Nat.mul_le_mul_right _ hle1
      omega
    have hEq : E = (carry2x.val * 2^256 + val256 dividend4x) +
        (qhat1.val - 1) * V * 2^(64*j) :=
      keyAddback hE2eq hadd_eq hupd_eq rfl rfl rfl
        (by clear * - hKhead hheadB; omega) hc_le
        hE'lt hEge hqc_pos
    refine ⟨qhat1.val - 1, by omega, ?_, ?_, ?_⟩
    · rw [← hdiv', ← hcarry']
      exact hEq
    · rw [← hdiv', ← hcarry']
      have hE2eq' : (carry2x.val * 2^256 + val256 dividend4x) +
          (qhat1.val - 1) * V * 2^(64*j) = E + 0 := by
        rw [hEq]; simp
      have hH' : H < (qhat1.val - 1 + 1) * V := by
        have hsucc : qhat1.val - 1 + 1 = qhat1.val := by omega
        rw [hsucc]
        have hEltqc : E < qhat1.val * V * 2^(64*j) := by
          have hpow : 2^(64*(j+t+1)) = 2^64 * 2^(64*(j+t)) := by
            have hji : j + t + 1 = (j + t) + 1 := by ring
            rw [hji, pow64_succ]
            ring
          exact keyEltqc hE2eq (hpow ▸ hE2lt)
        have hdiv : E / 2^(64*j) < qhat1.val * V :=
          (Nat.div_lt_iff_lt_mul (by positivity)).mpr hEltqc
        exact hdiv
      exact keyFinalBound hE2eq' hEdecomp_j hElow (by positivity) hH'
    · rw [← hquot']
      clear * - hquot1_eq
      omega
  · simp only [show ¬ (k > d_head) from fun hcon => hKhead (hcond.mp hcon), ↓reduceIte] at h
    have hKle : K ≤ head := by omega
    rw [if_pos hKle] at hE2eq
    obtain ⟨i8, hi8, h⟩ := spec_bind_ok (lo_spec qhat1) h
    have hi8val : i8.val = qhat1.val := by
      rw [hi8, Nat.mod_eq_of_lt hq1_lt]
    obtain ⟨quotient1, hquot1, h⟩ := spec_bind_ok
      (update_word_spec quotient index i8 (by omega)) h
    obtain ⟨hquot1_eq, -, -⟩ := hquot1
    rw [hj, hi8val, hqword] at hquot1_eq
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨hquot', hdiv'⟩, hcarry'⟩ := h
    refine ⟨qhat1.val, hq1_lt, ?_, ?_, ?_⟩
    · rw [← hdiv', ← hcarry', ← hE2_def, hE2eq]
      simp
    · rw [← hdiv', ← hcarry', ← hE2_def]
      have hHscaled : H * 2^(64*j) < (qhat1.val + 1) * V * 2^(64*j) :=
        (Nat.mul_lt_mul_right (show 0 < 2^(64*j) by positivity)).mpr hHq1
      have hfact : (qhat1.val + 1) * V * 2^(64*j) =
          qhat1.val * V * 2^(64*j) + V * 2^(64*j) := by ring
      exact keyFinalBound hE2eq hEdecomp_j hElow (by positivity) hHq1
    · rw [← hquot']
      clear * - hquot1_eq
      omega

lemma bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {r : β}
    (h : (m >>= f) = ok r) : ∃ a, m = ok a ∧ f a = ok r := by
  cases m with
  | ret a =>
    refine ⟨a, rfl, ?_⟩
    simpa [Bind.bind, bind_ok] using h
  | vis e =>
    simp [Bind.bind] at h
  | div =>
    simp [Bind.bind] at h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem div_loop1_ok (e t : ℕ) (iter : core.iter.adapters.rev.Rev
      (core.ops.range.Range Usize))
    (hstart : iter.iter.start.val = 0) (hend : iter.iter.end.val = e)
    (het : e + t ≤ 5) (ht2 : 2 ≤ t) (ht4 : t ≤ 4)
    (divisor dividend quotient : U256) (numd : Usize) (ht : numd.val = t)
    (carry : U64)
    (hVlo : 2^(64*t) / 2 ≤ val256 divisor)
    (hVhi : val256 divisor < 2^(64*t))
    (hE : carry.val * 2^256 + val256 dividend <
      val256 divisor * 2^(64*e))
    (hQwords : ∀ idx : ℕ, idx < e → word quotient idx = 0)
    (dividend' quotient' : U256)
    (h : math.u256_math.U256Muldiv.div_loop1 iter divisor dividend quotient
      numd carry = ok (dividend', quotient')) :
    ∃ carry' : U64,
      carry'.val * 2^256 + val256 dividend' < val256 divisor ∧
      carry.val * 2^256 + val256 dividend =
        (carry'.val * 2^256 + val256 dividend') +
          (val256 quotient' - val256 quotient) * val256 divisor ∧
      val256 quotient ≤ val256 quotient' := by
  induction e generalizing iter dividend quotient carry with
  | zero =>
    unfold math.u256_math.U256Muldiv.div_loop1 at h
    unfold loop at h
    obtain ⟨r, hr, h⟩ := bind_ok_inv h
    unfold math.u256_math.U256Muldiv.div_loop1.body at hr
    obtain ⟨⟨o, iter1⟩, ho, hr⟩ := spec_bind_ok (rev_range_next_spec iter) hr
    rw [if_neg (by omega)] at ho
    obtain ⟨ho_none, -⟩ := ho
    change o = none at ho_none
    rw [ho_none] at hr
    change ok (ControlFlow.done (dividend, quotient)) = ok r at hr
    simp only [ok.injEq] at hr
    rw [← hr] at h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨hdiv', hquot'⟩ := h
    refine ⟨carry, ?_, ?_, ?_⟩
    · rw [← hdiv']
      simpa using hE
    · rw [← hdiv', ← hquot']
      simp
    · rw [← hquot']
  | succ e ih =>
    unfold math.u256_math.U256Muldiv.div_loop1 at h
    unfold loop at h
    obtain ⟨r, hr, h⟩ := bind_ok_inv h
    unfold math.u256_math.U256Muldiv.div_loop1.body at hr
    obtain ⟨⟨o, iter1⟩, ho, hr⟩ := spec_bind_ok (rev_range_next_spec iter) hr
    rw [if_pos (by omega)] at ho
    obtain ⟨jUsize, ho_some, hj_val, hiter1⟩ := ho
    change o = some jUsize at ho_some
    rw [ho_some] at hr
    obtain ⟨quotient1, dividend1, carry1, hdivloop, hr_cont⟩ : ∃ quotient1 dividend1 carry1,
        math.u256_math.div_loop jUsize numd dividend carry divisor quotient =
          ok ((quotient1, dividend1), carry1) ∧
        r = ControlFlow.cont (iter1, dividend1, quotient1, carry1) := by
      obtain ⟨⟨⟨quotient1, dividend1⟩, carry1⟩, hdivloop, hr⟩ :=
        bind_ok_inv hr
      refine ⟨quotient1, dividend1, carry1, hdivloop, ?_⟩
      simpa [ok.injEq] using hr.symm
    rw [hr_cont] at h
    have hj : jUsize.val = e := by omega
    have hqword : word quotient e = 0 := hQwords e (by omega)
    obtain ⟨qf, hqf_lt, hEq1, hE1lt, hQ1⟩ :=
      div_loop_ok jUsize numd e t hj ht ht2 ht4 (by omega)
        dividend divisor quotient carry hVlo hVhi hE hqword
        quotient1 dividend1 carry1 hdivloop
    have hiter1_start : iter1.iter.start.val = 0 := by
      rw [hiter1]
      simp [hstart]
    have hiter1_end : iter1.iter.end.val = e := by
      rw [hiter1]
      simp [hj]
    have hQ1words : ∀ idx : ℕ, idx < e → word quotient1 idx = 0 := by
      intro idx hidx
      rw [word_eq_div_mod quotient1 idx (by omega), hQ1]
      have hword_idx : word quotient idx = 0 := hQwords idx (by omega)
      rw [word_eq_div_mod quotient idx (by omega)] at hword_idx
      have hpow : 2^(64*e) = 2^(64*idx) * 2^(64*(e-idx)) := by
        rw [← pow64_add]
        congr 2
        omega
      have hdiv_eq : (val256 quotient + qf * 2^(64*e)) / 2^(64*idx) =
          val256 quotient / 2^(64*idx) + qf * 2^(64*(e-idx)) := by
        rw [hpow]
        have hfact : qf * (2^(64*idx) * 2^(64*(e-idx))) =
            (qf * 2^(64*(e-idx))) * 2^(64*idx) := by ring
        rw [hfact, mul_comm (qf * 2^(64*(e-idx))) (2^(64*idx)), Nat.add_mul_div_left _ _ (by positivity)]
      rw [hdiv_eq]
      have hmod_eq : (val256 quotient / 2^(64*idx) +
          qf * 2^(64*(e-idx))) % 2^64 =
          (val256 quotient / 2^(64*idx)) % 2^64 := by
        have hge : 64 ≤ 64 * (e - idx) := by omega
        have hfact : qf * 2^(64*(e-idx)) =
            (qf * 2^(64*(e-idx)-64)) * 2^64 := by
          conv_rhs => rw [mul_assoc, ← pow_add]
          congr 2
          omega
        rw [hfact, mul_comm (qf * 2^(64*(e-idx)-64)) (2^64), Nat.add_mul_mod_self_left]
      rw [hmod_eq, hword_idx]
    have hloop : math.u256_math.U256Muldiv.div_loop1 iter1 divisor dividend1
        quotient1 numd carry1 = ok (dividend', quotient') := by
      unfold math.u256_math.U256Muldiv.div_loop1
      exact h
    obtain ⟨carry', hE'lt, hEq2, hQle⟩ :=
      ih iter1 hiter1_start hiter1_end (by omega) dividend1 quotient1 carry1
        hE1lt hQ1words hloop
    refine ⟨carry', hE'lt, ?_, ?_⟩
    · have hscaled : (val256 quotient' - val256 quotient) * val256 divisor =
          (val256 quotient' - val256 quotient1) * val256 divisor +
            qf * val256 divisor * 2^(64*e) := by
        have hQdiff : val256 quotient' - val256 quotient =
            (val256 quotient' - val256 quotient1) + qf * 2^(64*e) := by
          omega
        rw [hQdiff]
        ring
      have key : ∀ E E1 E' Qdiff Q1diff qcVBj : ℕ,
          E = E1 + qcVBj → E1 = E' + Q1diff → Qdiff = Q1diff + qcVBj →
          E = E' + Qdiff := by intro _ _ _ _ _ _ h1 h2 h3; omega
      exact key _ _ _ _ _ _ hEq1 hEq2 hscaled
    · omega



lemma keyRemBound {rem low S A : ℕ} (hrem : rem < A) (hA : A * S = 2^64)
    (hlow : low < 2^192) (hS : S < 2^64) (hSpos : 0 < S) :
    rem * S * 2^192 + low * S < 2^256 := by
  have h1 : rem * S < 2^64 := by
    have hmul := (Nat.mul_lt_mul_right hSpos).mpr hrem
    omega
  have h2 : low * S < 2^192 * 2^64 := Nat.mul_lt_mul'' hlow hS
  nlinarith [h1, h2, hrem, hA, hlow, hS, hSpos]

lemma keyScaledDiv {N D S Q E' : ℕ} (hS : 0 < S) (hD : 0 < D)
    (hEq : N * S = E' + Q * (D * S)) (hLt : E' < D * S) :
    Q = N / D ∧ E' = (N % D) * S := by
  have hQle : Q * D ≤ N := by
    by_contra hcon
    push Not at hcon
    have hmul : N * S < Q * D * S :=
      (Nat.mul_lt_mul_right hS).mpr hcon
    have hfact : Q * (D * S) = Q * D * S := by ring
    omega
  have hQlt : N < (Q + 1) * D := by
    by_contra hcon
    push Not at hcon
    have hmul : (Q + 1) * D * S ≤ N * S :=
      Nat.mul_le_mul_right _ hcon
    have hfact1 : (Q + 1) * D * S = Q * (D * S) + D * S := by ring
    omega
  have hQeq : Q = N / D := by
    exact (Nat.div_eq_of_lt_le (by
      have hfact : (Q + 1) * D = Q * D + D := by ring
      omega) (by omega)).symm
  refine ⟨hQeq, ?_⟩
  have hdecomp := Nat.div_add_mod N D
  have hfact : (N % D) * S = N * S - Q * (D * S) := by
    rw [← hQeq] at hdecomp
    have h1 : N * S = (D * Q + N % D) * S := by rw [hdecomp]
    have h2 : (D * Q + N % D) * S = Q * (D * S) + (N % D) * S := by ring
    omega
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem div_val_spec (n d q r : U256) (return_remainder : Bool)
    (h : math.u256_math.U256Muldiv.div n d return_remainder = ok (q, r)) :
    val256 q = val256 n / val256 d ∧
      val256 r = (if return_remainder then val256 n % val256 d else 0) := by
  unfold math.u256_math.U256Muldiv.div at h
  obtain ⟨dividend, hdividend, hrest⟩ := spec_bind_ok (copy_spec n) h
  rw [hdividend] at hrest
  clear dividend hdividend
  obtain ⟨quotient0, hquotient0, hrest⟩ := spec_bind_ok
    (new_spec 0#u128 0#u128) hrest
  simp at hquotient0
  obtain ⟨ndvd, hndvd, hrest⟩ := spec_bind_ok (num_words_spec n) hrest
  obtain ⟨ndvs, hndvs, h⟩ := spec_bind_ok (num_words_spec d) hrest
  obtain ⟨hndvd_le, hndvd_lt, hndvd_zero, hndvd_ge⟩ := hndvd
  obtain ⟨hndvs_le, hndvs_lt, hndvs_zero, hndvs_ge⟩ := hndvs
  have hndvs_pos : 0 < ndvs.val := by
    by_contra hcon
    have hndvs0 : ndvs.val = 0 := by omega
    have hndvs_eq : ndvs = 0#usize := by
      apply UScalar.eq_of_val_eq
      simp [hndvs0]
    rw [hndvs_eq] at h
    simp [massert] at h
  have hndvs_ne : ¬ ndvs = 0#usize := by
    intro hcon
    have : ndvs.val = 0 := by rw [hcon]; rfl
    omega
  simp only [massert, if_pos hndvs_ne, Bind.bind, bind_ok] at h
  have hd_pos : 0 < val256 d := by
    have hge := hndvs_ge hndvs_pos
    have hpow : 0 < 2^(64*(ndvs.val-1)) := by positivity
    omega
  by_cases hndvd0 : ndvd = 0#usize
  · rw [if_pos hndvd0] at h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hn0 : val256 n = 0 := hndvd_zero (by rw [hndvd0]; rfl)
    simp [hquotient0, hn0]
  · rw [if_neg hndvd0] at h
    have hndvd_pos : 0 < ndvd.val := by
      by_contra hcon
      have : ndvd.val = 0 := by omega
      apply hndvd0
      apply UScalar.eq_of_val_eq
      simp [this]
    by_cases hlt_words : ndvd < ndvs
    · rw [if_pos hlt_words] at h
      have hnd : val256 n < val256 d := by
        have h1 : val256 n < 2^(64*ndvd.val) := hndvd_lt
        have h2 : 2^(64*ndvd.val) ≤ 2^(64*(ndvs.val-1)) := by
          apply Nat.pow_le_pow_right (by norm_num)
          have hlt_val : ndvd.val < ndvs.val := hlt_words
          omega
        have h3 := hndvs_ge hndvs_pos
        omega
      by_cases hret : return_remainder
      · rw [if_pos hret] at h
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [hquotient0, hret, Nat.div_eq_of_lt hnd, Nat.mod_eq_of_lt hnd]
      · have hret_false : return_remainder = false := by
          cases return_remainder with
          | false => rfl
          | true => exact absurd rfl hret
        rw [if_neg (by simp [hret_false])] at h
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [hquotient0, hret_false, Nat.div_eq_of_lt hnd]
    · rw [if_neg hlt_words] at h
      have hge_words : ndvs.val ≤ ndvd.val := by
        by_contra hcon
        apply hlt_words
        show ndvd.val < ndvs.val
        omega
      by_cases hndvd_lt3 : ndvd < 3#usize
      · rw [if_pos hndvd_lt3] at h
        have hndvd_le2 : ndvd.val ≤ 2 := by
          have : ndvd.val < 3 := hndvd_lt3
          omega
        have hn128 : val256 n < 2^128 := by
          have h1 : (2:ℕ)^(64*ndvd.val) ≤ 2^128 := by
            apply Nat.pow_le_pow_right (by norm_num)
            omega
          omega
        have hd128 : val256 d < 2^128 := by
          have h1 : (2:ℕ)^(64*ndvs.val) ≤ 2^128 := by
            apply Nat.pow_le_pow_right (by norm_num)
            omega
          omega
        obtain ⟨rres, hrres, h⟩ := spec_bind_ok (try_into_u128_spec n hn128) h
        obtain ⟨u, hr_eq, hu⟩ := hrres
        rw [hr_eq] at h
        obtain ⟨dividend1x, hdividend1, h⟩ := spec_bind_ok
          (show core.result.Result.unwrap
              errors.ErrorCode.Insts.CoreFmtDebug
              (core.result.Result.Ok u) ⦃ z => z = u ⦄ by
            simp [core.result.Result.unwrap]) h
        rw [hdividend1] at h
        clear dividend1x hdividend1
        obtain ⟨rres1, hrres1, h⟩ := spec_bind_ok
          (try_into_u128_spec d hd128) h
        obtain ⟨v, hr1_eq, hv⟩ := hrres1
        rw [hr1_eq] at h
        obtain ⟨divisor1x, hdivisor1, h⟩ := spec_bind_ok
          (show core.result.Result.unwrap
              errors.ErrorCode.Insts.CoreFmtDebug
              (core.result.Result.Ok v) ⦃ z => z = v ⦄ by
            simp [core.result.Result.unwrap]) h
        rw [hdivisor1] at h
        clear divisor1x hdivisor1
        obtain ⟨quotient1, hquotient1, h⟩ := spec_bind_ok
          (u128_div_spec' (a := u) (b := v) (by rw [hv]; omega)) h
        rw [hu, hv] at hquotient1
        by_cases hret : return_remainder
        · rw [if_pos hret] at h
          obtain ⟨remainder, hremainder, h⟩ := spec_bind_ok
            (U128.rem_spec u (by rw [hv]; omega)) h
          rw [hu, hv] at hremainder
          obtain ⟨um, hum, h⟩ := spec_bind_ok (new_spec 0#u128 quotient1) h
          obtain ⟨um1, hum1, h⟩ := spec_bind_ok (new_spec 0#u128 remainder) h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [hum, hum1, hquotient1, hremainder, hret]
        · have hret_false : return_remainder = false := by
            cases return_remainder with
            | false => rfl
            | true => exact absurd rfl hret
          rw [if_neg (by simp [hret_false])] at h
          obtain ⟨um, hum, h⟩ := spec_bind_ok (new_spec 0#u128 quotient1) h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [hum, hquotient0, hquotient1, hret_false]
      · rw [if_neg hndvd_lt3] at h
        by_cases hndvs1 : ndvs = 1#usize
        · rw [if_pos hndvs1] at h
          obtain ⟨iter, hiter, h⟩ := spec_bind_ok
            (show core.iter.traits.iterator.Iterator.rev.trait_default
                (core.iter.traits.iterator.IteratorRange
                core.iter.range.StepUsize)
                (core.ops.range.Range.Insts.DoubleEndedIterator
                core.iter.range.StepUsize)
                ⟨0#usize, ndvd⟩ ⦃ z =>
                z.iter.start.val = 0 ∧ z.iter.end.val = ndvd.val ⦄ by
              apply Aeneas.Std.WP.spec_mono
                (core.iter.traits.iterator.Iterator.rev.trait_default.spec _ _ _)
              intro z hz
              simp [hz]) h
          obtain ⟨hiter_start, hiter_end⟩ := hiter
          have hword0_pos : 0 < word d 0 := by
            have hge := hndvs_ge hndvs_pos
            have hndvs_val : ndvs.val = 1 := by rw [hndvs1]; rfl
            rw [hndvs_val] at hge
            simp at hge
            have hword0 : word d 0 = val256 d := by
              rw [word_eq_div_mod d 0 (by norm_num)]
              simp [Nat.mod_eq_of_lt (by
                have h1 : val256 d < 2^(64*ndvs.val) := hndvs_lt
                rw [hndvs_val] at h1
                simpa using h1)]
            omega
          obtain ⟨⟨quotient1, k⟩, hschool_eq0, hschool⟩ :=
            spec_exists_eq (div_loop0_spec n d quotient0 ndvd.val hword0_pos
              (word_lt d 0 (by norm_num)) hndvd_lt hndvd_le hquotient0
              iter hiter_start hiter_end)
          rw [hschool_eq0] at h
          simp only [Bind.bind, bind_ok] at h
          change (if return_remainder = true then do
              let um ← math.u256_math.U256Muldiv.new 0#u128 k
              ok (quotient1, um)
            else ok (quotient1, quotient0)) = ok (q, r) at h
          obtain ⟨hschool_eq, hk_lt⟩ := hschool
          dsimp only at hschool_eq hk_lt
          have hval_d_word0 : val256 d = word d 0 := by
            have hndvs_val : ndvs.val = 1 := by rw [hndvs1]; rfl
            rw [word_eq_div_mod d 0 (by norm_num)]
            simp [Nat.mod_eq_of_lt (by
              have h1 : val256 d < 2^(64*ndvs.val) := hndvs_lt
              rw [hndvs_val] at h1
              simpa using h1)]
          have hq_eq : val256 quotient1 = val256 n / val256 d := by
            rw [hval_d_word0]
            have hle : val256 quotient1 * word d 0 ≤ val256 n := by omega
            have hlt : val256 n < (val256 quotient1 + 1) * word d 0 := by
              have hfact : (val256 quotient1 + 1) * word d 0 =
                  val256 quotient1 * word d 0 + word d 0 := by ring
              omega
            exact (Nat.div_eq_of_lt_le hle hlt).symm
          have hk_eq : k.val = val256 n % val256 d := by
            rw [hval_d_word0]
            have hdecomp := Nat.div_add_mod (val256 n) (word d 0)
            have hcomm : word d 0 * (val256 n / word d 0) =
                val256 quotient1 * word d 0 := by
              rw [hval_d_word0] at hq_eq
              rw [← hq_eq]
              ring
            omega
          by_cases hret : return_remainder
          · rw [if_pos hret] at h
            obtain ⟨um, hum, h⟩ := spec_bind_ok (new_spec 0#u128 k) h
            simp only [ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp [hum, hq_eq, hk_eq, hret]
          · have hret_false : return_remainder = false := by
              cases return_remainder with
              | false => rfl
              | true => exact absurd rfl hret
            rw [if_neg (by simp [hret_false])] at h
            simp only [ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp [hquotient0, hq_eq, hret_false]
        · rw [if_neg hndvs1] at h
          have ht2 : 2 ≤ ndvs.val := by
            by_contra hcon
            apply hndvs1
            apply UScalar.eq_of_val_eq
            show ndvs.val = 1
            clear * - hcon hndvs_pos
            omega
          have hndvd_ge3 : 3 ≤ ndvd.val := by
            have : ¬ ndvd.val < 3 := hndvd_lt3
            omega
          obtain ⟨i, hi, h⟩ := spec_bind_ok
            (usize_sub_spec' (a := ndvs) (b := 1#usize)
              (by show (1:ℕ) ≤ ndvs.val; omega)) h
          have hi_val : i.val = ndvs.val - 1 := by
            have h1v : (1#usize).val = 1 := rfl
            omega
          obtain ⟨i1, hi1, h⟩ := spec_bind_ok
            (get_word_spec d i (by omega)) h
          rw [hi_val] at hi1
          have htop_pos : 0 < word d (ndvs.val - 1) := by
            rw [word_eq_div_mod d (ndvs.val - 1) (by omega)]
            have hge := hndvs_ge hndvs_pos
            have hdiv_pos : 0 < val256 d / 2^(64*(ndvs.val-1)) :=
              Nat.div_pos hge (by positivity)
            have hdiv_lt : val256 d / 2^(64*(ndvs.val-1)) < 2^64 := by
              apply Nat.div_lt_of_lt_mul
              have hpow : 2^(64*(ndvs.val-1)) * 2^64 = 2^(64*ndvs.val) := by
                rw [← pow64_succ]
                congr 2
                omega
              omega
            rw [Nat.mod_eq_of_lt hdiv_lt]
            exact hdiv_pos
          obtain ⟨s, hs, h⟩ := spec_bind_ok
            (leading_zeros_spec i1 (by rw [hi1]; omega)) h
          obtain ⟨hs_lt, hs_ge, hs_lt_top⟩ := hs
          rw [hi1] at hs_ge hs_lt_top
          obtain ⟨i2, hi2, h⟩ := spec_bind_ok
            (usize_sub_spec' (a := ndvd) (b := 1#usize)
              (by show (1:ℕ) ≤ ndvd.val; omega)) h
          have hi2_val : i2.val = ndvd.val - 1 := by
            have h1v : (1#usize).val = 1 := rfl
            omega
          obtain ⟨i3, hi3, h⟩ := spec_bind_ok
            (get_word_spec n i2 (by omega)) h
          rw [hi2_val] at hi3
          have htopn_pos : 0 < word n (ndvd.val - 1) := by
            rw [word_eq_div_mod n (ndvd.val - 1) (by omega)]
            have hge := hndvd_ge hndvd_pos
            have hdiv_pos : 0 < val256 n / 2^(64*(ndvd.val-1)) :=
              Nat.div_pos hge (by positivity)
            have hdiv_lt : val256 n / 2^(64*(ndvd.val-1)) < 2^64 := by
              apply Nat.div_lt_of_lt_mul
              have hpow : 2^(64*(ndvd.val-1)) * 2^64 = 2^(64*ndvd.val) := by
                rw [← pow64_succ]
                congr 2
                omega
              omega
            rw [Nat.mod_eq_of_lt hdiv_lt]
            exact hdiv_pos
          obtain ⟨b, hb, h⟩ := spec_bind_ok
            (leading_zeros_spec i3 (by rw [hi3]; omega)) h
          obtain ⟨hb_lt, hb_ge, hb_lt_top⟩ := hb
          rw [hi3] at hb_ge hb_lt_top
          obtain ⟨⟨dividend1, carrySpace⟩, hpair_eq, hpair⟩ := spec_exists_eq
            (show (if ndvd = math.u256_math.NUM_WORDS then
                if b < s then do
                  let i4 ← Array.index_usize n.items i2
                  let i5 ← math.u256_math.U64_RESOLUTION - s
                  let dividend_carry_space1 ← i4 >>> i5
                  ok (n, dividend_carry_space1)
                else ok (n, 0#u64)
              else ok (n, 0#u64)) ⦃ p => p.1 = n ∧
                p.2.val = (if ndvd.val = 4 ∧ b.val < s.val then
                  word n 3 / 2^(64 - s.val) else 0) ⦄ by
              by_cases hndvd4 : ndvd.val = 4
              · have hndvd_eq : ndvd = math.u256_math.NUM_WORDS := by
                  apply UScalar.eq_of_val_eq
                  simp [hndvd4, math.u256_math.NUM_WORDS]
                rw [if_pos hndvd_eq]
                by_cases hbs : b.val < s.val
                · have hbs' : b < s := hbs
                  rw [if_pos hbs']
                  refine Aeneas.Std.WP.spec_bind
                    (show Array.index_usize n.items i2 ⦃ z =>
                        z.val = word n 3 ⦄ by
                      obtain ⟨a1,a2,a3,a4,harr⟩ := words4 n
                      unfold Array.index_usize
                      simp [harr, hi2_val, hndvd4, word]) ?_
                  intro i4 hi4
                  refine Aeneas.Std.WP.spec_bind
                    (show (math.u256_math.U64_RESOLUTION - s) ⦃ z =>
                        z.val = 64 - s.val ⦄ by
                      unfold math.u256_math.U64_RESOLUTION
                      have hstep32_lo_u128_spec := @lo_u128_spec
                      have hstep32_lo_spec := @lo_spec
                      have hstep32_hi_spec := @hi_spec
                      have hstep32_hi_lo_spec := @hi_lo_spec
                      have hstep32_new_spec := @new_spec
                      have hstep32_copy_spec := @copy_spec
                      have hstep32_get_word_spec := @get_word_spec
                      have hstep32_get_word_u128_spec := @get_word_u128_spec
                      have hstep32_update_word_spec := @update_word_spec
                      have hstep32_rev_range_next_spec := @rev_range_next_spec
                      have hstep32_num_words_spec := @num_words_spec
                      step*) ?_
                  intro i5 hi5
                  refine Aeneas.Std.WP.spec_bind
                    (show (i4 >>> i5) ⦃ z =>
                        z.val = word n 3 / 2^(64 - s.val) ⦄ by
                      have hstep33_lo_u128_spec := @lo_u128_spec
                      have hstep33_lo_spec := @lo_spec
                      have hstep33_hi_spec := @hi_spec
                      have hstep33_hi_lo_spec := @hi_lo_spec
                      have hstep33_new_spec := @new_spec
                      have hstep33_copy_spec := @copy_spec
                      have hstep33_get_word_spec := @get_word_spec
                      have hstep33_get_word_u128_spec := @get_word_u128_spec
                      have hstep33_update_word_spec := @update_word_spec
                      have hstep33_rev_range_next_spec := @rev_range_next_spec
                      have hstep33_num_words_spec := @num_words_spec
                      step*) ?_
                  intro carry1 hcarry1
                  simp only [WP.spec_ok]
                  refine ⟨trivial, ?_⟩
                  rw [hcarry1, if_pos ⟨hndvd4, hbs⟩]
                · have hbs' : ¬ b < s := fun hcon => hbs hcon
                  rw [if_neg hbs']
                  simp only [WP.spec_ok]
                  refine ⟨trivial, ?_⟩
                  rw [if_neg (by omega)]
                  rfl
              · have hndvd_ne : ¬ ndvd = math.u256_math.NUM_WORDS := by
                  intro hcon
                  apply hndvd4
                  have : ndvd.val = 4 := by
                    rw [hcon]
                    simp [math.u256_math.NUM_WORDS]
                  exact this
                rw [if_neg hndvd_ne]
                simp only [WP.spec_ok]
                refine ⟨trivial, ?_⟩
                rw [if_neg (by omega)]
                rfl)
          rw [hpair_eq] at h
          simp only [Bind.bind, bind_ok] at h
          obtain ⟨hdividend1, hcarrySpace⟩ := hpair
          change dividend1 = n at hdividend1
          rw [hdividend1] at h
          clear hdividend1 hpair_eq
          change (do
            let dividend2 ← math.u256_math.U256Muldiv.shift_left n s
            let divisor1 ← math.u256_math.U256Muldiv.shift_left d s
            let i4 ← ndvd - ndvs
            let i5 ← i4 + 1#usize
            let iter ←
              core.iter.traits.iterator.Iterator.rev.trait_default
                (core.iter.traits.iterator.IteratorRange
                core.iter.range.StepUsize)
                (core.ops.range.Range.Insts.DoubleEndedIterator
                core.iter.range.StepUsize) ⟨0#usize, i5⟩
            let (dividend3, quotient1) ←
              math.u256_math.U256Muldiv.div_loop1 iter divisor1 dividend2
                quotient0 ndvs carrySpace
            if return_remainder = true then do
              let dividend4 ← math.u256_math.U256Muldiv.shift_right dividend3 s
              ok (quotient1, dividend4)
            else ok (quotient1, quotient0)) = ok (q, r) at h
          obtain ⟨dividend2, hdividend2, h⟩ := spec_bind_ok
            (shift_left_spec n s hs_lt) h
          obtain ⟨divisor1, hdivisor1, h⟩ := spec_bind_ok
            (shift_left_spec d s hs_lt) h
          obtain ⟨i4, hi4, h⟩ := spec_bind_ok
            (usize_sub_spec' (a := ndvd) (b := ndvs) (by omega)) h
          have hi4_val : i4.val = ndvd.val - ndvs.val := hi4
          obtain ⟨i5, hi5, h⟩ := spec_bind_ok
            (usize_add_spec' (a := i4) (b := 1#usize) (by
              have h1v : (1#usize).val = 1 := rfl
              omega)) h
          have hi5_val : i5.val = ndvd.val - ndvs.val + 1 := by
            have h1v : (1#usize).val = 1 := rfl
            omega
          obtain ⟨iter, hiter, h⟩ := spec_bind_ok
            (show core.iter.traits.iterator.Iterator.rev.trait_default
                (core.iter.traits.iterator.IteratorRange
                core.iter.range.StepUsize)
                (core.ops.range.Range.Insts.DoubleEndedIterator
                core.iter.range.StepUsize)
                ⟨0#usize, i5⟩ ⦃ z =>
                z.iter.start.val = 0 ∧
                z.iter.end.val = ndvd.val - ndvs.val + 1 ⦄ by
              apply Aeneas.Std.WP.spec_mono
                (core.iter.traits.iterator.Iterator.rev.trait_default.spec _ _ _)
              intro z hz
              simp [hz, hi5_val]) h
          obtain ⟨hiter_start, hiter_end⟩ := hiter
          obtain ⟨⟨dividend3, quotient1⟩, hloop_eq, h⟩ := bind_ok_inv h
          change (if return_remainder = true then do
              let dividend4 ← math.u256_math.U256Muldiv.shift_right dividend3 s
              ok (quotient1, dividend4)
            else ok (quotient1, quotient0)) = ok (q, r) at h
          -- Normalization facts
          have htop_decomp : val256 d =
              word d (ndvs.val - 1) * 2^(64*(ndvs.val-1)) +
                val256 d % 2^(64*(ndvs.val-1)) := by
            have hdiv_eq : val256 d / 2^(64*(ndvs.val-1)) =
                word d (ndvs.val - 1) := by
              rw [word_eq_div_mod d (ndvs.val - 1) (by omega)]
              have hdiv_lt : val256 d / 2^(64*(ndvs.val-1)) < 2^64 := by
                apply Nat.div_lt_of_lt_mul
                have hpow : 2^(64*(ndvs.val-1)) * 2^64 =
                    2^(64*ndvs.val) := by
                  rw [← pow64_succ]
                  congr 2
                  omega
                omega
              rw [Nat.mod_eq_of_lt hdiv_lt]
            have h := Nat.div_add_mod (val256 d) (2^(64*(ndvs.val-1)))
            rw [hdiv_eq] at h
            have hcomm : 2^(64*(ndvs.val-1)) * word d (ndvs.val - 1) =
                word d (ndvs.val - 1) * 2^(64*(ndvs.val-1)) := by ring
            omega
          have hlow_lt : val256 d % 2^(64*(ndvs.val-1)) <
              2^(64*(ndvs.val-1)) := Nat.mod_lt _ (by positivity)
          have hVeq : val256 divisor1 = val256 d * 2^s.val := by
            rw [hdivisor1, Nat.mod_eq_of_lt]
            have h1 : val256 d * 2^s.val < 2^(64*ndvs.val) := by
              have htop_le : word d (ndvs.val - 1) ≤ 2^(64 - s.val) - 1 := by
                omega
              have hscaled1 : word d (ndvs.val - 1) *
                  2^(64*(ndvs.val-1)) * 2^s.val ≤
                  (2^(64 - s.val) - 1) * 2^(64*(ndvs.val-1)) * 2^s.val :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ htop_le)
              have hscaled2 : val256 d % 2^(64*(ndvs.val-1)) * 2^s.val <
                  2^(64*(ndvs.val-1)) * 2^s.val :=
                (Nat.mul_lt_mul_right (by positivity)).mpr hlow_lt
              have hfact : (2^(64 - s.val) - 1) *
                  2^(64*(ndvs.val-1)) * 2^s.val +
                  2^(64*(ndvs.val-1)) * 2^s.val = 2^(64*ndvs.val) := by
                have hpow1 : 2^(64 - s.val) * 2^s.val = 2^64 := by
                  rw [← pow_add]
                  congr 1
                  omega
                have hpow2 : 2^(64*(ndvs.val-1)) * 2^64 =
                    2^(64*ndvs.val) := by
                  rw [← pow64_succ]
                  congr 2
                  omega
                have hpos : 0 < (2:ℕ)^(64 - s.val) := by positivity
                calc (2^(64 - s.val) - 1) * 2^(64*(ndvs.val-1)) * 2^s.val +
                      2^(64*(ndvs.val-1)) * 2^s.val
                    = 2^(64 - s.val) * 2^(64*(ndvs.val-1)) * 2^s.val := by
                      have h1 : (2^(64 - s.val) - 1) + 1 = 2^(64 - s.val) := by
                        omega
                      have h2 : (2^(64 - s.val) - 1) * 2^(64*(ndvs.val-1)) *
                          2^s.val + 2^(64*(ndvs.val-1)) * 2^s.val =
                          ((2^(64 - s.val) - 1) + 1) *
                            2^(64*(ndvs.val-1)) * 2^s.val := by ring
                      rw [h2, h1]
                  _ = 2^(64*ndvs.val) := by
                      have hcomm : 2^(64 - s.val) * 2^(64*(ndvs.val-1)) *
                          2^s.val = 2^(64*(ndvs.val-1)) *
                            (2^(64 - s.val) * 2^s.val) := by ring
                      rw [hcomm, hpow1, hpow2]
              have hDscaled : val256 d * 2^s.val =
                  word d (ndvs.val - 1) * 2^(64*(ndvs.val-1)) * 2^s.val +
                    val256 d % 2^(64*(ndvs.val-1)) * 2^s.val := by
                conv_lhs => rw [htop_decomp]
                ring
              omega
            have h2 : (2:ℕ)^(64*ndvs.val) ≤ 2^256 := by
              apply Nat.pow_le_pow_right (by norm_num)
              omega
            omega
          have hVhi : val256 divisor1 < 2^(64*ndvs.val) := by
            rw [hVeq]
            have htop_le : word d (ndvs.val - 1) ≤ 2^(64 - s.val) - 1 := by
              omega
            have hscaled1 : word d (ndvs.val - 1) *
                2^(64*(ndvs.val-1)) * 2^s.val ≤
                (2^(64 - s.val) - 1) * 2^(64*(ndvs.val-1)) * 2^s.val :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ htop_le)
            have hscaled2 : val256 d % 2^(64*(ndvs.val-1)) * 2^s.val <
                2^(64*(ndvs.val-1)) * 2^s.val :=
              (Nat.mul_lt_mul_right (by positivity)).mpr hlow_lt
            have hfact : (2^(64 - s.val) - 1) *
                2^(64*(ndvs.val-1)) * 2^s.val +
                2^(64*(ndvs.val-1)) * 2^s.val = 2^(64*ndvs.val) := by
              have hpow1 : 2^(64 - s.val) * 2^s.val = 2^64 := by
                rw [← pow_add]
                congr 1
                omega
              have hpow2 : 2^(64*(ndvs.val-1)) * 2^64 =
                  2^(64*ndvs.val) := by
                rw [← pow64_succ]
                congr 2
                omega
              have hpos : 0 < (2:ℕ)^(64 - s.val) := by positivity
              calc (2^(64 - s.val) - 1) * 2^(64*(ndvs.val-1)) * 2^s.val +
                    2^(64*(ndvs.val-1)) * 2^s.val
                  = 2^(64 - s.val) * 2^(64*(ndvs.val-1)) * 2^s.val := by
                    have h1 : (2^(64 - s.val) - 1) + 1 = 2^(64 - s.val) := by
                      omega
                    have h2 : (2^(64 - s.val) - 1) * 2^(64*(ndvs.val-1)) *
                        2^s.val + 2^(64*(ndvs.val-1)) * 2^s.val =
                        ((2^(64 - s.val) - 1) + 1) *
                          2^(64*(ndvs.val-1)) * 2^s.val := by ring
                    rw [h2, h1]
                _ = 2^(64*ndvs.val) := by
                    have hcomm : 2^(64 - s.val) * 2^(64*(ndvs.val-1)) *
                        2^s.val = 2^(64*(ndvs.val-1)) *
                          (2^(64 - s.val) * 2^s.val) := by ring
                    rw [hcomm, hpow1, hpow2]
            have hDscaled : val256 d * 2^s.val =
                word d (ndvs.val - 1) * 2^(64*(ndvs.val-1)) * 2^s.val +
                  val256 d % 2^(64*(ndvs.val-1)) * 2^s.val := by
              conv_lhs => rw [htop_decomp]
              ring
            omega
          have hVlo : 2^(64*ndvs.val) / 2 ≤ val256 divisor1 := by
            rw [hVeq]
            have hscaled : 2^(63 - s.val) * 2^(64*(ndvs.val-1)) * 2^s.val ≤
                val256 d * 2^s.val := by
              have h1 : word d (ndvs.val - 1) * 2^(64*(ndvs.val-1)) ≤
                  val256 d := by omega
              have h2 : 2^(63 - s.val) * 2^(64*(ndvs.val-1)) ≤
                  word d (ndvs.val - 1) * 2^(64*(ndvs.val-1)) :=
                Nat.mul_le_mul_right _ hs_ge
              exact Nat.mul_le_mul_right _ (le_trans h2 h1)
            have hfact : 2^(63 - s.val) * 2^(64*(ndvs.val-1)) * 2^s.val =
                2^(64*ndvs.val) / 2 := by
              have hpow1 : 2^(63 - s.val) * 2^s.val = 2^63 := by
                rw [← pow_add]
                congr 1
                omega
              have hpow2 : 2^(64*ndvs.val) =
                  (2^63 * 2^(64*(ndvs.val-1))) * 2 := by
                have h1 : 2^(64*ndvs.val) =
                    2^(64*(ndvs.val-1)) * 2^64 := by
                  rw [← pow64_succ]
                  congr 2
                  omega
                rw [h1]
                ring
              rw [hpow2, Nat.mul_div_cancel _ (by norm_num)]
              have hcomm : 2^(63 - s.val) * 2^(64*(ndvs.val-1)) * 2^s.val =
                  (2^(63 - s.val) * 2^s.val) * 2^(64*(ndvs.val-1)) := by
                ring
              rw [hcomm, hpow1]
            omega
          have hEeq : carrySpace.val * 2^256 + val256 dividend2 =
              val256 n * 2^s.val := by
            by_cases hcarry_case : ndvd.val = 4 ∧ b.val < s.val
            · rw [hcarrySpace, if_pos hcarry_case, hdividend2]
              have htopn_decomp : val256 n =
                  word n 3 * 2^192 + val256 n % 2^192 := by
                have hdiv_eq : val256 n / 2^192 = word n 3 := by
                  rw [word_eq_div_mod n 3 (by norm_num)]
                  have hdiv_lt : val256 n / 2^192 < 2^64 := by
                    apply Nat.div_lt_of_lt_mul
                    have h1 : val256 n < 2^256 := val256_lt n
                    norm_num at h1 ⊢
                    omega
                  show val256 n / 2^192 = (val256 n / 2^192) % 2^64
                  rw [Nat.mod_eq_of_lt hdiv_lt]
                have h := Nat.div_add_mod (val256 n) (2^192)
                rw [hdiv_eq] at h
                omega
              have hlow3_lt : val256 n % 2^192 < 2^192 :=
                Nat.mod_lt _ (by positivity)
              have hword3_decomp : word n 3 =
                  (word n 3 / 2^(64 - s.val)) * 2^(64 - s.val) +
                    word n 3 % 2^(64 - s.val) := by
                have h := Nat.div_add_mod (word n 3) (2^(64 - s.val))
                have hcomm : 2^(64 - s.val) * (word n 3 / 2^(64 - s.val)) =
                    (word n 3 / 2^(64 - s.val)) * 2^(64 - s.val) := by ring
                omega
              have hrem_lt : word n 3 % 2^(64 - s.val) < 2^(64 - s.val) :=
                Nat.mod_lt _ (by positivity)
              have hmod_eq : (val256 n * 2^s.val) % 2^256 =
                  (word n 3 % 2^(64 - s.val)) * 2^s.val * 2^192 +
                    (val256 n % 2^192) * 2^s.val := by
                have hscaled : val256 n * 2^s.val =
                    (word n 3 / 2^(64 - s.val)) * 2^256 +
                      ((word n 3 % 2^(64 - s.val)) * 2^s.val * 2^192 +
                        (val256 n % 2^192) * 2^s.val) := by
                  conv_lhs => rw [htopn_decomp, hword3_decomp]
                  have hpow : 2^(64 - s.val) * 2^s.val = 2^64 := by
                    rw [← pow_add]
                    congr 1
                    omega
                  nlinarith [hpow]
                rw [hscaled, add_comm, mul_comm (word n 3 / 2^(64 - s.val)) (2^256), Nat.add_mul_mod_self_left]
                apply Nat.mod_eq_of_lt
                have h1 : (word n 3 % 2^(64 - s.val)) * 2^s.val * 2^192 <
                      2^64 * 2^192 := by
                  have h2 : (word n 3 % 2^(64 - s.val)) * 2^s.val < 2^64 := by
                    have hpow : 2^(64 - s.val) * 2^s.val = 2^64 := by
                      rw [← pow_add]
                      congr 1
                      omega
                    have hmul := (Nat.mul_lt_mul_right (show 0 < 2^s.val by positivity)).mpr hrem_lt
                    omega
                  exact (Nat.mul_lt_mul_right (by positivity)).mpr h2
                have h2 : (val256 n % 2^192) * 2^s.val <
                    2^192 * 2^64 := by
                  have h3 : (2:ℕ)^s.val < 2^64 :=
                    Nat.pow_lt_pow_right (by norm_num) hs_lt
                  exact Nat.mul_lt_mul'' hlow3_lt h3
                have hpow : 2^(64 - s.val) * 2^s.val = 2^64 := by
                  rw [← pow_add]
                  congr 1
                  omega
                exact keyRemBound hrem_lt hpow hlow3_lt
                  (Nat.pow_lt_pow_right (by norm_num) hs_lt) (by positivity)
              rw [hmod_eq]
              have hscaled : val256 n * 2^s.val =
                  (word n 3 / 2^(64 - s.val)) * 2^256 +
                    ((word n 3 % 2^(64 - s.val)) * 2^s.val * 2^192 +
                      (val256 n % 2^192) * 2^s.val) := by
                conv_lhs => rw [htopn_decomp, hword3_decomp]
                have hpow : 2^(64 - s.val) * 2^s.val = 2^64 := by
                  rw [← pow_add]
                  congr 1
                  omega
                nlinarith [hpow]
              omega
            · rw [hcarrySpace, if_neg hcarry_case, hdividend2]
              simp only [zero_mul, zero_add]
              apply Nat.mod_eq_of_lt
              by_cases hndvd4 : ndvd.val = 4
              · have hbs : s.val ≤ b.val := by omega
                have htopn_lt : word n 3 < 2^(64 - s.val) := by
                  have h1 : word n 3 < 2^(64 - b.val) := by
                    have hidx : ndvd.val - 1 = 3 := by omega
                    rw [hidx] at hb_lt_top
                    exact hb_lt_top
                  have h2 : (2:ℕ)^(64 - b.val) ≤ 2^(64 - s.val) :=
                    Nat.pow_le_pow_right (by norm_num) (by omega)
                  omega
                have htopn_decomp : val256 n =
                    word n 3 * 2^192 + val256 n % 2^192 := by
                  have hdiv_eq : val256 n / 2^192 = word n 3 := by
                    rw [word_eq_div_mod n 3 (by norm_num)]
                    have hdiv_lt : val256 n / 2^192 < 2^64 := by
                      apply Nat.div_lt_of_lt_mul
                      have h1 : val256 n < 2^256 := val256_lt n
                      norm_num at h1 ⊢
                      omega
                    show val256 n / 2^192 = (val256 n / 2^192) % 2^64
                    rw [Nat.mod_eq_of_lt hdiv_lt]
                  have h := Nat.div_add_mod (val256 n) (2^192)
                  rw [hdiv_eq] at h
                  have hcomm : 2^192 * word n 3 = word n 3 * 2^192 := by ring
                  omega
                have hlow3_lt : val256 n % 2^192 < 2^192 :=
                  Nat.mod_lt _ (by positivity)
                have hscaled : val256 n * 2^s.val =
                    word n 3 * 2^s.val * 2^192 +
                      (val256 n % 2^192) * 2^s.val := by
                  conv_lhs => rw [htopn_decomp]
                  ring
                rw [hscaled]
                have h1 : word n 3 * 2^s.val * 2^192 < 2^64 * 2^192 := by
                  have h2 : word n 3 * 2^s.val < 2^64 := by
                    have hpow : 2^(64 - s.val) * 2^s.val = 2^64 := by
                      rw [← pow_add]
                      congr 1
                      omega
                    have hmul := (Nat.mul_lt_mul_right (show 0 < 2^s.val by positivity)).mpr htopn_lt
                    omega
                  exact (Nat.mul_lt_mul_right (by positivity)).mpr h2
                have h2 : (val256 n % 2^192) * 2^s.val < 2^192 * 2^64 := by
                  have h3 : (2:ℕ)^s.val < 2^64 :=
                    Nat.pow_lt_pow_right (by norm_num) hs_lt
                  exact Nat.mul_lt_mul'' hlow3_lt h3
                have hpow : 2^(64 - s.val) * 2^s.val = 2^64 := by
                  rw [← pow_add]
                  congr 1
                  omega
                exact keyRemBound htopn_lt hpow hlow3_lt
                  (Nat.pow_lt_pow_right (by norm_num) hs_lt) (by positivity)
              · have hn_lt : val256 n < 2^192 := by
                  have h1 : (2:ℕ)^(64*ndvd.val) ≤ 2^192 := by
                    apply Nat.pow_le_pow_right (by norm_num)
                    omega
                  omega
                have hs_pow : (2:ℕ)^s.val < 2^64 :=
                  Nat.pow_lt_pow_right (by norm_num) hs_lt
                have hmul := Nat.mul_lt_mul'' hn_lt hs_pow
                norm_num at hmul ⊢
                omega
          have hElt : carrySpace.val * 2^256 + val256 dividend2 <
              val256 divisor1 * 2^(64*(ndvd.val - ndvs.val + 1)) := by
            rw [hEeq, hVeq]
            have h1 : val256 n < val256 d *
                2^(64*(ndvd.val - ndvs.val + 1)) := by
              have hge := hndvs_ge hndvs_pos
              have hscaled : 2^(64*(ndvs.val-1)) *
                  2^(64*(ndvd.val - ndvs.val + 1)) ≤
                  val256 d * 2^(64*(ndvd.val - ndvs.val + 1)) :=
                Nat.mul_le_mul_right _ hge
              have hpow : 2^(64*(ndvs.val-1)) *
                  2^(64*(ndvd.val - ndvs.val + 1)) = 2^(64*ndvd.val) := by
                rw [← pow64_add]
                congr 2
                omega
              omega
            have hfact : val256 d * 2^s.val *
                2^(64*(ndvd.val - ndvs.val + 1)) =
                (val256 d * 2^(64*(ndvd.val - ndvs.val + 1))) * 2^s.val := by
              ring
            rw [hfact]
            exact (Nat.mul_lt_mul_right (by positivity)).mpr h1
          have hQwords : ∀ idx : ℕ, idx < ndvd.val - ndvs.val + 1 →
              word quotient0 idx = 0 := by
            intro idx hidx
            rw [word_eq_div_mod quotient0 idx (by omega), hquotient0]
            simp
          obtain ⟨carry', hE'lt, hEqOuter, -⟩ :=
            div_loop1_ok (ndvd.val - ndvs.val + 1) ndvs.val iter
              hiter_start hiter_end (by omega) ht2 hndvs_le
              divisor1 dividend2 quotient0 ndvs rfl carrySpace
              hVlo hVhi hElt hQwords dividend3 quotient1 hloop_eq
          rw [hEeq, hVeq, hquotient0] at hEqOuter
          simp at hEqOuter
          have hE'lt' : carry'.val * 2^256 + val256 dividend3 <
              val256 d * 2^s.val := by
            rwa [hVeq] at hE'lt
          obtain ⟨hQeq, hE'eq⟩ := keyScaledDiv (by positivity) hd_pos
            hEqOuter hE'lt'
          by_cases hret : return_remainder
          · rw [if_pos hret] at h
            obtain ⟨dividend4, hdividend4, h⟩ := spec_bind_ok
              (shift_right_spec dividend3 s hs_lt) h
            simp only [ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hcarry'0 : carry'.val = 0 := by
              apply carry_eq_zero_of_lt
              have h1 : val256 d * 2^s.val < 2^256 := by
                rw [← hVeq]
                have h2 : val256 divisor1 < 2^(64*ndvs.val) := hVhi
                have h3 : (2:ℕ)^(64*ndvs.val) ≤ 2^256 := by
                  apply Nat.pow_le_pow_right (by norm_num)
                  omega
                exact lt_of_lt_of_le h2 h3
              exact lt_trans hE'lt' h1
            have hrem_eq : val256 dividend4 = val256 n % val256 d := by
              rw [hdividend4]
              have hval3 : val256 dividend3 = (val256 n % val256 d) * 2^s.val := by
                rw [hcarry'0] at hE'eq
                simp only [zero_mul, zero_add] at hE'eq
                exact hE'eq
              rw [hval3, Nat.mul_div_cancel _ (by positivity)]
            simp [hQeq, hrem_eq, hret]
          · have hret_false : return_remainder = false := by
              cases return_remainder with
              | false => rfl
              | true => exact absurd rfl hret
            rw [if_neg (by simp [hret_false])] at h
            simp only [ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp [hquotient0, hQeq, hret_false]

lemma val256_eq_foldr (x : U256) :
    val256 x = x.items.val.foldr
      (fun (w : Aeneas.Std.U64) (acc : Nat) => w.val + 2 ^ 64 * acc) 0 := by
  obtain ⟨a, b, c, d, hw⟩ := words4 x
  simp [val256, word, hw]
  ring

end B030

theorem orca_whirlpool_math.math.u256_math.U256Muldiv.div_ok_spec
    (n d q r : orca_whirlpool_math.math.u256_math.U256Muldiv) (return_remainder : Bool)
    (h : orca_whirlpool_math.math.u256_math.U256Muldiv.div n d return_remainder =
      Aeneas.Std.Result.ok (q, r)) :
    let v : orca_whirlpool_math.math.u256_math.U256Muldiv → Nat :=
      fun x => x.items.val.foldr (fun (w : Aeneas.Std.U64) (acc : Nat) => w.val + 2 ^ 64 * acc) 0
    v q = v n / v d ∧ v r = (if return_remainder then v n % v d else 0) := by
  have hval := B030.div_val_spec n d q r return_remainder h
  simp only [← B030.val256_eq_foldr]
  exact hval
