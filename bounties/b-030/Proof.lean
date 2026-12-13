import OrcaWhirlpoolMath

set_option maxHeartbeats 800000

namespace PreProofB030

open Aeneas Aeneas.Std Result ControlFlow
open orca_whirlpool_math

/-! ### Value interpretation of U256Muldiv -/

def wordVal (x : math.u256_math.U256Muldiv) (i : Nat) : Nat :=
  (x.items.val.getD i 0#u64).val

def u256Val (x : math.u256_math.U256Muldiv) : Nat :=
  wordVal x 0 + wordVal x 1 * 2 ^ 64 + wordVal x 2 * 2 ^ 128 + wordVal x 3 * 2 ^ 192

def extWord (x : math.u256_math.U256Muldiv) (c : Std.U64) (i : Nat) : Nat :=
  if i < 4 then wordVal x i else if i = 4 then c.val else 0

def extVal (x : math.u256_math.U256Muldiv) (c : Std.U64) : Nat :=
  u256Val x + c.val * 2 ^ 256

/-! ### Result monad and loop induction helpers -/

theorem bind_ok_iff {α β : Type} (m : Result α) (f : α → Result β) (y : β) :
    (Aeneas.Std.bind m f) = Result.ok y ↔ ∃ x, m = Result.ok x ∧ f x = Result.ok y := by
  induction m using Result.cases with
  | ret x => simp
  | vis eff k => simp
  | div => simp

theorem mbind_ok_iff {α β : Type} (m : Result α) (f : α → Result β) (y : β) :
    (Bind.bind m f) = Result.ok y ↔ ∃ x, m = Result.ok x ∧ f x = Result.ok y :=
  bind_ok_iff m f y

theorem bind_pair_ok_iff {α β γ : Type} (m : Result (α × β)) (f : α → β → Result γ) (y : γ) :
    (Aeneas.Std.bind m fun p => let (a, b) := p; f a b) = Result.ok y ↔
      ∃ a b, m = Result.ok (a, b) ∧ f a b = Result.ok y := by
  rw [bind_ok_iff]
  constructor
  · rintro ⟨⟨a, b⟩, hm, hf⟩; exact ⟨a, b, hm, hf⟩
  · rintro ⟨a, b, hm, hf⟩; exact ⟨(a, b), hm, hf⟩

/-! ### Scalar arithmetic .ok helpers -/

theorem uscalar_tryMk_ok {ty : UScalarTy} (n : Nat) (y : UScalar ty)
    (h : UScalar.tryMk ty n = Result.ok y) :
    n < 2 ^ ty.numBits ∧ y.val = n := by
  unfold UScalar.tryMk UScalar.tryMkOpt at h
  by_cases hlt : n < 2 ^ ty.numBits
  · simp [hlt] at h
    subst h
    exact ⟨hlt, by simp [UScalar.ofNatCore_val_eq]⟩
  · simp [hlt] at h

theorem uscalar_add_ok {ty : UScalarTy} (a b c : UScalar ty)
    (h : a + b = Result.ok c) :
    a.val + b.val < 2 ^ ty.numBits ∧ c.val = a.val + b.val := by
  exact uscalar_tryMk_ok (a.val + b.val) c h

theorem uscalar_sub_ok {ty : UScalarTy} (a b c : UScalar ty)
    (h : a - b = Result.ok c) :
    b.val ≤ a.val ∧ c.val = a.val - b.val := by
  simp only [HSub.hSub, UScalar.sub] at h
  by_cases hlt : a.val < b.val
  · simp [hlt] at h
  · simp only [hlt, ↓reduceIte, Result.ok.injEq] at h
    subst h
    refine ⟨by omega, ?_⟩
    have ha := a.hBounds
    change (BitVec.ofNat ty.numBits (a.val - b.val)).toNat = a.val - b.val
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)

theorem uscalar_mul_ok {ty : UScalarTy} (a b c : UScalar ty)
    (h : a * b = Result.ok c) :
    a.val * b.val < 2 ^ ty.numBits ∧ c.val = a.val * b.val := by
  exact uscalar_tryMk_ok (a.val * b.val) c h

theorem uscalar_div_ok {ty : UScalarTy} (a b c : UScalar ty)
    (h : a / b = Result.ok c) :
    b.val ≠ 0 ∧ c.val = a.val / b.val := by
  simp only [HDiv.hDiv, UScalar.div] at h
  by_cases h0 : b.bv = 0#ty.numBits
  · simp [h0] at h
  · simp [h0] at h
    subst h
    refine ⟨?_, by change (a.bv / b.bv).toNat = a.bv.toNat / b.bv.toNat; exact BitVec.toNat_udiv⟩
    intro hb0
    apply h0
    apply BitVec.eq_of_toNat_eq
    simp [hb0]

theorem uscalar_rem_ok {ty : UScalarTy} (a b c : UScalar ty)
    (h : a % b = Result.ok c) :
    b.val ≠ 0 ∧ c.val = a.val % b.val := by
  simp only [HMod.hMod, UScalar.rem] at h
  by_cases hne : (b.val != 0) = true
  · simp only [hne, ↓reduceIte, Result.ok.injEq] at h
    subst h
    refine ⟨?_, by change (a.bv % b.bv).toNat = a.bv.toNat % b.bv.toNat; exact BitVec.toNat_umod⟩
    intro hb0
    simp [hb0] at hne
  · simp [hne] at h

theorem uscalar_shr_ok {ty ty' : UScalarTy} (a : UScalar ty) (s : UScalar ty') (c : UScalar ty)
    (h : a >>> s = .ok c) :
    s.val < ty.numBits ∧ c.val = a.val / 2 ^ s.val := by
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_UScalar, UScalar.shiftRight] at h
  split at h
  · simp only [Result.ok.injEq] at h; subst h
    refine ⟨by assumption, ?_⟩
    change (a.bv >>> s.val).toNat = a.bv.toNat / 2 ^ s.val
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  · simp at h

theorem uscalar_shl_ok {ty ty' : UScalarTy} (a : UScalar ty) (s : UScalar ty') (c : UScalar ty)
    (h : a <<< s = .ok c) :
    s.val < ty.numBits ∧ c.val = (a.val * 2 ^ s.val) % 2 ^ ty.numBits := by
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft] at h
  split at h
  · simp only [Result.ok.injEq] at h; subst h
    refine ⟨by assumption, ?_⟩
    change (a.bv <<< s.val).toNat = (a.bv.toNat * 2 ^ s.val) % 2 ^ ty.numBits
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  · simp at h

theorem massert_ok_iff (b : Prop) [Decidable b] (u : Unit) :
    massert b = .ok u ↔ b := by
  unfold massert
  by_cases h : b <;> simp [h]

theorem loop_ok_inv {α β : Type}
    (measure : α → Nat) (inv : α → Prop) (post : β → Prop)
    (body : α → Result (ControlFlow α β)) :
    (∀ x, inv x →
      (∀ y, body x = .ok (.done y) → post y) ∧
      (∀ x', body x = .ok (.cont x') → inv x' ∧ measure x' < measure x)) →
    ∀ x y, inv x → loop body x = .ok y → post y := by
  intro hbody x y hinv hloop
  suffices ∀ n x, measure x = n → inv x → loop body x = .ok y → post y from
    this (measure x) x rfl hinv hloop
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hmeas hinv hloop
    rw [loop] at hloop
    rw [bind_ok_iff] at hloop
    rcases hloop with ⟨r, hb, hr⟩
    cases r with
    | done z =>
      simp only [Result.ok.injEq] at hr
      subst hr
      exact (hbody x hinv).1 z hb
    | cont x' =>
      have ⟨hinv', hlt⟩ := (hbody x hinv).2 x' hb
      exact ih (measure x') (hmeas ▸ hlt) x' rfl hinv' hr

/-! ### Basic word and array lemmas -/

theorem wordVal_lt (x : math.u256_math.U256Muldiv) (i : Nat) :
    wordVal x i < 2 ^ 64 := by
  unfold wordVal
  exact (x.items.val.getD i 0#u64).hBounds

theorem wordVal_ge_four (x : math.u256_math.U256Muldiv) {i : Nat} (hi : 4 ≤ i) :
    wordVal x i = 0 := by
  unfold wordVal
  have hlen : x.items.val.length = 4 := x.items.property
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

theorem u256Val_lt (x : math.u256_math.U256Muldiv) :
    u256Val x < 2 ^ 256 := by
  unfold u256Val
  have h0 := wordVal_lt x 0
  have h1 := wordVal_lt x 1
  have h2 := wordVal_lt x 2
  have h3 := wordVal_lt x 3
  omega

theorem extWord_lt (x : math.u256_math.U256Muldiv) (c : Std.U64) (i : Nat) :
    extWord x c i < 2 ^ 64 := by
  unfold extWord
  split
  · exact wordVal_lt x i
  · split
    · exact c.hBounds
    · omega

theorem array_index_usize_ok (a : Array Std.U64 4#usize) (idx : Std.Usize) (w : Std.U64)
    (h : Array.index_usize a idx = .ok w) :
    idx.val < 4 ∧ w = a.val.getD idx.val 0#u64 := by
  unfold Array.index_usize at h
  have hlen : a.val.length = 4 := a.property
  by_cases hlt : idx.val < a.val.length
  · simp [List.getElem?_eq_getElem hlt] at h
    subst h
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rfl
  · simp [List.getElem?_eq_none (by omega : a.val.length ≤ idx.val)] at h

theorem array_update_ok (a a' : Array Std.U64 4#usize) (idx : Std.Usize) (v : Std.U64)
    (h : Array.update a idx v = .ok a') :
    idx.val < 4 ∧
    ∀ k, (a'.val.getD k 0#u64).val = if k = idx.val then v.val else (a.val.getD k 0#u64).val := by
  unfold Array.update at h
  have hlen : a.val.length = 4 := a.property
  by_cases hlt : idx.val < a.val.length
  · simp [List.getElem?_eq_getElem hlt] at h
    subst h
    refine ⟨by omega, fun k => ?_⟩
    by_cases hkl : k < 4
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      simp only [Array.from_val]
      have hlen' : (a.val.set idx.val v).length = 4 := by simp [hlen]
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some]
      by_cases hk : k = idx.val
      · subst hk; simp [List.getElem_set_self]
      · simp [hk, List.getElem_set_ne (Ne.symm hk)]
    · have hk : k ≠ idx.val := by omega
      simp only [hk, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      simp only [Array.from_val]
      rw [List.getElem?_eq_none (by simp [hlen]; omega), List.getElem?_eq_none (by omega)]
  · simp [List.getElem?_eq_none (by omega : a.val.length ≤ idx.val)] at h

theorem get_word_ok (x : math.u256_math.U256Muldiv) (idx : Std.Usize) (w : Std.U64)
    (h : math.u256_math.U256Muldiv.get_word x idx = .ok w) :
    idx.val < 4 ∧ w.val = wordVal x idx.val := by
  unfold math.u256_math.U256Muldiv.get_word at h
  have ⟨hlt, hw⟩ := array_index_usize_ok x.items idx w h
  exact ⟨hlt, by rw [hw]; rfl⟩

theorem get_word_u128_ok (x : math.u256_math.U256Muldiv) (idx : Std.Usize) (w : Std.U128)
    (h : math.u256_math.U256Muldiv.get_word_u128 x idx = .ok w) :
    idx.val < 4 ∧ w.val = wordVal x idx.val := by
  unfold math.u256_math.U256Muldiv.get_word_u128 at h
  rw [bind_ok_iff] at h
  rcases h with ⟨w64, hw64, hw⟩
  have ⟨hlt, hval⟩ := array_index_usize_ok x.items idx w64 hw64
  simp only [Result.ok.injEq] at hw
  subst hw
  refine ⟨hlt, ?_⟩
  have hw_lt : w64.val < 2 ^ 64 := w64.hBounds
  simp [UScalar.cast_val_eq, hval, wordVal]
  have h1 : (x.items.val.getD idx.val 0#u64).val < 2 ^ 64 := wordVal_lt x idx.val
  rw [List.getD_eq_getElem?_getD] at h1
  omega

theorem update_word_ok (x x' : math.u256_math.U256Muldiv) (idx : Std.Usize) (v : Std.U64)
    (h : math.u256_math.U256Muldiv.update_word x idx v = .ok x') :
    idx.val < 4 ∧ ∀ k, wordVal x' k = if k = idx.val then v.val else wordVal x k := by
  unfold math.u256_math.U256Muldiv.update_word at h
  rw [bind_ok_iff] at h
  rcases h with ⟨a', ha', hx'⟩
  simp only [Result.ok.injEq] at hx'
  subst hx'
  exact array_update_ok x.items a' idx v ha'

/-! ### LoHi and hi_lo lemmas -/

theorem lo_u128_ok (x : Std.U128) (y : Std.U128)
    (h : U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 x = .ok y) :
    y.val = x.val % 2 ^ 64 := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 at h
  unfold math.u256_math.U64_MAX at h
  simp only [bind_ok, Result.ok.injEq] at h
  subst h
  have hmask : (UScalar.cast .U128 core.num.U64.MAX).val = 2 ^ 64 - 1 := by decide
  rw [UScalar.val_and, hmask, Nat.and_two_pow_sub_one_eq_mod]

theorem lo_ok (x : Std.U128) (y : Std.U64)
    (h : U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo x = .ok y) :
    y.val = x.val % 2 ^ 64 := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo at h
  unfold math.u256_math.U64_MAX at h
  simp only [bind_ok, lift, Result.ok.injEq] at h
  subst h
  have hmask : (UScalar.cast .U128 core.num.U64.MAX).val = 2 ^ 64 - 1 := by decide
  have h1 : (x &&& UScalar.cast .U128 core.num.U64.MAX).val = x.val % 2 ^ 64 := by
    rw [UScalar.val_and, hmask, Nat.and_two_pow_sub_one_eq_mod]
  simp [UScalar.cast_val_eq, h1]

theorem hi_u128_ok (x : Std.U128) (y : Std.U128)
    (h : U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 x = .ok y) :
    y.val = x.val / 2 ^ 64 := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 at h
  unfold math.u256_math.U64_RESOLUTION at h
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_UScalar, UScalar.shiftRight] at h
  simp at h
  subst h
  change (x.bv >>> 64).toNat = x.bv.toNat / 2 ^ 64
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem hi_ok (x : Std.U128) (y : Std.U64)
    (h : U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi x = .ok y) :
    y.val = x.val / 2 ^ 64 := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi at h
  rw [bind_ok_iff] at h
  rcases h with ⟨i, hi, hy⟩
  have hival : i.val = x.val / 2 ^ 64 := hi_u128_ok x i hi
  simp only [Result.ok.injEq] at hy
  subst hy
  have hlt : x.val / 2 ^ 64 < 2 ^ 64 := by
    have := x.hBounds
    simp only [UScalarTy.U128_numBits_eq] at this
    omega
  simp [UScalar.cast_val_eq, hival]
  omega

theorem mul_two_pow_or_eq_add (k a b : Nat) (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  induction k generalizing b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0
    simp
  | succ k ih =>
    have hdiv : b / 2 < 2 ^ k := by omega
    have h1 := ih (b / 2) hdiv
    have hshift : ∀ x y : Nat, (2 * x) ||| (2 * y + b % 2) = 2 * (x ||| y) + b % 2 := by
      intro x y
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
        rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
        have h1' : (2 * x) % 2 = 0 := by omega
        have h2' : (2 * y + b % 2) % 2 = b % 2 := by omega
        have h3' : (2 * (x ||| y) + b % 2) % 2 = b % 2 := by omega
        rw [h1', h2', h3']
        cases Nat.mod_two_eq_zero_or_one b with
        | inl h0 => simp [h0]
        | inr h1 => simp [h1]
      | succ i =>
        rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        have h1' : (2 * x) / 2 = x := by omega
        have h2' : (2 * y + b % 2) / 2 = y := by omega
        have h3' : (2 * (x ||| y) + b % 2) / 2 = x ||| y := by omega
        rw [h1', h2', h3', Nat.testBit_or]
    have heq1 : a * 2 ^ (k + 1) = 2 * (a * 2 ^ k) := by ring
    have heq2 : b = 2 * (b / 2) + b % 2 := by omega
    conv_lhs => rw [heq1, heq2]
    rw [hshift, h1]
    omega

theorem hi_lo_ok (hhi hlo : Std.U64) (y : Std.U128)
    (h : math.u256_math.hi_lo hhi hlo = .ok y) :
    y.val = hhi.val * 2 ^ 64 + hlo.val := by
  unfold math.u256_math.hi_lo math.u256_math.U64_RESOLUTION at h
  simp only [lift, bind_ok] at h
  rw [bind_ok_iff] at h
  rcases h with ⟨i1, hi1, hy⟩
  simp only [Result.ok.injEq] at hy
  subst hy
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft] at hi1
  simp at hi1
  subst hi1
  have hhi_lt : hhi.val < 2 ^ 64 := hhi.hBounds
  have hlo_lt : hlo.val < 2 ^ 64 := hlo.hBounds
  have h1 : (UScalar.cast .U128 hhi).val = hhi.val := by
    simp [UScalar.cast_val_eq]; omega
  have h2 : (UScalar.cast .U128 hlo).val = hlo.val := by
    simp [UScalar.cast_val_eq]; omega
  change ((UScalar.cast .U128 hhi).bv <<< 64 ||| (UScalar.cast .U128 hlo).bv).toNat =
    hhi.val * 2 ^ 64 + hlo.val
  have ha : (UScalar.cast .U128 hhi).bv.toNat = hhi.val := h1
  have hb : (UScalar.cast .U128 hlo).bv.toNat = hlo.val := h2
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, ha, hb]
  simp only [UScalarTy.U128_numBits_eq]
  have hmod : hhi.val <<< 64 % 2 ^ 128 = hhi.val * 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  exact mul_two_pow_or_eq_add 64 hhi.val hlo.val hlo_lt

theorem new_ok (h l : Std.U128) (x : math.u256_math.U256Muldiv)
    (hx : math.u256_math.U256Muldiv.new h l = .ok x) :
    wordVal x 0 = l.val % 2 ^ 64 ∧
    wordVal x 1 = l.val / 2 ^ 64 ∧
    wordVal x 2 = h.val % 2 ^ 64 ∧
    wordVal x 3 = h.val / 2 ^ 64 ∧
    u256Val x = h.val * 2 ^ 128 + l.val := by
  unfold math.u256_math.U256Muldiv.new at hx
  rw [bind_ok_iff] at hx; rcases hx with ⟨i0, hi0, hx⟩
  rw [bind_ok_iff] at hx; rcases hx with ⟨i1, hi1, hx⟩
  rw [bind_ok_iff] at hx; rcases hx with ⟨i2, hi2, hx⟩
  rw [bind_ok_iff] at hx; rcases hx with ⟨i3, hi3, hx⟩
  simp only [Result.ok.injEq] at hx; subst hx
  have h0 := lo_ok l i0 hi0
  have h1 := hi_ok l i1 hi1
  have h2 := lo_ok h i2 hi2
  have h3 := hi_ok h i3 hi3
  have hw0 : wordVal { items := Array.make 4#usize [i0, i1, i2, i3] } 0 = i0.val := rfl
  have hw1 : wordVal { items := Array.make 4#usize [i0, i1, i2, i3] } 1 = i1.val := rfl
  have hw2 : wordVal { items := Array.make 4#usize [i0, i1, i2, i3] } 2 = i2.val := rfl
  have hw3 : wordVal { items := Array.make 4#usize [i0, i1, i2, i3] } 3 = i3.val := rfl
  refine ⟨by rw [hw0, h0], by rw [hw1, h1], by rw [hw2, h2], by rw [hw3, h3], ?_⟩
  unfold u256Val
  rw [hw0, hw1, hw2, hw3, h0, h1, h2, h3]
  omega

theorem copy_ok (self x : math.u256_math.U256Muldiv)
    (h : math.u256_math.U256Muldiv.copy self = .ok x) :
    x = self := by
  unfold math.u256_math.U256Muldiv.copy at h
  simp only [lift, bind_ok] at h
  unfold core.slice.Slice.copy_from_slice Array.to_slice_mut Array.to_slice at h
  simp [Slice.len, Array.repeat, self.items.property] at h
  subst h
  cases self with
  | mk items =>
    congr 1
    cases items with
    | mk l =>
      simp [Array.from_slice]

/-! ### leading_zeros lemma -/

theorem leading_zeros_u64_spec (w : Std.U64) (hw : w.val ≠ 0) :
    let s := core.num.U64.leading_zeros w
    s.val < 64 ∧ 2 ^ (63 - s.val) ≤ w.val ∧ w.val < 2 ^ (64 - s.val) := by
  intro s
  have hbv_ne : w.bv ≠ 0 := by
    intro h0
    apply hw
    change w.bv.toNat = 0
    simp [h0]
  have hs : s.val = 64 - Nat.log 2 w.val - 1 := by
    change (BitVec.ofNat 32 (BitVec.leadingZeros w.bv)).toNat = 64 - Nat.log 2 w.bv.toNat - 1
    unfold BitVec.leadingZeros
    simp only [hbv_ne, ↓reduceIte, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hlog_lt : Nat.log 2 w.val < 64 := by
    have := w.hBounds
    exact Nat.log_lt_of_lt_pow hw this
  have h1 : 63 - s.val = Nat.log 2 w.val := by omega
  have h2 : 64 - s.val = Nat.log 2 w.val + 1 := by omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [h1]
    exact Nat.pow_log_le_self 2 hw
  · rw [h2]
    exact Nat.lt_pow_succ_log_self (by omega) w.val

/-! ### Range iterator helpers (without quoted field names) -/

theorem range_next_ok (s e : Std.Usize) (o : Option Std.Usize) (r' : core.ops.range.Range Std.Usize)
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize (core.ops.range.Range.mk s e) = .ok (o, r')) :
    (s.val < e.val → ∃ s' : Std.Usize, o = some s ∧ r' = core.ops.range.Range.mk s' e ∧ s'.val = s.val + 1) ∧
    (e.val ≤ s.val → o = none ∧ r' = core.ops.range.Range.mk s e) := by
  have hspec := core.iter.range.IteratorRange.next_UScalar_spec
    (ty := .Usize)
    (cloneInst := core.clone.CloneUsize)
    (partialOrdInst := core.cmp.PartialOrdUsize)
    (fun x => rfl)
    (fun a b => by simp [core.cmp.impls.PartialOrdUsize.lt])
    (core.ops.range.Range.mk s e)
  change core.iter.range.IteratorRange.next
    (core.iter.range.UScalarStep .Usize core.clone.CloneUsize core.cmp.PartialOrdUsize)
    (core.ops.range.Range.mk s e) = .ok (o, r') at h
  rw [h, WP.spec_ok] at hspec
  rcases hspec with ⟨hif, hend⟩
  rcases r' with ⟨s', e'⟩
  have heq : e' = e := hend
  subst heq
  constructor
  · intro hlt
    simp only [hlt, ↓reduceIte] at hif
    exact ⟨s', hif.1, rfl, hif.2⟩
  · intro hge
    have hnot : ¬(s.val < e'.val) := by omega
    simp only [hnot, ↓reduceIte] at hif
    exact ⟨hif.1, by rw [hif.2]⟩

theorem rev_range_next_ok (s e : Std.Usize) (o : Option Std.Usize)
    (it' : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
    (h : core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize)
      ⟨core.ops.range.Range.mk s e⟩ = .ok (o, it')) :
    (s.val < e.val → ∃ e' : Std.Usize, o = some e' ∧ it' = ⟨core.ops.range.Range.mk s e'⟩ ∧ e'.val + 1 = e.val) ∧
    (e.val ≤ s.val → o = none ∧ it' = ⟨core.ops.range.Range.mk s e⟩) := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
    core.ops.range.Range.Insts.DoubleEndedIterator
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back
    core.iter.range.StepUsize core.iter.range.UScalarStep
    core.iter.range.UScalarStep.backward_checked at h
  simp only [core.cmp.impls.PartialOrdUsize.lt, bind_ok] at h
  constructor
  · intro hlt
    simp only [hlt, decide_true, ↓reduceIte] at h
    have hle : (1#usize).val ≤ e.val := by scalar_tac
    simp only [hle, ↓reduceDIte, bind_ok] at h
    have hpair := Result.ok_injective h
    have ⟨ho, hit⟩ := Prod.mk.inj hpair
    refine ⟨UScalar.ofNatCore (e.val - (1#usize).val) (by scalar_tac), ho.symm, hit.symm, ?_⟩
    simp [UScalar.ofNatCore_val_eq]
    omega
  · intro hge
    have hnot : ¬(s.val < e.val) := by omega
    simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
    have hpair := Result.ok_injective h
    have ⟨ho, hit⟩ := Prod.mk.inj hpair
    exact ⟨ho.symm, hit.symm⟩

theorem rev_default_ok (r : core.ops.range.Range Std.Usize)
    (it : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
    (h : core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) r = .ok it) :
    it = ⟨r⟩ := by
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, Result.ok.injEq] at h
  exact h.symm

/-! ### Section 2: num_words and try_into_u128 -/

theorem num_words_ok (x : math.u256_math.U256Muldiv) (n : Std.Usize)
    (h : math.u256_math.U256Muldiv.num_words x = .ok n) :
    n.val ≤ 4 ∧
    (∀ i, n.val ≤ i → wordVal x i = 0) ∧
    (0 < n.val → 0 < wordVal x (n.val - 1)) := by
  unfold math.u256_math.U256Muldiv.num_words at h
  simp only [lift, bind_ok] at h
  rw [bind_ok_iff] at h
  rcases h with ⟨it, hit, hloop⟩
  have hit_eq := rev_default_ok _ it hit
  subst hit_eq
  unfold math.u256_math.U256Muldiv.num_words_loop at hloop
  have hlen : (Slice.len (Array.to_slice x.items)).val = 4 := by
    simp [Array.to_slice, Slice.len, x.items.property]
  let inv : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize) → Prop :=
    fun r =>
      match r with
      | ⟨core.ops.range.Range.mk s e⟩ =>
        s = 0#usize ∧ e.val ≤ 4 ∧ ∀ i, e.val ≤ i → wordVal x i = 0
  let meas : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize) → Nat :=
    fun r =>
      match r with
      | ⟨core.ops.range.Range.mk _ e⟩ => e.val
  let post : Std.Usize → Prop :=
    fun res =>
      res.val ≤ 4 ∧
      (∀ i, res.val ≤ i → wordVal x i = 0) ∧
      (0 < res.val → 0 < wordVal x (res.val - 1))
  have hmain := loop_ok_inv meas inv post
    (fun iter1 => math.u256_math.U256Muldiv.num_words_loop.body x.items iter1)
  have hinit : inv ⟨core.ops.range.Range.mk 0#usize (Slice.len (Array.to_slice x.items))⟩ := by
    dsimp only [inv]
    exact ⟨rfl, by omega, fun i hi => wordVal_ge_four x (by omega)⟩
  refine hmain ?_ _ n hinit hloop
  intro iter1 hinv
  rcases iter1 with ⟨⟨s, e⟩⟩
  rcases hinv with ⟨rfl, he4, hzero⟩
  constructor
  · intro y hb
    unfold math.u256_math.U256Muldiv.num_words_loop.body at hb
    rw [bind_ok_iff] at hb
    rcases hb with ⟨⟨o, iter2⟩, hnext, hb⟩
    have hspec := rev_range_next_ok 0#usize e o iter2 hnext
    by_cases hlt : (0#usize).val < e.val
    · rcases hspec.1 hlt with ⟨e', rfl, rfl, he'⟩
      change (do let i1 ← Array.index_usize x.items e'; if i1 != 0#u64 then do let i2 ← e' + 1#usize; ok (done i2) else ok (cont _)) = ok (done y) at hb
      rw [bind_ok_iff] at hb
      rcases hb with ⟨w, hw, hb⟩
      have ⟨_, hwval⟩ := array_index_usize_ok x.items e' w hw
      by_cases hne : w ≠ 0#u64
      · simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte] at hb
        rw [bind_ok_iff] at hb
        rcases hb with ⟨i2, hi2, hb⟩
        simp only [Result.ok.injEq, ControlFlow.done.injEq] at hb
        subst hb
        have hi2val : i2.val = e'.val + 1 := by
          have ⟨_, hv⟩ := uscalar_add_ok e' 1#usize i2 hi2
          simpa using hv
        have hwpos : 0 < wordVal x e'.val := by
          unfold wordVal; rw [← hwval]
          by_contra h0
          apply hne
          apply UScalar.eq_of_val_eq
          have : (0#u64).val = 0 := rfl
          omega
        refine ⟨by omega, fun i hi => hzero i (by omega), fun _ => by
          have : i2.val - 1 = e'.val := by omega
          rw [this]; exact hwpos⟩
      · simp only [bne_iff_ne, hne, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hb
    · rcases hspec.2 (by omega) with ⟨rfl, rfl⟩
      change ok (done 0#usize) = ok (done y) at hb
      simp only [Result.ok.injEq, ControlFlow.done.injEq] at hb
      subst hb
      refine ⟨by decide, fun i hi => hzero i (by omega), fun h0 => by simp at h0⟩
  · intro iter' hb
    unfold math.u256_math.U256Muldiv.num_words_loop.body at hb
    rw [bind_ok_iff] at hb
    rcases hb with ⟨⟨o, iter2⟩, hnext, hb⟩
    have hspec := rev_range_next_ok 0#usize e o iter2 hnext
    by_cases hlt : (0#usize).val < e.val
    · rcases hspec.1 hlt with ⟨e', rfl, rfl, he'⟩
      change (do let i1 ← Array.index_usize x.items e'; if i1 != 0#u64 then do let i2 ← e' + 1#usize; ok (done i2) else ok (cont _)) = ok (cont iter') at hb
      rw [bind_ok_iff] at hb
      rcases hb with ⟨w, hw, hb⟩
      have ⟨_, hwval⟩ := array_index_usize_ok x.items e' w hw
      by_cases hne : w ≠ 0#u64
      · simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte] at hb
        rw [bind_ok_iff] at hb
        rcases hb with ⟨i2, _, hb⟩
        simp only [Result.ok.injEq, reduceCtorEq] at hb
      · push Not at hne
        simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          Result.ok.injEq, ControlFlow.cont.injEq] at hb
        subst hb
        have hwe' : wordVal x e'.val = 0 := by
          unfold wordVal; rw [← hwval, hne]; rfl
        refine ⟨⟨rfl, by omega, fun i hi => ?_⟩, by dsimp only [meas]; omega⟩
        by_cases hie : i = e'.val
        · rw [hie]; exact hwe'
        · exact hzero i (by omega)
    · rcases hspec.2 (by omega) with ⟨rfl, rfl⟩
      change ok (done 0#usize) = ok (cont iter') at hb
      simp only [Result.ok.injEq, reduceCtorEq] at hb

theorem u256Val_eq_zero_of_num_words_zero (x : math.u256_math.U256Muldiv)
    (h : ∀ i, 0 ≤ i → wordVal x i = 0) :
    u256Val x = 0 := by
  unfold u256Val
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]
  rfl

theorem u256Val_lt_pow_num_words (x : math.u256_math.U256Muldiv) (n : Nat)
    (hn : n ≤ 4) (hzero : ∀ i, n ≤ i → wordVal x i = 0) :
    u256Val x < 2 ^ (64 * n) := by
  unfold u256Val
  have h0 := wordVal_lt x 0
  have h1 := wordVal_lt x 1
  have h2 := wordVal_lt x 2
  have h3 := wordVal_lt x 3
  match n with
  | 0 => rw [hzero 0 (by omega), hzero 1 (by omega), hzero 2 (by omega), hzero 3 (by omega)]; omega
  | 1 => rw [hzero 1 (by omega), hzero 2 (by omega), hzero 3 (by omega)]; omega
  | 2 => rw [hzero 2 (by omega), hzero 3 (by omega)]; omega
  | 3 => rw [hzero 3 (by omega)]; omega
  | 4 => omega

theorem pow_le_u256Val_of_num_words (x : math.u256_math.U256Muldiv) (n : Nat)
    (hn1 : 0 < n) (hn4 : n ≤ 4) (hpos : 0 < wordVal x (n - 1)) :
    2 ^ (64 * (n - 1)) ≤ u256Val x := by
  unfold u256Val
  match n with
  | 1 => simp only [Nat.reduceSub] at hpos; omega
  | 2 => simp only [Nat.reduceSub] at hpos; omega
  | 3 => simp only [Nat.reduceSub] at hpos; omega
  | 4 => simp only [Nat.reduceSub] at hpos; omega

theorem try_into_u128_ok (x : math.u256_math.U256Muldiv) (v : Std.U128)
    (h : math.u256_math.U256Muldiv.try_into_u128 x = .ok (core.result.Result.Ok v)) :
    v.val = u256Val x := by
  unfold math.u256_math.U256Muldiv.try_into_u128 at h
  rw [bind_ok_iff] at h
  rcases h with ⟨n, hn, h⟩
  have ⟨hn4, hzero, _⟩ := num_words_ok x n hn
  by_cases hgt : n > 2#usize
  · simp [hgt] at h
  · simp only [hgt, ↓reduceIte] at h
    have hn2 : n.val ≤ 2 := by scalar_tac
    rw [bind_ok_iff] at h; rcases h with ⟨i1, hi1, h⟩
    simp only [lift, bind_ok] at h
    rw [bind_ok_iff] at h; rcases h with ⟨i3, hi3, h⟩
    rw [bind_ok_iff] at h; rcases h with ⟨i4, hi4, h⟩
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
    subst h
    have ⟨_, h1val⟩ := array_index_usize_ok x.items 1#usize i1 hi1
    have ⟨_, h0val⟩ := array_index_usize_ok x.items 0#usize i4 hi4
    have hhi_lo : math.u256_math.hi_lo i1 i4 = .ok (i3 ||| UScalar.cast .U128 i4) := by
      unfold math.u256_math.hi_lo
      simp only [lift, bind_ok, hi3]
    have hv := hi_lo_ok i1 i4 _ hhi_lo
    unfold u256Val
    rw [hzero 2 (by omega), hzero 3 (by omega)]
    have hw1 : wordVal x 1 = i1.val := by unfold wordVal; rw [h1val]; rfl
    have hw0 : wordVal x 0 = i4.val := by unfold wordVal; rw [h0val]; rfl
    rw [hw0, hw1, hv]
    omega

/-! ### Section 3: shift_left and shift_right for s < 64 -/

theorem shl_or_shr_u64 (a b : Std.U64) (s : Std.U32) (hs1 : 0 < s.val) (hs2 : s.val < 64)
    (i2 i6 : Std.U64) (hi2 : a <<< s = Result.ok i2)
    (i5 : Std.U32) (hi5 : 64#u32 - s = Result.ok i5) (hi6 : b >>> i5 = Result.ok i6) :
    (i2 ||| i6).val = (a.val % 2 ^ (64 - s.val)) * 2 ^ s.val + b.val / 2 ^ (64 - s.val) := by
  have ⟨_, h2⟩ := uscalar_shl_ok a s i2 hi2
  have ⟨_, h5⟩ := uscalar_sub_ok 64#u32 s i5 hi5
  have ⟨_, h6⟩ := uscalar_shr_ok b i5 i6 hi6
  simp only [UScalarTy.U64_numBits_eq] at h2
  have hi5v : i5.val = 64 - s.val := by simpa using h5
  rw [hi5v] at h6
  have ha_mod : (a.val * 2 ^ s.val) % 2 ^ 64 = (a.val % 2 ^ (64 - s.val)) * 2 ^ s.val := by
    have hpow : 2 ^ 64 = 2 ^ (64 - s.val) * 2 ^ s.val := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow, Nat.mul_mod_mul_right]
  have hb_lt : b.val / 2 ^ (64 - s.val) < 2 ^ s.val := by
    have hb := b.hBounds
    simp only [UScalarTy.U64_numBits_eq] at hb
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    have hpow : 2 ^ 64 = 2 ^ s.val * 2 ^ (64 - s.val) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    omega
  rw [UScalar.val_or, h2, ha_mod, h6]
  exact mul_two_pow_or_eq_add s.val (a.val % 2 ^ (64 - s.val)) (b.val / 2 ^ (64 - s.val)) hb_lt

theorem shr_or_shl_u64 (a b : Std.U64) (s : Std.U32) (hs1 : 0 < s.val) (hs2 : s.val < 64)
    (i2 i6 : Std.U64) (hi2 : a >>> s = Result.ok i2)
    (i5 : Std.U32) (hi5 : 64#u32 - s = Result.ok i5) (hi6 : b <<< i5 = Result.ok i6) :
    (i2 ||| i6).val = (b.val % 2 ^ s.val) * 2 ^ (64 - s.val) + a.val / 2 ^ s.val := by
  have ⟨_, h2⟩ := uscalar_shr_ok a s i2 hi2
  have ⟨_, h5⟩ := uscalar_sub_ok 64#u32 s i5 hi5
  have ⟨_, h6⟩ := uscalar_shl_ok b i5 i6 hi6
  simp only [UScalarTy.U64_numBits_eq] at h6
  have hi5v : i5.val = 64 - s.val := by simpa using h5
  rw [hi5v] at h6
  have hb_mod : (b.val * 2 ^ (64 - s.val)) % 2 ^ 64 = (b.val % 2 ^ s.val) * 2 ^ (64 - s.val) := by
    have hpow : 2 ^ 64 = 2 ^ s.val * 2 ^ (64 - s.val) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, Nat.mul_mod_mul_right]
  have ha_lt : a.val / 2 ^ s.val < 2 ^ (64 - s.val) := by
    have ha := a.hBounds
    simp only [UScalarTy.U64_numBits_eq] at ha
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    have hpow : 2 ^ 64 = 2 ^ (64 - s.val) * 2 ^ s.val := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    omega
  rw [UScalar.val_or, Nat.or_comm, h6, hb_mod, h2]
  exact mul_two_pow_or_eq_add (64 - s.val) (b.val % 2 ^ s.val) (a.val / 2 ^ s.val) ha_lt

theorem shift_left_loop1_step_ok (x : math.u256_math.U256Muldiv) (s : Std.U32)
    (hs1 : 0 < s.val) (hs2 : s.val < 64)
    (e : Std.Usize) (he1 : 1 < e.val) (he4 : e.val ≤ 4)
    (res : math.u256_math.U256Muldiv)
    (h : math.u256_math.U256Muldiv.shift_left_loop1.body s
      ⟨core.ops.range.Range.mk 1#usize e⟩ x = .ok (.cont (it', res))) :
    ∃ e' : Std.Usize, it' = ⟨core.ops.range.Range.mk 1#usize e'⟩ ∧ e'.val + 1 = e.val ∧
      ∀ k, wordVal res k =
        if k = e'.val then
          (wordVal x e'.val % 2 ^ (64 - s.val)) * 2 ^ s.val +
            wordVal x (e'.val - 1) / 2 ^ (64 - s.val)
        else wordVal x k := by
  unfold math.u256_math.U256Muldiv.shift_left_loop1.body math.u256_math.U64_RESOLUTION at h
  rw [bind_ok_iff] at h; rcases h with ⟨⟨o, iter1⟩, hnext, h⟩
  have hspec := rev_range_next_ok 1#usize e o iter1 hnext
  rcases hspec.1 (by have : (1#usize).val = 1 := rfl; omega) with ⟨e', rfl, rfl, he'⟩
  change (do
    let i1 ← Array.index_usize x.items e'
    let i2 ← i1 <<< s
    let i3 ← e' - 1#usize
    let i4 ← Array.index_usize x.items i3
    let i5 ← 64#u32 - s
    let i6 ← i4 >>> i5
    let i7 ← lift (i2 ||| i6)
    let a ← Array.update x.items e' i7
    ok (cont (_, { items := a }))) = ok (cont (it', res)) at h
  rw [bind_ok_iff] at h; rcases h with ⟨i1, hi1, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨i2, hi2, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨i3, hi3, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨i4, hi4, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨i5, hi5, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨i6, hi6, h⟩
  simp only [lift, bind_ok] at h
  rw [bind_ok_iff] at h; rcases h with ⟨a, ha, h⟩
  simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at h
  rcases h with ⟨hit', hres⟩
  subst hit'; subst hres
  have ⟨_, h1val⟩ := array_index_usize_ok x.items e' i1 hi1
  have ⟨_, h3val⟩ := uscalar_sub_ok e' 1#usize i3 hi3
  have ⟨_, h4val⟩ := array_index_usize_ok x.items i3 i4 hi4
  have ⟨_, hupd⟩ := array_update_ok x.items a e' (i2 ||| i6) ha
  have hor := shl_or_shr_u64 i1 i4 s hs1 hs2 i2 i6 hi2 i5 hi5 hi6
  refine ⟨e', rfl, he', fun k => ?_⟩
  change (a.val.getD k 0#u64).val = _
  rw [hupd k]
  by_cases hk : k = e'.val
  · simp only [hk, ↓reduceIte, hor]
    have hw1 : i1.val = wordVal x e'.val := by rw [h1val]; rfl
    have hw4 : i4.val = wordVal x (e'.val - 1) := by
      have hi3v : i3.val = e'.val - 1 := by simpa using h3val
      rw [h4val, hi3v]; rfl
    rw [hw1, hw4]
  · simp only [hk, ↓reduceIte]; rfl

theorem shift_left_loop1_not_done (x : math.u256_math.U256Muldiv) (s : Std.U32)
    (e : Std.Usize) (he1 : 1 < e.val) (z : math.u256_math.U256Muldiv)
    (h : math.u256_math.U256Muldiv.shift_left_loop1.body s
      ⟨core.ops.range.Range.mk 1#usize e⟩ x = .ok (.done z)) : False := by
  unfold math.u256_math.U256Muldiv.shift_left_loop1.body at h
  rw [bind_ok_iff] at h; rcases h with ⟨⟨o, iter1⟩, hnext, h⟩
  rcases (rev_range_next_ok 1#usize e o iter1 hnext).1 (by have : (1#usize).val = 1 := rfl; omega) with
    ⟨e', rfl, rfl, _⟩
  change (do
    let i1 ← Array.index_usize x.items e'
    let i2 ← i1 <<< s
    let i3 ← e' - 1#usize
    let i4 ← Array.index_usize x.items i3
    let i5 ← math.u256_math.U64_RESOLUTION - s
    let i6 ← i4 >>> i5
    let i7 ← lift (i2 ||| i6)
    let a ← Array.update x.items e' i7
    ok (cont (_, math.u256_math.U256Muldiv.mk a))) = ok (done z) at h
  rw [bind_ok_iff] at h; rcases h with ⟨_, _, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, _, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, _, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, _, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, _, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, _, h⟩
  simp only [lift, bind_ok] at h
  rw [bind_ok_iff] at h; rcases h with ⟨_, _, h⟩
  simp at h

theorem shift_left_lt64_ok (x res : math.u256_math.U256Muldiv) (s : Std.U32)
    (hs : s.val < 64)
    (h : math.u256_math.U256Muldiv.shift_left x s = .ok res) :
    wordVal res 0 = (wordVal x 0 % 2 ^ (64 - s.val)) * 2 ^ s.val ∧
    wordVal res 1 = (wordVal x 1 % 2 ^ (64 - s.val)) * 2 ^ s.val + wordVal x 0 / 2 ^ (64 - s.val) ∧
    wordVal res 2 = (wordVal x 2 % 2 ^ (64 - s.val)) * 2 ^ s.val + wordVal x 1 / 2 ^ (64 - s.val) ∧
    wordVal res 3 = (wordVal x 3 % 2 ^ (64 - s.val)) * 2 ^ s.val + wordVal x 2 / 2 ^ (64 - s.val) ∧
    u256Val res + (wordVal x 3 / 2 ^ (64 - s.val)) * 2 ^ 256 = u256Val x * 2 ^ s.val := by
  have hcomb : ∀ w0 w1 w2 w3 : Nat,
      w0 < 2 ^ 64 → w1 < 2 ^ 64 → w2 < 2 ^ 64 → w3 < 2 ^ 64 →
      ((w0 % 2 ^ (64 - s.val)) * 2 ^ s.val) +
      ((w1 % 2 ^ (64 - s.val)) * 2 ^ s.val + w0 / 2 ^ (64 - s.val)) * 2 ^ 64 +
      ((w2 % 2 ^ (64 - s.val)) * 2 ^ s.val + w1 / 2 ^ (64 - s.val)) * 2 ^ 128 +
      ((w3 % 2 ^ (64 - s.val)) * 2 ^ s.val + w2 / 2 ^ (64 - s.val)) * 2 ^ 192 +
      (w3 / 2 ^ (64 - s.val)) * 2 ^ 256 =
      (w0 + w1 * 2 ^ 64 + w2 * 2 ^ 128 + w3 * 2 ^ 192) * 2 ^ s.val := by
    intro w0 w1 w2 w3 _ _ _ _
    have hp : 2 ^ (64 - s.val) * 2 ^ s.val = 2 ^ 64 := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hd : ∀ w : Nat, w % 2 ^ (64 - s.val) * 2 ^ s.val + w / 2 ^ (64 - s.val) * 2 ^ 64 =
        w * 2 ^ s.val := by
      intro w
      calc w % 2 ^ (64 - s.val) * 2 ^ s.val + w / 2 ^ (64 - s.val) * 2 ^ 64
          = (w % 2 ^ (64 - s.val) + w / 2 ^ (64 - s.val) * 2 ^ (64 - s.val)) * 2 ^ s.val := by
              rw [Nat.add_mul, Nat.mul_assoc, hp]
        _ = w * 2 ^ s.val := by
              rw [Nat.mul_comm (w / 2 ^ (64 - s.val)), Nat.mod_add_div]
    calc ((w0 % 2 ^ (64 - s.val)) * 2 ^ s.val) +
        ((w1 % 2 ^ (64 - s.val)) * 2 ^ s.val + w0 / 2 ^ (64 - s.val)) * 2 ^ 64 +
        ((w2 % 2 ^ (64 - s.val)) * 2 ^ s.val + w1 / 2 ^ (64 - s.val)) * 2 ^ 128 +
        ((w3 % 2 ^ (64 - s.val)) * 2 ^ s.val + w2 / 2 ^ (64 - s.val)) * 2 ^ 192 +
        (w3 / 2 ^ (64 - s.val)) * 2 ^ 256
        = (w0 % 2 ^ (64 - s.val) * 2 ^ s.val + w0 / 2 ^ (64 - s.val) * 2 ^ 64) +
          (w1 % 2 ^ (64 - s.val) * 2 ^ s.val + w1 / 2 ^ (64 - s.val) * 2 ^ 64) * 2 ^ 64 +
          (w2 % 2 ^ (64 - s.val) * 2 ^ s.val + w2 / 2 ^ (64 - s.val) * 2 ^ 64) * 2 ^ 128 +
          (w3 % 2 ^ (64 - s.val) * 2 ^ s.val + w3 / 2 ^ (64 - s.val) * 2 ^ 64) * 2 ^ 192 := by ring
      _ = (w0 * 2 ^ s.val) + (w1 * 2 ^ s.val) * 2 ^ 64 + (w2 * 2 ^ s.val) * 2 ^ 128 +
          (w3 * 2 ^ s.val) * 2 ^ 192 := by rw [hd w0, hd w1, hd w2, hd w3]
      _ = (w0 + w1 * 2 ^ 64 + w2 * 2 ^ 128 + w3 * 2 ^ 192) * 2 ^ s.val := by ring
  unfold math.u256_math.U256Muldiv.shift_left math.u256_math.NUM_WORDS
    math.u256_math.U64_RESOLUTION at h
  simp only [lift, bind_ok] at h
  rw [bind_ok_iff] at h; rcases h with ⟨i1, hi1, h⟩
  have hi1v : i1.val = 256 := by
    have ⟨_, hv⟩ := uscalar_mul_ok 64#u32 (UScalar.cast .U32 4#usize) i1 hi1
    have hc : (UScalar.cast .U32 4#usize).val = 4 := by simp [UScalar.cast_val_eq]
    have h64 : (64#u32).val = 64 := rfl
    rw [hv, h64, hc]
  have hnotge : ¬(s ≥ i1) := by scalar_tac
  simp only [hnotge, ↓reduceIte] at h
  rw [bind_ok_iff] at h; rcases h with ⟨r0, hr0, h⟩
  have hr0eq := copy_ok x r0 hr0; subst r0
  rw [bind_ok_iff] at h; rcases h with ⟨⟨s1, r1⟩, hloop0, h⟩
  have hloop0_eq : s1 = s ∧ r1 = x := by
    unfold math.u256_math.U256Muldiv.shift_left_loop0 at hloop0
    rw [loop] at hloop0
    unfold math.u256_math.U256Muldiv.shift_left_loop0.body math.u256_math.U64_RESOLUTION at hloop0
    have hnotge64 : ¬(s ≥ 64#u32) := by scalar_tac
    simp only [hnotge64, ↓reduceIte, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hloop0
    exact ⟨hloop0.1.symm, hloop0.2.symm⟩
  rcases hloop0_eq with ⟨hs1eq, hr1eq⟩
  subst s1; subst r1
  change (if s = 0#u32 then ok x else _) = ok res at h
  by_cases hs0 : s = 0#u32
  · simp only [hs0, ↓reduceIte, Result.ok.injEq] at h
    subst h
    have hw0 := wordVal_lt x 0; have hw1 := wordVal_lt x 1
    have hw2 := wordVal_lt x 2; have hw3 := wordVal_lt x 3
    have h0v : s.val = 0 := by rw [hs0]; rfl
    simp only [h0v, Nat.sub_zero, Nat.pow_zero, Nat.mul_one,
      Nat.mod_eq_of_lt hw0, Nat.mod_eq_of_lt hw1, Nat.mod_eq_of_lt hw2, Nat.mod_eq_of_lt hw3,
      Nat.div_eq_of_lt hw0, Nat.div_eq_of_lt hw1, Nat.div_eq_of_lt hw2, Nat.div_eq_of_lt hw3]
    simp
  · simp only [hs0, ↓reduceIte] at h
    have hspos : 0 < s.val := by
      by_contra h0
      apply hs0; apply UScalar.eq_of_val_eq; have : (0#u32).val = 0 := rfl; omega
    rw [bind_ok_iff] at h; rcases h with ⟨it, hit, h⟩
    have hit_eq := rev_default_ok _ it hit; subst hit_eq
    rw [bind_ok_iff] at h; rcases h with ⟨r2, hloop1, h⟩
    rw [bind_ok_iff] at h; rcases h with ⟨i2, hi2, h⟩
    rw [bind_ok_iff] at h; rcases h with ⟨i3, hi3, h⟩
    rw [bind_ok_iff] at h; rcases h with ⟨a, ha, h⟩
    simp only [Result.ok.injEq] at h; subst h
    unfold math.u256_math.U256Muldiv.shift_left_loop1 at hloop1
    rw [loop, bind_ok_iff] at hloop1; rcases hloop1 with ⟨cf1, hstep1, hloop1⟩
    cases cf1 with
    | done z => exact False.elim (shift_left_loop1_not_done x s 4#usize (by decide) z hstep1)
    | cont p1 =>
      rcases p1 with ⟨it1, m1⟩
      rcases shift_left_loop1_step_ok x s hspos hs 4#usize (by decide) (by decide) m1 hstep1 with
        ⟨e1, rfl, he1, hm1⟩
      have he1v : e1.val = 3 := by have : (4#usize).val = 4 := rfl; omega
      dsimp only at hloop1
      rw [loop, bind_ok_iff] at hloop1; rcases hloop1 with ⟨cf2, hstep2, hloop1⟩
      cases cf2 with
      | done z => exact False.elim (shift_left_loop1_not_done m1 s e1 (by omega) z hstep2)
      | cont p2 =>
        rcases p2 with ⟨it2, m2⟩
        rcases shift_left_loop1_step_ok m1 s hspos hs e1 (by omega) (by omega) m2 hstep2 with
          ⟨e2, rfl, he2, hm2⟩
        have he2v : e2.val = 2 := by omega
        dsimp only at hloop1
        rw [loop, bind_ok_iff] at hloop1; rcases hloop1 with ⟨cf3, hstep3, hloop1⟩
        cases cf3 with
        | done z => exact False.elim (shift_left_loop1_not_done m2 s e2 (by omega) z hstep3)
        | cont p3 =>
          rcases p3 with ⟨it3, m3⟩
          rcases shift_left_loop1_step_ok m2 s hspos hs e2 (by omega) (by omega) m3 hstep3 with
            ⟨e3, rfl, he3, hm3⟩
          have he3v : e3.val = 1 := by omega
          dsimp only at hloop1
          rw [loop, bind_ok_iff] at hloop1; rcases hloop1 with ⟨cf4, hstep4, hloop1⟩
          unfold math.u256_math.U256Muldiv.shift_left_loop1.body at hstep4
          rw [bind_ok_iff] at hstep4; rcases hstep4 with ⟨⟨o, it4⟩, hn4, hstep4⟩
          rcases (rev_range_next_ok 1#usize e3 o it4 hn4).2 (by have : (1#usize).val = 1 := rfl; omega) with ⟨rfl, rfl⟩
          change ok (done m3) = ok cf4 at hstep4
          simp only [Result.ok.injEq] at hstep4; subst hstep4
          simp only [Result.ok.injEq] at hloop1; subst hloop1
          have ⟨_, hi2val⟩ := array_index_usize_ok m3.items 0#usize i2 hi2
          have ⟨_, hi3val⟩ := uscalar_shl_ok i2 s i3 hi3
          simp only [UScalarTy.U64_numBits_eq] at hi3val
          have ⟨_, hupd⟩ := array_update_ok m3.items a 0#usize i3 ha
          have hm1_0 : wordVal m1 0 = wordVal x 0 := by rw [hm1 0]; simp [he1v]
          have hm1_1 : wordVal m1 1 = wordVal x 1 := by rw [hm1 1]; simp [he1v]
          have hm1_2 : wordVal m1 2 = wordVal x 2 := by rw [hm1 2]; simp [he1v]
          have hm1_3 : wordVal m1 3 = (wordVal x 3 % 2 ^ (64 - s.val)) * 2 ^ s.val + wordVal x 2 / 2 ^ (64 - s.val) := by
            rw [hm1 3]; simp [he1v]
          have hm2_0 : wordVal m2 0 = wordVal x 0 := by rw [hm2 0]; simp [he2v, hm1_0]
          have hm2_1 : wordVal m2 1 = wordVal x 1 := by rw [hm2 1]; simp [he2v, hm1_1]
          have hm2_2 : wordVal m2 2 = (wordVal x 2 % 2 ^ (64 - s.val)) * 2 ^ s.val + wordVal x 1 / 2 ^ (64 - s.val) := by
            rw [hm2 2]; simp [he2v, hm1_2, hm1_1]
          have hm2_3 : wordVal m2 3 = wordVal m1 3 := by rw [hm2 3]; simp [he2v]
          have hm3_0 : wordVal m3 0 = wordVal x 0 := by rw [hm3 0]; simp [he3v, hm2_0]
          have hm3_1 : wordVal m3 1 = (wordVal x 1 % 2 ^ (64 - s.val)) * 2 ^ s.val + wordVal x 0 / 2 ^ (64 - s.val) := by
            rw [hm3 1]; simp [he3v, hm2_1, hm2_0]
          have hm3_2 : wordVal m3 2 = wordVal m2 2 := by rw [hm3 2]; simp [he3v]
          have hm3_3 : wordVal m3 3 = wordVal m1 3 := by rw [hm3 3]; simp [he3v, hm2_3]
          have hw0 : wordVal { items := a } 0 = (wordVal x 0 % 2 ^ (64 - s.val)) * 2 ^ s.val := by
            change (a.val.getD 0 0#u64).val = _
            rw [hupd 0]
            have h0v : (0#usize).val = 0 := rfl
            simp only [h0v, ↓reduceIte, hi3val]
            have hi2eq : i2.val = wordVal x 0 := by rw [hi2val]; exact hm3_0
            rw [hi2eq]
            have hpow : 2 ^ 64 = 2 ^ (64 - s.val) * 2 ^ s.val := by
              rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
            rw [hpow, Nat.mul_mod_mul_right]
          have hw1 : wordVal { items := a } 1 = (wordVal x 1 % 2 ^ (64 - s.val)) * 2 ^ s.val + wordVal x 0 / 2 ^ (64 - s.val) := by
            change (a.val.getD 1 0#u64).val = _
            rw [hupd 1]; simp only [show (1 : Nat) ≠ (0#usize).val by decide, ↓reduceIte]
            exact hm3_1
          have hw2 : wordVal { items := a } 2 = (wordVal x 2 % 2 ^ (64 - s.val)) * 2 ^ s.val + wordVal x 1 / 2 ^ (64 - s.val) := by
            change (a.val.getD 2 0#u64).val = _
            rw [hupd 2]; simp only [show (2 : Nat) ≠ (0#usize).val by decide, ↓reduceIte]
            rw [← hm2_2]; exact hm3_2
          have hw3 : wordVal { items := a } 3 = (wordVal x 3 % 2 ^ (64 - s.val)) * 2 ^ s.val + wordVal x 2 / 2 ^ (64 - s.val) := by
            change (a.val.getD 3 0#u64).val = _
            rw [hupd 3]; simp only [show (3 : Nat) ≠ (0#usize).val by decide, ↓reduceIte]
            rw [← hm1_3]; exact hm3_3
          refine ⟨hw0, hw1, hw2, hw3, ?_⟩
          unfold u256Val
          rw [hw0, hw1, hw2, hw3]
          exact hcomb _ _ _ _ (wordVal_lt x 0) (wordVal_lt x 1) (wordVal_lt x 2) (wordVal_lt x 3)

theorem shift_right_loop1_step_ok (x : math.u256_math.U256Muldiv) (s : Std.U32)
    (hs1 : 0 < s.val) (hs2 : s.val < 64)
    (st : Std.Usize) (hst : st.val < 3)
    (res : math.u256_math.U256Muldiv)
    (h : math.u256_math.U256Muldiv.shift_right_loop1.body s
      (core.ops.range.Range.mk st 3#usize) x = .ok (.cont (it', res))) :
    ∃ st' : Std.Usize, it' = core.ops.range.Range.mk st' 3#usize ∧ st'.val = st.val + 1 ∧
      ∀ k, wordVal res k =
        if k = st.val then
          (wordVal x (st.val + 1) % 2 ^ s.val) * 2 ^ (64 - s.val) + wordVal x st.val / 2 ^ s.val
        else wordVal x k := by
  unfold math.u256_math.U256Muldiv.shift_right_loop1.body math.u256_math.U64_RESOLUTION at h
  rw [bind_ok_iff] at h; rcases h with ⟨⟨o, iter1⟩, hnext, h⟩
  have hspec := range_next_ok st 3#usize o iter1 hnext
  rcases hspec.1 (by have : (3#usize).val = 3 := rfl; omega) with ⟨st', rfl, rfl, hst'⟩
  change (do
    let i1 ← Array.index_usize x.items st
    let i2 ← i1 >>> s
    let i3 ← st + 1#usize
    let i4 ← Array.index_usize x.items i3
    let i5 ← 64#u32 - s
    let i6 ← i4 <<< i5
    let i7 ← lift (i2 ||| i6)
    let a ← Array.update x.items st i7
    ok (cont (_, { items := a }))) = ok (cont (it', res)) at h
  rw [bind_ok_iff] at h; rcases h with ⟨i1, hi1, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨i2, hi2, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨i3, hi3, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨i4, hi4, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨i5, hi5, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨i6, hi6, h⟩
  simp only [lift, bind_ok] at h
  rw [bind_ok_iff] at h; rcases h with ⟨a, ha, h⟩
  simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at h
  rcases h with ⟨hit', hres⟩
  subst hit'; subst hres
  have ⟨_, h1val⟩ := array_index_usize_ok x.items st i1 hi1
  have ⟨_, h3val⟩ := uscalar_add_ok st 1#usize i3 hi3
  have ⟨_, h4val⟩ := array_index_usize_ok x.items i3 i4 hi4
  have ⟨_, hupd⟩ := array_update_ok x.items a st (i2 ||| i6) ha
  have hor := shr_or_shl_u64 i1 i4 s hs1 hs2 i2 i6 hi2 i5 hi5 hi6
  refine ⟨st', rfl, hst', fun k => ?_⟩
  change (a.val.getD k 0#u64).val = _
  rw [hupd k]
  by_cases hk : k = st.val
  · simp only [hk, ↓reduceIte, hor]
    have hw1 : i1.val = wordVal x st.val := by rw [h1val]; rfl
    have hw4 : i4.val = wordVal x (st.val + 1) := by
      have hi3v : i3.val = st.val + 1 := by simpa using h3val
      rw [h4val, hi3v]; rfl
    rw [hw1, hw4]
  · simp only [hk, ↓reduceIte]; rfl

theorem shift_right_loop1_not_done (x : math.u256_math.U256Muldiv) (s : Std.U32)
    (st : Std.Usize) (hst : st.val < 3) (z : math.u256_math.U256Muldiv)
    (h : math.u256_math.U256Muldiv.shift_right_loop1.body s
      (core.ops.range.Range.mk st 3#usize) x = .ok (.done z)) : False := by
  unfold math.u256_math.U256Muldiv.shift_right_loop1.body at h
  rw [bind_ok_iff] at h; rcases h with ⟨⟨o, iter1⟩, hnext, h⟩
  rcases (range_next_ok st 3#usize o iter1 hnext).1 (by have : (3#usize).val = 3 := rfl; omega) with
    ⟨st', rfl, rfl, _⟩
  change (do
    let i1 ← Array.index_usize x.items st
    let i2 ← i1 >>> s
    let i3 ← st + 1#usize
    let i4 ← Array.index_usize x.items i3
    let i5 ← math.u256_math.U64_RESOLUTION - s
    let i6 ← i4 <<< i5
    let i7 ← lift (i2 ||| i6)
    let a ← Array.update x.items st i7
    ok (cont (_, math.u256_math.U256Muldiv.mk a))) = ok (done z) at h
  rw [bind_ok_iff] at h; rcases h with ⟨_, _, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, _, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, _, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, _, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, _, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, _, h⟩
  simp only [lift, bind_ok] at h
  rw [bind_ok_iff] at h; rcases h with ⟨_, _, h⟩
  simp at h

theorem shift_right_lt64_ok (x res : math.u256_math.U256Muldiv) (s : Std.U32)
    (hs : s.val < 64)
    (h : math.u256_math.U256Muldiv.shift_right x s = .ok res) :
    u256Val res = u256Val x / 2 ^ s.val := by
  unfold math.u256_math.U256Muldiv.shift_right math.u256_math.NUM_WORDS
    math.u256_math.U64_RESOLUTION at h
  simp only [lift, bind_ok] at h
  rw [bind_ok_iff] at h; rcases h with ⟨i1, hi1, h⟩
  have hi1v : i1.val = 256 := by
    have ⟨_, hv⟩ := uscalar_mul_ok 64#u32 (UScalar.cast .U32 4#usize) i1 hi1
    have hc : (UScalar.cast .U32 4#usize).val = 4 := by simp [UScalar.cast_val_eq]
    have h64 : (64#u32).val = 64 := rfl
    rw [hv, h64, hc]
  have hnotge : ¬(s ≥ i1) := by scalar_tac
  simp only [hnotge, ↓reduceIte] at h
  rw [bind_ok_iff] at h; rcases h with ⟨r0, hr0, h⟩
  have hr0eq := copy_ok x r0 hr0; subst r0
  rw [bind_ok_iff] at h; rcases h with ⟨⟨s1, r1⟩, hloop0, h⟩
  have hloop0_eq : s1 = s ∧ r1 = x := by
    unfold math.u256_math.U256Muldiv.shift_right_loop0 at hloop0
    rw [loop] at hloop0
    unfold math.u256_math.U256Muldiv.shift_right_loop0.body math.u256_math.U64_RESOLUTION at hloop0
    have hnotge64 : ¬(s ≥ 64#u32) := by scalar_tac
    simp only [hnotge64, ↓reduceIte, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hloop0
    exact ⟨hloop0.1.symm, hloop0.2.symm⟩
  rcases hloop0_eq with ⟨hs1eq, hr1eq⟩
  subst s1; subst r1
  change (if s = 0#u32 then ok x else _) = ok res at h
  by_cases hs0 : s = 0#u32
  · simp only [hs0, ↓reduceIte, Result.ok.injEq] at h
    subst h
    have h0v : s.val = 0 := by rw [hs0]; rfl
    simp [h0v]
  · simp only [hs0, ↓reduceIte] at h
    have hspos : 0 < s.val := by
      by_contra h0
      apply hs0; apply UScalar.eq_of_val_eq; have : (0#u32).val = 0 := rfl; omega
    rw [bind_ok_iff] at h; rcases h with ⟨i2, hi2, h⟩
    have hi2eq : i2 = 3#usize := by
      have ⟨_, hv⟩ := uscalar_sub_ok 4#usize 1#usize i2 hi2
      apply UScalar.eq_of_val_eq
      have h4 : (4#usize).val = 4 := rfl
      have h1 : (1#usize).val = 1 := rfl
      have h3 : (3#usize).val = 3 := rfl
      omega
    subst hi2eq
    rw [bind_ok_iff] at h; rcases h with ⟨r2, hloop1, h⟩
    rw [bind_ok_iff] at h; rcases h with ⟨i3, hi3, h⟩
    rw [bind_ok_iff] at h; rcases h with ⟨i4, hi4, h⟩
    rw [bind_ok_iff] at h; rcases h with ⟨a, ha, h⟩
    simp only [Result.ok.injEq] at h; subst h
    unfold math.u256_math.U256Muldiv.shift_right_loop1 at hloop1
    rw [loop, bind_ok_iff] at hloop1; rcases hloop1 with ⟨cf1, hstep1, hloop1⟩
    cases cf1 with
    | done z => exact False.elim (shift_right_loop1_not_done x s 0#usize (by decide) z hstep1)
    | cont p1 =>
      rcases p1 with ⟨it1, m1⟩
      rcases shift_right_loop1_step_ok x s hspos hs 0#usize (by decide) m1 hstep1 with
        ⟨st1, rfl, hst1, hm1⟩
      have hst1v : st1.val = 1 := by have : (0#usize).val = 0 := rfl; omega
      dsimp only at hloop1
      rw [loop, bind_ok_iff] at hloop1; rcases hloop1 with ⟨cf2, hstep2, hloop1⟩
      cases cf2 with
      | done z => exact False.elim (shift_right_loop1_not_done m1 s st1 (by omega) z hstep2)
      | cont p2 =>
        rcases p2 with ⟨it2, m2⟩
        rcases shift_right_loop1_step_ok m1 s hspos hs st1 (by omega) m2 hstep2 with
          ⟨st2, rfl, hst2, hm2⟩
        have hst2v : st2.val = 2 := by omega
        dsimp only at hloop1
        rw [loop, bind_ok_iff] at hloop1; rcases hloop1 with ⟨cf3, hstep3, hloop1⟩
        cases cf3 with
        | done z => exact False.elim (shift_right_loop1_not_done m2 s st2 (by omega) z hstep3)
        | cont p3 =>
          rcases p3 with ⟨it3, m3⟩
          rcases shift_right_loop1_step_ok m2 s hspos hs st2 (by omega) m3 hstep3 with
            ⟨st3, rfl, hst3, hm3⟩
          have hst3v : st3.val = 3 := by omega
          dsimp only at hloop1
          rw [loop, bind_ok_iff] at hloop1; rcases hloop1 with ⟨cf4, hstep4, hloop1⟩
          unfold math.u256_math.U256Muldiv.shift_right_loop1.body at hstep4
          rw [bind_ok_iff] at hstep4; rcases hstep4 with ⟨⟨o, it4⟩, hn4, hstep4⟩
          rcases (range_next_ok st3 3#usize o it4 hn4).2 (by have : (3#usize).val = 3 := rfl; omega) with ⟨rfl, rfl⟩
          change ok (done m3) = ok cf4 at hstep4
          simp only [Result.ok.injEq] at hstep4; subst hstep4
          simp only [Result.ok.injEq] at hloop1; subst hloop1
          have ⟨_, hi3val⟩ := array_index_usize_ok m3.items 3#usize i3 hi3
          have ⟨_, hi4val⟩ := uscalar_shr_ok i3 s i4 hi4
          have ⟨_, hupd⟩ := array_update_ok m3.items a 3#usize i4 ha
          have hm1_0 : wordVal m1 0 = (wordVal x 1 % 2 ^ s.val) * 2 ^ (64 - s.val) + wordVal x 0 / 2 ^ s.val := by
            rw [hm1 0]; simp [show (0#usize).val = 0 from rfl]
          have hm1_1 : wordVal m1 1 = wordVal x 1 := by rw [hm1 1]; simp [show (0#usize).val = 0 from rfl]
          have hm1_2 : wordVal m1 2 = wordVal x 2 := by rw [hm1 2]; simp [show (0#usize).val = 0 from rfl]
          have hm1_3 : wordVal m1 3 = wordVal x 3 := by rw [hm1 3]; simp [show (0#usize).val = 0 from rfl]
          have hm2_0 : wordVal m2 0 = wordVal m1 0 := by rw [hm2 0]; simp [hst1v]
          have hm2_1 : wordVal m2 1 = (wordVal x 2 % 2 ^ s.val) * 2 ^ (64 - s.val) + wordVal x 1 / 2 ^ s.val := by
            rw [hm2 1]; simp [hst1v, hm1_2, hm1_1]
          have hm2_2 : wordVal m2 2 = wordVal x 2 := by rw [hm2 2]; simp [hst1v, hm1_2]
          have hm2_3 : wordVal m2 3 = wordVal x 3 := by rw [hm2 3]; simp [hst1v, hm1_3]
          have hm3_0 : wordVal m3 0 = wordVal m1 0 := by rw [hm3 0]; simp [hst2v, hm2_0]
          have hm3_1 : wordVal m3 1 = wordVal m2 1 := by rw [hm3 1]; simp [hst2v]
          have hm3_2 : wordVal m3 2 = (wordVal x 3 % 2 ^ s.val) * 2 ^ (64 - s.val) + wordVal x 2 / 2 ^ s.val := by
            rw [hm3 2]; simp [hst2v, hm2_3, hm2_2]
          have hm3_3 : wordVal m3 3 = wordVal x 3 := by rw [hm3 3]; simp [hst2v, hm2_3]
          have hw0 : wordVal { items := a } 0 = (wordVal x 1 % 2 ^ s.val) * 2 ^ (64 - s.val) + wordVal x 0 / 2 ^ s.val := by
            change (a.val.getD 0 0#u64).val = _
            rw [hupd 0]; simp only [show (0 : Nat) ≠ (3#usize).val by decide, ↓reduceIte]
            rw [← hm1_0]; exact hm3_0
          have hw1 : wordVal { items := a } 1 = (wordVal x 2 % 2 ^ s.val) * 2 ^ (64 - s.val) + wordVal x 1 / 2 ^ s.val := by
            change (a.val.getD 1 0#u64).val = _
            rw [hupd 1]; simp only [show (1 : Nat) ≠ (3#usize).val by decide, ↓reduceIte]
            rw [← hm2_1]; exact hm3_1
          have hw2 : wordVal { items := a } 2 = (wordVal x 3 % 2 ^ s.val) * 2 ^ (64 - s.val) + wordVal x 2 / 2 ^ s.val := by
            change (a.val.getD 2 0#u64).val = _
            rw [hupd 2]; simp only [show (2 : Nat) ≠ (3#usize).val by decide, ↓reduceIte]
            exact hm3_2
          have hw3 : wordVal { items := a } 3 = wordVal x 3 / 2 ^ s.val := by
            change (a.val.getD 3 0#u64).val = _
            rw [hupd 3]
            have h3 : (3#usize).val = 3 := rfl
            rw [h3]; simp only [↓reduceIte, hi4val]
            have hi3eq : i3.val = wordVal x 3 := by rw [hi3val]; exact hm3_3
            rw [hi3eq]
          have heq : u256Val { items := a } * 2 ^ s.val + wordVal x 0 % 2 ^ s.val = u256Val x := by
            unfold u256Val
            rw [hw0, hw1, hw2, hw3]
            have hp : 2 ^ (64 - s.val) * 2 ^ s.val = 2 ^ 64 := by
              rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
            have hd : ∀ w : Nat, w / 2 ^ s.val * 2 ^ s.val + w % 2 ^ s.val = w := by
              intro w; rw [Nat.mul_comm, Nat.div_add_mod]
            have hstep : ∀ w : Nat, w % 2 ^ s.val * 2 ^ (64 - s.val) * 2 ^ s.val = w % 2 ^ s.val * 2 ^ 64 := by
              intro w; rw [Nat.mul_assoc, hp]
            calc (((wordVal x 1 % 2 ^ s.val) * 2 ^ (64 - s.val) + wordVal x 0 / 2 ^ s.val) +
                  ((wordVal x 2 % 2 ^ s.val) * 2 ^ (64 - s.val) + wordVal x 1 / 2 ^ s.val) * 2 ^ 64 +
                  ((wordVal x 3 % 2 ^ s.val) * 2 ^ (64 - s.val) + wordVal x 2 / 2 ^ s.val) * 2 ^ 128 +
                  (wordVal x 3 / 2 ^ s.val) * 2 ^ 192) * 2 ^ s.val + wordVal x 0 % 2 ^ s.val
                = (wordVal x 0 / 2 ^ s.val * 2 ^ s.val + wordVal x 0 % 2 ^ s.val) +
                  (wordVal x 1 % 2 ^ s.val * 2 ^ (64 - s.val) * 2 ^ s.val + wordVal x 1 / 2 ^ s.val * 2 ^ s.val * 2 ^ 64) +
                  (wordVal x 2 % 2 ^ s.val * 2 ^ (64 - s.val) * 2 ^ s.val * 2 ^ 64 + wordVal x 2 / 2 ^ s.val * 2 ^ s.val * 2 ^ 128) +
                  (wordVal x 3 % 2 ^ s.val * 2 ^ (64 - s.val) * 2 ^ s.val * 2 ^ 128 + wordVal x 3 / 2 ^ s.val * 2 ^ s.val * 2 ^ 192) := by
                    ring
              _ = (wordVal x 0 / 2 ^ s.val * 2 ^ s.val + wordVal x 0 % 2 ^ s.val) +
                  (wordVal x 1 / 2 ^ s.val * 2 ^ s.val + wordVal x 1 % 2 ^ s.val) * 2 ^ 64 +
                  (wordVal x 2 / 2 ^ s.val * 2 ^ s.val + wordVal x 2 % 2 ^ s.val) * 2 ^ 128 +
                  (wordVal x 3 / 2 ^ s.val * 2 ^ s.val + wordVal x 3 % 2 ^ s.val) * 2 ^ 192 := by
                    rw [hstep (wordVal x 1), hstep (wordVal x 2), hstep (wordVal x 3)]; ring
              _ = wordVal x 0 + wordVal x 1 * 2 ^ 64 + wordVal x 2 * 2 ^ 128 + wordVal x 3 * 2 ^ 192 := by
                    rw [hd (wordVal x 0), hd (wordVal x 1), hd (wordVal x 2), hd (wordVal x 3)]
          have hrem : wordVal x 0 % 2 ^ s.val < 2 ^ s.val := Nat.mod_lt _ (Nat.two_pow_pos _)
          rw [← heq, Nat.add_comm, Nat.mul_comm (u256Val _),
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hrem, Nat.zero_add]

/-! ### Section 4: Single-word division (div_loop0) -/

theorem u256Val_div_pow_step (x : math.u256_math.U256Muldiv) (j : Nat) (hj : j < 4) :
    u256Val x / 2 ^ (64 * j) = (u256Val x / 2 ^ (64 * (j + 1))) * 2 ^ 64 + wordVal x j := by
  unfold u256Val
  have h0 := wordVal_lt x 0; have h1 := wordVal_lt x 1
  have h2 := wordVal_lt x 2; have h3 := wordVal_lt x 3
  match j with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega

theorem u256Val_div_pow_update (x x' : math.u256_math.U256Muldiv) (j v : Nat)
    (hj : j < 4) (hv : v < 2 ^ 64)
    (hupd : ∀ k, wordVal x' k = if k = j then v else wordVal x k)
    (hbelow : ∀ k, k ≤ j → wordVal x k = 0) :
    u256Val x' / 2 ^ (64 * j) = (u256Val x / 2 ^ (64 * (j + 1))) * 2 ^ 64 + v := by
  rw [u256Val_div_pow_step x' j hj, hupd j]
  simp only [↓reduceIte]
  congr 2
  unfold u256Val
  have h0 := wordVal_lt x 0; have h1 := wordVal_lt x 1
  have h2 := wordVal_lt x 2; have h3 := wordVal_lt x 3
  rw [hupd 0, hupd 1, hupd 2, hupd 3]
  match j with
  | 0 => simp; omega
  | 1 => simp; omega
  | 2 => simp; omega
  | 3 => simp; omega

theorem div_loop0_ok (divisor dividend q0 q1 : math.u256_math.U256Muldiv)
    (m : Std.Usize) (k1 : Std.U128)
    (hm : m.val ≤ 4)
    (hdiv_zero : ∀ i, m.val ≤ i → wordVal dividend i = 0)
    (hd_pos : 0 < wordVal divisor 0)
    (hq0 : ∀ i, wordVal q0 i = 0)
    (hloop : math.u256_math.U256Muldiv.div_loop0
      ⟨core.ops.range.Range.mk 0#usize m⟩ divisor dividend q0 0#u128 = .ok (q1, k1)) :
    u256Val dividend = u256Val q1 * wordVal divisor 0 + k1.val ∧
    k1.val < wordVal divisor 0 := by
  unfold math.u256_math.U256Muldiv.div_loop0 at hloop
  let inv : (core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize) ×
      math.u256_math.U256Muldiv × Std.U128) → Prop :=
    fun st =>
      match st with
      | (⟨core.ops.range.Range.mk s e⟩, q, k) =>
        s = 0#usize ∧ e.val ≤ m.val ∧ k.val < wordVal divisor 0 ∧
        (∀ i, i < e.val → wordVal q i = 0) ∧
        u256Val dividend / 2 ^ (64 * e.val) =
          (u256Val q / 2 ^ (64 * e.val)) * wordVal divisor 0 + k.val
  let meas : (core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize) ×
      math.u256_math.U256Muldiv × Std.U128) → Nat :=
    fun st => match st with | (⟨core.ops.range.Range.mk _ e⟩, _, _) => e.val
  let post : (math.u256_math.U256Muldiv × Std.U128) → Prop :=
    fun res => u256Val dividend = u256Val res.1 * wordVal divisor 0 + res.2.val ∧
      res.2.val < wordVal divisor 0
  have hmain := loop_ok_inv meas inv post
    (fun (iter1, quotient1, k1) =>
      math.u256_math.U256Muldiv.div_loop0.body divisor dividend iter1 quotient1 k1)
  have hinit : inv (⟨core.ops.range.Range.mk 0#usize m⟩, q0, 0#u128) := by
    dsimp only [inv]
    refine ⟨rfl, le_refl _, by simpa using hd_pos, fun i _ => hq0 i, ?_⟩
    have hlt1 := u256Val_lt_pow_num_words dividend m.val hm hdiv_zero
    have hq0val : u256Val q0 = 0 := u256Val_eq_zero_of_num_words_zero q0 (fun i _ => hq0 i)
    rw [Nat.div_eq_of_lt hlt1, hq0val]
    simp
  refine hmain ?_ _ (q1, k1) hinit hloop
  intro st hinv
  rcases st with ⟨⟨⟨s, e⟩⟩, q, k⟩
  rcases hinv with ⟨rfl, hem, hklt, hqbelow, heq⟩
  have hd_lt : wordVal divisor 0 < 2 ^ 64 := wordVal_lt divisor 0
  constructor
  · intro y hb
    unfold math.u256_math.U256Muldiv.div_loop0.body at hb
    rw [bind_ok_iff] at hb; rcases hb with ⟨⟨o, iter1⟩, hnext, hb⟩
    have hspec := rev_range_next_ok 0#usize e o iter1 hnext
    by_cases hlt : (0#usize).val < e.val
    · rcases hspec.1 hlt with ⟨j, rfl, rfl, hj⟩
      change (do
        let i ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo k
        let i1 ← math.u256_math.U256Muldiv.get_word dividend j
        let d1 ← math.u256_math.hi_lo i i1
        let d2 ← math.u256_math.U256Muldiv.get_word_u128 divisor 0#usize
        let q' ← d1 / d2
        let i2 ← d2 * q'
        let k' ← d1 - i2
        let i3 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo q'
        let quotient1 ← math.u256_math.U256Muldiv.update_word q j i3
        ok (cont (_, quotient1, k'))) = ok (done y) at hb
      rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
      simp at hb
    · rcases hspec.2 (by omega) with ⟨rfl, rfl⟩
      change ok (done (q, k)) = ok (done y) at hb
      simp only [Result.ok.injEq, ControlFlow.done.injEq] at hb
      subst hb
      have he0 : e.val = 0 := by have : (0#usize).val = 0 := rfl; omega
      rw [he0] at heq
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one] at heq
      exact ⟨heq, hklt⟩
  · intro st' hb
    unfold math.u256_math.U256Muldiv.div_loop0.body at hb
    rw [bind_ok_iff] at hb; rcases hb with ⟨⟨o, iter1⟩, hnext, hb⟩
    have hspec := rev_range_next_ok 0#usize e o iter1 hnext
    by_cases hlt : (0#usize).val < e.val
    · rcases hspec.1 hlt with ⟨j, rfl, rfl, hj⟩
      change (do
        let i ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo k
        let i1 ← math.u256_math.U256Muldiv.get_word dividend j
        let d1 ← math.u256_math.hi_lo i i1
        let d2 ← math.u256_math.U256Muldiv.get_word_u128 divisor 0#usize
        let q' ← d1 / d2
        let i2 ← d2 * q'
        let k' ← d1 - i2
        let i3 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo q'
        let quotient1 ← math.u256_math.U256Muldiv.update_word q j i3
        ok (cont (_, quotient1, k'))) = ok (cont st') at hb
      rw [bind_ok_iff] at hb; rcases hb with ⟨i, hi, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨i1, hi1, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨d1, hd1, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨d2, hd2, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨q', hq', hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨i2, hi2, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨k', hk', hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨i3, hi3, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨quotient1, hquot1, hb⟩
      simp only [Result.ok.injEq, ControlFlow.cont.injEq] at hb
      subst hb
      have hival : i.val = k.val := by
        rw [lo_ok k i hi, Nat.mod_eq_of_lt (by omega)]
      have ⟨_, hi1val⟩ := get_word_ok dividend j i1 hi1
      have hd1val : d1.val = k.val * 2 ^ 64 + wordVal dividend j.val := by
        rw [hi_lo_ok i i1 d1 hd1, hival, hi1val]
      have ⟨_, hd2val⟩ := get_word_u128_ok divisor 0#usize d2 hd2
      have hd2eq : d2.val = wordVal divisor 0 := hd2val
      have ⟨_, hq'val⟩ := uscalar_div_ok d1 d2 q' hq'
      have ⟨_, hi2val⟩ := uscalar_mul_ok d2 q' i2 hi2
      have ⟨_, hk'val⟩ := uscalar_sub_ok d1 i2 k' hk'
      have hq'lt : q'.val < 2 ^ 64 := by
        rw [hq'val, hd1val, hd2eq, Nat.div_lt_iff_lt_mul hd_pos]
        have hwj := wordVal_lt dividend j.val
        have hkm : k.val + 1 ≤ wordVal divisor 0 := by omega
        calc k.val * 2 ^ 64 + wordVal dividend j.val
            < k.val * 2 ^ 64 + 2 ^ 64 := by omega
          _ = (k.val + 1) * 2 ^ 64 := by ring
          _ ≤ wordVal divisor 0 * 2 ^ 64 := Nat.mul_le_mul_right _ hkm
          _ = 2 ^ 64 * wordVal divisor 0 := by ring
      have hi3val : i3.val = q'.val := by
        rw [lo_ok q' i3 hi3, Nat.mod_eq_of_lt hq'lt]
      have ⟨_, hupd⟩ := update_word_ok q quotient1 j i3 hquot1
      have hd1_eq : d1.val = q'.val * wordVal divisor 0 + k'.val := by
        have hle : d2.val * q'.val ≤ d1.val := by rw [hq'val]; exact Nat.mul_div_le _ _
        have hcomm : d2.val * q'.val = q'.val * d2.val := Nat.mul_comm _ _
        rw [hk'val, hi2val, hd2eq]
        rw [hd2eq] at hle hcomm
        omega
      have hk'lt : k'.val < wordVal divisor 0 := by
        have hdm := Nat.div_add_mod d1.val d2.val
        have hmod := Nat.mod_lt d1.val (by omega : 0 < d2.val)
        rw [hk'val, hi2val, hq'val]
        omega
      refine ⟨⟨rfl, by omega, hk'lt, ?_, ?_⟩, by dsimp only [meas]; omega⟩
      · intro idx hidx
        rw [hupd idx]
        simp [show idx ≠ j.val by omega]
        exact hqbelow idx (by omega)
      · rw [u256Val_div_pow_step dividend j.val (by omega)]
        rw [u256Val_div_pow_update q quotient1 j.val i3.val (by omega) i3.hBounds hupd (fun l hl => hqbelow l (by omega))]
        rw [hj, heq, hi3val]
        calc (u256Val q / 2 ^ (64 * e.val) * wordVal divisor 0 + k.val) * 2 ^ 64 + wordVal dividend j.val
            = u256Val q / 2 ^ (64 * e.val) * 2 ^ 64 * wordVal divisor 0 + d1.val := by rw [hd1val]; ring
          _ = (u256Val q / 2 ^ (64 * e.val) * 2 ^ 64 + q'.val) * wordVal divisor 0 + k'.val := by
              rw [hd1_eq]; ring
    · rcases hspec.2 (by omega) with ⟨rfl, rfl⟩
      change ok (done (q, k)) = ok (cont st') at hb
      simp at hb

/-! ### Section 5: Knuth Algorithm D (div_loop_loop0, loop1, loop2, div_loop, div_loop1) -/

theorem div_loop_loop0_ok
    (d1 qhat rhat d1_2 cmp1 cmp2 qhat_out : Std.U128)
    (d0 d0_2 U_hi V n : Nat)
    (hn : 2 ≤ n)
    (hd1_ge : 2 ^ 63 ≤ d1.val) (hd1_lt : d1.val < 2 ^ 64)
    (hd1_2_lt : d1_2.val < 2 ^ 64) (hd0_2_lt : d0_2 < 2 ^ 64)
    (hd0_lt : d0 < (d1.val + 1) * 2 ^ 64)
    (hqhat_init : qhat.val = d0 / d1.val)
    (hrhat_init : rhat.val = d0 % d1.val)
    (hcmp1_init : cmp1.val = rhat.val * 2 ^ 64 + d0_2)
    (hcmp2_init : cmp2.val = qhat.val * d1_2.val)
    (hU_lo : (d0 * 2 ^ 64 + d0_2) * 2 ^ (64 * (n - 2)) ≤ U_hi)
    (hU_hi : U_hi < (d0 * 2 ^ 64 + d0_2 + 1) * 2 ^ (64 * (n - 2)))
    (hV_lo : (d1.val * 2 ^ 64 + d1_2.val) * 2 ^ (64 * (n - 2)) ≤ V)
    (hV_hi : V < (d1.val * 2 ^ 64 + d1_2.val + 1) * 2 ^ (64 * (n - 2)))
    (hU_lt_VB : U_hi < V * 2 ^ 64)
    (hloop : math.u256_math.div_loop_loop0 d1 qhat rhat d1_2 cmp1 cmp2 = .ok qhat_out) :
    qhat_out.val < 2 ^ 64 ∧ U_hi / V ≤ qhat_out.val ∧ qhat_out.val ≤ U_hi / V + 1 := by
  have hV_pos : 0 < V := by
    have : 0 < 2 ^ (64 * (n - 2)) := Nat.two_pow_pos _
    have : 0 < d1.val * 2 ^ 64 + d1_2.val := by omega
    exact lt_of_lt_of_le (Nat.mul_pos ‹_› ‹_›) hV_lo
  have hqtrue_lt : U_hi / V < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul hV_pos]; simpa [Nat.mul_comm] using hU_lt_VB
  have hqhat_le_B1 : qhat.val ≤ 2 ^ 64 + 1 := by
    rw [hqhat_init]
    have : d0 < (2 ^ 64 + 2) * d1.val := by
      have : (d1.val + 1) * 2 ^ 64 ≤ (2 ^ 64 + 2) * d1.val := by nlinarith
      omega
    have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
    omega
  have hqtrue_le_qhat : U_hi / V ≤ qhat.val := by
    rw [hqhat_init]
    have hpow : 2 ^ (64 * (n - 1)) = 2 ^ 64 * 2 ^ (64 * (n - 2)) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hV_ge : d1.val * 2 ^ (64 * (n - 1)) ≤ V := by
      calc d1.val * 2 ^ (64 * (n - 1))
          = d1.val * 2 ^ 64 * 2 ^ (64 * (n - 2)) := by rw [hpow]; ring
        _ ≤ (d1.val * 2 ^ 64 + d1_2.val) * 2 ^ (64 * (n - 2)) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ V := hV_lo
    have hU_lt' : U_hi < (d0 + 1) * 2 ^ (64 * (n - 1)) := by
      calc U_hi < (d0 * 2 ^ 64 + d0_2 + 1) * 2 ^ (64 * (n - 2)) := hU_hi
        _ ≤ (d0 + 1) * 2 ^ 64 * 2 ^ (64 * (n - 2)) := Nat.mul_le_mul_right _ (by omega)
        _ = (d0 + 1) * 2 ^ (64 * (n - 1)) := by rw [hpow]; ring
    have hmul : (U_hi / V) * d1.val < d0 + 1 := by
      by_contra hge
      push Not at hge
      have h1 : (d0 + 1) * 2 ^ (64 * (n - 1)) ≤ (U_hi / V) * V := by
        calc (d0 + 1) * 2 ^ (64 * (n - 1))
            ≤ (U_hi / V) * d1.val * 2 ^ (64 * (n - 1)) := Nat.mul_le_mul_right _ hge
          _ = (U_hi / V) * (d1.val * 2 ^ (64 * (n - 1))) := by ring
          _ ≤ (U_hi / V) * V := Nat.mul_le_mul_left _ hV_ge
      have h2 : (U_hi / V) * V ≤ U_hi := Nat.div_mul_le_self U_hi V
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  unfold math.u256_math.div_loop_loop0 at hloop
  let inv : (Std.U128 × Std.U128 × Std.U128 × Std.U128) → Prop :=
    fun st =>
      match st with
      | (qh, rh, c1, c2) =>
        qh.val ≤ 2 ^ 64 + 1 ∧
        U_hi / V ≤ qh.val ∧
        rh.val < 2 ^ 64 ∧
        qh.val * d1.val + rh.val = d0 ∧
        c1.val = rh.val * 2 ^ 64 + d0_2 ∧
        c2.val = qh.val * d1_2.val
  let meas : (Std.U128 × Std.U128 × Std.U128 × Std.U128) → Nat :=
    fun st => st.1.val
  let post : Std.U128 → Prop :=
    fun res => res.val < 2 ^ 64 ∧ U_hi / V ≤ res.val ∧ res.val ≤ U_hi / V + 1
  have hmain := loop_ok_inv meas inv post
    (fun (q1, r1, c1, c2) => math.u256_math.div_loop_loop0.body d1 d1_2 q1 r1 c1 c2)
  have hinit : inv (qhat, rhat, cmp1, cmp2) := by
    refine ⟨hqhat_le_B1, hqtrue_le_qhat, ?_, ?_, hcmp1_init, hcmp2_init⟩
    · rw [hrhat_init]; exact lt_trans (Nat.mod_lt d0 (by omega)) hd1_lt
    · rw [hqhat_init, hrhat_init, Nat.mul_comm, Nat.div_add_mod]
  refine hmain ?_ _ qhat_out hinit hloop
  -- Helper for the decrement-and-check branch shared by both if-arms
  have hdecr_step : ∀ (qh rh c1 c2 : Std.U128),
      inv (qh, rh, c1, c2) →
      (2 ^ 64 ≤ qh.val ∨ c2.val > c1.val) →
      (∀ y, (Aeneas.Std.bind (qh - 1#u128) fun qh1 =>
        Aeneas.Std.bind (rh + d1) fun rh1 =>
        Aeneas.Std.bind (U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi rh1) fun i1 =>
        if (i1 != 0#u64) = true then ok (done qh1)
        else
          Aeneas.Std.bind (U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo rh1) fun i2 =>
          Aeneas.Std.bind (U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo c1) fun i3 =>
          Aeneas.Std.bind (math.u256_math.hi_lo i2 i3) fun c11 =>
          Aeneas.Std.bind (c2 - d1_2) fun c21 =>
          ok (cont (qh1, rh1, c11, c21))) = .ok (.done y) → post y) ∧
      (∀ st', (Aeneas.Std.bind (qh - 1#u128) fun qh1 =>
        Aeneas.Std.bind (rh + d1) fun rh1 =>
        Aeneas.Std.bind (U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi rh1) fun i1 =>
        if (i1 != 0#u64) = true then ok (done qh1)
        else
          Aeneas.Std.bind (U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo rh1) fun i2 =>
          Aeneas.Std.bind (U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo c1) fun i3 =>
          Aeneas.Std.bind (math.u256_math.hi_lo i2 i3) fun c11 =>
          Aeneas.Std.bind (c2 - d1_2) fun c21 =>
          ok (cont (qh1, rh1, c11, c21))) = .ok (.cont st') → inv st' ∧ meas st' < meas (qh, rh, c1, c2)) := by
    intro qh rh c1 c2 ⟨hqh_le, hqtrue_le, hrh_lt, hdiv_eq, hc1_eq, hc2_eq⟩ hcond
    have hqtrue_le_pred : U_hi / V ≤ qh.val - 1 := by
      rcases hcond with hgeB | hgt
      · omega
      · have hmul_gt : qh.val * (d1.val * 2 ^ 64 + d1_2.val) > d0 * 2 ^ 64 + d0_2 := by
          have : qh.val * (d1.val * 2 ^ 64 + d1_2.val) = qh.val * d1.val * 2 ^ 64 + qh.val * d1_2.val := by ring
          have : d0 * 2 ^ 64 + d0_2 = qh.val * d1.val * 2 ^ 64 + (rh.val * 2 ^ 64 + d0_2) := by
            rw [← hdiv_eq]; ring
          omega
        have hqhV_gt : U_hi < qh.val * V := by
          calc U_hi < (d0 * 2 ^ 64 + d0_2 + 1) * 2 ^ (64 * (n - 2)) := hU_hi
            _ ≤ qh.val * (d1.val * 2 ^ 64 + d1_2.val) * 2 ^ (64 * (n - 2)) := Nat.mul_le_mul_right _ (by omega)
            _ = qh.val * ((d1.val * 2 ^ 64 + d1_2.val) * 2 ^ (64 * (n - 2))) := by ring
            _ ≤ qh.val * V := Nat.mul_le_mul_left _ hV_lo
        have : U_hi / V < qh.val := (Nat.div_lt_iff_lt_mul hV_pos).mpr (by simpa [Nat.mul_comm] using hqhV_gt)
        omega
    constructor
    · intro y hb
      rw [bind_ok_iff] at hb; rcases hb with ⟨qh1, hqh1, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨rh1, hrh1, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨i1, hi1, hb⟩
      have ⟨hqh_ge1, hqh1v⟩ := uscalar_sub_ok qh 1#u128 qh1 hqh1
      have hqh1val : qh1.val = qh.val - 1 := by simpa using hqh1v
      have ⟨_, hrh1v⟩ := uscalar_add_ok rh d1 rh1 hrh1
      have hi1v := hi_ok rh1 i1 hi1
      by_cases hne : i1 ≠ 0#u64
      · simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte,
          Result.ok.injEq, ControlFlow.done.injEq] at hb
        subst hb
        have hrh1_ge : 2 ^ 64 ≤ rh1.val := by
          by_contra hlt
          apply hne; apply UScalar.eq_of_val_eq
          have h0 : (0#u64).val = 0 := rfl
          rw [hi1v, h0, Nat.div_eq_of_lt (by omega)]
        have hdiv1 : qh1.val * d1.val + rh1.val = d0 := by
          have h1v : (1#u128).val = 1 := rfl
          have : qh.val = qh1.val + 1 := by omega
          rw [hrh1v, ← hdiv_eq, this]; ring
        have hqh1_lt : qh1.val < 2 ^ 64 := by
          by_contra hge
          push Not at hge
          have hmul : 2 ^ 64 * d1.val ≤ qh1.val * d1.val := Nat.mul_le_mul_right d1.val hge
          have hd0' : qh1.val * d1.val + rh1.val < 2 ^ 64 * d1.val + 2 ^ 64 := by
            rw [hdiv1]
            calc d0 < (d1.val + 1) * 2 ^ 64 := hd0_lt
              _ = 2 ^ 64 * d1.val + 2 ^ 64 := by ring
          omega
        -- Show qh1 ≤ U_hi / V + 1
        have hqh1_le : qh1.val ≤ U_hi / V + 1 := by
          by_cases h0 : qh1.val = 0
          · rw [h0]; exact Nat.zero_le _
          · have hpow : 2 ^ (64 * (n - 1)) = 2 ^ 64 * 2 ^ (64 * (n - 2)) := by
              rw [← Nat.pow_add]; congr 1; omega
            have hV_lt' : V < (d1.val + 1) * 2 ^ (64 * (n - 1)) := by
              calc V < (d1.val * 2 ^ 64 + d1_2.val + 1) * 2 ^ (64 * (n - 2)) := hV_hi
                _ ≤ (d1.val + 1) * 2 ^ 64 * 2 ^ (64 * (n - 2)) := Nat.mul_le_mul_right _ (by omega)
                _ = (d1.val + 1) * 2 ^ (64 * (n - 1)) := by rw [hpow]; ring
            have hU_ge' : d0 * 2 ^ (64 * (n - 1)) ≤ U_hi := by
              calc d0 * 2 ^ (64 * (n - 1))
                  = d0 * 2 ^ 64 * 2 ^ (64 * (n - 2)) := by rw [hpow]; ring
                _ ≤ (d0 * 2 ^ 64 + d0_2) * 2 ^ (64 * (n - 2)) := Nat.mul_le_mul_right _ (by omega)
                _ ≤ U_hi := hU_lo
            have hmul_le : (qh1.val - 1) * (d1.val + 1) ≤ d0 := by
              have h1 : (qh1.val - 1) * (d1.val + 1) + (d1.val + 1) = qh1.val * (d1.val + 1) := by
                rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
              have h2 : qh1.val * (d1.val + 1) = qh1.val * d1.val + qh1.val := by ring
              have h3 : qh1.val * d1.val + qh1.val ≤ d0 := by omega
              omega
            have hltU : (qh1.val - 1) * V ≤ U_hi := by
              calc (qh1.val - 1) * V
                  ≤ (qh1.val - 1) * ((d1.val + 1) * 2 ^ (64 * (n - 1))) := Nat.mul_le_mul_left _ (le_of_lt hV_lt')
                _ = (qh1.val - 1) * (d1.val + 1) * 2 ^ (64 * (n - 1)) := by ring
                _ ≤ d0 * 2 ^ (64 * (n - 1)) := Nat.mul_le_mul_right _ hmul_le
                _ ≤ U_hi := hU_ge'
            have hsub : qh1.val - 1 ≤ U_hi / V := (Nat.le_div_iff_mul_le hV_pos).mpr hltU
            omega
        exact ⟨hqh1_lt, by omega, hqh1_le⟩
      · simp only [bne_iff_ne, hne, ↓reduceIte] at hb
        rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
        rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
        rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
        rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
        simp at hb
    · intro st' hb
      rw [bind_ok_iff] at hb; rcases hb with ⟨qh1, hqh1, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨rh1, hrh1, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨i1, hi1, hb⟩
      have ⟨hqh_ge1, hqh1v⟩ := uscalar_sub_ok qh 1#u128 qh1 hqh1
      have hqh1val : qh1.val = qh.val - 1 := by simpa using hqh1v
      have ⟨_, hrh1v⟩ := uscalar_add_ok rh d1 rh1 hrh1
      have hi1v := hi_ok rh1 i1 hi1
      by_cases hne : i1 ≠ 0#u64
      · simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte,
          Result.ok.injEq, reduceCtorEq] at hb
      · push Not at hne
        simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hb
        rw [bind_ok_iff] at hb; rcases hb with ⟨i2, hi2, hb⟩
        rw [bind_ok_iff] at hb; rcases hb with ⟨i3, hi3, hb⟩
        rw [bind_ok_iff] at hb; rcases hb with ⟨c11, hc11, hb⟩
        rw [bind_ok_iff] at hb; rcases hb with ⟨c21, hc21, hb⟩
        simp only [Result.ok.injEq, ControlFlow.cont.injEq] at hb
        subst hb
        have hrh1_lt : rh1.val < 2 ^ 64 := by
          have : i1.val = 0 := by rw [hne]; rfl
          rw [hi1v] at this
          omega
        have hi2v : i2.val = rh1.val := by rw [lo_ok rh1 i2 hi2, Nat.mod_eq_of_lt hrh1_lt]
        have hi3v : i3.val = d0_2 := by
          rw [lo_ok c1 i3 hi3, hc1_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd0_2_lt]
        have hc11v : c11.val = rh1.val * 2 ^ 64 + d0_2 := by
          rw [hi_lo_ok i2 i3 c11 hc11, hi2v, hi3v]
        have ⟨_, hc21v⟩ := uscalar_sub_ok c2 d1_2 c21 hc21
        have hqh_pos : 1 ≤ qh.val := by simpa using hqh_ge1
        have hc21_eq : c21.val = qh1.val * d1_2.val := by
          rw [hc21v, hc2_eq, hqh1val, Nat.sub_mul, Nat.one_mul]
        have hdiv1 : qh1.val * d1.val + rh1.val = d0 := by
          have : qh.val = qh1.val + 1 := by omega
          rw [hrh1v, ← hdiv_eq, this]; ring
        refine ⟨⟨by omega, by omega, hrh1_lt, hdiv1, hc11v, hc21_eq⟩, ?_⟩
        dsimp only [meas]; omega
  intro st hinv
  rcases st with ⟨qh, rh, c1, c2⟩
  rcases hinv with ⟨hqh_le, hqtrue_le, hrh_lt, hdiv_eq, hc1_eq, hc2_eq⟩
  have hinv_all : inv (qh, rh, c1, c2) := ⟨hqh_le, hqtrue_le, hrh_lt, hdiv_eq, hc1_eq, hc2_eq⟩
  constructor
  · intro y hb
    unfold math.u256_math.div_loop_loop0.body at hb
    rw [bind_ok_iff] at hb; rcases hb with ⟨i, hi, hb⟩
    have hiv := hi_ok qh i hi
    by_cases hne : i ≠ 0#u64
    · have hne_b : (i != 0#u64) = true := bne_iff_ne.mpr hne
      simp only [hne_b, ↓reduceIte] at hb
      have hgeB : 2 ^ 64 ≤ qh.val := by
        by_contra hlt
        apply hne; apply UScalar.eq_of_val_eq
        have h0 : (0#u64).val = 0 := rfl
        rw [hiv, h0, Nat.div_eq_of_lt (by omega)]
      exact (hdecr_step qh rh c1 c2 hinv_all (Or.inl hgeB)).1 y hb
    · push Not at hne
      simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hb
      have hqh_lt : qh.val < 2 ^ 64 := by
        have : i.val = 0 := by rw [hne]; rfl
        rw [hiv] at this; omega
      by_cases hgt : c2 > c1
      · simp only [hgt, ↓reduceIte] at hb
        have hgtv : c2.val > c1.val := by scalar_tac
        exact (hdecr_step qh rh c1 c2 hinv_all (Or.inr hgtv)).1 y hb
      · simp only [hgt, ↓reduceIte, Result.ok.injEq, ControlFlow.done.injEq] at hb
        subst hb
        have hle_cmp : c2.val ≤ c1.val := by scalar_tac
        -- Show qh ≤ U_hi / V + 1
        have hqh_le_plus1 : qh.val ≤ U_hi / V + 1 := by
          by_cases h0 : qh.val = 0
          · rw [h0]; exact Nat.zero_le _
          · have h1 : qh.val * (d1.val * 2 ^ 64 + d1_2.val) ≤ d0 * 2 ^ 64 + d0_2 := by
              have : qh.val * (d1.val * 2 ^ 64 + d1_2.val) = qh.val * d1.val * 2 ^ 64 + qh.val * d1_2.val := by ring
              have : d0 * 2 ^ 64 + d0_2 = qh.val * d1.val * 2 ^ 64 + (rh.val * 2 ^ 64 + d0_2) := by
                rw [← hdiv_eq]; ring
              omega
            have h2 : (qh.val - 1) * (d1.val * 2 ^ 64 + d1_2.val + 1) ≤ qh.val * (d1.val * 2 ^ 64 + d1_2.val) := by
              have h3 : qh.val * (d1.val * 2 ^ 64 + d1_2.val) =
                  (qh.val - 1) * (d1.val * 2 ^ 64 + d1_2.val) + (d1.val * 2 ^ 64 + d1_2.val) := by
                rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
              have h4 : (qh.val - 1) * (d1.val * 2 ^ 64 + d1_2.val + 1) =
                  (qh.val - 1) * (d1.val * 2 ^ 64 + d1_2.val) + (qh.val - 1) := by ring
              have h5 : 2 ^ 64 ≤ d1.val * 2 ^ 64 := Nat.le_mul_of_pos_left _ (by omega)
              omega
            have hltU : (qh.val - 1) * V ≤ U_hi := by
              calc (qh.val - 1) * V
                  ≤ (qh.val - 1) * ((d1.val * 2 ^ 64 + d1_2.val + 1) * 2 ^ (64 * (n - 2))) :=
                      Nat.mul_le_mul_left _ (le_of_lt hV_hi)
                _ = (qh.val - 1) * (d1.val * 2 ^ 64 + d1_2.val + 1) * 2 ^ (64 * (n - 2)) := by ring
                _ ≤ (d0 * 2 ^ 64 + d0_2) * 2 ^ (64 * (n - 2)) := Nat.mul_le_mul_right _ (le_trans h2 h1)
                _ ≤ U_hi := hU_lo
            have hsub : qh.val - 1 ≤ U_hi / V := (Nat.le_div_iff_mul_le hV_pos).mpr hltU
            omega
        exact ⟨hqh_lt, hqtrue_le, hqh_le_plus1⟩
  · intro st' hb
    unfold math.u256_math.div_loop_loop0.body at hb
    rw [bind_ok_iff] at hb; rcases hb with ⟨i, hi, hb⟩
    have hiv := hi_ok qh i hi
    by_cases hne : i ≠ 0#u64
    · have hne_b : (i != 0#u64) = true := bne_iff_ne.mpr hne
      simp only [hne_b, ↓reduceIte] at hb
      have hgeB : 2 ^ 64 ≤ qh.val := by
        by_contra hlt
        apply hne; apply UScalar.eq_of_val_eq
        have h0 : (0#u64).val = 0 := rfl
        rw [hiv, h0, Nat.div_eq_of_lt (by omega)]
      exact (hdecr_step qh rh c1 c2 hinv_all (Or.inl hgeB)).2 st' hb
    · push Not at hne
      simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hb
      by_cases hgt : c2 > c1
      · simp only [hgt, ↓reduceIte] at hb
        have hgtv : c2.val > c1.val := by scalar_tac
        exact (hdecr_step qh rh c1 c2 hinv_all (Or.inr hgtv)).2 st' hb
      · simp only [hgt, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hb

/-! ### wordSum and div_loop_loop1 / div_loop_loop2 -/

def wordSum (x : math.u256_math.U256Muldiv) (start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => wordSum x start n + wordVal x (start + n) * 2 ^ (64 * n)

theorem wordSum_lt (x : math.u256_math.U256Muldiv) (start len : Nat) :
    wordSum x start len < 2 ^ (64 * len) := by
  induction len with
  | zero => simp [wordSum]
  | succ len ih =>
    simp only [wordSum]
    have hw := wordVal_lt x (start + len)
    have hp : 2 ^ (64 * (len + 1)) = 2 ^ 64 * 2 ^ (64 * len) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hmul : (wordVal x (start + len) + 1) * 2 ^ (64 * len) ≤ 2 ^ 64 * 2 ^ (64 * len) :=
      Nat.mul_le_mul_right _ (by omega)
    have hadd : wordSum x start len + wordVal x (start + len) * 2 ^ (64 * len) <
        (wordVal x (start + len) + 1) * 2 ^ (64 * len) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega

theorem wordSum_congr (x y : math.u256_math.U256Muldiv) (start len : Nat)
    (h : ∀ i, i < len → wordVal x (start + i) = wordVal y (start + i)) :
    wordSum x start len = wordSum y start len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [wordSum]
    rw [ih (fun i hi => h i (by omega)), h len (by omega)]

theorem wordSum_zero_eq_u256Val (x : math.u256_math.U256Muldiv) (n : Nat)
    (hn : n ≤ 4) (hzero : ∀ i, n ≤ i → wordVal x i = 0) :
    wordSum x 0 n = u256Val x := by
  unfold u256Val
  match n with
  | 0 => simp [wordSum, hzero 0 (by omega), hzero 1 (by omega), hzero 2 (by omega), hzero 3 (by omega)]
  | 1 => simp [wordSum, hzero 1 (by omega), hzero 2 (by omega), hzero 3 (by omega)]
  | 2 => simp [wordSum, hzero 2 (by omega), hzero 3 (by omega)]
  | 3 => simp [wordSum, hzero 3 (by omega)]
  | 4 => simp [wordSum]

theorem div_loop1_step_arith (u k q v : Nat)
    (hu : u < 2 ^ 64) (hk : k < 2 ^ 64) (hq : q < 2 ^ 64) (hv : v < 2 ^ 64) :
    let p := q * v
    let p_lo := p % 2 ^ 64
    let p_hi := p / 2 ^ 64
    let t : BitVec 128 := BitVec.ofNat 128 u - BitVec.ofNat 128 k - BitVec.ofNat 128 p_lo
    let r := t.toNat % 2 ^ 64
    let k' : BitVec 64 := BitVec.ofNat 64 p_hi - BitVec.ofNat 64 (t.toNat / 2 ^ 64)
    u + k'.toNat * 2 ^ 64 = r + k + q * v := by
  intro p p_lo p_hi t r k'
  have hp_le : p ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hp_div : p = p_hi * 2 ^ 64 + p_lo := by
    dsimp only [p_hi, p_lo]; rw [Nat.mul_comm, Nat.div_add_mod]
  have hp_lo_lt : p_lo < 2 ^ 64 := Nat.mod_lt _ (by omega)
  have hp_hi_le : p_hi ≤ 2 ^ 64 - 2 := by
    have : (2 ^ 64 - 1) * (2 ^ 64 - 1) = (2 ^ 64 - 2) * 2 ^ 64 + 1 := by decide
    omega
  have ht_eq : t.toNat = (u + 2 ^ 128 - k + 2 ^ 128 - p_lo) % 2 ^ 128 := by
    dsimp only [t]
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hu' : u % 2 ^ 128 = u := Nat.mod_eq_of_lt (by omega)
    have hk' : k % 2 ^ 128 = k := Nat.mod_eq_of_lt (by omega)
    have hplo' : p_lo % 2 ^ 128 = p_lo := Nat.mod_eq_of_lt (by omega)
    rw [hu', hk', hplo']
    have h1 : (2 ^ 128 - k + u) % 2 ^ 128 = (u + 2 ^ 128 - k) % 2 ^ 128 := by congr 1; omega
    rw [h1]
    have h2 : (2 ^ 128 - p_lo + (u + 2 ^ 128 - k) % 2 ^ 128) % 2 ^ 128 =
        (u + 2 ^ 128 - k + 2 ^ 128 - p_lo) % 2 ^ 128 := by
      have : (2 ^ 128 - p_lo + (u + 2 ^ 128 - k) % 2 ^ 128) % 2 ^ 128 =
          (2 ^ 128 - p_lo + (u + 2 ^ 128 - k)) % 2 ^ 128 := by
        rw [Nat.add_mod_mod]
      rw [this]; congr 1; omega
    exact h2
  have hk'_eq : k'.toNat = (p_hi + 2 ^ 64 - (t.toNat / 2 ^ 64) % 2 ^ 64) % 2 ^ 64 := by
    dsimp only [k']
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : p_hi < 2 ^ 64)]
    congr 1; omega
  by_cases hc1 : k + p_lo ≤ u
  · have ht_val : t.toNat = u - k - p_lo := by rw [ht_eq]; omega
    have hdiv : t.toNat / 2 ^ 64 = 0 := by rw [ht_val]; omega
    have hr_val : r = u - k - p_lo := by dsimp only [r]; rw [ht_val]; omega
    have hk'_val : k'.toNat = p_hi := by rw [hk'_eq, hdiv]; omega
    rw [hk'_val, hr_val]; omega
  · by_cases hc2 : k + p_lo ≤ u + 2 ^ 64
    · have ht_val : t.toNat = (2 ^ 64 - 1) * 2 ^ 64 + (u + 2 ^ 64 - k - p_lo) := by
        rw [ht_eq]; omega
      have hdiv : t.toNat / 2 ^ 64 = 2 ^ 64 - 1 := by rw [ht_val]; omega
      have hr_val : r = u + 2 ^ 64 - k - p_lo := by dsimp only [r]; rw [ht_val]; omega
      have hk'_val : k'.toNat = p_hi + 1 := by rw [hk'_eq, hdiv]; omega
      rw [hk'_val, hr_val]; omega
    · have hp_hi_le3 : p_hi ≤ 2 ^ 64 - 3 := by
        have hplo_ge2 : 2 ≤ p_lo := by omega
        have : (2 ^ 64 - 1) * (2 ^ 64 - 1) = (2 ^ 64 - 2) * 2 ^ 64 + 1 := by decide
        omega
      have ht_val : t.toNat = (2 ^ 64 - 2) * 2 ^ 64 + (u + 2 * 2 ^ 64 - k - p_lo) := by
        rw [ht_eq]; omega
      have hdiv : t.toNat / 2 ^ 64 = 2 ^ 64 - 2 := by rw [ht_val]; omega
      have hr_val : r = u + 2 * 2 ^ 64 - k - p_lo := by dsimp only [r]; rw [ht_val]; omega
      have hk'_val : k'.toNat = p_hi + 2 := by rw [hk'_eq, hdiv]; omega
      rw [hk'_val, hr_val]; omega

theorem div_loop_loop1_ok (j n : Std.Usize)
    (dividend divisor dividend1 : math.u256_math.U256Muldiv)
    (qhat k_out : Std.U128)
    (hjn : j.val + n.val ≤ 4)
    (hqhat : qhat.val < 2 ^ 64)
    (hloop : math.u256_math.div_loop_loop1
      (core.ops.range.Range.mk 0#usize n) j dividend divisor qhat 0#u128 = .ok (dividend1, k_out)) :
    k_out.val < 2 ^ 64 ∧
    (∀ idx, idx < j.val ∨ j.val + n.val ≤ idx → wordVal dividend1 idx = wordVal dividend idx) ∧
    wordSum dividend j.val n.val + k_out.val * 2 ^ (64 * n.val) =
      wordSum dividend1 j.val n.val + qhat.val * wordSum divisor 0 n.val := by
  unfold math.u256_math.div_loop_loop1 at hloop
  let inv : (core.ops.range.Range Std.Usize × math.u256_math.U256Muldiv × Std.U128) → Prop :=
    fun st =>
      match st with
      | (core.ops.range.Range.mk s e, d, k) =>
        e = n ∧ s.val ≤ n.val ∧ k.val < 2 ^ 64 ∧
        (∀ idx, idx < j.val ∨ j.val + s.val ≤ idx → wordVal d idx = wordVal dividend idx) ∧
        wordSum dividend j.val s.val + k.val * 2 ^ (64 * s.val) =
          wordSum d j.val s.val + qhat.val * wordSum divisor 0 s.val
  let meas : (core.ops.range.Range Std.Usize × math.u256_math.U256Muldiv × Std.U128) → Nat :=
    fun st => match st with | (core.ops.range.Range.mk s e, _, _) => e.val - s.val
  let post : (math.u256_math.U256Muldiv × Std.U128) → Prop :=
    fun res =>
      res.2.val < 2 ^ 64 ∧
      (∀ idx, idx < j.val ∨ j.val + n.val ≤ idx → wordVal res.1 idx = wordVal dividend idx) ∧
      wordSum dividend j.val n.val + res.2.val * 2 ^ (64 * n.val) =
        wordSum res.1 j.val n.val + qhat.val * wordSum divisor 0 n.val
  have hmain := loop_ok_inv meas inv post
    (fun (iter1, dividend1, k1) => math.u256_math.div_loop_loop1.body j divisor qhat iter1 dividend1 k1)
  have hinit : inv (core.ops.range.Range.mk 0#usize n, dividend, 0#u128) := by
    dsimp only [inv]
    have h0 : (0#usize).val = 0 := rfl
    have hk0 : (0#u128).val = 0 := rfl
    refine ⟨rfl, by omega, by decide, fun _ _ => rfl, ?_⟩
    simp [h0, hk0, wordSum]
  refine hmain ?_ _ (dividend1, k_out) hinit hloop
  intro st hinv
  rcases st with ⟨⟨s, e⟩, d, k⟩
  rcases hinv with ⟨rfl, hsn, hklt, hframe, hsum⟩
  constructor
  · intro y hb
    unfold math.u256_math.div_loop_loop1.body at hb
    rw [bind_ok_iff] at hb; rcases hb with ⟨⟨o, iter1⟩, hnext, hb⟩
    have hspec := range_next_ok s e o iter1 hnext
    by_cases hlt : s.val < e.val
    · rcases hspec.1 hlt with ⟨s', rfl, rfl, hs'⟩
      change (do
        let i1 ← math.u256_math.U256Muldiv.get_word_u128 divisor s
        let p ← qhat * i1
        let i2 ← j + s
        let i3 ← math.u256_math.U256Muldiv.get_word_u128 d i2
        let i4 ← lift (core.num.U128.wrapping_sub i3 k)
        let i5 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 p
        let t ← lift (core.num.U128.wrapping_sub i4 i5)
        let i6 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo t
        let d1 ← math.u256_math.U256Muldiv.update_word d i2 i6
        let i7 ← p >>> math.u256_math.U64_RESOLUTION
        let i8 ← lift (UScalar.cast .U64 i7)
        let i9 ← t >>> math.u256_math.U64_RESOLUTION
        let i10 ← lift (UScalar.cast .U64 i9)
        let i11 ← lift (core.num.U64.wrapping_sub i8 i10)
        let k1 ← lift (UScalar.cast .U128 i11)
        ok (cont (_, d1, k1))) = ok (done y) at hb
      rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
      simp only [lift, bind_ok] at hb
      rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
      simp only [Result.ok.injEq, reduceCtorEq] at hb
    · rcases hspec.2 (by omega) with ⟨rfl, rfl⟩
      change ok (done (d, k)) = ok (done y) at hb
      simp only [Result.ok.injEq, ControlFlow.done.injEq] at hb
      subst hb
      have hseq : s.val = e.val := by omega
      rw [hseq] at hframe hsum
      exact ⟨hklt, hframe, hsum⟩
  · intro st' hb
    unfold math.u256_math.div_loop_loop1.body at hb
    rw [bind_ok_iff] at hb; rcases hb with ⟨⟨o, iter1⟩, hnext, hb⟩
    have hspec := range_next_ok s e o iter1 hnext
    by_cases hlt : s.val < e.val
    · rcases hspec.1 hlt with ⟨s', rfl, rfl, hs'⟩
      change (do
        let i1 ← math.u256_math.U256Muldiv.get_word_u128 divisor s
        let p ← qhat * i1
        let i2 ← j + s
        let i3 ← math.u256_math.U256Muldiv.get_word_u128 d i2
        let i4 ← lift (core.num.U128.wrapping_sub i3 k)
        let i5 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 p
        let t ← lift (core.num.U128.wrapping_sub i4 i5)
        let i6 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo t
        let d1 ← math.u256_math.U256Muldiv.update_word d i2 i6
        let i7 ← p >>> math.u256_math.U64_RESOLUTION
        let i8 ← lift (UScalar.cast .U64 i7)
        let i9 ← t >>> math.u256_math.U64_RESOLUTION
        let i10 ← lift (UScalar.cast .U64 i9)
        let i11 ← lift (core.num.U64.wrapping_sub i8 i10)
        let k1 ← lift (UScalar.cast .U128 i11)
        ok (cont (_, d1, k1))) = ok (cont st') at hb
      rw [bind_ok_iff] at hb; rcases hb with ⟨i1, hi1, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨p, hp, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨i2, hi2, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨i3, hi3, hb⟩
      simp only [lift, bind_ok] at hb
      rw [bind_ok_iff] at hb; rcases hb with ⟨i5, hi5, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨i6, hi6, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨d1, hd1, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨i7, hi7, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨i9, hi9, hb⟩
      simp only [Result.ok.injEq, ControlFlow.cont.injEq] at hb
      subst hb
      have ⟨_, hi1v⟩ := get_word_u128_ok divisor s i1 hi1
      have ⟨_, hpv⟩ := uscalar_mul_ok qhat i1 p hp
      have ⟨_, hi2v⟩ := uscalar_add_ok j s i2 hi2
      have ⟨_, hi3v⟩ := get_word_u128_ok d i2 i3 hi3
      have hi3eq : i3.val = wordVal dividend (j.val + s.val) := by
        rw [hi3v, hi2v, hframe (j.val + s.val) (Or.inr (le_refl _))]
      have hi5v : i5.val = p.val % 2 ^ 64 := lo_u128_ok p i5 hi5
      let t := core.num.U128.wrapping_sub (core.num.U128.wrapping_sub i3 k) i5
      have hi6v : i6.val = t.val % 2 ^ 64 := lo_ok t i6 hi6
      have ⟨_, hupd⟩ := update_word_ok d d1 i2 i6 hd1
      have hi7v : i7.val = p.val / 2 ^ 64 := by
        have ⟨_, hv⟩ := uscalar_shr_ok p math.u256_math.U64_RESOLUTION i7 hi7
        simpa [math.u256_math.U64_RESOLUTION] using hv
      have hi9v : i9.val = t.val / 2 ^ 64 := by
        have ⟨_, hv⟩ := uscalar_shr_ok t math.u256_math.U64_RESOLUTION i9 hi9
        simpa [math.u256_math.U64_RESOLUTION] using hv
      let i8 := UScalar.cast .U64 i7
      let i10 := UScalar.cast .U64 i9
      let i11 := core.num.U64.wrapping_sub i8 i10
      let k1 := UScalar.cast .U128 i11
      have hk1v : k1.val = i11.val := by
        have hi11lt := i11.hBounds
        simp only [UScalarTy.U64_numBits_eq] at hi11lt
        simp [k1, UScalar.cast_val_eq]; omega
      have hk1lt : k1.val < 2 ^ 64 := by rw [hk1v]; exact i11.hBounds
      have htbv : t.bv = BitVec.ofNat 128 (wordVal dividend (j.val + s.val)) -
          BitVec.ofNat 128 k.val - BitVec.ofNat 128 (qhat.val * wordVal divisor s.val % 2 ^ 64) := by
        apply BitVec.eq_of_toNat_eq
        change (i3.bv - k.bv - i5.bv).toNat = _
        have heq1 : i3.bv = BitVec.ofNat 128 (wordVal dividend (j.val + s.val)) := by
          apply BitVec.eq_of_toNat_eq
          change i3.val = wordVal dividend (j.val + s.val) % 2 ^ 128
          rw [hi3eq, Nat.mod_eq_of_lt (by have := wordVal_lt dividend (j.val + s.val); omega)]
        have heq2 : k.bv = BitVec.ofNat 128 k.val := by
          apply BitVec.eq_of_toNat_eq
          change k.val = k.val % 2 ^ 128
          rw [Nat.mod_eq_of_lt (by omega)]
        have heq3 : i5.bv = BitVec.ofNat 128 (qhat.val * wordVal divisor s.val % 2 ^ 64) := by
          apply BitVec.eq_of_toNat_eq
          change i5.val = (qhat.val * wordVal divisor s.val % 2 ^ 64) % 2 ^ 128
          rw [hi5v, hpv, hi1v, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by omega : 0 < 2 ^ 64)) (by decide))]
        rw [heq1, heq2, heq3]
      have hi11bv : i11.bv = BitVec.ofNat 64 (qhat.val * wordVal divisor s.val / 2 ^ 64) -
          BitVec.ofNat 64 (t.val / 2 ^ 64) := by
        apply BitVec.eq_of_toNat_eq
        change (i8.bv - i10.bv).toNat = _
        have heq8 : i8.bv = BitVec.ofNat 64 (qhat.val * wordVal divisor s.val / 2 ^ 64) := by
          apply BitVec.eq_of_toNat_eq
          simp [i8, hi7v, hpv, hi1v]
        have heq10 : i10.bv = BitVec.ofNat 64 (t.val / 2 ^ 64) := by
          apply BitVec.eq_of_toNat_eq
          simp [i10, hi9v]
        rw [heq8, heq10]
      have harith := div_loop1_step_arith (wordVal dividend (j.val + s.val)) k.val qhat.val (wordVal divisor s.val)
        (wordVal_lt _ _) hklt hqhat (wordVal_lt _ _)
      have hstep_eq : wordVal dividend (j.val + s.val) + k1.val * 2 ^ 64 =
          i6.val + k.val + qhat.val * wordVal divisor s.val := by
        have htval : t.val = (BitVec.ofNat 128 (wordVal dividend (j.val + s.val)) -
            BitVec.ofNat 128 k.val - BitVec.ofNat 128 (qhat.val * wordVal divisor s.val % 2 ^ 64)).toNat := by
          change t.bv.toNat = _; rw [htbv]
        have hk1eq : k1.val = (BitVec.ofNat 64 (qhat.val * wordVal divisor s.val / 2 ^ 64) -
            BitVec.ofNat 64 (t.val / 2 ^ 64)).toNat := by
          rw [hk1v]; change i11.bv.toNat = _; rw [hi11bv]
        rw [hk1eq, hi6v, htval]
        exact harith
      refine ⟨⟨rfl, by omega, hk1lt, ?_, ?_⟩, by dsimp only [meas]; omega⟩
      · intro idx hidx
        rw [hupd idx, hi2v]
        simp only [show idx ≠ j.val + s.val by omega, ↓reduceIte]
        exact hframe idx (by omega)
      · rw [hs']
        simp only [wordSum, Nat.zero_add]
        have hd1_prev : wordSum d1 j.val s.val = wordSum d j.val s.val := by
          apply wordSum_congr
          intro l hl
          rw [hupd (j.val + l), hi2v]
          simp only [show j.val + l ≠ j.val + s.val by omega, ↓reduceIte]
        have hd1_cur : wordVal d1 (j.val + s.val) = i6.val := by
          rw [hupd (j.val + s.val), hi2v]; simp
        rw [hd1_prev, hd1_cur]
        have hpow : 2 ^ (64 * (s.val + 1)) = 2 ^ 64 * 2 ^ (64 * s.val) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow]
        calc wordSum dividend j.val s.val + wordVal dividend (j.val + s.val) * 2 ^ (64 * s.val) +
              k1.val * (2 ^ 64 * 2 ^ (64 * s.val))
            = wordSum dividend j.val s.val +
              (wordVal dividend (j.val + s.val) + k1.val * 2 ^ 64) * 2 ^ (64 * s.val) := by ring
          _ = wordSum dividend j.val s.val +
              (i6.val + k.val + qhat.val * wordVal divisor s.val) * 2 ^ (64 * s.val) := by
              rw [hstep_eq]
          _ = (wordSum dividend j.val s.val + k.val * 2 ^ (64 * s.val)) +
              i6.val * 2 ^ (64 * s.val) + qhat.val * (wordVal divisor s.val * 2 ^ (64 * s.val)) := by ring
          _ = wordSum d j.val s.val + qhat.val * wordSum divisor 0 s.val +
              i6.val * 2 ^ (64 * s.val) + qhat.val * (wordVal divisor s.val * 2 ^ (64 * s.val)) := by
              rw [hsum]
          _ = wordSum d j.val s.val + i6.val * 2 ^ (64 * s.val) +
              qhat.val * (wordSum divisor 0 s.val + wordVal divisor s.val * 2 ^ (64 * s.val)) := by ring
    · rcases hspec.2 (by omega) with ⟨rfl, rfl⟩
      change ok (done (d, k)) = ok (cont st') at hb
      simp at hb

theorem div_loop_loop2_ok (j n : Std.Usize)
    (dividend2 divisor dividend3 : math.u256_math.U256Muldiv)
    (t0 k_out : Std.U128)
    (hjn : j.val + n.val ≤ 4)
    (hloop : math.u256_math.div_loop_loop2
      (core.ops.range.Range.mk 0#usize n) j dividend2 divisor 0#u128 t0 = .ok (dividend3, k_out)) :
    k_out.val ≤ 1 ∧
    (∀ idx, idx < j.val ∨ j.val + n.val ≤ idx → wordVal dividend3 idx = wordVal dividend2 idx) ∧
    wordSum dividend2 j.val n.val + wordSum divisor 0 n.val =
      wordSum dividend3 j.val n.val + k_out.val * 2 ^ (64 * n.val) := by
  unfold math.u256_math.div_loop_loop2 at hloop
  let inv : (core.ops.range.Range Std.Usize × math.u256_math.U256Muldiv × Std.U128 × Std.U128) → Prop :=
    fun st =>
      match st with
      | (core.ops.range.Range.mk s e, d, k, _) =>
        e = n ∧ s.val ≤ n.val ∧ k.val ≤ 1 ∧
        (∀ idx, idx < j.val ∨ j.val + s.val ≤ idx → wordVal d idx = wordVal dividend2 idx) ∧
        wordSum dividend2 j.val s.val + wordSum divisor 0 s.val =
          wordSum d j.val s.val + k.val * 2 ^ (64 * s.val)
  let meas : (core.ops.range.Range Std.Usize × math.u256_math.U256Muldiv × Std.U128 × Std.U128) → Nat :=
    fun st => match st with | (core.ops.range.Range.mk s e, _, _, _) => e.val - s.val
  let post : (math.u256_math.U256Muldiv × Std.U128) → Prop :=
    fun res =>
      res.2.val ≤ 1 ∧
      (∀ idx, idx < j.val ∨ j.val + n.val ≤ idx → wordVal res.1 idx = wordVal dividend2 idx) ∧
      wordSum dividend2 j.val n.val + wordSum divisor 0 n.val =
        wordSum res.1 j.val n.val + res.2.val * 2 ^ (64 * n.val)
  have hmain := loop_ok_inv meas inv post
    (fun (iter1, d1, k1, t1) => math.u256_math.div_loop_loop2.body j divisor iter1 d1 k1 t1)
  have hinit : inv (core.ops.range.Range.mk 0#usize n, dividend2, 0#u128, t0) := by
    dsimp only [inv]
    have h0 : (0#usize).val = 0 := rfl
    have hk0 : (0#u128).val = 0 := rfl
    refine ⟨rfl, by omega, by decide, fun _ _ => rfl, ?_⟩
    simp [h0, hk0, wordSum]
  refine hmain ?_ _ (dividend3, k_out) hinit hloop
  intro st hinv
  rcases st with ⟨⟨s, e⟩, d, k, tcur⟩
  rcases hinv with ⟨rfl, hsn, hkle, hframe, hsum⟩
  constructor
  · intro y hb
    unfold math.u256_math.div_loop_loop2.body at hb
    rw [bind_ok_iff] at hb; rcases hb with ⟨⟨o, iter1⟩, hnext, hb⟩
    have hspec := range_next_ok s e o iter1 hnext
    by_cases hlt : s.val < e.val
    · rcases hspec.1 hlt with ⟨s', rfl, rfl, _⟩
      change (do
        let i1 ← j + s
        let i2 ← math.u256_math.U256Muldiv.get_word_u128 d i1
        let i3 ← math.u256_math.U256Muldiv.get_word_u128 divisor s
        let i4 ← lift (core.num.U128.wrapping_add i2 i3)
        let t1 ← lift (core.num.U128.wrapping_add i4 k)
        let i5 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo t1
        let d1 ← math.u256_math.U256Muldiv.update_word d i1 i5
        let k1 ← t1 >>> math.u256_math.U64_RESOLUTION
        ok (cont (_, d1, k1, t1))) = ok (done y) at hb
      rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
      simp only [lift, bind_ok] at hb
      rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨_, _, hb⟩
      simp at hb
    · rcases hspec.2 (by omega) with ⟨rfl, rfl⟩
      change ok (done (d, k)) = ok (done y) at hb
      simp only [Result.ok.injEq, ControlFlow.done.injEq] at hb
      subst hb
      have hseq : s.val = e.val := by omega
      rw [hseq] at hframe hsum
      exact ⟨hkle, hframe, hsum⟩
  · intro st' hb
    unfold math.u256_math.div_loop_loop2.body at hb
    rw [bind_ok_iff] at hb; rcases hb with ⟨⟨o, iter1⟩, hnext, hb⟩
    have hspec := range_next_ok s e o iter1 hnext
    by_cases hlt : s.val < e.val
    · rcases hspec.1 hlt with ⟨s', rfl, rfl, hs'⟩
      change (do
        let i1 ← j + s
        let i2 ← math.u256_math.U256Muldiv.get_word_u128 d i1
        let i3 ← math.u256_math.U256Muldiv.get_word_u128 divisor s
        let i4 ← lift (core.num.U128.wrapping_add i2 i3)
        let t1 ← lift (core.num.U128.wrapping_add i4 k)
        let i5 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo t1
        let d1 ← math.u256_math.U256Muldiv.update_word d i1 i5
        let k1 ← t1 >>> math.u256_math.U64_RESOLUTION
        ok (cont (_, d1, k1, t1))) = ok (cont st') at hb
      rw [bind_ok_iff] at hb; rcases hb with ⟨i1, hi1, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨i2, hi2, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨i3, hi3, hb⟩
      simp only [lift, bind_ok] at hb
      rw [bind_ok_iff] at hb; rcases hb with ⟨i5, hi5, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨d1, hd1, hb⟩
      rw [bind_ok_iff] at hb; rcases hb with ⟨k1, hk1, hb⟩
      simp only [Result.ok.injEq, ControlFlow.cont.injEq] at hb
      subst hb
      have ⟨_, hi1v⟩ := uscalar_add_ok j s i1 hi1
      have ⟨_, hi2v⟩ := get_word_u128_ok d i1 i2 hi2
      have hi2eq : i2.val = wordVal dividend2 (j.val + s.val) := by
        rw [hi2v, hi1v, hframe (j.val + s.val) (Or.inr (le_refl _))]
      have ⟨_, hi3v⟩ := get_word_u128_ok divisor s i3 hi3
      let t1 := core.num.U128.wrapping_add (core.num.U128.wrapping_add i2 i3) k
      have ht1v : t1.val = wordVal dividend2 (j.val + s.val) + wordVal divisor s.val + k.val := by
        have hw1 := wordVal_lt dividend2 (j.val + s.val)
        have hw2 := wordVal_lt divisor s.val
        change ((i2.bv + i3.bv) + k.bv).toNat = _
        rw [BitVec.toNat_add, BitVec.toNat_add]
        have hi2b : i2.bv.toNat = wordVal dividend2 (j.val + s.val) := hi2eq
        have hi3b : i3.bv.toNat = wordVal divisor s.val := hi3v
        have hkb : k.bv.toNat = k.val := rfl
        rw [hi2b, hi3b, hkb]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hi5v : i5.val = t1.val % 2 ^ 64 := lo_ok t1 i5 hi5
      have hk1v : k1.val = t1.val / 2 ^ 64 := by
        have ⟨_, hv⟩ := uscalar_shr_ok t1 math.u256_math.U64_RESOLUTION k1 hk1
        simpa [math.u256_math.U64_RESOLUTION] using hv
      have hk1le : k1.val ≤ 1 := by
        have hw1 := wordVal_lt dividend2 (j.val + s.val)
        have hw2 := wordVal_lt divisor s.val
        rw [hk1v, ht1v]; omega
      have ⟨_, hupd⟩ := update_word_ok d d1 i1 i5 hd1
      refine ⟨⟨rfl, by omega, hk1le, ?_, ?_⟩, by dsimp only [meas]; omega⟩
      · intro idx hidx
        rw [hupd idx, hi1v]
        simp only [show idx ≠ j.val + s.val by omega, ↓reduceIte]
        exact hframe idx (by omega)
      · rw [hs']
        simp only [wordSum, Nat.zero_add]
        have hd1_prev : wordSum d1 j.val s.val = wordSum d j.val s.val := by
          apply wordSum_congr
          intro l hl
          rw [hupd (j.val + l), hi1v]
          simp only [show j.val + l ≠ j.val + s.val by omega, ↓reduceIte]
        have hd1_cur : wordVal d1 (j.val + s.val) = i5.val := by
          rw [hupd (j.val + s.val), hi1v]; simp
        rw [hd1_prev, hd1_cur]
        have hpow : 2 ^ (64 * (s.val + 1)) = 2 ^ 64 * 2 ^ (64 * s.val) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow]
        have hstep : wordVal dividend2 (j.val + s.val) + wordVal divisor s.val + k.val =
            i5.val + k1.val * 2 ^ 64 := by
          rw [hi5v, hk1v, ← ht1v]; omega
        calc wordSum dividend2 j.val s.val + wordVal dividend2 (j.val + s.val) * 2 ^ (64 * s.val) +
              (wordSum divisor 0 s.val + wordVal divisor s.val * 2 ^ (64 * s.val))
            = (wordSum dividend2 j.val s.val + wordSum divisor 0 s.val) +
              (wordVal dividend2 (j.val + s.val) + wordVal divisor s.val) * 2 ^ (64 * s.val) := by ring
          _ = wordSum d j.val s.val + k.val * 2 ^ (64 * s.val) +
              (wordVal dividend2 (j.val + s.val) + wordVal divisor s.val) * 2 ^ (64 * s.val) := by
              rw [hsum]
          _ = wordSum d j.val s.val +
              (wordVal dividend2 (j.val + s.val) + wordVal divisor s.val + k.val) * 2 ^ (64 * s.val) := by ring
          _ = wordSum d j.val s.val + (i5.val + k1.val * 2 ^ 64) * 2 ^ (64 * s.val) := by
              rw [hstep]
          _ = wordSum d j.val s.val + i5.val * 2 ^ (64 * s.val) +
              k1.val * (2 ^ 64 * 2 ^ (64 * s.val)) := by ring
    · rcases hspec.2 (by omega) with ⟨rfl, rfl⟩
      change ok (done (d, k)) = ok (cont st') at hb
      simp at hb

/-! ### Section 5b: div_loop and div_loop1 -/

theorem extVal_decomp (d : math.u256_math.U256Muldiv) (c : Std.U64) (j n : Nat)
    (hjn : j + n ≤ 4) (hhi : ∀ k, j + n < k → extWord d c k = 0) :
    extVal d c = wordSum d 0 j + (wordSum d j n + extWord d c (j + n) * 2 ^ (64 * n)) * 2 ^ (64 * j) := by
  unfold extVal u256Val
  match j with
  | 0 =>
    match n with
    | 0 => have h1 := hhi 1 (by omega); have h2 := hhi 2 (by omega); have h3 := hhi 3 (by omega); have h4 := hhi 4 (by omega); simp [extWord] at h1 h2 h3 h4; simp [wordSum, extWord, h1, h2, h3, h4]
    | 1 => have h2 := hhi 2 (by omega); have h3 := hhi 3 (by omega); have h4 := hhi 4 (by omega); simp [extWord] at h2 h3 h4; simp [wordSum, extWord, h2, h3, h4]
    | 2 => have h3 := hhi 3 (by omega); have h4 := hhi 4 (by omega); simp [extWord] at h3 h4; simp [wordSum, extWord, h3, h4]
    | 3 => have h4 := hhi 4 (by omega); simp [extWord] at h4; simp [wordSum, extWord, h4]
    | 4 => simp [wordSum, extWord]
    | _ + 5 => omega
  | 1 =>
    match n with
    | 0 => have h2 := hhi 2 (by omega); have h3 := hhi 3 (by omega); have h4 := hhi 4 (by omega); simp [extWord] at h2 h3 h4; simp [wordSum, extWord, h2, h3, h4]
    | 1 => have h3 := hhi 3 (by omega); have h4 := hhi 4 (by omega); simp [extWord] at h3 h4; simp [wordSum, extWord, h3, h4]; ring
    | 2 => have h4 := hhi 4 (by omega); simp [extWord] at h4; simp [wordSum, extWord, h4]; ring
    | 3 => simp [wordSum, extWord]; ring
    | _ + 4 => omega
  | 2 =>
    match n with
    | 0 => have h3 := hhi 3 (by omega); have h4 := hhi 4 (by omega); simp [extWord] at h3 h4; simp [wordSum, extWord, h3, h4]
    | 1 => have h4 := hhi 4 (by omega); simp [extWord] at h4; simp [wordSum, extWord, h4]; ring
    | 2 => simp [wordSum, extWord]; ring
    | _ + 3 => omega
  | 3 =>
    match n with
    | 0 => have h4 := hhi 4 (by omega); simp [extWord] at h4; simp [wordSum, extWord, h4]
    | 1 => simp [wordSum, extWord]; ring
    | _ + 2 => omega
  | 4 =>
    match n with
    | 0 => simp [wordSum, extWord]
    | _ + 1 => omega
  | _ + 5 => omega

theorem extWord_zero_of_lt (d : math.u256_math.U256Muldiv) (c : Std.U64) (m : Nat)
    (hm : m ≤ 4) (hlt : extVal d c < 2 ^ (64 * (m + 1))) :
    ∀ k, m < k → extWord d c k = 0 := by
  intro k hk
  unfold extVal u256Val at hlt
  unfold extWord
  split
  · match k with
    | 0 => omega
    | 1 => have : 2 ^ (64 * (m + 1)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega); omega
    | 2 => have : 2 ^ (64 * (m + 1)) ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) (by omega); omega
    | 3 => have : 2 ^ (64 * (m + 1)) ≤ 2 ^ 192 := Nat.pow_le_pow_right (by omega) (by omega); omega
  · split
    · have : 2 ^ (64 * (m + 1)) ≤ 2 ^ 256 := Nat.pow_le_pow_right (by omega) (by omega); omega
    · rfl

theorem wordSum_top_two_bounds (d : math.u256_math.U256Muldiv) (c : Std.U64) (j n : Nat)
    (hn2 : 2 ≤ n) (hjn : j + n ≤ 4) :
    ((extWord d c (j + n) * 2 ^ 64 + wordVal d (j + n - 1)) * 2 ^ 64 + wordVal d (j + n - 2)) * 2 ^ (64 * (n - 2)) ≤
      wordSum d j n + extWord d c (j + n) * 2 ^ (64 * n) ∧
    wordSum d j n + extWord d c (j + n) * 2 ^ (64 * n) <
      ((extWord d c (j + n) * 2 ^ 64 + wordVal d (j + n - 1)) * 2 ^ 64 + wordVal d (j + n - 2) + 1) * 2 ^ (64 * (n - 2)) := by
  have hw0 := wordVal_lt d j; have hw1 := wordVal_lt d (j + 1)
  have hw2 := wordVal_lt d (j + 2); have hw3 := wordVal_lt d (j + 3)
  have hc := extWord_lt d c (j + n)
  match n with
  | 2 =>
    simp only [wordSum, Nat.reduceSub, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    have h1 : j + 2 - 1 = j + 1 := by omega
    have h2 : j + 2 - 2 = j := by omega
    rw [h1, h2]; omega
  | 3 =>
    simp only [wordSum, Nat.reduceSub, Nat.mul_one, Nat.add_zero]
    have h1 : j + 3 - 1 = j + 2 := by omega
    have h2 : j + 3 - 2 = j + 1 := by omega
    rw [h1, h2]; omega
  | 4 =>
    simp only [wordSum, Nat.reduceSub, Nat.add_zero]
    have h1 : j + 4 - 1 = j + 3 := by omega
    have h2 : j + 4 - 2 = j + 2 := by omega
    rw [h1, h2]; omega

theorem u256Val_top_two_bounds (v : math.u256_math.U256Muldiv) (n : Nat)
    (hn2 : 2 ≤ n) (hn4 : n ≤ 4) (hzero : ∀ k, n ≤ k → wordVal v k = 0) :
    (wordVal v (n - 1) * 2 ^ 64 + wordVal v (n - 2)) * 2 ^ (64 * (n - 2)) ≤ u256Val v ∧
    u256Val v < (wordVal v (n - 1) * 2 ^ 64 + wordVal v (n - 2) + 1) * 2 ^ (64 * (n - 2)) := by
  unfold u256Val
  have hw0 := wordVal_lt v 0; have hw1 := wordVal_lt v 1
  have hw2 := wordVal_lt v 2; have hw3 := wordVal_lt v 3
  match n with
  | 2 => simp only [Nat.reduceSub]; rw [hzero 2 (by omega), hzero 3 (by omega)]; omega
  | 3 => simp only [Nat.reduceSub]; rw [hzero 3 (by omega)]; omega
  | 4 => simp only [Nat.reduceSub]; omega

theorem wrapping_mul_u128_val (a b : Std.U128) (h : a.val * b.val < 2 ^ 128) :
    (core.num.U128.wrapping_mul a b).val = a.val * b.val := by
  change (a.bv * b.bv).toNat = a.bv.toNat * b.bv.toNat
  rw [BitVec.toNat_mul]
  exact Nat.mod_eq_of_lt h

theorem div_loop_ok (j n : Std.Usize)
    (dividend divisor quotient quotient_out dividend_out : math.u256_math.U256Muldiv)
    (carry carry_out : Std.U64)
    (hn2 : 2 ≤ n.val) (hjn : j.val + n.val ≤ 4)
    (hv_zero : ∀ k, n.val ≤ k → wordVal divisor k = 0)
    (hv_norm : 2 ^ 63 ≤ wordVal divisor (n.val - 1))
    (hU_lt : extVal dividend carry < u256Val divisor * 2 ^ (64 * (j.val + 1)))
    (hdiv : math.u256_math.div_loop j n dividend carry divisor quotient =
      .ok ((quotient_out, dividend_out), carry_out)) :
    extVal dividend_out carry_out + wordVal quotient_out j.val * u256Val divisor * 2 ^ (64 * j.val) =
      extVal dividend carry ∧
    extVal dividend_out carry_out < u256Val divisor * 2 ^ (64 * j.val) ∧
    (∀ k, k ≠ j.val → wordVal quotient_out k = wordVal quotient k) := by
  have hV_lt : u256Val divisor < 2 ^ (64 * n.val) := u256Val_lt_pow_num_words divisor n.val (by omega) hv_zero
  have hV_pos : 0 < u256Val divisor := by
    have := pow_le_u256Val_of_num_words divisor n.val (by omega) (by omega) (by omega)
    have : 0 < 2 ^ (64 * (n.val - 1)) := Nat.two_pow_pos _
    omega
  have hU_lt_pow : extVal dividend carry < 2 ^ (64 * (j.val + n.val + 1)) := by
    calc extVal dividend carry < u256Val divisor * 2 ^ (64 * (j.val + 1)) := hU_lt
      _ < 2 ^ (64 * n.val) * 2 ^ (64 * (j.val + 1)) := Nat.mul_lt_mul_of_pos_right hV_lt (Nat.two_pow_pos _)
      _ = 2 ^ (64 * (j.val + n.val + 1)) := by rw [← Nat.pow_add]; congr 1; omega
  have hhi_zero : ∀ k, j.val + n.val < k → extWord dividend carry k = 0 :=
    extWord_zero_of_lt dividend carry (j.val + n.val) hjn hU_lt_pow
  have hU_decomp := extVal_decomp dividend carry j.val n.val hjn hhi_zero
  let U_hi := wordSum dividend j.val n.val + extWord dividend carry (j.val + n.val) * 2 ^ (64 * n.val)
  let U_lo := wordSum dividend 0 j.val
  have hU_lo_lt : U_lo < 2 ^ (64 * j.val) := wordSum_lt dividend 0 j.val
  have hU_hi_lt_VB : U_hi < u256Val divisor * 2 ^ 64 := by
    have hpow : 2 ^ (64 * (j.val + 1)) = 2 ^ 64 * 2 ^ (64 * j.val) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h1 : U_hi * 2 ^ (64 * j.val) < u256Val divisor * 2 ^ 64 * 2 ^ (64 * j.val) := by
      calc U_hi * 2 ^ (64 * j.val) ≤ U_lo + U_hi * 2 ^ (64 * j.val) := Nat.le_add_left _ _
        _ = extVal dividend carry := hU_decomp.symm
        _ < u256Val divisor * 2 ^ (64 * (j.val + 1)) := hU_lt
        _ = u256Val divisor * 2 ^ 64 * 2 ^ (64 * j.val) := by rw [hpow]; ring
    exact Nat.lt_of_mul_lt_mul_right h1
  -- Now step through div_loop
  unfold math.u256_math.div_loop math.u256_math.NUM_WORDS at hdiv
  rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨i, hi, hdiv⟩
  have ⟨_, hiv⟩ := uscalar_add_ok j n i hi
  rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨div_hi, hdiv_hi, hdiv⟩
  have hdiv_hi_val : div_hi.val = extWord dividend carry (j.val + n.val) := by
    by_cases heq4 : i = 4#usize
    · simp only [heq4, ↓reduceIte, Result.ok.injEq] at hdiv_hi
      subst hdiv_hi
      have hi4 : j.val + n.val = 4 := by rw [← hiv, heq4]; rfl
      simp [extWord, hi4]
    · simp only [heq4, ↓reduceIte] at hdiv_hi
      have ⟨hlt4, hv⟩ := get_word_ok dividend i div_hi hdiv_hi
      rw [hv, hiv]; simp [extWord, show j.val + n.val < 4 by omega]
  rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨i1, hi1, hdiv⟩
  rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨i2, hi2, hdiv⟩
  rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨d0, hd0, hdiv⟩
  rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨i3, hi3, hdiv⟩
  rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨d1, hd1, hdiv⟩
  rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨qhat, hqhat, hdiv⟩
  rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨i4, hi4, hdiv⟩
  rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨rhat, hrhat, hdiv⟩
  rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨i5, hi5, hdiv⟩
  rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨d0_2, hd0_2, hdiv⟩
  rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨i6, hi6, hdiv⟩
  rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨d1_2, hd1_2, hdiv⟩
  rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨i7, hi7, hdiv⟩
  rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨cmp1, hcmp1, hdiv⟩
  simp only [lift, bind_ok] at hdiv
  rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨qhat1, hqhat1, hdiv⟩
  rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨⟨dividend1, k⟩, hloop1, hdiv⟩
  change Aeneas.Std.bind _ (fun d_head => _) = _ at hdiv
  rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨d_head, hd_head, hdiv⟩
  rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨⟨dividend2, carry1⟩, hupd_head, hdiv⟩
  change (if k > d_head then _ else _) = _ at hdiv
  -- Extract values of d0, d1, qhat, rhat, d0_2, d1_2, cmp1, cmp2
  have hi1v : i1.val = j.val + n.val - 1 := by
    have ⟨_, v⟩ := uscalar_sub_ok i 1#usize i1 hi1; simpa [hiv] using v
  have ⟨_, hi2v⟩ := get_word_ok dividend i1 i2 hi2
  have hd0v : d0.val = extWord dividend carry (j.val + n.val) * 2 ^ 64 + wordVal dividend (j.val + n.val - 1) := by
    rw [hi_lo_ok div_hi i2 d0 hd0, hdiv_hi_val, hi2v, hi1v]
  have hi3v : i3.val = n.val - 1 := by
    have ⟨_, v⟩ := uscalar_sub_ok n 1#usize i3 hi3; simpa using v
  have ⟨_, hd1v⟩ := get_word_u128_ok divisor i3 d1 hd1
  rw [hi3v] at hd1v
  have hd1_ge : 2 ^ 63 ≤ d1.val := by rw [hd1v]; exact hv_norm
  have hd1_lt : d1.val < 2 ^ 64 := by rw [hd1v]; exact wordVal_lt divisor (n.val - 1)
  have ⟨_, hqhatv⟩ := uscalar_div_ok d0 d1 qhat hqhat
  have ⟨_, hi4v⟩ := uscalar_mul_ok d1 qhat i4 hi4
  have ⟨_, hrhatv⟩ := uscalar_sub_ok d0 i4 rhat hrhat
  have hrhat_mod : rhat.val = d0.val % d1.val := by
    have hdm := Nat.div_add_mod d0.val d1.val
    rw [hrhatv, hi4v, hqhatv]; omega
  have hi5v : i5.val = j.val + n.val - 2 := by
    have ⟨_, v⟩ := uscalar_sub_ok i 2#usize i5 hi5; simpa [hiv] using v
  have ⟨_, hd0_2v⟩ := get_word_ok dividend i5 d0_2 hd0_2
  rw [hi5v] at hd0_2v
  have hi6v : i6.val = n.val - 2 := by
    have ⟨_, v⟩ := uscalar_sub_ok n 2#usize i6 hi6; simpa using v
  have ⟨_, hd1_2v⟩ := get_word_u128_ok divisor i6 d1_2 hd1_2
  rw [hi6v] at hd1_2v
  have hd1_2_lt : d1_2.val < 2 ^ 64 := by rw [hd1_2v]; exact wordVal_lt divisor (n.val - 2)
  have hi7v : i7.val = rhat.val := by
    rw [lo_ok rhat i7 hi7, Nat.mod_eq_of_lt (by rw [hrhat_mod]; exact lt_trans (Nat.mod_lt _ (by omega)) hd1_lt)]
  have hcmp1v : cmp1.val = rhat.val * 2 ^ 64 + d0_2.val := by
    rw [hi_lo_ok i7 d0_2 cmp1 hcmp1, hi7v]
  have ⟨hU_lo, hU_hi⟩ := wordSum_top_two_bounds dividend carry j.val n.val hn2 hjn
  have ⟨hV_lo, hV_hi⟩ := u256Val_top_two_bounds divisor n.val hn2 (by omega) hv_zero
  have hd0_lt : d0.val < (d1.val + 1) * 2 ^ 64 := by
    have hpow : 2 ^ (64 * (n.val - 1)) = 2 ^ 64 * 2 ^ (64 * (n.val - 2)) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hU_ge' : d0.val * 2 ^ (64 * (n.val - 1)) ≤ U_hi := by
      rw [hd0v]
      calc (extWord dividend carry (j.val + n.val) * 2 ^ 64 + wordVal dividend (j.val + n.val - 1)) * 2 ^ (64 * (n.val - 1))
          = (extWord dividend carry (j.val + n.val) * 2 ^ 64 + wordVal dividend (j.val + n.val - 1)) * 2 ^ 64 * 2 ^ (64 * (n.val - 2)) := by rw [hpow]; ring
        _ ≤ ((extWord dividend carry (j.val + n.val) * 2 ^ 64 + wordVal dividend (j.val + n.val - 1)) * 2 ^ 64 + wordVal dividend (j.val + n.val - 2)) * 2 ^ (64 * (n.val - 2)) :=
            Nat.mul_le_mul_right (2 ^ (64 * (n.val - 2))) (Nat.le_add_right _ _)
        _ ≤ U_hi := hU_lo
    have hV_lt' : u256Val divisor < (d1.val + 1) * 2 ^ (64 * (n.val - 1)) := by
      rw [hd1v]
      calc u256Val divisor < (wordVal divisor (n.val - 1) * 2 ^ 64 + wordVal divisor (n.val - 2) + 1) * 2 ^ (64 * (n.val - 2)) := hV_hi
        _ ≤ (wordVal divisor (n.val - 1) + 1) * 2 ^ 64 * 2 ^ (64 * (n.val - 2)) := Nat.mul_le_mul_right _ (by have := wordVal_lt divisor (n.val - 2); omega)
        _ = (wordVal divisor (n.val - 1) + 1) * 2 ^ (64 * (n.val - 1)) := by rw [hpow]; ring
    have hmul : d0.val * 2 ^ (64 * (n.val - 1)) < (d1.val + 1) * 2 ^ 64 * 2 ^ (64 * (n.val - 1)) := by
      calc d0.val * 2 ^ (64 * (n.val - 1)) ≤ U_hi := hU_ge'
        _ < u256Val divisor * 2 ^ 64 := hU_hi_lt_VB
        _ < (d1.val + 1) * 2 ^ (64 * (n.val - 1)) * 2 ^ 64 := Nat.mul_lt_mul_of_pos_right hV_lt' (by omega)
        _ = (d1.val + 1) * 2 ^ 64 * 2 ^ (64 * (n.val - 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hqhat_le_B1 : qhat.val ≤ 2 ^ 64 + 1 := by
    rw [hqhatv]
    have : d0.val < (2 ^ 64 + 2) * d1.val := by
      have h1 : (d1.val + 1) * 2 ^ 64 = d1.val * 2 ^ 64 + 2 ^ 64 := by ring
      have h2 : (2 ^ 64 + 2) * d1.val = d1.val * 2 ^ 64 + 2 * d1.val := by ring
      omega
    have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
    omega
  have hcmp2v : (core.num.U128.wrapping_mul qhat d1_2).val = qhat.val * d1_2.val := by
    have hprod_lt : qhat.val * d1_2.val < 2 ^ 128 := by
      calc qhat.val * d1_2.val ≤ (2 ^ 64 + 1) * (2 ^ 64 - 1) := Nat.mul_le_mul hqhat_le_B1 (by omega)
        _ < 2 ^ 128 := by decide
    exact wrapping_mul_u128_val qhat d1_2 hprod_lt
  -- Apply div_loop_loop0_ok!
  have ⟨hqhat1_lt, hqtrue_le, hqhat1_le⟩ := div_loop_loop0_ok
    d1 qhat rhat d1_2 cmp1 (core.num.U128.wrapping_mul qhat d1_2) qhat1
    d0.val d0_2.val U_hi (u256Val divisor) n.val hn2 hd1_ge hd1_lt hd1_2_lt d0_2.hBounds
    hd0_lt hqhatv hrhat_mod hcmp1v hcmp2v
    (by rw [hd0v, hd0_2v]; exact hU_lo) (by rw [hd0v, hd0_2v]; exact hU_hi)
    (by rw [hd1v, hd1_2v]; exact hV_lo) (by rw [hd1v, hd1_2v]; exact hV_hi)
    hU_hi_lt_VB hqhat1
  -- Apply div_loop_loop1_ok!
  have ⟨hk_lt, hd1_frame, hd1_sum⟩ := div_loop_loop1_ok j n dividend divisor dividend1 qhat1 k hjn hqhat1_lt hloop1
  have hV_sum : wordSum divisor 0 n.val = u256Val divisor :=
    wordSum_zero_eq_u256Val divisor n.val (by omega) hv_zero
  rw [hV_sum] at hd1_sum
  -- Extract d_head
  have hd_head_val : d_head.val = extWord dividend carry (j.val + n.val) := by
    by_cases heq4 : i = 4#usize
    · simp only [heq4, ↓reduceIte, Result.ok.injEq] at hd_head
      subst hd_head
      have hi4 : j.val + n.val = 4 := by rw [← hiv, heq4]; rfl
      have hclt : carry.val < 2 ^ 64 := carry.hBounds
      simp [extWord, hi4, UScalar.cast_val_eq]; omega
    · simp only [heq4, ↓reduceIte] at hd_head
      rw [bind_ok_iff] at hd_head; rcases hd_head with ⟨i8, hi8, hd_head⟩
      have ⟨_, hi8v⟩ := uscalar_add_ok j n i8 hi8
      have ⟨hlt4, hv⟩ := get_word_u128_ok dividend1 i8 d_head hd_head
      rw [hv, hi8v, hd1_frame (j.val + n.val) (Or.inr (le_refl _))]
      simp [extWord, show j.val + n.val < 4 by omega]
  have hd_head_lt : d_head.val < 2 ^ 64 := by rw [hd_head_val]; exact extWord_lt _ _ _
  -- Extract (dividend2, carry1) after writing t.lo to head
  let t := core.num.U128.wrapping_sub d_head k
  have hupd2 : (∀ idx, idx ≠ j.val + n.val → extWord dividend2 carry1 idx = extWord dividend1 carry idx) ∧
      extWord dividend2 carry1 (j.val + n.val) = t.val % 2 ^ 64 := by
    by_cases heq4 : i = 4#usize
    · simp only [heq4, ↓reduceIte] at hupd_head
      rw [bind_ok_iff] at hupd_head; rcases hupd_head with ⟨c2, hc2, hupd_head⟩
      simp only [Result.ok.injEq, Prod.mk.injEq] at hupd_head
      rcases hupd_head with ⟨rfl, rfl⟩
      have hc2v := lo_ok t c2 hc2
      have hi4 : j.val + n.val = 4 := by rw [← hiv, heq4]; rfl
      constructor
      · intro idx hne
        unfold extWord
        split
        · rfl
        · split
          · omega
          · rfl
      · simp [extWord, hi4, hc2v]
    · simp only [heq4, ↓reduceIte] at hupd_head
      rw [bind_ok_iff] at hupd_head; rcases hupd_head with ⟨i8, hi8, hupd_head⟩
      rw [bind_ok_iff] at hupd_head; rcases hupd_head with ⟨i9, hi9, hupd_head⟩
      rw [bind_ok_iff] at hupd_head; rcases hupd_head with ⟨d3, hd3, hupd_head⟩
      simp only [Result.ok.injEq, Prod.mk.injEq] at hupd_head
      rcases hupd_head with ⟨rfl, rfl⟩
      have ⟨_, hi8v⟩ := uscalar_add_ok j n i8 hi8
      have hi9v := lo_ok t i9 hi9
      have ⟨hlt4, hupd⟩ := update_word_ok dividend1 d3 i8 i9 hd3
      constructor
      · intro idx hne
        unfold extWord
        split
        · rw [hupd idx, hi8v]; simp [hne]
        · rfl
      · have hlt : j.val + n.val < 4 := by omega
        simp [extWord, hlt, hupd (j.val + n.val), hi8v, hi9v]
  have hd2_hi_zero : ∀ idx, j.val + n.val < idx → extWord dividend2 carry1 idx = 0 := by
    intro idx hidx
    rw [hupd2.1 idx (by omega)]
    unfold extWord
    split
    · rw [hd1_frame idx (Or.inr (by omega))]
      have := hhi_zero idx hidx; simp [extWord, ‹idx < 4›] at this; exact this
    · split
      · have := hhi_zero idx hidx; simp [extWord, ‹idx = 4›] at this; exact this
      · rfl
  have hd2_lo_eq : wordSum dividend2 0 j.val = U_lo := by
    apply wordSum_congr; intro l hl
    simp only [Nat.zero_add]
    have h1 := hupd2.1 l (by omega)
    have hlt4 : l < 4 := by omega
    simp only [extWord, hlt4, ↓reduceIte] at h1
    rw [h1, hd1_frame l (Or.inl hl)]
  have hd2_mid_eq : wordSum dividend2 j.val n.val = wordSum dividend1 j.val n.val := by
    apply wordSum_congr; intro l hl
    have h1 := hupd2.1 (j.val + l) (by omega)
    have hlt4 : j.val + l < 4 := by omega
    simp only [extWord, hlt4, ↓reduceIte] at h1
    exact h1
  -- Now split on `if k > d_head`
  by_cases hkd : k > d_head
  · -- Add-back branch: k.val > d_head.val
    have hkd_val : d_head.val < k.val := by scalar_tac
    simp only [hkd, ↓reduceIte] at hdiv
    rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨qhat2, hqhat2, hdiv⟩
    rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨⟨dividend3, k1⟩, hloop2, hdiv⟩
    change Aeneas.Std.bind _ (fun i8 => _) = _ at hdiv
    rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨i8, hi8, hdiv⟩
    rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨i9, hi9, hdiv⟩
    -- Notice: get_word_u128 dividend3 i8 = ok i9 implies i8.val < 4, i.e., j.val + n.val < 4!
    have ⟨_, hi8v⟩ := uscalar_add_ok j n i8 hi8
    have ⟨hi8_lt4, hi9v⟩ := get_word_u128_ok dividend3 i8 i9 hi9
    have hjn_lt4 : j.val + n.val < 4 := by omega
    have hnot4 : i ≠ 4#usize := by
      intro h4; rw [h4] at hiv; have : (4#usize).val = 4 := rfl; omega
    rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨new_carry, hnc, hdiv⟩
    rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨⟨dividend4, carry2⟩, hupd4, hdiv⟩
    change Aeneas.Std.bind _ (fun i11 => Aeneas.Std.bind _ (fun quotient1 => ok _)) = _ at hdiv
    rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨i11, hi11, hdiv⟩
    rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨quotient1, hquot1, hdiv⟩
    simp only [Result.ok.injEq, Prod.mk.injEq] at hdiv
    rcases hdiv with ⟨⟨rfl, rfl⟩, rfl⟩
    -- Unpack hupd4 (else branch since i ≠ 4#usize)
    simp only [hnot4, ↓reduceIte] at hupd4
    rw [bind_ok_iff] at hupd4; rcases hupd4 with ⟨i11', hi11', hupd4⟩
    rw [bind_ok_iff] at hupd4; rcases hupd4 with ⟨i13, hi13, hupd4⟩
    rw [bind_ok_iff] at hupd4; rcases hupd4 with ⟨dividend5, hd5, hupd4⟩
    simp only [Result.ok.injEq, Prod.mk.injEq] at hupd4
    rcases hupd4 with ⟨rfl, rfl⟩
    -- Apply div_loop_loop2_ok
    have ⟨hk1_le, hd3_frame, hd3_sum⟩ := div_loop_loop2_ok j n dividend2 divisor dividend3 t k1 hjn hloop2
    rw [hV_sum] at hd3_sum
    -- Show qhat1 = U_hi / V + 1 and k = d_head + 1
    have hU_hi_eq : U_hi + k.val * 2 ^ (64 * n.val) =
        wordSum dividend1 j.val n.val + qhat1.val * u256Val divisor + d_head.val * 2 ^ (64 * n.val) := by
      dsimp only [U_hi]; rw [← hd_head_val]; omega
    have hqhat1_gt_true : U_hi < qhat1.val * u256Val divisor := by
      have hws_lt := wordSum_lt dividend1 j.val n.val
      have hk_ge : d_head.val + 1 ≤ k.val := by omega
      have : (d_head.val + 1) * 2 ^ (64 * n.val) ≤ k.val * 2 ^ (64 * n.val) := Nat.mul_le_mul_right _ hk_ge
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have hqhat1_eq : qhat1.val = U_hi / u256Val divisor + 1 := by
      have : U_hi / u256Val divisor < qhat1.val :=
        (Nat.div_lt_iff_lt_mul hV_pos).mpr (by simpa [Nat.mul_comm] using hqhat1_gt_true)
      omega
    have ⟨_, hqhat2v⟩ := uscalar_sub_ok qhat1 1#u128 qhat2 hqhat2
    have hqhat2_eq : qhat2.val = U_hi / u256Val divisor := by
      have h1v : (1#u128).val = 1 := rfl; omega
    have hk_eq : k.val = d_head.val + 1 := by
      by_contra hne
      have hk_ge2 : d_head.val + 2 ≤ k.val := by omega
      have h1 : (d_head.val + 2) * 2 ^ (64 * n.val) ≤ k.val * 2 ^ (64 * n.val) := Nat.mul_le_mul_right _ hk_ge2
      have hqV : qhat1.val * u256Val divisor = (U_hi / u256Val divisor) * u256Val divisor + u256Val divisor := by
        rw [hqhat1_eq, Nat.add_mul, Nat.one_mul]
      have hdiv_le : (U_hi / u256Val divisor) * u256Val divisor ≤ U_hi := Nat.div_mul_le_self _ _
      have hws_lt := wordSum_lt dividend1 j.val n.val
      rw [Nat.add_mul] at h1
      omega
    -- Therefore t.val % 2^64 = 2^64 - 1
    have ht_lo : t.val % 2 ^ 64 = 2 ^ 64 - 1 := by
      change (d_head.bv - k.bv).toNat % 2 ^ 64 = 2 ^ 64 - 1
      rw [BitVec.toNat_sub]
      have hdhb : d_head.bv.toNat = d_head.val := rfl
      have hkb : k.bv.toNat = d_head.val + 1 := hk_eq
      rw [hdhb, hkb]
      have : (2 ^ 128 - (d_head.val + 1) + d_head.val) % 2 ^ 128 = 2 ^ 128 - 1 := by
        have : 2 ^ 128 - (d_head.val + 1) + d_head.val = 2 ^ 128 - 1 := by omega
        rw [this]; exact Nat.mod_eq_of_lt (by omega)
      rw [this]; decide
    -- And k1 = 1!
    have hd3_sum' : wordSum dividend3 j.val n.val + k1.val * 2 ^ (64 * n.val) =
        (U_hi - qhat2.val * u256Val divisor) + 2 ^ (64 * n.val) := by
      have hqV : qhat1.val * u256Val divisor = qhat2.val * u256Val divisor + u256Val divisor := by
        rw [hqhat1_eq, hqhat2_eq, Nat.add_mul, Nat.one_mul]
      have hdiv_le : qhat2.val * u256Val divisor ≤ U_hi := by
        rw [hqhat2_eq]; exact Nat.div_mul_le_self _ _
      rw [← hd3_sum, hd2_mid_eq]
      rw [hk_eq, Nat.add_mul, Nat.one_mul, hqV] at hU_hi_eq
      omega
    have hk1_eq : k1.val = 1 := by
      have hws3_lt := wordSum_lt dividend3 j.val n.val
      by_contra hne
      have hk1_0 : k1.val = 0 := by omega
      rw [hk1_0, Nat.zero_mul, Nat.add_zero] at hd3_sum'
      omega
    have hws3_eq : wordSum dividend3 j.val n.val = U_hi - qhat2.val * u256Val divisor := by
      rw [hk1_eq, Nat.one_mul] at hd3_sum'; omega
    -- Head word of dividend5 becomes ((2^64 - 1) + 1) % 2^64 = 0!
    have ⟨_, hi11'v⟩ := get_word_u128_ok dividend3 i8 i11' hi11'
    have hi11'_eq : i11'.val = 2 ^ 64 - 1 := by
      rw [hi11'v, hi8v, hd3_frame (j.val + n.val) (Or.inr (le_refl _))]
      have h2 := hupd2.2
      simp only [extWord, hjn_lt4, ↓reduceIte] at h2
      rw [h2, ht_lo]
    have hi13v : i13.val = 0 := by
      rw [lo_ok _ i13 hi13]
      change (i11'.bv + k1.bv).toNat % 2 ^ 64 = 0
      rw [BitVec.toNat_add]
      have h1 : i11'.bv.toNat = 2 ^ 64 - 1 := hi11'_eq
      have h2 : k1.bv.toNat = 1 := hk1_eq
      rw [h1, h2]; decide
    have ⟨_, hupd5⟩ := update_word_ok dividend3 dividend5 i8 i13 hd5
    have hd5_hi_zero : ∀ idx, j.val + n.val < idx → extWord dividend5 carry1 idx = 0 := by
      intro idx hidx
      have hprev := hd2_hi_zero idx hidx
      unfold extWord at hprev ⊢
      by_cases hlt4 : idx < 4
      · simp only [hlt4, ↓reduceIte] at hprev ⊢
        rw [hupd5 idx, hi8v]; simp only [show idx ≠ j.val + n.val by omega, ↓reduceIte]
        rw [hd3_frame idx (Or.inr (by omega))]; exact hprev
      · simp only [hlt4, ↓reduceIte] at hprev ⊢; exact hprev
    have hd5_head_zero : extWord dividend5 carry1 (j.val + n.val) = 0 := by
      simp [extWord, hjn_lt4, hupd5 (j.val + n.val), hi8v, hi13v]
    have hd5_lo : wordSum dividend5 0 j.val = U_lo := by
      rw [← hd2_lo_eq]; apply wordSum_congr; intro l hl
      simp only [Nat.zero_add]
      rw [hupd5 l, hi8v]; simp only [show l ≠ j.val + n.val by omega, ↓reduceIte]
      exact hd3_frame l (Or.inl hl)
    have hd5_mid : wordSum dividend5 j.val n.val = U_hi - qhat2.val * u256Val divisor := by
      rw [← hws3_eq]; apply wordSum_congr; intro l hl
      rw [hupd5 (j.val + l), hi8v]; simp only [show j.val + l ≠ j.val + n.val by omega, ↓reduceIte]
    have hd5_val : extVal dividend5 carry1 = U_lo + (U_hi - qhat2.val * u256Val divisor) * 2 ^ (64 * j.val) := by
      rw [extVal_decomp dividend5 carry1 j.val n.val hjn hd5_hi_zero, hd5_lo, hd5_mid, hd5_head_zero]
      simp
    have hq2_lt : qhat2.val < 2 ^ 64 := by omega
    have hi11v : i11.val = qhat2.val := by rw [lo_ok qhat2 i11 hi11, Nat.mod_eq_of_lt hq2_lt]
    have ⟨_, hqupd⟩ := update_word_ok quotient quotient1 j i11 hquot1
    have hqj : wordVal quotient1 j.val = qhat2.val := by rw [hqupd j.val]; simp [hi11v]
    have hrem_lt : U_hi - qhat2.val * u256Val divisor < u256Val divisor := by
      rw [hqhat2_eq]
      have hdm := Nat.div_add_mod U_hi (u256Val divisor)
      have hml := Nat.mod_lt U_hi hV_pos
      have hcomm : U_hi / u256Val divisor * u256Val divisor = u256Val divisor * (U_hi / u256Val divisor) := Nat.mul_comm _ _
      omega
    have hdiv_le : qhat2.val * u256Val divisor ≤ U_hi := by rw [hqhat2_eq]; exact Nat.div_mul_le_self _ _
    refine ⟨?_, ?_, fun k hne => by rw [hqupd k]; simp [hne]⟩
    · rw [hd5_val, hqj, hU_decomp]
      have h1 : (U_hi - qhat2.val * u256Val divisor) * 2 ^ (64 * j.val) +
          qhat2.val * u256Val divisor * 2 ^ (64 * j.val) = U_hi * 2 ^ (64 * j.val) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hdiv_le]
      rw [Nat.add_assoc, h1]
    · rw [hd5_val]
      have h1 : (U_hi - qhat2.val * u256Val divisor + 1) * 2 ^ (64 * j.val) ≤ u256Val divisor * 2 ^ (64 * j.val) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
  · -- No add-back branch: k.val ≤ d_head.val
    have hkd_val : k.val ≤ d_head.val := by scalar_tac
    simp only [hkd, ↓reduceIte] at hdiv
    rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨i8, hi8, hdiv⟩
    rw [bind_ok_iff] at hdiv; rcases hdiv with ⟨quotient1, hquot1, hdiv⟩
    simp only [Result.ok.injEq, Prod.mk.injEq] at hdiv
    rcases hdiv with ⟨⟨rfl, rfl⟩, rfl⟩
    have ht_lo : t.val % 2 ^ 64 = d_head.val - k.val := by
      change (d_head.bv - k.bv).toNat % 2 ^ 64 = d_head.val - k.val
      rw [BitVec.toNat_sub]
      have hdhb : d_head.bv.toNat = d_head.val := rfl
      have hkb : k.bv.toNat = k.val := rfl
      rw [hdhb, hkb]
      have h1 : (2 ^ 128 - k.val + d_head.val) % 2 ^ 128 = d_head.val - k.val := by
        have : 2 ^ 128 - k.val + d_head.val = 2 ^ 128 + (d_head.val - k.val) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    have hU_hi_sub : wordSum dividend1 j.val n.val + (d_head.val - k.val) * 2 ^ (64 * n.val) +
        qhat1.val * u256Val divisor = U_hi := by
      dsimp only [U_hi]
      rw [← hd_head_val]
      have : (d_head.val - k.val) * 2 ^ (64 * n.val) + k.val * 2 ^ (64 * n.val) =
          d_head.val * 2 ^ (64 * n.val) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hkd_val]
      omega
    have hU_hi'_lt : wordSum dividend1 j.val n.val + (d_head.val - k.val) * 2 ^ (64 * n.val) < u256Val divisor := by
      have hdm := Nat.div_add_mod U_hi (u256Val divisor)
      have hml := Nat.mod_lt U_hi hV_pos
      have hmul : (U_hi / u256Val divisor) * u256Val divisor ≤ qhat1.val * u256Val divisor :=
        Nat.mul_le_mul_right _ hqtrue_le
      have hcomm : U_hi / u256Val divisor * u256Val divisor = u256Val divisor * (U_hi / u256Val divisor) := Nat.mul_comm _ _
      omega
    have hd2_val : extVal dividend2 carry1 =
        U_lo + (wordSum dividend1 j.val n.val + (d_head.val - k.val) * 2 ^ (64 * n.val)) * 2 ^ (64 * j.val) := by
      rw [extVal_decomp dividend2 carry1 j.val n.val hjn hd2_hi_zero, hd2_lo_eq, hd2_mid_eq, hupd2.2, ht_lo]
    have hi8v : i8.val = qhat1.val := by rw [lo_ok qhat1 i8 hi8, Nat.mod_eq_of_lt hqhat1_lt]
    have ⟨_, hqupd⟩ := update_word_ok quotient quotient1 j i8 hquot1
    have hqj : wordVal quotient1 j.val = qhat1.val := by rw [hqupd j.val]; simp [hi8v]
    refine ⟨?_, ?_, fun k hne => by rw [hqupd k]; simp [hne]⟩
    · rw [hd2_val, hqj, hU_decomp]
      calc U_lo + (wordSum dividend1 j.val n.val + (d_head.val - k.val) * 2 ^ (64 * n.val)) * 2 ^ (64 * j.val) +
            qhat1.val * u256Val divisor * 2 ^ (64 * j.val)
          = U_lo + (wordSum dividend1 j.val n.val + (d_head.val - k.val) * 2 ^ (64 * n.val) +
              qhat1.val * u256Val divisor) * 2 ^ (64 * j.val) := by ring
        _ = U_lo + U_hi * 2 ^ (64 * j.val) := by rw [hU_hi_sub]
    · rw [hd2_val]
      have h1 : (wordSum dividend1 j.val n.val + (d_head.val - k.val) * 2 ^ (64 * n.val) + 1) * 2 ^ (64 * j.val) ≤
          u256Val divisor * 2 ^ (64 * j.val) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega

theorem u256Val_update_add (q q' : math.u256_math.U256Muldiv) (j : Nat)
    (hj : j < 4) (hzero : wordVal q j = 0)
    (hother : ∀ k, k ≠ j → wordVal q' k = wordVal q k) :
    u256Val q' = u256Val q + wordVal q' j * 2 ^ (64 * j) := by
  unfold u256Val
  match j with
  | 0 => rw [hother 1 (by omega), hother 2 (by omega), hother 3 (by omega), hzero]; ring
  | 1 => rw [hother 0 (by omega), hother 2 (by omega), hother 3 (by omega), hzero]; ring
  | 2 => rw [hother 0 (by omega), hother 1 (by omega), hother 3 (by omega), hzero]; ring
  | 3 => rw [hother 0 (by omega), hother 1 (by omega), hother 2 (by omega), hzero]; ring

theorem div_loop1_ok (n e0 : Std.Usize)
    (divisor dividend0 q0 dividend_out q_out : math.u256_math.U256Muldiv)
    (carry0 : Std.U64)
    (hn2 : 2 ≤ n.val) (he0_pos : 0 < e0.val) (hbound : e0.val - 1 + n.val ≤ 4)
    (hv_zero : ∀ k, n.val ≤ k → wordVal divisor k = 0)
    (hv_norm : 2 ^ 63 ≤ wordVal divisor (n.val - 1))
    (hU_init : extVal dividend0 carry0 < u256Val divisor * 2 ^ (64 * e0.val))
    (hq0_zero : ∀ k, wordVal q0 k = 0)
    (hloop : math.u256_math.U256Muldiv.div_loop1
      ⟨core.ops.range.Range.mk 0#usize e0⟩ divisor dividend0 q0 n carry0 =
      .ok (dividend_out, q_out)) :
    u256Val dividend_out + u256Val q_out * u256Val divisor = extVal dividend0 carry0 ∧
    u256Val dividend_out < u256Val divisor := by
  unfold math.u256_math.U256Muldiv.div_loop1 at hloop
  let inv : (core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize) ×
      math.u256_math.U256Muldiv × math.u256_math.U256Muldiv × Std.U64) → Prop :=
    fun st =>
      match st with
      | (⟨core.ops.range.Range.mk s e⟩, d, q, c) =>
        s = 0#usize ∧ e.val ≤ e0.val ∧
        (∀ k, k < e.val → wordVal q k = 0) ∧
        extVal d c + u256Val q * u256Val divisor = extVal dividend0 carry0 ∧
        extVal d c < u256Val divisor * 2 ^ (64 * e.val)
  let meas : (core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize) ×
      math.u256_math.U256Muldiv × math.u256_math.U256Muldiv × Std.U64) → Nat :=
    fun st => match st with | (⟨core.ops.range.Range.mk _ e⟩, _, _, _) => e.val
  let post : (math.u256_math.U256Muldiv × math.u256_math.U256Muldiv) → Prop :=
    fun res => u256Val res.1 + u256Val res.2 * u256Val divisor = extVal dividend0 carry0 ∧
      u256Val res.1 < u256Val divisor
  have hmain := loop_ok_inv meas inv post
    (fun (iter1, d1, q1, c1) => math.u256_math.U256Muldiv.div_loop1.body divisor n iter1 d1 q1 c1)
  have hinit : inv (⟨core.ops.range.Range.mk 0#usize e0⟩, dividend0, q0, carry0) := by
    dsimp only [inv]
    have hq0v : u256Val q0 = 0 := u256Val_eq_zero_of_num_words_zero q0 (fun i _ => hq0_zero i)
    refine ⟨rfl, le_refl _, fun k _ => hq0_zero k, by rw [hq0v]; simp, hU_init⟩
  refine hmain ?_ _ (dividend_out, q_out) hinit hloop
  intro st hinv
  rcases st with ⟨⟨⟨s, e⟩⟩, d, q, c⟩
  rcases hinv with ⟨rfl, hee0, hqbelow, hsum, hlt_bound⟩
  constructor
  · intro y hb
    unfold math.u256_math.U256Muldiv.div_loop1.body at hb
    rw [bind_ok_iff] at hb; rcases hb with ⟨⟨o, iter1⟩, hnext, hb⟩
    have hspec := rev_range_next_ok 0#usize e o iter1 hnext
    by_cases hlt : (0#usize).val < e.val
    · rcases hspec.1 hlt with ⟨j, rfl, rfl, _⟩
      change (do
        let ((q1, d1), c1) ← math.u256_math.div_loop j n d c divisor q
        ok (cont (_, d1, q1, c1))) = ok (done y) at hb
      rw [bind_ok_iff] at hb; rcases hb with ⟨⟨⟨_, _⟩, _⟩, _, hb⟩
      simp at hb
    · rcases hspec.2 (by omega) with ⟨rfl, rfl⟩
      change ok (done (d, q)) = ok (done y) at hb
      simp only [Result.ok.injEq, ControlFlow.done.injEq] at hb
      subst hb
      have he0' : e.val = 0 := by have : (0#usize).val = 0 := rfl; omega
      rw [he0'] at hlt_bound
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one] at hlt_bound
      have hV_lt := u256Val_lt divisor
      have hc0 : c.val = 0 := by
        unfold extVal at hlt_bound; omega
      have hext_eq : extVal d c = u256Val d := by unfold extVal; rw [hc0]; simp
      rw [hext_eq] at hsum hlt_bound
      exact ⟨hsum, hlt_bound⟩
  · intro st' hb
    unfold math.u256_math.U256Muldiv.div_loop1.body at hb
    rw [bind_ok_iff] at hb; rcases hb with ⟨⟨o, iter1⟩, hnext, hb⟩
    have hspec := rev_range_next_ok 0#usize e o iter1 hnext
    by_cases hlt : (0#usize).val < e.val
    · rcases hspec.1 hlt with ⟨j, rfl, rfl, hj⟩
      change (do
        let ((q1, d1), c1) ← math.u256_math.div_loop j n d c divisor q
        ok (cont (_, d1, q1, c1))) = ok (cont st') at hb
      rw [bind_ok_iff] at hb; rcases hb with ⟨⟨⟨q1, d1⟩, c1⟩, hdl, hb⟩
      have hb := ControlFlow.cont.inj (Result.ok_injective hb)
      subst hb
      clear hnext hspec
      have hjn' : j.val + n.val ≤ 4 := by omega
      have ⟨hdl_eq, hdl_lt, hq_other⟩ := div_loop_ok j n d divisor q q1 d1 c c1
        hn2 hjn' hv_zero hv_norm (by rw [hj]; exact hlt_bound) hdl
      have hq1_val : u256Val q1 = u256Val q + wordVal q1 j.val * 2 ^ (64 * j.val) :=
        u256Val_update_add q q1 j.val (by omega) (hqbelow j.val (by omega)) hq_other
      refine ⟨⟨rfl, by omega, ?_, ?_, hdl_lt⟩, by dsimp only [meas]; omega⟩
      · intro k hk
        rw [hq_other k (by omega)]
        exact hqbelow k (by omega)
      · rw [hq1_val]
        calc extVal d1 c1 + (u256Val q + wordVal q1 j.val * 2 ^ (64 * j.val)) * u256Val divisor
            = (extVal d1 c1 + wordVal q1 j.val * u256Val divisor * 2 ^ (64 * j.val)) +
              u256Val q * u256Val divisor := by ring
          _ = extVal d c + u256Val q * u256Val divisor := by rw [hdl_eq]
          _ = extVal dividend0 carry0 := hsum
    · rcases hspec.2 (by omega) with ⟨rfl, rfl⟩
      change ok (done (d, q)) = ok (cont st') at hb
      simp only [Result.ok.injEq, reduceCtorEq] at hb

/-! ### Section 6: Main Theorem -/

theorem u256_div_exact
    (self divisor : math.u256_math.U256Muldiv)
    (return_remainder : Bool)
    (q r : math.u256_math.U256Muldiv)
    (h : math.u256_math.U256Muldiv.div self divisor return_remainder = .ok (q, r)) :
    u256Val divisor ≠ 0 ∧
    u256Val q = u256Val self / u256Val divisor ∧
    (return_remainder = true → u256Val r = u256Val self % u256Val divisor) ∧
    (return_remainder = false → u256Val r = 0) := by
  unfold math.u256_math.U256Muldiv.div at h
  rw [bind_ok_iff] at h; rcases h with ⟨dividend, hcopy, h⟩
  have hcopy_eq := copy_ok self dividend hcopy; subst dividend
  rw [bind_ok_iff] at h; rcases h with ⟨quot0, hquot0, h⟩
  have ⟨hq0_0, hq0_1, hq0_2, hq0_3, hq0_val⟩ := new_ok 0#u128 0#u128 quot0 hquot0
  have hq0_zero : ∀ k, wordVal quot0 k = 0 := by
    intro k
    match k with
    | 0 => simpa using hq0_0
    | 1 => simpa using hq0_1
    | 2 => simpa using hq0_2
    | 3 => simpa using hq0_3
    | k + 4 => exact wordVal_ge_four quot0 (by omega)
  have hq0_u256 : u256Val quot0 = 0 := by simpa using hq0_val
  rw [bind_ok_iff] at h; rcases h with ⟨m, hm, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨n, hn, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨u, hu, h⟩
  have ⟨hm4, hm_zero, hm_pos⟩ := num_words_ok self m hm
  have ⟨hn4, hn_zero, hn_pos⟩ := num_words_ok divisor n hn
  have hn_ne0 : n ≠ 0#usize := (massert_ok_iff _ u).mp hu
  have hn_gt0 : 0 < n.val := by
    by_contra h0
    apply hn_ne0; apply UScalar.eq_of_val_eq; have : (0#usize).val = 0 := rfl; omega
  have hV_pos : 0 < u256Val divisor := by
    have := pow_le_u256Val_of_num_words divisor n.val hn_gt0 hn4 (hn_pos hn_gt0)
    have : 0 < 2 ^ (64 * (n.val - 1)) := Nat.two_pow_pos _
    omega
  have hV_ne0 : u256Val divisor ≠ 0 := by omega
  -- Case 0: m = 0
  by_cases hm0 : m = 0#usize
  · simp only [hm0, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hm0v : m.val = 0 := by rw [hm0]; rfl
    have hself0 : u256Val self = 0 := u256Val_eq_zero_of_num_words_zero self (fun i _ => hm_zero i (by omega))
    refine ⟨hV_ne0, by rw [hq0_u256, hself0]; simp, fun _ => by rw [hq0_u256, hself0]; simp, fun _ => hq0_u256⟩
  · simp only [hm0, ↓reduceIte] at h
    have hm_gt0 : 0 < m.val := by
      by_contra h0
      apply hm0; apply UScalar.eq_of_val_eq; have : (0#usize).val = 0 := rfl; omega
    -- Case 1: m < n
    by_cases hmn : m < n
    · simp only [hmn, ↓reduceIte] at h
      have hmn_val : m.val < n.val := by scalar_tac
      have hself_lt_V : u256Val self < u256Val divisor := by
        have h1 := u256Val_lt_pow_num_words self m.val hm4 hm_zero
        have h2 := pow_le_u256Val_of_num_words divisor n.val hn_gt0 hn4 (hn_pos hn_gt0)
        have h3 : 2 ^ (64 * m.val) ≤ 2 ^ (64 * (n.val - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      cases return_remainder
      · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨hV_ne0, by rw [hq0_u256, Nat.div_eq_of_lt hself_lt_V], (fun hf => by cases hf), fun _ => hq0_u256⟩
      · simp only [↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨hV_ne0, by rw [hq0_u256, Nat.div_eq_of_lt hself_lt_V],
          fun _ => (Nat.mod_eq_of_lt hself_lt_V).symm, (fun hf => by cases hf)⟩
    · simp only [hmn, ↓reduceIte] at h
      have hnm_val : n.val ≤ m.val := by scalar_tac
      -- Case 2: m < 3
      by_cases hm3 : m < 3#usize
      · simp only [hm3, ↓reduceIte] at h
        rw [bind_ok_iff] at h; rcases h with ⟨r0, hr0, h⟩
        rw [bind_ok_iff] at h; rcases h with ⟨d1, hd1, h⟩
        rw [bind_ok_iff] at h; rcases h with ⟨r1, hr1, h⟩
        rw [bind_ok_iff] at h; rcases h with ⟨v1, hv1, h⟩
        rw [bind_ok_iff] at h; rcases h with ⟨q1, hq1, h⟩
        have hr0ok : r0 = core.result.Result.Ok d1 := by
          unfold core.result.Result.unwrap at hd1
          cases r0 with
          | Ok x => simp at hd1; rw [hd1]
          | Err e => simp at hd1
        have hr1ok : r1 = core.result.Result.Ok v1 := by
          unfold core.result.Result.unwrap at hv1
          cases r1 with
          | Ok x => simp at hv1; rw [hv1]
          | Err e => simp at hv1
        rw [hr0ok] at hr0; rw [hr1ok] at hr1
        have hd1v := try_into_u128_ok self d1 hr0
        have hv1v := try_into_u128_ok divisor v1 hr1
        have ⟨_, hq1v⟩ := uscalar_div_ok d1 v1 q1 hq1
        cases return_remainder
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          rw [bind_ok_iff] at h; rcases h with ⟨um, hum, h⟩
          simp only [Result.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have ⟨_, _, _, _, humv⟩ := new_ok 0#u128 q1 um hum
          refine ⟨hV_ne0, ?_, (fun hf => by cases hf), fun _ => hq0_u256⟩
          simp only [humv, hq1v, hd1v, hv1v]; simp
        · simp only [↓reduceIte] at h
          rw [bind_ok_iff] at h; rcases h with ⟨rem, hrem, h⟩
          rw [bind_ok_iff] at h; rcases h with ⟨um, hum, h⟩
          rw [bind_ok_iff] at h; rcases h with ⟨um1, hum1, h⟩
          simp only [Result.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have ⟨_, hremv⟩ := uscalar_rem_ok d1 v1 rem hrem
          have ⟨_, _, _, _, humv⟩ := new_ok 0#u128 q1 um hum
          have ⟨_, _, _, _, hum1v⟩ := new_ok 0#u128 rem um1 hum1
          refine ⟨hV_ne0, ?_, ?_, (fun hf => by cases hf)⟩
          · simp only [humv, hq1v, hd1v, hv1v]; simp
          · intro _; simp only [hum1v, hremv, hd1v, hv1v]; simp
      · simp only [hm3, ↓reduceIte] at h
        have hm_ge3 : 3 ≤ m.val := by scalar_tac
        -- Case 3: n = 1
        by_cases hn1 : n = 1#usize
        · simp only [hn1, ↓reduceIte] at h
          rw [bind_ok_iff] at h; rcases h with ⟨it, hit, h⟩
          have hit_eq := rev_default_ok _ it hit; subst it
          rw [bind_ok_iff] at h; rcases h with ⟨⟨q1, k⟩, hloop0, h⟩
          change (if return_remainder = true then _ else _) = _ at h
          have hn1v : n.val = 1 := by rw [hn1]; rfl
          have hd0_pos : 0 < wordVal divisor 0 := by
            have := hn_pos hn_gt0; rw [hn1v] at this; exact this
          have hV_eq_w0 : u256Val divisor = wordVal divisor 0 := by
            unfold u256Val
            rw [hn_zero 1 (by omega), hn_zero 2 (by omega), hn_zero 3 (by omega)]; simp
          have ⟨hdiv_eq, hk_lt⟩ := div_loop0_ok divisor self quot0 q1 m k hm4 hm_zero hd0_pos hq0_zero hloop0
          rw [← hV_eq_w0] at hdiv_eq hk_lt
          have hq1_eq : u256Val q1 = u256Val self / u256Val divisor := by
            rw [hdiv_eq, Nat.add_comm, Nat.mul_comm (u256Val q1),
              Nat.add_mul_div_left _ _ hV_pos, Nat.div_eq_of_lt hk_lt, Nat.zero_add]
          have hk_eq : k.val = u256Val self % u256Val divisor := by
            rw [hdiv_eq, Nat.mul_comm (u256Val q1), Nat.mul_add_mod, Nat.mod_eq_of_lt hk_lt]
          cases return_remainder
          · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨hV_ne0, hq1_eq, (fun hf => by cases hf), fun _ => hq0_u256⟩
          · simp only [↓reduceIte] at h
            rw [bind_ok_iff] at h; rcases h with ⟨um, hum, h⟩
            simp only [Result.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have ⟨_, _, _, _, humv⟩ := new_ok 0#u128 k um hum
            refine ⟨hV_ne0, hq1_eq, fun _ => ?_, (fun hf => by cases hf)⟩
            have : (0#u128).val = 0 := rfl
            rw [humv, this, Nat.zero_mul, Nat.zero_add, hk_eq]
        · -- Case 4: Knuth Algorithm D (2 ≤ n ≤ m ≤ 4, 3 ≤ m)
          simp only [hn1, ↓reduceIte] at h
          have hn_ge2 : 2 ≤ n.val := by
            by_contra hlt
            apply hn1; apply UScalar.eq_of_val_eq; have : (1#usize).val = 1 := rfl; omega
          rw [bind_ok_iff] at h; rcases h with ⟨i, hi, h⟩
          rw [bind_ok_iff] at h; rcases h with ⟨i1, hi1, h⟩
          simp only [lift, bind_ok] at h
          rw [bind_ok_iff] at h; rcases h with ⟨i2, hi2, h⟩
          rw [bind_ok_iff] at h; rcases h with ⟨i3, hi3, h⟩
          rw [bind_ok_iff] at h; rcases h with ⟨⟨dividend1, carry0⟩, hcarry, h⟩
          change Aeneas.Std.bind _ (fun dividend2 => _) = _ at h
          rw [bind_ok_iff] at h; rcases h with ⟨dividend2, hshl_d, h⟩
          rw [bind_ok_iff] at h; rcases h with ⟨divisor1, hshl_v, h⟩
          rw [bind_ok_iff] at h; rcases h with ⟨i4, hi4, h⟩
          rw [bind_ok_iff] at h; rcases h with ⟨i5, hi5, h⟩
          rw [bind_ok_iff] at h; rcases h with ⟨it, hit, h⟩
          have hit_eq := rev_default_ok _ it hit; subst it
          rw [bind_ok_iff] at h; rcases h with ⟨⟨dividend3, q1⟩, hloop1, h⟩
          change (if return_remainder = true then _ else _) = _ at h
          -- Extract s, b, and carry0
          have hiv : i.val = n.val - 1 := by have ⟨_, v⟩ := uscalar_sub_ok n 1#usize i hi; simpa using v
          have ⟨_, hi1v⟩ := get_word_ok divisor i i1 hi1
          rw [hiv] at hi1v
          have hi1_ne0 : i1.val ≠ 0 := by rw [hi1v]; exact Nat.ne_of_gt (hn_pos hn_gt0)
          let s := core.num.U64.leading_zeros i1
          have hs_spec := leading_zeros_u64_spec i1 hi1_ne0
          have hs_lt : s.val < 64 := hs_spec.1
          have hs_lo : 2 ^ (63 - s.val) ≤ i1.val := hs_spec.2.1
          have hs_hi : i1.val < 2 ^ (64 - s.val) := hs_spec.2.2
          have hi2v : i2.val = m.val - 1 := by have ⟨_, v⟩ := uscalar_sub_ok m 1#usize i2 hi2; simpa using v
          have ⟨_, hi3v⟩ := get_word_ok self i2 i3 hi3
          rw [hi2v] at hi3v
          have hi3_ne0 : i3.val ≠ 0 := by rw [hi3v]; exact Nat.ne_of_gt (hm_pos hm_gt0)
          let b := core.num.U64.leading_zeros i3
          have ⟨hb_lt, hb_lo, hb_hi⟩ := leading_zeros_u64_spec i3 hi3_ne0
          have hnw4 : math.u256_math.NUM_WORDS.val = 4 := by
            unfold math.u256_math.NUM_WORDS; rfl
          have hcarry_eq : dividend1 = self ∧ carry0.val = wordVal self 3 / 2 ^ (64 - s.val) := by
            by_cases hm4eq : m = math.u256_math.NUM_WORDS
            · simp only [hm4eq, ↓reduceIte] at hcarry
              have hm4v : m.val = 4 := by rw [hm4eq, hnw4]
              change (if b < s then _ else _) = _ at hcarry
              by_cases hbs : b < s
              · simp only [hbs, ↓reduceIte] at hcarry
                rw [bind_ok_iff] at hcarry; rcases hcarry with ⟨w4, hw4, hcarry⟩
                rw [bind_ok_iff] at hcarry; rcases hcarry with ⟨sh, hsh, hcarry⟩
                rw [bind_ok_iff] at hcarry; rcases hcarry with ⟨c1, hc1, hcarry⟩
                simp only [Result.ok.injEq, Prod.mk.injEq] at hcarry
                rcases hcarry with ⟨rfl, rfl⟩
                have ⟨_, hw4v⟩ := array_index_usize_ok self.items i2 w4 hw4
                have ⟨_, hshv⟩ := uscalar_sub_ok math.u256_math.U64_RESOLUTION s sh hsh
                have ⟨_, hc1v⟩ := uscalar_shr_ok w4 sh c1 hc1
                have hi2_3 : i2.val = 3 := by omega
                have hw4_eq : w4.val = wordVal self 3 := by rw [hw4v, hi2_3]; rfl
                have hsh_eq : sh.val = 64 - s.val := by
                  have : math.u256_math.U64_RESOLUTION.val = 64 := by unfold math.u256_math.U64_RESOLUTION; rfl
                  omega
                exact ⟨rfl, by rw [hc1v, hw4_eq, hsh_eq]⟩
              · simp only [hbs, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hcarry
                rcases hcarry with ⟨rfl, rfl⟩
                have hsb : s.val ≤ b.val := by scalar_tac
                have hw3_lt : wordVal self 3 < 2 ^ (64 - s.val) := by
                  have h1 : wordVal self 3 < 2 ^ (64 - b.val) := by
                    have : m.val - 1 = 3 := by omega
                    rw [← this, ← hi3v]; exact hb_hi
                  have h2 : 2 ^ (64 - b.val) ≤ 2 ^ (64 - s.val) := Nat.pow_le_pow_right (by omega) (by omega)
                  omega
                exact ⟨rfl, by rw [Nat.div_eq_of_lt hw3_lt]; rfl⟩
            · simp only [hm4eq, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hcarry
              rcases hcarry with ⟨rfl, rfl⟩
              have hm3v : m.val = 3 := by
                by_contra hne
                apply hm4eq; apply UScalar.eq_of_val_eq; omega
              have hw3_0 : wordVal self 3 = 0 := hm_zero 3 (by omega)
              exact ⟨rfl, by rw [hw3_0, Nat.zero_div]; rfl⟩
          rcases hcarry_eq with ⟨hd1eq, hcarry0v⟩
          subst dividend1
          -- Apply shift_left_lt64_ok to dividend2 and divisor1
          have ⟨_, _, _, _, hshl_d_val⟩ := shift_left_lt64_ok self dividend2 s hs_lt hshl_d
          have ⟨hv1_0, hv1_1, hv1_2, hv1_3, hshl_v_val⟩ := shift_left_lt64_ok divisor divisor1 s hs_lt hshl_v
          have hext_init : extVal dividend2 carry0 = u256Val self * 2 ^ s.val := by
            unfold extVal; rw [hcarry0v]; exact hshl_d_val
          -- Properties of divisor1
          have hnv_cases : n.val = 2 ∨ n.val = 3 ∨ n.val = 4 := by omega
          have hv1_zero : ∀ k, n.val ≤ k → wordVal divisor1 k = 0 := by
            intro k hk
            by_cases hk4 : 4 ≤ k
            · exact wordVal_ge_four divisor1 hk4
            · have hv_top_lt : wordVal divisor (n.val - 1) < 2 ^ (64 - s.val) := by rw [← hi1v]; exact hs_hi
              rcases hnv_cases with hnv | hnv | hnv
              · have hk23 : k = 2 ∨ k = 3 := by omega
                rcases hk23 with rfl | rfl
                · rw [hv1_2, hn_zero 2 (by omega), Nat.zero_mod, Nat.zero_mul, Nat.zero_add]
                  rw [hnv] at hv_top_lt; exact Nat.div_eq_of_lt hv_top_lt
                · rw [hv1_3, hn_zero 3 (by omega), hn_zero 2 (by omega)]; simp
              · have hk3 : k = 3 := by omega
                subst hk3
                rw [hv1_3, hn_zero 3 (by omega), Nat.zero_mod, Nat.zero_mul, Nat.zero_add]
                rw [hnv] at hv_top_lt; exact Nat.div_eq_of_lt hv_top_lt
              · omega
          have hv1_val : u256Val divisor1 = u256Val divisor * 2 ^ s.val := by
            have hw3_div : wordVal divisor 3 / 2 ^ (64 - s.val) = 0 := by
              by_cases hn4eq : n.val = 4
              · have : wordVal divisor 3 < 2 ^ (64 - s.val) := by
                  have : n.val - 1 = 3 := by omega
                  rw [← this, ← hi1v]; exact hs_hi
                exact Nat.div_eq_of_lt this
              · rw [hn_zero 3 (by omega), Nat.zero_div]
            rw [hw3_div, Nat.zero_mul, Nat.add_zero] at hshl_v_val
            exact hshl_v_val
          have hv1_norm : 2 ^ 63 ≤ wordVal divisor1 (n.val - 1) := by
            have htop_lo : 2 ^ (63 - s.val) ≤ wordVal divisor (n.val - 1) := by rw [← hi1v]; exact hs_lo
            have htop_hi : wordVal divisor (n.val - 1) < 2 ^ (64 - s.val) := by rw [← hi1v]; exact hs_hi
            have hmod_top : wordVal divisor (n.val - 1) % 2 ^ (64 - s.val) = wordVal divisor (n.val - 1) :=
              Nat.mod_eq_of_lt htop_hi
            have hmul_ge : 2 ^ 63 ≤ wordVal divisor (n.val - 1) * 2 ^ s.val := by
              calc 2 ^ 63 = 2 ^ (63 - s.val) * 2 ^ s.val := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
                _ ≤ wordVal divisor (n.val - 1) * 2 ^ s.val := Nat.mul_le_mul_right _ htop_lo
            rcases hnv_cases with hnv | hnv | hnv
            · rw [hnv] at hmod_top hmul_ge ⊢; simp only [Nat.reduceSub] at hmod_top hmul_ge ⊢
              rw [hv1_1, hmod_top]; exact Nat.le_trans hmul_ge (Nat.le_add_right _ _)
            · rw [hnv] at hmod_top hmul_ge ⊢; simp only [Nat.reduceSub] at hmod_top hmul_ge ⊢
              rw [hv1_2, hmod_top]; exact Nat.le_trans hmul_ge (Nat.le_add_right _ _)
            · rw [hnv] at hmod_top hmul_ge ⊢; simp only [Nat.reduceSub] at hmod_top hmul_ge ⊢
              rw [hv1_3, hmod_top]; exact Nat.le_trans hmul_ge (Nat.le_add_right _ _)
          -- Check i4, i5 and initial bound for div_loop1_ok
          have ⟨_, hi4v⟩ := uscalar_sub_ok m n i4 hi4
          have ⟨_, hi5v⟩ := uscalar_add_ok i4 1#usize i5 hi5
          have hi5_eq : i5.val = m.val - n.val + 1 := by
            have : (1#usize).val = 1 := rfl; omega
          have hU_init_bound : extVal dividend2 carry0 < u256Val divisor1 * 2 ^ (64 * i5.val) := by
            rw [hext_init]
            have hself_lt := u256Val_lt_pow_num_words self m.val hm4 hm_zero
            have hv1_ge : 2 ^ 63 * 2 ^ (64 * (n.val - 1)) ≤ u256Val divisor1 := by
              unfold u256Val
              rcases hnv_cases with hnv | hnv | hnv
              · rw [hnv] at hv1_norm ⊢; simp only [Nat.reduceSub] at hv1_norm ⊢; omega
              · rw [hnv] at hv1_norm ⊢; simp only [Nat.reduceSub] at hv1_norm ⊢; omega
              · rw [hnv] at hv1_norm ⊢; simp only [Nat.reduceSub] at hv1_norm ⊢; omega
            have hs_le : 2 ^ s.val ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
            have hexp : 64 * m.val = 64 * (n.val - 1) + 64 * i5.val := by omega
            calc u256Val self * 2 ^ s.val
                < 2 ^ (64 * m.val) * 2 ^ s.val := Nat.mul_lt_mul_of_pos_right hself_lt (Nat.two_pow_pos _)
              _ ≤ 2 ^ (64 * m.val) * 2 ^ 63 := Nat.mul_le_mul_left _ hs_le
              _ = 2 ^ 63 * 2 ^ (64 * (n.val - 1)) * 2 ^ (64 * i5.val) := by
                  rw [hexp, Nat.pow_add]; ring
              _ ≤ u256Val divisor1 * 2 ^ (64 * i5.val) := Nat.mul_le_mul_right _ hv1_ge
          -- Apply div_loop1_ok!
          have ⟨hd3_sum, hd3_lt⟩ := div_loop1_ok n i5 divisor1 dividend2 quot0 dividend3 q1 carry0
            hn_ge2 (by omega) (by omega) hv1_zero hv1_norm hU_init_bound hq0_zero hloop1
          rw [hext_init, hv1_val] at hd3_sum
          rw [hv1_val] at hd3_lt
          -- Unnormalize!
          have hd3_div_pow : 2 ^ s.val ∣ u256Val dividend3 := by
            have hsub : u256Val dividend3 = u256Val self * 2 ^ s.val - u256Val q1 * (u256Val divisor * 2 ^ s.val) := by omega
            have hfac : u256Val q1 * (u256Val divisor * 2 ^ s.val) = u256Val q1 * u256Val divisor * 2 ^ s.val := by ring
            rw [hsub, hfac, ← Nat.sub_mul]
            exact Nat.dvd_mul_left (2 ^ s.val) _
          have hrem_unnorm : u256Val dividend3 / 2 ^ s.val * 2 ^ s.val = u256Val dividend3 :=
            Nat.div_mul_cancel hd3_div_pow
          have hdiv_final : u256Val self = u256Val q1 * u256Val divisor + u256Val dividend3 / 2 ^ s.val := by
            have h1 : (u256Val q1 * u256Val divisor + u256Val dividend3 / 2 ^ s.val) * 2 ^ s.val =
                u256Val self * 2 ^ s.val := by
              rw [Nat.add_mul, hrem_unnorm]; linarith
            exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos s.val) h1.symm
          have hrem_lt_V : u256Val dividend3 / 2 ^ s.val < u256Val divisor := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s.val)]
            exact hd3_lt
          have hq1_exact : u256Val q1 = u256Val self / u256Val divisor := by
            rw [hdiv_final, Nat.add_comm, Nat.mul_comm (u256Val q1),
              Nat.add_mul_div_left _ _ hV_pos, Nat.div_eq_of_lt hrem_lt_V, Nat.zero_add]
          have hr_exact : u256Val dividend3 / 2 ^ s.val = u256Val self % u256Val divisor := by
            rw [hdiv_final, Nat.mul_comm (u256Val q1), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt_V]
          cases return_remainder
          · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨hV_ne0, hq1_exact, (fun hf => by cases hf), fun _ => hq0_u256⟩
          · simp only [↓reduceIte] at h
            rw [bind_ok_iff] at h; rcases h with ⟨dividend4, hshr, h⟩
            simp only [Result.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hshr_val := shift_right_lt64_ok dividend3 dividend4 s hs_lt hshr
            exact ⟨hV_ne0, hq1_exact, fun _ => by rw [hshr_val, hr_exact], (fun hf => by cases hf)⟩

theorem u256_div_eq_mul_add_rem
    (self divisor : math.u256_math.U256Muldiv)
    (q r : math.u256_math.U256Muldiv)
    (h : math.u256_math.U256Muldiv.div self divisor true = .ok (q, r)) :
    u256Val self = u256Val q * u256Val divisor + u256Val r ∧
    u256Val r < u256Val divisor := by
  have ⟨hV_ne0, hq, hr, _⟩ := u256_div_exact self divisor true q r h
  have hr' := hr rfl
  rw [hq, hr']
  refine ⟨?_, Nat.mod_lt _ (Nat.pos_of_ne_zero hV_ne0)⟩
  rw [Nat.mul_comm, Nat.div_add_mod]

theorem foldr_eq_u256Val (x : math.u256_math.U256Muldiv) :
    x.items.val.foldr (fun (w : Aeneas.Std.U64) (acc : Nat) => w.val + 2 ^ 64 * acc) 0 =
      u256Val x := by
  have hlen : x.items.val.length = 4 := x.items.property
  unfold u256Val wordVal
  match hl : x.items.val with
  | [w0, w1, w2, w3] =>
    simp only [List.foldr, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    ring
  | [] => simp [hl] at hlen
  | [_] => simp [hl] at hlen
  | [_, _] => simp [hl] at hlen
  | [_, _, _] => simp [hl] at hlen
  | _ :: _ :: _ :: _ :: _ :: _ => simp [hl] at hlen

end PreProofB030

theorem orca_whirlpool_math.math.u256_math.U256Muldiv.div_ok_spec
    (n d q r : orca_whirlpool_math.math.u256_math.U256Muldiv) (return_remainder : Bool)
    (h : orca_whirlpool_math.math.u256_math.U256Muldiv.div n d return_remainder =
      Aeneas.Std.Result.ok (q, r)) :
    let v : orca_whirlpool_math.math.u256_math.U256Muldiv → Nat :=
      fun x => x.items.val.foldr (fun (w : Aeneas.Std.U64) (acc : Nat) => w.val + 2 ^ 64 * acc) 0
    v q = v n / v d ∧ v r = (if return_remainder then v n % v d else 0) := by
  intro v
  have hv : ∀ x, v x = PreProofB030.u256Val x := PreProofB030.foldr_eq_u256Val
  rw [hv q, hv n, hv d, hv r]
  have ⟨_, hq, hrt, hrf⟩ := PreProofB030.u256_div_exact n d return_remainder q r h
  refine ⟨hq, ?_⟩
  cases return_remainder
  · simpa using hrf rfl
  · simpa using hrt rfl
