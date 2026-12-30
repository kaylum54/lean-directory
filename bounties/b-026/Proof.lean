import Solana.Wire

namespace B026
open Wire

/-! The writer: one step of its loop. -/

theorem put_step (b : ByteArray) (v : UInt64) :
    putVarint b v = if v ≥ 128 then putVarint (b.push (v.toUInt8 ||| 128)) (v >>> 7) else b.push v.toUInt8 := by
  by_cases h : v ≥ 128
  · rw [ite_eq_left h]
    unfold putVarint
    simp only [Id.run, forIn]
    rw [Lean.Loop.forIn_eq_of_monadTail]
    simp only [ite_eq_left h, pure_bind]
  · rw [ite_eq_right h]
    unfold putVarint
    simp only [Id.run, forIn]
    rw [Lean.Loop.forIn_eq_of_monadTail]
    simp only [ite_eq_right h, pure_bind]
    rfl

theorem push_eq (c : ByteArray) (y : UInt8) : c.push y = c ++ ByteArray.mk #[y] := by
  apply ByteArray.ext
  rw [ByteArray.data_push, ByteArray.data_append]
  rfl

theorem shr_lt {v : UInt64} (h : v ≥ 128) : (v >>> 7).toNat < v.toNat := by
  have h1 : 128 ≤ v.toNat := by simpa using UInt64.le_iff_toNat_le.mp h
  have : (v >>> 7).toNat = v.toNat / 128 := by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  omega

theorem put_prefix (v : UInt64) : ∀ c : ByteArray, ∃ t, putVarint c v = c ++ t := by
  induction hn : v.toNat using Nat.strongRecOn generalizing v with
  | ind n ih =>
    intro c
    rw [put_step]
    by_cases h : v ≥ 128
    · rw [ite_eq_left h]
      obtain ⟨t, ht⟩ := ih _ (hn ▸ shr_lt h) (v >>> 7) rfl (c.push (v.toUInt8 ||| 128))
      exact ⟨ByteArray.mk #[v.toUInt8 ||| 128] ++ t, by rw [ht, push_eq, ByteArray.append_assoc]⟩
    · rw [ite_eq_right h]; exact ⟨_, push_eq _ _⟩

/-- `x` is written in `B` from `p` up to `e`. -/
inductive Enc (B : ByteArray) : Nat → UInt64 → Nat → Prop
  | last {p : Nat} {x : UInt64} (hx : ¬ x ≥ 128) (h : p < B.size) (hb : B[p] = x.toUInt8) : Enc B p x (p + 1)
  | more {p : Nat} {x : UInt64} {e : Nat} (hx : x ≥ 128) (h : p < B.size) (hb : B[p] = x.toUInt8 ||| 128)
      (hr : Enc B (p + 1) (x >>> 7) e) : Enc B p x e

theorem Enc.lt {B : ByteArray} {p e : Nat} {x : UInt64} (h : Enc B p x e) : p < B.size := by
  cases h <;> assumption

theorem byte_at (c t : ByteArray) (y : UInt8) :
    ∃ h : c.size < (c.push y ++ t).size, (c.push y ++ t)[c.size] = y := by
  have hs : c.size < (c.push y).size := by rw [ByteArray.size_push]; omega
  refine ⟨by rw [ByteArray.size_append]; omega, ?_⟩
  rw [ByteArray.getElem_append_left hs]
  exact Array.getElem_push_eq

theorem enc_put (rest : ByteArray) (v : UInt64) :
    ∀ c : ByteArray, Enc (putVarint c v ++ rest) c.size v (putVarint c v).size := by
  induction hn : v.toNat using Nat.strongRecOn generalizing v with
  | ind n ih =>
    intro c
    by_cases h : v ≥ 128
    · have hs := put_step c v
      rw [ite_eq_left h] at hs
      have hr := ih _ (hn ▸ shr_lt h) (v >>> 7) rfl (c.push (v.toUInt8 ||| 128))
      obtain ⟨t, ht⟩ := put_prefix (v >>> 7) (c.push (v.toUInt8 ||| 128))
      rw [← hs, ByteArray.size_push] at hr
      rw [← hs] at ht
      obtain ⟨h1, h2⟩ := byte_at c (t ++ rest) (v.toUInt8 ||| 128)
      rw [← ByteArray.append_assoc, ← ht] at h1
      refine .more h h1 ?_ hr
      simp only [ht, ByteArray.append_assoc]; exact h2
    · have hs := put_step c v
      rw [ite_eq_right h] at hs
      obtain ⟨h1, h2⟩ := byte_at c rest v.toUInt8
      rw [hs, ByteArray.size_push]
      exact .last h h1 h2

/-! The reader as a recursion over its remaining steps. -/

def rv (b : ByteArray) (o : Nat) : Nat → Nat → UInt64 → UInt64
  | 0, _, v => v
  | n + 1, i, v =>
    if h : o + i < b.size then
      if (b[o + i] &&& 128 == 0) = true then v ||| (b[o + i] &&& 127).toUInt64 <<< (7 * i).toUInt64
      else rv b o n (i + 1) (v ||| (b[o + i] &&& 127).toUInt64 <<< (7 * i).toUInt64)
    else v

def rl (b : ByteArray) (o : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, i =>
    if h : o + i < b.size then
      if (b[o + i] &&& 128 == 0) = true then i + 1 else rl b o n (i + 1)
    else 0

theorem varint_eq (b : ByteArray) (o : Nat) (ho : o < b.size) : varint b o = rv b o 10 0 0 := by
  unfold varint
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Id.run]
  rw [ite_eq_right (by omega)]
  show _ = rv b o ((10 - 0 + 1 - 1) / 1) 0 0
  generalize (10 - 0 + 1 - 1) / 1 = n
  generalize (0 : Nat) = i
  generalize (0 : UInt64) = v
  induction n generalizing i v with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.forIn_cons]
    unfold rv
    by_cases h : o + i < b.size
    · by_cases h2 : (b[o + i] &&& 128 == 0) = true
      · simp only [dite_eq_left h, ite_eq_left h2]; rfl
      · simp only [dite_eq_left h, ite_eq_right h2]; exact ih _ _
    · simp only [dite_eq_right h]; rfl

theorem varintLen_aux (b : ByteArray) (o : Nat) : ∀ n i,
    (Id.run do
      let s ← forIn (List.range' i n) ((none, ()) : Option Nat × Unit) fun i _ =>
        if h : o + i < b.size then
          if (b[o + i] &&& 128 == 0) = true then pure (ForInStep.done (some (i + 1), ()))
          else pure (ForInStep.yield (none, ()))
        else pure (ForInStep.done (some 0, ()))
      match s.fst with
      | some r => pure r
      | none => pure 0) = rl b o n i := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    rw [List.range'_succ, List.forIn_cons]
    unfold rl
    by_cases h : o + i < b.size
    · by_cases h2 : (b[o + i] &&& 128 == 0) = true
      · simp only [dite_eq_left h, ite_eq_left h2]; rfl
      · simp only [dite_eq_left h, ite_eq_right h2]; exact ih _
    · simp only [dite_eq_right h]; rfl

theorem varintLen_eq (b : ByteArray) (o : Nat) (ho : o < b.size) : varintLen b o = rl b o 10 0 := by
  unfold varintLen
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Id.run]
  rw [ite_eq_right (by omega)]
  have key := varintLen_aux b o ((10 - 0 + 1 - 1) / 1) 0
  simp only [Id.run] at key
  refine Eq.trans ?_ key
  congr 1
  funext s
  obtain ⟨a, u⟩ := s
  cases a <;> rfl

/-! Bits. -/

theorem high_set (y : UInt8) : ¬ ((y ||| 128) &&& 128 == 0) = true := by
  have : ∀ z : BitVec 8, (z ||| 128#8) &&& 128#8 ≠ 0#8 := by decide
  intro h
  exact this y.toBitVec (by simpa using congrArg UInt8.toBitVec (beq_iff_eq.mp h))

theorem toNat8 {x : UInt64} (h : ¬ x ≥ 128) : x.toNat < 128 := by
  have := mt UInt64.le_iff_toNat_le.mpr h
  simpa using this

theorem high_clear {x : UInt64} (h : ¬ x ≥ 128) : (x.toUInt8 &&& 128 == 0) = true := by
  have hx := toNat8 h
  have : ∀ z : BitVec 8, z.toNat < 128 → z &&& 128#8 = 0#8 := by decide
  have h2 := this x.toUInt8.toBitVec (by
    show x.toUInt8.toNat < 128
    rw [UInt64.toNat_toUInt8]; omega)
  exact beq_iff_eq.mpr (UInt8.toBitVec_inj.mp (by simpa using h2))

theorem shl_toNat (a : UInt64) {s : Nat} (hs : s < 64) : (a <<< s.toUInt64).toNat = a.toNat <<< s % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft]
  have : s.toUInt64.toNat = s := by rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  rw [this, Nat.mod_eq_of_lt hs]

theorem low_eq {x : UInt64} (h : ¬ x ≥ 128) : (x.toUInt8 &&& 127).toUInt64 = x := by
  have hx := toNat8 h
  apply UInt64.toNat_inj.mp
  rw [UInt8.toNat_toUInt64, UInt8.toNat_and, UInt64.toNat_toUInt8]
  show x.toNat % 2 ^ 8 &&& (2 ^ 7 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]; omega

theorem join (v x : UInt64) {s : Nat} (hs : s + 7 < 64) :
    (v ||| ((x.toUInt8 ||| 128) &&& 127).toUInt64 <<< s.toUInt64) ||| (x >>> 7) <<< (s + 7).toUInt64 =
      v ||| x <<< s.toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_or, shl_toNat _ hs, shl_toNat _ (show s < 64 by omega), UInt8.toNat_toUInt64,
    UInt8.toNat_and, UInt8.toNat_or, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  have e1 : (128 : UInt8).toNat = 2 ^ 7 := rfl
  have e2 : (127 : UInt8).toNat = 2 ^ 7 - 1 := rfl
  have e3 : (7 : UInt64).toNat % 64 = 7 := rfl
  rw [e1, e2, e3]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow, Nat.testBit_shiftRight]
  by_cases k1 : k < 64 <;> by_cases k2 : s ≤ k <;> by_cases k3 : s + 7 ≤ k
  · have a1 : ¬ (k - s < 7) := by omega
    have a2 : 7 + (k - (s + 7)) = k - s := by omega
    simp [k1, k2, k3, a1, a2]
  · have a1 : k - s < 7 := by omega
    have a2 : ¬ (7 = k - s) := by omega
    have a3 : k - s < 8 := by omega
    simp [k1, k2, k3, a1, a2, a3]
  · omega
  · simp [k1, k2, k3]
  all_goals simp [k1]

theorem read {B : ByteArray} {o p e : Nat} {x : UInt64} (hE : Enc B p x e) :
    ∀ n i v, p = o + i → n + i = 10 → x.toNat * 2 ^ (7 * i) < 2 ^ 64 → 0 < n →
      rv B o n i v = v ||| x <<< (7 * i).toUInt64 ∧ o + rl B o n i = e := by
  induction hE with
  | @last p x hx h hb =>
    intro n i v hp hn hb2 hpos
    subst hp
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold rv rl
    have hc := high_clear hx
    simp only [dite_eq_left h, hb, ite_eq_left hc, low_eq hx]
    exact ⟨trivial, by omega⟩
  | @more p x e hx h hb hr ih =>
    intro n i v hp hn hb2 hpos
    subst hp
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h128 : 128 ≤ x.toNat := by simpa using UInt64.le_iff_toNat_le.mp hx
    have hi : i < 9 := by
      apply Nat.lt_of_not_le
      intro h9
      have : 2 ^ (7 * 9) ≤ 2 ^ (7 * i) := Nat.pow_le_pow_right (by omega) (by omega)
      have := Nat.mul_le_mul h128 this
      omega
    have hsh : (x >>> 7).toNat = x.toNat / 128 := by
      rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
    have hnext : (x >>> 7).toNat * 2 ^ (7 * (i + 1)) < 2 ^ 64 := by
      rw [hsh, show 7 * (i + 1) = 7 + 7 * i by omega, Nat.pow_add, ← Nat.mul_assoc]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ 128)) hb2
    obtain ⟨r1, r2⟩ := ih n (i + 1) (v ||| ((x.toUInt8 ||| 128) &&& 127).toUInt64 <<< (7 * i).toUInt64)
      (by omega) (by omega) hnext (by omega)
    unfold rv rl
    simp only [dite_eq_left h, hb, ite_eq_right (high_set x.toUInt8)]
    refine ⟨?_, r2⟩
    rw [r1, show 7 * (i + 1) = 7 * i + 7 by omega]
    exact join v x (by omega)

theorem both (b rest : ByteArray) (v : UInt64) :
    varint (putVarint b v ++ rest) b.size = v ∧
      b.size + varintLen (putVarint b v ++ rest) b.size = (putVarint b v).size := by
  have hE := enc_put rest v b
  have hlt : b.size < (putVarint b v ++ rest).size := hE.lt
  rw [varint_eq _ _ hlt, varintLen_eq _ _ hlt]
  obtain ⟨h1, h2⟩ := read (o := b.size) hE 10 0 0 rfl rfl (by simpa using v.toNat_lt) (by omega)
  refine ⟨?_, h2⟩
  rw [h1]
  simp

/-! Forms the published statement may take. -/

theorem val (b rest : ByteArray) (v : UInt64) : varint (putVarint b v ++ rest) b.size = v := (both b rest v).1
theorem len (b rest : ByteArray) (v : UInt64) :
    varintLen (putVarint b v ++ rest) b.size = (putVarint b v).size - b.size := by
  have := (both b rest v).2; omega
theorem val0 (b : ByteArray) (v : UInt64) : varint (putVarint b v) b.size = v := by
  simpa using val b ByteArray.empty v
theorem len0 (b : ByteArray) (v : UInt64) : varintLen (putVarint b v) b.size = (putVarint b v).size - b.size := by
  simpa using len b ByteArray.empty v
theorem valE (v : UInt64) : varint (putVarint ByteArray.empty v) 0 = v := val0 ByteArray.empty v
theorem lenE (v : UInt64) : varintLen (putVarint ByteArray.empty v) 0 = (putVarint ByteArray.empty v).size := by
  simpa using len0 ByteArray.empty v
theorem valER (rest : ByteArray) (v : UInt64) : varint (putVarint ByteArray.empty v ++ rest) 0 = v := val ByteArray.empty rest v
theorem lenER (rest : ByteArray) (v : UInt64) :
    varintLen (putVarint ByteArray.empty v ++ rest) 0 = (putVarint ByteArray.empty v).size := by
  simpa using len ByteArray.empty rest v
theorem size_lt (b : ByteArray) (v : UInt64) : b.size < (putVarint b v).size := by
  have := (enc_put ByteArray.empty v b).lt
  simpa using this
theorem skip (b rest : ByteArray) (v : UInt64) :
    skipVarint (putVarint b v ++ rest) b.size = (putVarint b v).size := by
  have h1 := size_lt b v
  have h2 : (putVarint b v ++ rest).size = (putVarint b v).size + rest.size := ByteArray.size_append
  unfold skipVarint adv
  simp only [len b rest v, h2]
  rw [ite_eq_right (by simp; omega), ite_eq_left (by simp; omega)]
  omega
theorem skip0 (b : ByteArray) (v : UInt64) : skipVarint (putVarint b v) b.size = (putVarint b v).size := by
  simpa using skip b ByteArray.empty v
theorem rl_le (b : ByteArray) (o : Nat) : ∀ n i, rl b o n i ≤ n + i := by
  intro n
  induction n with
  | zero => intro i; simp [rl]
  | succ n ih =>
    intro i; unfold rl; have := ih (i + 1)
    split
    · split <;> omega
    · omega
theorem size_le (b : ByteArray) (v : UInt64) : (putVarint b v).size ≤ b.size + 10 := by
  have h := len0 b v
  rw [varintLen_eq _ _ (size_lt b v)] at h
  have := rl_le (putVarint b v) b.size 10 0
  omega
theorem len_le (b : ByteArray) (o : Nat) : varintLen b o ≤ 10 := by
  by_cases h : o < b.size
  · rw [varintLen_eq _ _ h]; exact rl_le b o 10 0
  · unfold varintLen; simp only [Id.run]; rw [ite_eq_left (by omega)]; exact Nat.zero_le _
theorem len_pos (b rest : ByteArray) (v : UInt64) : 0 < varintLen (putVarint b v ++ rest) b.size := by
  rw [len]; have := size_lt b v; omega
theorem len_pos0 (b : ByteArray) (v : UInt64) : 0 < varintLen (putVarint b v) b.size := by
  rw [len0]; have := size_lt b v; omega

end B026

theorem Wire.varint_putVarint (b rest : ByteArray) (v : UInt64) :
    Wire.varint (Wire.putVarint b v ++ rest) b.size = v ∧
      Wire.varintLen (Wire.putVarint b v ++ rest) b.size = (Wire.putVarint b v).size - b.size := by
  first
    | exact ⟨B026.val .., B026.len ..⟩
    | exact B026.both ..
    | (intros; simp [B026.val, B026.len, B026.val0, B026.len0, B026.valE, B026.lenE, B026.valER, B026.lenER, B026.skip, B026.skip0]; done)
    | (intros; simp only [B026.val, B026.len, B026.val0, B026.len0, B026.valE, B026.lenE, B026.valER, B026.lenER, B026.skip, B026.skip0]; have := B026.size_lt; have := B026.size_le; simp_all; done)
    | (intros; refine ⟨?_, ?_⟩ <;> first | exact B026.val .. | exact B026.len .. | exact B026.len_le .. | exact B026.len_pos .. | exact B026.len_pos0 .. | exact B026.size_le .. | exact B026.size_lt .. | (simp [B026.val, B026.len, B026.val0, B026.len0, B026.valE, B026.lenE, B026.valER, B026.lenER, B026.skip, B026.skip0]; done) | (simp only [B026.val, B026.len, B026.val0, B026.len0, B026.valE, B026.lenE, B026.valER, B026.lenER, B026.skip, B026.skip0]; first | (have := B026.size_lt ‹_› ‹_›; omega) | (have := B026.size_le ‹_› ‹_›; omega)))
    | (intros; refine ⟨?_, ?_, ?_⟩ <;> first | exact B026.val .. | exact B026.len .. | exact B026.len_le .. | exact B026.len_pos .. | exact B026.len_pos0 .. | exact B026.size_le .. | exact B026.size_lt .. | (simp [B026.val, B026.len, B026.val0, B026.len0, B026.valE, B026.lenE, B026.valER, B026.lenER, B026.skip, B026.skip0]; done) | (simp only [B026.val, B026.len, B026.val0, B026.len0, B026.valE, B026.lenE, B026.valER, B026.lenER, B026.skip, B026.skip0]; first | (have := B026.size_lt ‹_› ‹_›; omega) | (have := B026.size_le ‹_› ‹_›; omega)))
