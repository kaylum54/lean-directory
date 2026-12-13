import OrcaWhirlpoolMath
open Aeneas Aeneas.Std Result ControlFlow Error
open orca_whirlpool_math
namespace PreProofB033
private abbrev U256 := math.u256_math.U256Muldiv
open core.result.Result (Ok Err)
private abbrev bf := Bool.false_eq_true
private theorem bOk {α β : Type _} {m : Result α} {f : α → Result β} {b : β}
  (h : (m >>= f) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
 cases hm : m with
 | ret a => exact ⟨a, rfl, by simpa [hm] using h⟩
 | vis e k => simp [hm] at h
 | div => simp [hm] at h
private theorem bind_ok_eq {α β : Type _} (a : α) (f : α → Result β) :
  (ok a >>= f) = f a := by
 simp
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
private theorem tf64 {x : Std.U128} {y : Std.U64}
  (h : U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from x =
   ok (Ok y)) :
  y.val = x.val := by
 unfold U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from core.num.tryFromUScalar at h
 split at h
 ·
  rename_i hlt
  simp only [ok.injEq, Ok.injEq] at h; subst h; have hlt' : x.val < 2 ^ 64 := by scalar_tac
  exact uscalar_cast_val_of_lt x hlt'
 · simp at h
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
private theorem uSub {ty : UScalarTy} {x y z : UScalar ty}
  (h : x - y = ok z) : y.val ≤ x.val ∧ z.val = x.val - y.val := by
 have hspec := UScalar.sub_equiv x y; rw [h] at hspec; simp only [Result.match.ok] at hspec
 exact ⟨hspec.1, by omega⟩
private theorem uMul {ty : UScalarTy} {x y z : UScalar ty}
  (h : x * y = ok z) : z.val = x.val * y.val := by
 have hspec := UScalar.mul_equiv x y
 change UScalar.mul x y = ok z at h
 rw [h] at hspec; simp only [Result.match.ok] at hspec
 exact hspec.2.1
private theorem c64 (x : Std.U64) : (UScalar.cast .U128 x).val = x.val := by
 apply uscalar_cast_val_of_lt
 change x.bv.toNat < 2 ^ 128
 have := x.bv.isLt
 omega
private theorem c16 (x : Std.U16) : (UScalar.cast .U128 x).val = x.val := by
 apply uscalar_cast_val_of_lt
 change x.bv.toNat < 2 ^ 128
 have := x.bv.isLt
 omega
theorem checked_mul_div_round_up_if_spec
  (n0 n1 d : Std.U128) (round_up : Bool) (res : Std.U128)
  (h : math.bit_math.checked_mul_div_round_up_if n0 n1 d round_up =
   ok (Ok res)) :
  0 < d.val ∧
  (round_up = false → res.val = (n0.val * n1.val) / d.val) ∧
  (round_up = true →
   n0.val * n1.val ≤ res.val * d.val ∧
   res.val * d.val < n0.val * n1.val + d.val) := by
 unfold math.bit_math.checked_mul_div_round_up_if at h
 split at h
 · simp at h
 ·
  rename_i hd0
  have hd_pos : 0 < d.val := by
   have hne : d.val ≠ 0 := by
    intro hz
    apply hd0
    exact UScalar.eq_of_val_eq hz
   omega
  obtain ⟨o, ho, h⟩ := bOk h; simp only [lift, ok.injEq] at ho; subst ho; obtain ⟨r, hr, h⟩ := bOk h; obtain ⟨cf, hcf, h⟩ := bOk h
  cases hmul : U128.checked_mul n0 n1 with
  | none =>
   simp [hmul, core.option.Option.ok_or] at hr
   subst hr
   simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
   subst hcf
   exact False.elim (frNe h)
  | some prod =>
   have hprod : prod.val = n0.val * n1.val := by
    have h1 := U128.checked_mul_bv_spec n0 n1; rw [hmul] at h1
    exact h1.2.1
   simp [hmul, core.option.Option.ok_or] at hr
   subst hr
   simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
   subst hcf; obtain ⟨q, hdiv, h⟩ := bOk h; have hq : q.val = prod.val / d.val := (uDiv hdiv).2
   cases round_up with
   | false =>
    simp only [bf, ↓reduceIte, ok.injEq,
     Ok.injEq] at h
    subst h
    refine ⟨hd_pos, fun _ => by rw [hq, hprod], fun h' => by cases h'⟩
   | true =>
    simp only [↓reduceIte] at h; obtain ⟨rem, hrem, h⟩ := bOk h; have hrem_val : rem.val = prod.val % d.val := (uRem hrem).2
    split at h
    ·
     rename_i hrem_pos
     obtain ⟨q1, hadd, h⟩ := bOk h; have hq1 : q1.val = q.val + 1 := uAdd hadd; simp only [ok.injEq, Ok.injEq] at h; subst h
     have hrem_gt : 0 < prod.val % d.val := by
      have : 0 < rem.val := hrem_pos
      omega
     have hdm := Nat.div_add_mod prod.val d.val; have hlt := Nat.mod_lt prod.val hd_pos
     refine ⟨hd_pos, (fun h' => by cases h'), fun _ => ?_⟩
     rw [hq1, hq, ← hprod]
     constructor <;> nlinarith
    ·
     rename_i hrem_zero
     simp only [ok.injEq, Ok.injEq] at h; subst h
     have hrem_eq : prod.val % d.val = 0 := by
      have : ¬ (0 < rem.val) := hrem_zero
      omega
     have hdm := Nat.div_add_mod prod.val d.val
     refine ⟨hd_pos, (fun h' => by cases h'), fun _ => ?_⟩
     rw [hq, ← hprod]
     constructor <;> nlinarith
theorem cmdS (n0 n1 d res : Std.U128)
  (h : math.bit_math.checked_mul_div n0 n1 d = ok (Ok res)) :
  0 < d.val ∧ res.val = (n0.val * n1.val) / d.val := by
 unfold math.bit_math.checked_mul_div at h
 obtain ⟨hd, hf, _⟩ := checked_mul_div_round_up_if_spec n0 n1 d false res h
 exact ⟨hd, hf rfl⟩
theorem cmdRU (n0 n1 d res : Std.U128)
  (h : math.bit_math.checked_mul_div_round_up n0 n1 d = ok (Ok res)) :
  0 < d.val ∧ n0.val * n1.val ≤ res.val * d.val ∧
  res.val * d.val < n0.val * n1.val + d.val := by
 unfold math.bit_math.checked_mul_div_round_up at h
 obtain ⟨hd, _, ht⟩ := checked_mul_div_round_up_if_spec n0 n1 d true res h
 exact ⟨hd, ht rfl⟩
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
 unfold math.token_math.try_get_amount_delta_b at h
 obtain ⟨⟨lo, hi⟩, hord, h⟩ := bOk h; obtain ⟨hlo, hhi⟩ := increasing_price_order_spec p0 p1 lo hi hord; obtain ⟨n1, hsub, h⟩ := bOk h; obtain ⟨_, hn1⟩ := uSub hsub; have hn1' : n1.val = max p0.val p1.val - min p0.val p1.val := by rw [hn1, hlo, hhi]
 split at h
 ·
  rename_i hL0
  simp only [ok.injEq, Ok.injEq,
   math.token_math.AmountDeltaU64.Valid.injEq] at h
  subst h; have hLv : L.val = 0 := by rw [hL0]; rfl
  simp [hLv]
 ·
  split at h
  ·
   rename_i hn10
   simp only [ok.injEq, Ok.injEq,
    math.token_math.AmountDeltaU64.Valid.injEq] at h
   subst h; have hn1v : n1.val = 0 := by rw [hn10]; rfl
   have hdp : max p0.val p1.val - min p0.val p1.val = 0 := by omega
   simp [hdp]
  ·
   obtain ⟨o, ho, h⟩ := bOk h; simp only [lift, ok.injEq] at ho; subst ho
   cases hmul : U128.checked_mul L n1 with
   | none => simp [hmul] at h
   | some p =>
    have hp : p.val = L.val * n1.val := by
     have h1 := U128.checked_mul_bv_spec L n1; rw [hmul] at h1
     exact h1.2.1
    simp only [hmul] at h; obtain ⟨shr, hshr, h⟩ := bOk h
    have hshr_val : shr.val = p.val / 2 ^ 64 := by
     change UScalar.shiftRight_UScalar p math.bit_math.Q64_RESOLUTION = ok shr at hshr
     simp only [UScalar.shiftRight_UScalar, UScalar.shiftRight,
      math.bit_math.Q64_RESOLUTION] at hshr
     have hshr' : ⟨p.bv >>> (64 : Nat)⟩ = shr := by
      simpa using hshr
     subst hshr'; simp only [UScalar.val, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hshr_lt : shr.val < 2 ^ 64 := by
     have hp_lt : p.val < 2 ^ 128 := p.bv.isLt
     omega
    obtain ⟨res0, hres0, h⟩ := bOk h; simp only [lift, ok.injEq] at hres0; subst hres0
    have hcast_val : (UScalar.cast .U64 shr).val = shr.val :=
     uscalar_cast_val_of_lt shr hshr_lt
    have hmod_val : (p &&& math.bit_math.Q64_MASK).val = p.val % 2 ^ 64 := by
     simp only [HAnd.hAnd, AndOp.and, UScalar.and, math.bit_math.Q64_MASK, UScalar.val]; have hmask : (18446744073709551615#u128).bv = BitVec.ofNat 128 (2 ^ 64 - 1) := by decide
     rw [hmask]
     change (p.bv &&& BitVec.ofNat 128 (2 ^ 64 - 1)).toNat = p.bv.toNat % 2 ^ 64
     rw [BitVec.toNat_and, BitVec.toNat_ofNat]
     simpa using Nat.and_two_pow_sub_one_eq_mod p.bv.toNat 64
    obtain ⟨should_round, hsr, h⟩ := bOk h
    cases round_up with
    | false =>
     simp only [bf, ↓reduceIte, ok.injEq] at hsr; subst hsr
     simp only [bf, ↓reduceIte, ok.injEq,
      Ok.injEq, math.token_math.AmountDeltaU64.Valid.injEq] at h
     subst h
     refine ⟨fun _ => ?_, (fun h' => by cases h')⟩
     rw [hcast_val, hshr_val, hp, hn1']; have hdm := Nat.div_add_mod (L.val * (max p0.val p1.val - min p0.val p1.val)) (2 ^ 64); have hlt := Nat.mod_lt (L.val * (max p0.val p1.val - min p0.val p1.val)) (by positivity : 0 < 2 ^ 64)
     constructor <;> omega
    | true =>
     simp only [↓reduceIte] at hsr; obtain ⟨i1, hi1, hsr⟩ := bOk hsr; simp only [lift, ok.injEq] at hi1; subst hi1; simp only [ok.injEq] at hsr; subst hsr
     split at h
     ·
      rename_i hmask_pos
      split at h
      · simp at h
      ·
       obtain ⟨r1, hadd, h⟩ := bOk h; have hr1 : r1.val = (UScalar.cast .U64 shr).val + 1 := uAdd hadd
       simp only [ok.injEq, Ok.injEq,
        math.token_math.AmountDeltaU64.Valid.injEq] at h
       subst h
       have hrem_pos : 0 < p.val % 2 ^ 64 := by
        have hgt : 0 < (p &&& math.bit_math.Q64_MASK).val := of_decide_eq_true hmask_pos
        omega
       refine ⟨(fun h' => by cases h'), fun _ => ?_⟩
       rw [hr1, hcast_val, hshr_val, ← hn1', ← hp]; have hdm := Nat.div_add_mod p.val (2 ^ 64); have hlt := Nat.mod_lt p.val (by positivity : 0 < 2 ^ 64)
       constructor <;> omega
     ·
      rename_i hmask_zero
      simp only [ok.injEq,
       Ok.injEq, math.token_math.AmountDeltaU64.Valid.injEq] at h
      subst h
      have hrem_zero : p.val % 2 ^ 64 = 0 := by
       have hle : ¬ (0 < (p &&& math.bit_math.Q64_MASK).val) := by
        simpa [decide_eq_true_eq] using hmask_zero
       omega
      refine ⟨(fun h' => by cases h'), fun _ => ?_⟩
      rw [hcast_val, hshr_val, ← hn1', ← hp]; have hdm := Nat.div_add_mod p.val (2 ^ 64)
      constructor <;> omega
theorem gDB
  (p0 p1 L : Std.U128) (round_up : Bool) (v : Std.U64)
  (h : math.token_math.get_amount_delta_b p0 p1 L round_up =
   ok (Ok v)) :
  let dp := max p0.val p1.val - min p0.val p1.val
  (round_up = false → v.val * 2 ^ 64 ≤ L.val * dp ∧ L.val * dp < (v.val + 1) * 2 ^ 64) ∧
  (round_up = true → L.val * dp ≤ v.val * 2 ^ 64 ∧ v.val * 2 ^ 64 < L.val * dp + 2 ^ 64) := by
 unfold math.token_math.get_amount_delta_b at h
 obtain ⟨r, hr, h⟩ := bOk h
 cases r with
 | Err e => simp at h
 | Ok adu =>
  cases adu with
  | ExceedsMax e => simp at h
  | Valid w =>
   simp only [ok.injEq, Ok.injEq] at h; subst h
   exact tgDB p0 p1 L round_up w hr
theorem get_next_sqrt_price_from_b_input_spec
  (p L : Std.U128) (amount : Std.U64) (p_next : Std.U128)
  (h : math.token_math.get_next_sqrt_price_from_b_round_down p L amount true =
   ok (Ok p_next)) :
  p.val ≤ p_next.val ∧ L.val * (p_next.val - p.val) ≤ amount.val * 2 ^ 64 := by
 unfold math.token_math.get_next_sqrt_price_from_b_round_down at h
 obtain ⟨i, hi, h⟩ := bOk h; simp only [lift, ok.injEq] at hi; subst hi; obtain ⟨ax64, hshl, h⟩ := bOk h
 have hax64 : ax64.val = amount.val * 2 ^ 64 := by
  change UScalar.shiftLeft_UScalar (UScalar.cast .U128 amount) math.bit_math.Q64_RESOLUTION = ok ax64 at hshl
  simp only [UScalar.shiftLeft_UScalar, UScalar.shiftLeft, math.bit_math.Q64_RESOLUTION] at hshl
  split at hshl
  ·
   rename_i hlt
   simp only [ok.injEq] at hshl; subst hshl; have ham_lt : amount.val < 2 ^ 64 := amount.bv.isLt; have hcast : (UScalar.cast .U128 amount).val = amount.val := c64 amount; have hbv : (UScalar.cast .U128 amount).bv.toNat = amount.val := hcast; simp only [UScalar.val]
   change ((UScalar.cast .U128 amount).bv <<< 64).toNat = amount.bv.toNat * 2 ^ 64
   rw [BitVec.toNat_shiftLeft, hbv, Nat.shiftLeft_eq]
   change (amount.val * 2 ^ 64) % 2 ^ 128 = amount.val * 2 ^ 64
   exact Nat.mod_eq_of_lt (by omega)
  · simp at hshl
 obtain ⟨r, hr, h⟩ := bOk h; obtain ⟨cf, hcf, h⟩ := bOk h
 cases cf with
 | Break res => exact False.elim (frNe h)
 | Continue val =>
  have hr_ok := tbOk hcf; rw [hr_ok] at hr; obtain ⟨hL_pos, hval_eq, _⟩ := div_round_up_if_spec ax64 L false val hr
  have hval : val.val = (amount.val * 2 ^ 64) / L.val := by
   rw [hval_eq rfl, hax64]
  simp only [↓reduceIte] at h; obtain ⟨o, ho, h⟩ := bOk h; simp only [lift, ok.injEq] at ho; subst ho
  cases hadd : U128.checked_add p val with
  | none => simp [hadd, core.option.Option.ok_or] at h
  | some pn =>
   simp only [hadd, core.option.Option.ok_or, ok.injEq, Ok.injEq] at h; subst h
   have hpn : pn.val = p.val + val.val := by
    have h1 := U128.checked_add_bv_spec p val; rw [hadd] at h1
    exact h1.2.1
   refine ⟨by omega, ?_⟩
   have hsub : pn.val - p.val = val.val := by omega
   rw [hsub, hval]
   exact Nat.mul_div_le (amount.val * 2 ^ 64) L.val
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
def uW (u : U256) (i : Nat) : Nat :=
 (u.items.val.getD i 0#u64).val
def uN (u : U256) : Nat :=
 uW u 0 + uW u 1 * 2 ^ 64 + uW u 2 * 2 ^ 128 + uW u 3 * 2 ^ 192
private theorem uWLt (u : U256) (i : Nat) :
  uW u i < 2 ^ 64 := by
 exact (u.items.val.getD i 0#u64).bv.isLt
private theorem uNLt (u : U256) : uN u < 2 ^ 256 := by
 unfold uN
 have h0 := uWLt u 0; have h1 := uWLt u 1; have h2 := uWLt u 2; have h3 := uWLt u 3
 omega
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
private theorem gW (u : U256) (i : Std.Usize) (w : Std.U64)
  (h : math.u256_math.U256Muldiv.get_word u i = ok w) :
  i.val < 4 ∧ w.val = uW u i.val :=
 aIdx u i w h
private theorem get_word_u128_ok (u : U256) (i : Std.Usize) (w : Std.U128)
  (h : math.u256_math.U256Muldiv.get_word_u128 u i = ok w) :
  i.val < 4 ∧ w.val = uW u i.val := by
 unfold math.u256_math.U256Muldiv.get_word_u128 at h
 obtain ⟨w64, hw64, h⟩ := bOk h; simp only [ok.injEq] at h; subst h; obtain ⟨hi, hv⟩ := aIdx u i w64 hw64
 exact ⟨hi, by rw [c64, hv]⟩
private theorem uWOk (u u' : U256) (i : Std.Usize) (w : Std.U64)
  (h : math.u256_math.U256Muldiv.update_word u i w = ok u') :
  i.val < 4 ∧
  (∀ j : Nat, j < 4 → uW u' j = if j = i.val then w.val else uW u j) := by
 unfold math.u256_math.U256Muldiv.update_word at h
 obtain ⟨a, ha, h⟩ := bOk h; simp only [ok.injEq] at h; subst h
 exact aUpd u i w a ha
private theorem lo_u128_ok (x y : Std.U128)
  (h : U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 x = ok y) :
  y.val = x.val % 2 ^ 64 := by
 unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 math.u256_math.U64_MAX at h
 simp only [bind_ok, ok.injEq] at h; subst h; simp only [HAnd.hAnd, AndOp.and, UScalar.and, UScalar.val]; have hmask : (UScalar.cast .U128 core.num.U64.MAX).bv = BitVec.ofNat 128 (2 ^ 64 - 1) := by decide
 rw [hmask]
 change (x.bv &&& BitVec.ofNat 128 (2 ^ 64 - 1)).toNat = x.bv.toNat % 2 ^ 64
 rw [BitVec.toNat_and, BitVec.toNat_ofNat]
 simpa using Nat.and_two_pow_sub_one_eq_mod x.bv.toNat 64
private theorem lo_ok (x : Std.U128) (y : Std.U64)
  (h : U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo x = ok y) :
  y.val = x.val % 2 ^ 64 := by
 unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo math.u256_math.U64_MAX at h
 simp only [lift, bind_ok, ok.injEq] at h; subst h
 have hlt : (x &&& UScalar.cast .U128 core.num.U64.MAX).val < 2 ^ 64 := by
  have h1 : (x &&& UScalar.cast .U128 core.num.U64.MAX).val = x.val % 2 ^ 64 :=
   lo_u128_ok x _ (by unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 math.u256_math.U64_MAX; simp)
  omega
 rw [uscalar_cast_val_of_lt _ hlt]
 exact lo_u128_ok x _ (by unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 math.u256_math.U64_MAX; simp)
private theorem hi_u128_ok (x y : Std.U128)
  (h : U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 x = ok y) :
  y.val = x.val / 2 ^ 64 := by
 unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 at h
 change UScalar.shiftRight_UScalar x math.u256_math.U64_RESOLUTION = ok y at h
 simp only [UScalar.shiftRight_UScalar, UScalar.shiftRight,
  math.u256_math.U64_RESOLUTION] at h
 have hy : ⟨x.bv >>> (64 : Nat)⟩ = y := by simpa using h
 subst hy; simp only [UScalar.val, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
private theorem hi_ok (x : Std.U128) (y : Std.U64)
  (h : U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi x = ok y) :
  y.val = x.val / 2 ^ 64 := by
 unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi at h
 obtain ⟨i, hi, h⟩ := bOk h; simp only [ok.injEq] at h; subst h; have hiv : i.val = x.val / 2 ^ 64 := hi_u128_ok x i hi
 have hlt : i.val < 2 ^ 64 := by
  have hx : x.val < 2 ^ 128 := x.bv.isLt
  omega
 rw [uscalar_cast_val_of_lt (ty1 := .U64) i hlt, hiv]
private theorem hi_lo_ok (hi lo : Std.U64) (y : Std.U128)
  (h : math.u256_math.hi_lo hi lo = ok y) :
  y.val = hi.val * 2 ^ 64 + lo.val := by
 unfold math.u256_math.hi_lo at h
 obtain ⟨i, hi0, h⟩ := bOk h; simp only [lift, ok.injEq] at hi0; subst hi0; obtain ⟨i1, hshl, h⟩ := bOk h; obtain ⟨i2, hi2, h⟩ := bOk h; simp only [lift, ok.injEq] at hi2; subst hi2; simp only [ok.injEq] at h; subst h
 have hi1 : i1.val = hi.val * 2 ^ 64 := by
  change UScalar.shiftLeft_UScalar (UScalar.cast .U128 hi) math.u256_math.U64_RESOLUTION = ok i1 at hshl
  simp only [UScalar.shiftLeft_UScalar, UScalar.shiftLeft, math.u256_math.U64_RESOLUTION] at hshl
  split at hshl
  ·
   simp only [ok.injEq] at hshl; subst hshl; have hlt : hi.val < 2 ^ 64 := hi.bv.isLt; have hc : (UScalar.cast .U128 hi).bv.toNat = hi.val := c64 hi; simp only [UScalar.val]
   change ((UScalar.cast .U128 hi).bv <<< 64).toNat = hi.bv.toNat * 2 ^ 64
   rw [BitVec.toNat_shiftLeft, hc, Nat.shiftLeft_eq]
   change (hi.val * 2 ^ 64) % 2 ^ 128 = hi.val * 2 ^ 64
   exact Nat.mod_eq_of_lt (by omega)
  · simp at hshl
 have hi2_val : (UScalar.cast .U128 lo).val = lo.val := c64 lo; have hlo_lt : lo.val < 2 ^ 64 := lo.bv.isLt
 have hbv_or : (i1 ||| UScalar.cast .U128 lo).val = i1.val + (UScalar.cast .U128 lo).val := by
  change (i1.bv ||| (UScalar.cast .U128 lo).bv).toNat = i1.bv.toNat + (UScalar.cast .U128 lo).bv.toNat
  rw [BitVec.toNat_or]; have ha : i1.bv.toNat = hi.val * 2 ^ 64 := hi1; have hb : (UScalar.cast .U128 lo).bv.toNat = lo.val := hi2_val; rw [ha, hb]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or, Nat.mul_comm hi.val (2 ^ 64), Nat.testBit_two_pow_mul_add _ hlo_lt]
  by_cases hk : k < 64
  ·
   have h0 : (2 ^ 64 * hi.val).testBit k = false := by
    rw [Nat.testBit_two_pow_mul]
    simp [show ¬ (64 ≤ k) by omega]
   rw [h0, ite_eq_left_iff.mpr (fun h => absurd hk h)]
   simp
  ·
   have hlo_bit : lo.val.testBit k = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hlo_lt (Nat.pow_le_pow_right (by omega) (by omega)))
   have hge : 64 ≤ k := by omega
   rw [Nat.testBit_two_pow_mul, ite_eq_right_iff.mpr (fun h => absurd h hk), hlo_bit]
   simp [hge]
 rw [hbv_or, hi1, hi2_val]
private theorem u256_new_ok (h_hi h_lo : Std.U128) (u : U256)
  (h : math.u256_math.U256Muldiv.new h_hi h_lo = ok u) :
  uN u = h_hi.val * 2 ^ 128 + h_lo.val ∧
  uW u 0 = h_lo.val % 2 ^ 64 ∧ uW u 1 = h_lo.val / 2 ^ 64 ∧
  uW u 2 = h_hi.val % 2 ^ 64 ∧ uW u 3 = h_hi.val / 2 ^ 64 := by
 unfold math.u256_math.U256Muldiv.new at h
 obtain ⟨i0, hi0, h⟩ := bOk h; obtain ⟨i1, hi1, h⟩ := bOk h; obtain ⟨i2, hi2, h⟩ := bOk h; obtain ⟨i3, hi3, h⟩ := bOk h; simp only [ok.injEq] at h; subst h; have h0 := lo_ok h_lo i0 hi0; have h1 := hi_ok h_lo i1 hi1; have h2 := lo_ok h_hi i2 hi2; have h3 := hi_ok h_hi i3 hi3
 have hval : (Array.make 4#usize [i0, i1, i2, i3]).val = [i0, i1, i2, i3] := by
  simp only [Array.make, Array.from_val]
 have hw0 : uW { items := Array.make 4#usize [i0, i1, i2, i3] } 0 = i0.val := by
  simp only [uW, hval, List.getD, List.getElem?_cons_zero, Option.getD_some]
 have hw1 : uW { items := Array.make 4#usize [i0, i1, i2, i3] } 1 = i1.val := by
  simp only [uW, hval, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
 have hw2 : uW { items := Array.make 4#usize [i0, i1, i2, i3] } 2 = i2.val := by
  simp only [uW, hval, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
 have hw3 : uW { items := Array.make 4#usize [i0, i1, i2, i3] } 3 = i3.val := by
  simp only [uW, hval, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
 refine ⟨?_, by rw [hw0, h0], by rw [hw1, h1], by rw [hw2, h2], by rw [hw3, h3]⟩
 unfold uN
 rw [hw0, hw1, hw2, hw3, h0, h1, h2, h3]; have hd1 := Nat.div_add_mod h_lo.val (2 ^ 64); have hd2 := Nat.div_add_mod h_hi.val (2 ^ 64)
 calc h_lo.val % 2 ^ 64 + h_lo.val / 2 ^ 64 * 2 ^ 64 +
    h_hi.val % 2 ^ 64 * 2 ^ 128 + h_hi.val / 2 ^ 64 * 2 ^ 192
   = (2 ^ 64 * (h_lo.val / 2 ^ 64) + h_lo.val % 2 ^ 64) +
    (2 ^ 64 * (h_hi.val / 2 ^ 64) + h_hi.val % 2 ^ 64) * 2 ^ 128 := by ring
  _ = h_lo.val + h_hi.val * 2 ^ 128 := by rw [hd1, hd2]
  _ = h_hi.val * 2 ^ 128 + h_lo.val := by ring
private theorem mul_u256_ok (v n : Std.U128) (u : U256)
  (h : math.u256_math.mul_u256 v n = ok u) :
  uN u = v.val * n.val := by
 unfold math.u256_math.mul_u256 at h
 obtain ⟨v_lo, hv_lo, h⟩ := bOk h; obtain ⟨n_lo, hn_lo, h⟩ := bOk h; obtain ⟨c0, hc0, h⟩ := bOk h; obtain ⟨n_hi, hn_hi, h⟩ := bOk h; obtain ⟨a1, ha1, h⟩ := bOk h; obtain ⟨v_hi, hv_hi, h⟩ := bOk h; obtain ⟨b0, hb0, h⟩ := bOk h
 obtain ⟨c0_hi, hc0_hi, h⟩ := bOk h; obtain ⟨a1_lo, ha1_lo, h⟩ := bOk h; obtain ⟨i6, hi6, h⟩ := bOk h; obtain ⟨b0_lo, hb0_lo, h⟩ := bOk h; obtain ⟨c1, hc1, h⟩ := bOk h; obtain ⟨c1_lo, hc1_lo, h⟩ := bOk h; obtain ⟨c0_lo, hc0_lo, h⟩ := bOk h
 obtain ⟨c01, hc01, h⟩ := bOk h; obtain ⟨i10, hi10, h⟩ := bOk h; obtain ⟨c1_hi, hc1_hi, h⟩ := bOk h; obtain ⟨i12, hi12, h⟩ := bOk h; obtain ⟨a1_hi, ha1_hi, h⟩ := bOk h; obtain ⟨i14, hi14, h⟩ := bOk h; obtain ⟨b0_hi, hb0_hi, h⟩ := bOk h; obtain ⟨c11, hc11, h⟩ := bOk h
 have hnew := (u256_new_ok c11 c01 u h).1; have h_vlo := lo_u128_ok v v_lo hv_lo; have h_nlo := lo_u128_ok n n_lo hn_lo; have h_c0 := uMul hc0; have h_nhi := hi_u128_ok n n_hi hn_hi; have h_a1 := uMul ha1; have h_vhi := hi_u128_ok v v_hi hv_hi; have h_b0 := uMul hb0
 have h_c0hi := hi_u128_ok c0 c0_hi hc0_hi; have h_a1lo := lo_u128_ok a1 a1_lo ha1_lo; have h_i6 := uAdd hi6; have h_b0lo := lo_u128_ok b0 b0_lo hb0_lo; have h_c1 := uAdd hc1; have h_c1lo := lo_ok c1 c1_lo hc1_lo; have h_c0lo := lo_ok c0 c0_lo hc0_lo; have h_c01 := hi_lo_ok c1_lo c0_lo c01 hc01
 have h_i10 := uMul hi10; have h_c1hi := hi_u128_ok c1 c1_hi hc1_hi; have h_i12 := uAdd hi12; have h_a1hi := hi_u128_ok a1 a1_hi ha1_hi; have h_i14 := uAdd hi14; have h_b0hi := hi_u128_ok b0 b0_hi hb0_hi; have h_c11 := uAdd hc11
 have hv_split : v.val = v_hi.val * 2 ^ 64 + v_lo.val := by
  rw [h_vhi, h_vlo]; have := Nat.div_add_mod v.val (2 ^ 64); omega
 have hn_split : n.val = n_hi.val * 2 ^ 64 + n_lo.val := by
  rw [h_nhi, h_nlo]; have := Nat.div_add_mod n.val (2 ^ 64); omega
 have hc0_split : c0.val = c0_hi.val * 2 ^ 64 + c0_lo.val := by
  rw [h_c0hi, h_c0lo]; have := Nat.div_add_mod c0.val (2 ^ 64); omega
 have ha1_split : a1.val = a1_hi.val * 2 ^ 64 + a1_lo.val := by
  rw [h_a1hi, h_a1lo]; have := Nat.div_add_mod a1.val (2 ^ 64); omega
 have hb0_split : b0.val = b0_hi.val * 2 ^ 64 + b0_lo.val := by
  rw [h_b0hi, h_b0lo]; have := Nat.div_add_mod b0.val (2 ^ 64); omega
 have hc1_split : c1.val = c1_hi.val * 2 ^ 64 + c1_lo.val := by
  rw [h_c1hi, h_c1lo]; have := Nat.div_add_mod c1.val (2 ^ 64); omega
 have hmul_eq :
   c11.val * 2 ^ 128 + c01.val = (v_hi.val * 2 ^ 64 + v_lo.val) * (n_hi.val * 2 ^ 64 + n_lo.val) := by
  have h1 : c0_hi.val * 2 ^ 64 + c0_lo.val = v_lo.val * n_lo.val := by rw [← hc0_split, h_c0]
  have h2 : a1_hi.val * 2 ^ 64 + a1_lo.val = v_lo.val * n_hi.val := by rw [← ha1_split, h_a1]
  have h3 : b0_hi.val * 2 ^ 64 + b0_lo.val = v_hi.val * n_lo.val := by rw [← hb0_split, h_b0]
  have h4 : c1_hi.val * 2 ^ 64 + c1_lo.val = c0_hi.val + a1_lo.val + b0_lo.val := by
   rw [← hc1_split, h_c1, h_i6]
  rw [h_c11, h_i14, h_i12, h_i10, h_c01]
  calc (v_hi.val * n_hi.val + c1_hi.val + a1_hi.val + b0_hi.val) * 2 ^ 128 +
     (c1_lo.val * 2 ^ 64 + c0_lo.val)
    = v_hi.val * n_hi.val * 2 ^ 128 +
     (c1_hi.val * 2 ^ 64 + c1_lo.val) * 2 ^ 64 +
     (a1_hi.val + b0_hi.val) * 2 ^ 128 + c0_lo.val := by ring
   _ = v_hi.val * n_hi.val * 2 ^ 128 +
     (c0_hi.val + a1_lo.val + b0_lo.val) * 2 ^ 64 +
     (a1_hi.val + b0_hi.val) * 2 ^ 128 + c0_lo.val := by rw [h4]
   _ = v_hi.val * n_hi.val * 2 ^ 128 +
     (a1_hi.val * 2 ^ 64 + a1_lo.val) * 2 ^ 64 +
     (b0_hi.val * 2 ^ 64 + b0_lo.val) * 2 ^ 64 +
     (c0_hi.val * 2 ^ 64 + c0_lo.val) := by ring
   _ = v_hi.val * n_hi.val * 2 ^ 128 +
     (v_lo.val * n_hi.val) * 2 ^ 64 +
     (v_hi.val * n_lo.val) * 2 ^ 64 +
     (v_lo.val * n_lo.val) := by rw [h1, h2, h3]
   _ = (v_hi.val * 2 ^ 64 + v_lo.val) * (n_hi.val * 2 ^ 64 + n_lo.val) := by ring
 rw [hnew, hv_split, hn_split, hmul_eq]
private theorem nwC : math.u256_math.NUM_WORDS.val = 4 := by
 simp [math.u256_math.NUM_WORDS]
private theorem u256_copy_ok (u u' : U256)
  (h : math.u256_math.U256Muldiv.copy u = ok u') :
  u' = u := by
 unfold math.u256_math.U256Muldiv.copy at h
 obtain ⟨⟨s, back⟩, hsm, h⟩ := bOk h; obtain ⟨s1, hs1, h⟩ := bOk h; obtain ⟨s2, hs2, h⟩ := bOk h; simp only [ok.injEq] at h; subst h; simp only [lift, ok.injEq] at hsm hs1
 unfold Array.to_slice_mut at hsm
 unfold Array.to_slice at hs1
 simp only [Prod.mk.injEq] at hsm
 rcases hsm with ⟨rfl, rfl⟩
 subst hs1
 unfold core.slice.Slice.copy_from_slice at hs2
 split at hs2
 ·
  simp only [ok.injEq] at hs2; subst hs2
  cases u with
  | mk items =>
   congr 1
   cases items with
   | mk l =>
    simp [Array.from_slice]
 · simp at hs2
private theorem u256_is_zero_ok (u : U256) (b : Bool)
  (h : math.u256_math.U256Muldiv.is_zero u = ok b) :
  b = true ↔ uN u = 0 := by
 unfold math.u256_math.U256Muldiv.is_zero math.u256_math.U256Muldiv.is_zero_loop at h
 have hinv := loop_ok_induction
  (fun iter1 => math.u256_math.U256Muldiv.is_zero_loop.body u iter1)
  (fun iter => (rangeStart iter).val ≤ 4 ∧ (rangeEnd iter).val = 4 ∧
   ∀ j < (rangeStart iter).val, uW u j = 0)
  (fun res => res = true ↔ ∀ j < 4, uW u j = 0)
  (fun iter => (rangeEnd iter).val - (rangeStart iter).val)
  (by
   intro iter r ⟨hs_le, he_eq, hall⟩ hbody
   unfold math.u256_math.U256Muldiv.is_zero_loop.body at hbody
   obtain ⟨⟨o, iter1⟩, hnext, hbody'⟩ := bOk hbody
   rcases range_next_ok iter o iter1 hnext with
    ⟨hlt, rfl, hs1, he1⟩ | ⟨hge, rfl, rfl⟩
   ·
    obtain ⟨w, hw, hbody'⟩ := bOk hbody'; obtain ⟨_, hw_val⟩ := aIdx u (rangeStart iter) w hw
    split at hbody'
    ·
     rename_i hne
     simp only [ok.injEq] at hbody'; subst hbody'
     constructor
     · intro hfalse; cases hfalse
     ·
      intro hall4
      have hz : w.val = 0 := by rw [hw_val]; exact hall4 _ (by omega)
      have : w = 0#u64 := UScalar.eq_of_val_eq hz
      simp [this] at hne
    ·
     rename_i heq
     simp only [ok.injEq] at hbody'; subst hbody'
     have hw0 : uW u (rangeStart iter).val = 0 := by
      have : w.val = 0 := by simpa using heq
      rw [← hw_val, this]
     refine ⟨⟨by omega, by rw [he1, he_eq], fun j hj => ?_⟩, by rw [he1]; omega⟩
     by_cases hje : j = (rangeStart iter).val
     · subst hje; exact hw0
     · exact hall j (by omega)
   ·
    have h' := Result.ok_injective hbody'; subst h'
    exact ⟨fun _ j hj => hall j (by omega), fun _ => rfl⟩)
  (core.ops.range.Range.mk 0#usize math.u256_math.NUM_WORDS) b
  ⟨by simp [rangeStart], by simp [rangeEnd, nwC], fun j hj => by simp [rangeStart] at hj⟩ h
 rw [hinv]
 unfold uN
 constructor
 ·
  intro hall
  rw [hall 0 (by omega), hall 1 (by omega), hall 2 (by omega), hall 3 (by omega)]
  norm_num
 ·
  intro hz j hj
  have h0 : uW u 0 = 0 := by omega
  have h1 : uW u 1 = 0 := by omega
  have h2 : uW u 2 = 0 := by omega
  have h3 : uW u 3 = 0 := by omega
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> assumption
private theorem u256_num_words_ok (u : U256) (n : Std.Usize)
  (h : math.u256_math.U256Muldiv.num_words u = ok n) :
  n.val ≤ 4 ∧
  (∀ j, n.val ≤ j → j < 4 → uW u j = 0) ∧
  (0 < n.val → 0 < uW u (n.val - 1)) := by
 unfold math.u256_math.U256Muldiv.num_words math.u256_math.U256Muldiv.num_words_loop at h
 obtain ⟨s, hs, h⟩ := bOk h; simp only [lift, ok.injEq] at hs; subst hs; obtain ⟨iter0, hiter0, h⟩ := bOk h
 have hlen : (Slice.len (Array.to_slice u.items)).val = 4 := by
  simp [Slice.len, Array.to_slice, u.items.property]
 unfold core.iter.traits.iterator.Iterator.rev.trait_default at hiter0
 have hiter0' := Result.ok_injective hiter0; subst hiter0'
 exact loop_ok_induction
  (fun iter1 => math.u256_math.U256Muldiv.num_words_loop.body u.items iter1)
  (fun iter => (rangeStart iter.iter).val = 0 ∧ (rangeEnd iter.iter).val ≤ 4 ∧
   ∀ j, (rangeEnd iter.iter).val ≤ j → j < 4 → uW u j = 0)
  (fun res => res.val ≤ 4 ∧
   (∀ j, res.val ≤ j → j < 4 → uW u j = 0) ∧
   (0 < res.val → 0 < uW u (res.val - 1)))
  (fun iter => (rangeEnd iter.iter).val)
  (by
   intro iter r ⟨hs0, he_le, hhi⟩ hbody
   unfold math.u256_math.U256Muldiv.num_words_loop.body at hbody
   obtain ⟨⟨o, iter1⟩, hnext, hbody'⟩ := bOk hbody
   rcases rev_range_next_ok iter o iter1 hnext with
    ⟨hlt, ⟨v, rfl, hv1, hs1, he1⟩⟩ | ⟨hge, rfl, rfl⟩
   ·
    obtain ⟨w, hw, hbody'⟩ := bOk hbody'; obtain ⟨_, hw_val⟩ := aIdx u v w hw
    split at hbody'
    ·
     rename_i hne
     obtain ⟨i2, hi2, hbody'⟩ := bOk hbody'; have hi2_val : i2.val = v.val + 1 := uAdd hi2; simp only [ok.injEq] at hbody'; subst hbody'
     have hw_pos : 0 < uW u v.val := by
      by_contra h0
      have hzv : w.val = 0 := by omega
      have : w = 0#u64 := UScalar.eq_of_val_eq hzv
      simp [this] at hne
     refine ⟨by omega, fun j hj1 hj2 => hhi j (by omega) hj2, fun _ => ?_⟩
     have : i2.val - 1 = v.val := by omega
     rw [this]; exact hw_pos
    ·
     rename_i heq
     simp only [ok.injEq] at hbody'; subst hbody'
     have hw0 : uW u v.val = 0 := by
      have : w.val = 0 := by simpa using heq
      rw [← hw_val, this]
     refine ⟨⟨by rw [hs1, hs0], by omega, fun j hj1 hj2 => ?_⟩, by omega⟩
     by_cases hje : j = v.val
     · subst hje; exact hw0
     · exact hhi j (by omega) hj2
   ·
    have h' := Result.ok_injective hbody'; subst h'; have he0 : (rangeEnd iter1.iter).val = 0 := by omega
    refine ⟨by decide, fun j _ hj2 => hhi j (by omega) hj2, fun hpos => by simp at hpos⟩)
  { iter := core.ops.range.Range.mk 0#usize (Slice.len (Array.to_slice u.items)) } n
  ⟨by simp [rangeStart], by simp only [rangeEnd]; omega, fun j hj1 hj2 => by simp only [rangeEnd] at hj1; omega⟩ h
private theorem u256_num_words_bounds (u : U256) (n : Std.Usize)
  (h : math.u256_math.U256Muldiv.num_words u = ok n) :
  uN u < 2 ^ (64 * n.val) ∧
  (0 < n.val → 2 ^ (64 * (n.val - 1)) ≤ uN u) := by
 obtain ⟨hn_le, hhi, hpos⟩ := u256_num_words_ok u n h; have h0 := uWLt u 0; have h1 := uWLt u 1; have h2 := uWLt u 2; have h3 := uWLt u 3
 unfold uN
 have hnv : n.val = 0 ∨ n.val = 1 ∨ n.val = 2 ∨ n.val = 3 ∨ n.val = 4 := by omega
 rcases hnv with h0' | h1' | h2' | h3' | h4'
 ·
  rw [h0', hhi 0 (by omega) (by omega), hhi 1 (by omega) (by omega),
    hhi 2 (by omega) (by omega), hhi 3 (by omega) (by omega)]
  exact ⟨by norm_num, fun h => by omega⟩
 ·
  rw [h1', hhi 1 (by omega) (by omega), hhi 2 (by omega) (by omega), hhi 3 (by omega) (by omega)]
  have hp : 0 < uW u 0 := by have := hpos (by omega); rw [h1'] at this; exact this
  exact ⟨by omega, fun _ => by norm_num; omega⟩
 ·
  rw [h2', hhi 2 (by omega) (by omega), hhi 3 (by omega) (by omega)]
  have hp : 0 < uW u 1 := by have := hpos (by omega); rw [h2'] at this; exact this
  exact ⟨by omega, fun _ => by omega⟩
 ·
  rw [h3', hhi 3 (by omega) (by omega)]
  have hp : 0 < uW u 2 := by have := hpos (by omega); rw [h3'] at this; exact this
  exact ⟨by omega, fun _ => by omega⟩
 ·
  rw [h4']
  have hp : 0 < uW u 3 := by have := hpos (by omega); rw [h4'] at this; exact this
  exact ⟨by omega, fun _ => by omega⟩
private theorem u256_try_into_u128_ok (u : U256) (v : Std.U128)
  (h : math.u256_math.U256Muldiv.try_into_u128 u = ok (Ok v)) :
  uN u = v.val := by
 unfold math.u256_math.U256Muldiv.try_into_u128 at h
 obtain ⟨nw, hnw, h⟩ := bOk h; obtain ⟨hnw_le, hhi, _⟩ := u256_num_words_ok u nw hnw
 split at h
 · simp at h
 ·
  rename_i hle
  have hnw2 : nw.val ≤ 2 := by
   have : ¬ (2 < nw.val) := hle
   omega
  obtain ⟨w1, hw1, h⟩ := bOk h; obtain ⟨_, hw1_val⟩ := aIdx u 1#usize w1 hw1; obtain ⟨i2, hi2, h⟩ := bOk h; simp only [lift, ok.injEq] at hi2; subst hi2; obtain ⟨i3, hi3, h⟩ := bOk h; obtain ⟨w0, hw0, h⟩ := bOk h
  obtain ⟨_, hw0_val⟩ := aIdx u 0#usize w0 hw0; obtain ⟨i5, hi5, h⟩ := bOk h; simp only [lift, ok.injEq] at hi5; subst hi5; obtain ⟨i6, hi6, h⟩ := bOk h; simp only [lift, ok.injEq] at hi6; subst hi6; simp only [ok.injEq, Ok.injEq] at h; subst h
  have hhilo : math.u256_math.hi_lo w1 w0 = ok (i3 ||| UScalar.cast .U128 w0) := by
   unfold math.u256_math.hi_lo
   simp only [lift, bind_ok]; rw [hi3]; simp only [bind_ok]
  have hv := hi_lo_ok w1 w0 _ hhilo; have hw0_val' : w0.val = uW u 0 := hw0_val; have hw1_val' : w1.val = uW u 1 := hw1_val
  unfold uN
  rw [hhi 2 (by omega) (by omega), hhi 3 (by omega) (by omega), ← hw0_val', ← hw1_val', hv]
  ring
private theorem u256_add_ok (a b c : U256)
  (h : math.u256_math.U256Muldiv.add a b = ok c) :
  uN c = (uN a + uN b) % 2 ^ 256 := by
 unfold math.u256_math.U256Muldiv.add math.u256_math.U256Muldiv.add_loop at h
 obtain ⟨res0, hres0, h⟩ := bOk h; obtain ⟨_, h0, h1, h2, h3⟩ := u256_new_ok 0#u128 0#u128 res0 hres0
 let psum : U256 → Nat → Nat := fun u k =>
  match k with
  | 0 => 0
  | 1 => uW u 0
  | 2 => uW u 0 + uW u 1 * 2 ^ 64
  | 3 => uW u 0 + uW u 1 * 2 ^ 64 + uW u 2 * 2 ^ 128
  | _ => uN u
 have hinv := loop_ok_induction
  (fun (iter1, result1, carry1) =>
   math.u256_math.U256Muldiv.add_loop.body a b iter1 result1 carry1)
  (fun (iter, res, carry) =>
   (rangeStart iter).val ≤ 4 ∧ (rangeEnd iter).val = 4 ∧ carry.val ≤ 1 ∧
   psum res (rangeStart iter).val + carry.val * 2 ^ (64 * (rangeStart iter).val) =
    psum a (rangeStart iter).val + psum b (rangeStart iter).val)
  (fun res => uN res = (uN a + uN b) % 2 ^ 256)
  (fun (iter, _, _) => (rangeEnd iter).val - (rangeStart iter).val)
  (by
   rintro ⟨iter, res, carry⟩ r ⟨hs_le, he_eq, hc_le, hsum⟩ hbody
   unfold math.u256_math.U256Muldiv.add_loop.body at hbody
   obtain ⟨⟨o, iter1⟩, hnext, hbody'⟩ := bOk hbody
   rcases range_next_ok iter o iter1 hnext with
    ⟨hlt, rfl, hs1, he1⟩ | ⟨hge, rfl, rfl⟩
   ·
    obtain ⟨x, hx, hbody'⟩ := bOk hbody'; obtain ⟨y, hy, hbody'⟩ := bOk hbody'; obtain ⟨i1, hi1, hbody'⟩ := bOk hbody'; obtain ⟨t, ht, hbody'⟩ := bOk hbody'; obtain ⟨i2, hi2, hbody'⟩ := bOk hbody'; obtain ⟨res1, hres1, hbody'⟩ := bOk hbody'
    obtain ⟨carry1, hcarry1, hbody'⟩ := bOk hbody'; simp only [ok.injEq] at hbody'; subst hbody'; have hx_val := (get_word_u128_ok a (rangeStart iter) x hx).2; have hy_val := (get_word_u128_ok b (rangeStart iter) y hy).2; have hi1_val := uAdd hi1; have ht_val := uAdd ht
    have hi2_val := lo_ok t i2 hi2; have hres1_w := (uWOk res res1 (rangeStart iter) i2 hres1).2; have hc1_val := hi_u128_ok t carry1 hcarry1; have hxw := uWLt a (rangeStart iter).val; have hyw := uWLt b (rangeStart iter).val; have ht_lt : t.val < 2 * 2 ^ 64 := by omega
    have hc1_le : carry1.val ≤ 1 := by omega
    have htdm : t.val = carry1.val * 2 ^ 64 + i2.val := by
     rw [hc1_val, hi2_val]; have := Nat.div_add_mod t.val (2 ^ 64); omega
    refine ⟨⟨by omega, by rw [he1, he_eq], hc1_le, ?_⟩, by dsimp only; rw [he1]; omega⟩
    rw [hs1]
    have hk : (rangeStart iter).val = 0 ∨ (rangeStart iter).val = 1 ∨
      (rangeStart iter).val = 2 ∨ (rangeStart iter).val = 3 := by omega
    rcases hk with hk | hk | hk | hk
    ·
     simp only [hk, psum] at hsum ⊢; rw [hres1_w 0 (by omega), ite_eq_left_iff.mpr (by omega)]; rw [hk] at hx_val hy_val
     omega
    ·
     simp only [hk, psum] at hsum ⊢
     rw [hres1_w 0 (by omega), ite_eq_right_iff.mpr (by omega),
       hres1_w 1 (by omega), ite_eq_left_iff.mpr (by omega)]
     rw [hk] at hx_val hy_val
     omega
    ·
     simp only [hk, psum] at hsum ⊢
     rw [hres1_w 0 (by omega), ite_eq_right_iff.mpr (by omega),
       hres1_w 1 (by omega), ite_eq_right_iff.mpr (by omega),
       hres1_w 2 (by omega), ite_eq_left_iff.mpr (by omega)]
     rw [hk] at hx_val hy_val
     have hstep2 : i2.val + carry1.val * 2 ^ 64 = uW a 2 + uW b 2 + carry.val := by
      omega
     calc uW res 0 + uW res 1 * 2 ^ 64 + i2.val * 2 ^ 128 +
        carry1.val * 2 ^ (64 * (2 + 1))
       = (uW res 0 + uW res 1 * 2 ^ 64) +
        (i2.val + carry1.val * 2 ^ 64) * 2 ^ 128 := by ring
      _ = (uW res 0 + uW res 1 * 2 ^ 64) +
        (uW a 2 + uW b 2 + carry.val) * 2 ^ 128 := by rw [hstep2]
      _ = (uW res 0 + uW res 1 * 2 ^ 64 + carry.val * 2 ^ (64 * 2)) +
        (uW a 2 + uW b 2) * 2 ^ 128 := by ring
      _ = (uW a 0 + uW a 1 * 2 ^ 64 + (uW b 0 + uW b 1 * 2 ^ 64)) +
        (uW a 2 + uW b 2) * 2 ^ 128 := by rw [hsum]
      _ = uW a 0 + uW a 1 * 2 ^ 64 + uW a 2 * 2 ^ 128 +
        (uW b 0 + uW b 1 * 2 ^ 64 + uW b 2 * 2 ^ 128) := by ring
    ·
     simp only [hk, psum] at hsum ⊢
     unfold uN
     rw [hres1_w 0 (by omega), ite_eq_right_iff.mpr (by omega),
       hres1_w 1 (by omega), ite_eq_right_iff.mpr (by omega),
       hres1_w 2 (by omega), ite_eq_right_iff.mpr (by omega),
       hres1_w 3 (by omega), ite_eq_left_iff.mpr (by omega)]
     rw [hk] at hx_val hy_val
     have hstep3 : i2.val + carry1.val * 2 ^ 64 = uW a 3 + uW b 3 + carry.val := by
      omega
     calc uW res 0 + uW res 1 * 2 ^ 64 + uW res 2 * 2 ^ 128 +
        i2.val * 2 ^ 192 + carry1.val * 2 ^ (64 * (3 + 1))
       = (uW res 0 + uW res 1 * 2 ^ 64 + uW res 2 * 2 ^ 128) +
        (i2.val + carry1.val * 2 ^ 64) * 2 ^ 192 := by ring
      _ = (uW res 0 + uW res 1 * 2 ^ 64 + uW res 2 * 2 ^ 128) +
        (uW a 3 + uW b 3 + carry.val) * 2 ^ 192 := by rw [hstep3]
      _ = (uW res 0 + uW res 1 * 2 ^ 64 + uW res 2 * 2 ^ 128 +
        carry.val * 2 ^ (64 * 3)) + (uW a 3 + uW b 3) * 2 ^ 192 := by ring
      _ = (uW a 0 + uW a 1 * 2 ^ 64 + uW a 2 * 2 ^ 128 +
        (uW b 0 + uW b 1 * 2 ^ 64 + uW b 2 * 2 ^ 128)) +
        (uW a 3 + uW b 3) * 2 ^ 192 := by rw [hsum]
      _ = uW a 0 + uW a 1 * 2 ^ 64 + uW a 2 * 2 ^ 128 + uW a 3 * 2 ^ 192 +
        (uW b 0 + uW b 1 * 2 ^ 64 + uW b 2 * 2 ^ 128 + uW b 3 * 2 ^ 192) := by ring
   ·
    have h' := Result.ok_injective hbody'; subst h'; dsimp only; have hs4 : (rangeStart iter1).val = 4 := by omega
    simp only [hs4, psum] at hsum; have hlt := uNLt res; rw [← hsum]; have : carry.val * 2 ^ (64 * 4) = carry.val * 2 ^ 256 := rfl
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt])
  (core.ops.range.Range.mk 0#usize math.u256_math.NUM_WORDS, res0, 0#u128) c
  ⟨by simp [rangeStart], by simp [rangeEnd, nwC], by decide, by simp [rangeStart, psum]⟩ h
 exact hinv
private theorem u256_shift_word_left_ok (u u' : U256)
  (h : math.u256_math.U256Muldiv.shift_word_left u = ok u') :
  uW u' 0 = 0 ∧ uW u' 1 = uW u 0 ∧
  uW u' 2 = uW u 1 ∧ uW u' 3 = uW u 2 := by
 unfold math.u256_math.U256Muldiv.shift_word_left
  math.u256_math.U256Muldiv.shift_word_left_loop at h
 obtain ⟨res0, hres0, h⟩ := bOk h; obtain ⟨_, h0, h1, h2, h3⟩ := u256_new_ok 0#u128 0#u128 res0 hres0; obtain ⟨i, hi, h⟩ := bOk h
 have hi_val : i.val = 3 := by
  have hsub := (uSub hi).2; rw [nwC] at hsub
  change i.val = 4 - 1 at hsub; omega
 obtain ⟨iter0, hiter0, h⟩ := bOk h
 unfold core.iter.traits.iterator.Iterator.rev.trait_default at hiter0
 have hiter0' := Result.ok_injective hiter0; subst hiter0'
 exact loop_ok_induction
  (fun (iter1, res1) => math.u256_math.U256Muldiv.shift_word_left_loop.body u iter1 res1)
  (fun (iter, res) =>
   (rangeStart iter.iter).val = 0 ∧ (rangeEnd iter.iter).val ≤ 3 ∧
   uW res 0 = 0 ∧
   (∀ j, (rangeEnd iter.iter).val ≤ j → j < 3 → uW res (j + 1) = uW u j))
  (fun res => uW res 0 = 0 ∧ uW res 1 = uW u 0 ∧
   uW res 2 = uW u 1 ∧ uW res 3 = uW u 2)
  (fun (iter, _) => (rangeEnd iter.iter).val)
  (by
   rintro ⟨iter, res⟩ r ⟨hs0, he_le, hr0, hhi⟩ hbody
   unfold math.u256_math.U256Muldiv.shift_word_left_loop.body at hbody
   obtain ⟨⟨o, iter1⟩, hnext, hbody'⟩ := bOk hbody
   rcases rev_range_next_ok iter o iter1 hnext with
    ⟨hlt, ⟨v, rfl, hv1, hs1, he1⟩⟩ | ⟨hge, rfl, rfl⟩
   ·
    obtain ⟨w, hw, hbody'⟩ := bOk hbody'; obtain ⟨_, hw_val⟩ := aIdx u v w hw; obtain ⟨i2, hi2, hbody'⟩ := bOk hbody'; have hi2_val : i2.val = v.val + 1 := uAdd hi2; obtain ⟨a, ha, hbody'⟩ := bOk hbody'; have ha_w := (aUpd res i2 w a ha).2; simp only [ok.injEq] at hbody'; subst hbody'
    refine ⟨⟨by rw [hs1, hs0], by omega, ?_, fun j hj1 hj2 => ?_⟩, by dsimp only; omega⟩
    · rw [ha_w 0 (by omega), ite_eq_right_iff.mpr (by omega)]; exact hr0
    ·
     by_cases hje : j = v.val
     · subst hje; rw [ha_w (v.val + 1) (by omega), ite_eq_left_iff.mpr (by omega), hw_val]
     · rw [ha_w (j + 1) (by omega), ite_eq_right_iff.mpr (by omega)]; exact hhi j (by omega) hj2
   ·
    have h' := Result.ok_injective hbody'; subst h'; have he0 : (rangeEnd iter1.iter).val = 0 := by omega
    exact ⟨hr0, hhi 0 (by omega) (by omega), hhi 1 (by omega) (by omega), hhi 2 (by omega) (by omega)⟩)
  ({ iter := core.ops.range.Range.mk 0#usize i }, res0) u'
  ⟨by simp [rangeStart], by simp only [rangeEnd]; omega, by simpa using h0,
   fun j hj1 hj2 => by simp only [rangeEnd] at hj1; omega⟩ h
private theorem u256_checked_shift_word_left_ok (u u' : U256)
  (h : math.u256_math.U256Muldiv.checked_shift_word_left u = ok (some u')) :
  uN u' = uN u * 2 ^ 64 := by
 unfold math.u256_math.U256Muldiv.checked_shift_word_left at h
 obtain ⟨s, hs, h⟩ := bOk h; simp only [lift, ok.injEq] at hs; subst hs; obtain ⟨last, hlast, h⟩ := bOk h
 unfold core.slice.Slice.last at hlast
 simp only [ok.injEq] at hlast; subst hlast; have hlen_u : u.items.val.length = 4 := u.items.property
 have hlen : (Array.to_slice u.items).val.length = 4 := by
  simp [Array.to_slice, hlen_u]
 have hlast_eq : (Array.to_slice u.items).val.getLast? = some (u.items.val[3]'(by omega)) := by
  have hne : (Array.to_slice u.items).val ≠ [] := by
   intro he; simp [he] at hlen
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
  congr 1
  simp [Array.to_slice, hlen_u]
 rw [hlast_eq] at h; dsimp only at h
 split at h
 · simp at h
 ·
  rename_i hle
  obtain ⟨um, hum, h⟩ := bOk h; simp only [ok.injEq, Option.some.injEq] at h; subst h
  have hw3 : uW u 3 = 0 := by
   have h3 : (u.items.val[3]'(by omega)).val = 0 := by
    have : ¬ (0 < (u.items.val[3]'(by omega)).val) := hle
    omega
   simp only [uW, List.getD, List.getElem?_eq_getElem (by omega : 3 < u.items.val.length), Option.getD_some]
   exact h3
  obtain ⟨h0, h1, h2, h3⟩ := u256_shift_word_left_ok u um hum
  unfold uN
  rw [h0, h1, h2, h3, hw3]
  ring
private theorem nat_mul_pow_or_add {a b k : Nat} (hb : b < 2 ^ k) :
  (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
 apply Nat.eq_of_testBit_eq
 intro j
 rw [Nat.testBit_or, Nat.mul_comm a (2 ^ k), Nat.testBit_two_pow_mul_add _ hb]
 by_cases hj : j < k
 ·
  have h0 : (2 ^ k * a).testBit j = false := by
   rw [Nat.testBit_two_pow_mul]; simp [show ¬ (k ≤ j) by omega]
  rw [h0, ite_eq_left_iff.mpr (fun h => absurd hj h)]
  simp
 ·
  have hge : k ≤ j := by omega
  have hb0 : b.testBit j = false :=
   Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hge))
  rw [Nat.testBit_two_pow_mul, ite_eq_right_iff.mpr (fun h => absurd h hj), hb0]
  simp [hge]
private theorem u64_shl_ok (x : Std.U64) (s : Std.U32) (y : Std.U64)
  (h : x <<< s = ok y) :
  s.val < 64 ∧ y.val = (x.val * 2 ^ s.val) % 2 ^ 64 := by
 change UScalar.shiftLeft_UScalar x s = ok y at h
 simp only [UScalar.shiftLeft_UScalar, UScalar.shiftLeft] at h
 split at h
 ·
  rename_i hlt
  simp only [ok.injEq] at h; subst h; have hs : s.val < 64 := hlt
  refine ⟨hs, ?_⟩
  simp only [UScalar.val]
  change (x.bv <<< s.val).toNat = (x.bv.toNat * 2 ^ s.val) % 2 ^ 64
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
 · simp at h
private theorem u64_shr_ok (x : Std.U64) (s : Std.U32) (y : Std.U64)
  (h : x >>> s = ok y) :
  s.val < 64 ∧ y.val = x.val / 2 ^ s.val := by
 change UScalar.shiftRight_UScalar x s = ok y at h
 simp only [UScalar.shiftRight_UScalar, UScalar.shiftRight] at h
 split at h
 ·
  rename_i hlt
  simp only [ok.injEq] at h; subst h; have hs : s.val < 64 := hlt
  refine ⟨hs, ?_⟩
  simp only [UScalar.val]
  change (x.bv >>> s.val).toNat = x.bv.toNat / 2 ^ s.val
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
 · simp at h
private theorem u64_shift_combine_left (hi lo : Std.U64) (s : Nat) (hs0 : 0 < s) (hs : s < 64)
  (a b : Std.U64)
  (ha : a.val = (hi.val * 2 ^ s) % 2 ^ 64)
  (hb : b.val = lo.val / 2 ^ (64 - s)) :
  (a ||| b).val = a.val + b.val := by
 have hb_lt : b.val < 2 ^ s := by
  rw [hb]; have hlo : lo.val < 2 ^ 64 := lo.bv.isLt; have hpow : 2 ^ 64 = 2 ^ (64 - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
  exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hlo)
 have ha_mul : ∃ q, a.val = q * 2 ^ s := by
  refine ⟨hi.val % 2 ^ (64 - s), ?_⟩
  rw [ha]; have hpow : 2 ^ 64 = 2 ^ (64 - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
  rw [hpow, Nat.mul_mod_mul_right]
 obtain ⟨q, hq⟩ := ha_mul
 change (a.bv ||| b.bv).toNat = a.bv.toNat + b.bv.toNat
 rw [BitVec.toNat_or]; have h1 : a.bv.toNat = q * 2 ^ s := hq; have h2 : b.bv.toNat < 2 ^ s := hb_lt; rw [h1]
 exact nat_mul_pow_or_add h2
private theorem u256_shift_left_small_ok (u u' : U256) (s : Std.U32)
  (hs : s.val < 64)
  (h : math.u256_math.U256Muldiv.shift_left u s = ok u') :
  uN u' + (if s.val = 0 then 0 else uW u 3 / 2 ^ (64 - s.val)) * 2 ^ 256 =
   uN u * 2 ^ s.val := by
 unfold math.u256_math.U256Muldiv.shift_left at h
 obtain ⟨i, hi, h⟩ := bOk h; simp only [lift, ok.injEq] at hi; subst hi; obtain ⟨i1, hi1, h⟩ := bOk h
 have hi1_val : i1.val = 256 := by
  have hmul := uMul hi1; have hres : math.u256_math.U64_RESOLUTION.val = 64 := by simp [math.u256_math.U64_RESOLUTION]
  have hcast : (UScalar.cast .U32 math.u256_math.NUM_WORDS).val = 4 := by
   rw [uscalar_cast_val_of_lt _ (by rw [nwC]; decide), nwC]
  rw [hmul, hres, hcast]
 split at h
 · rename_i hge; exfalso; have : i1.val ≤ s.val := hge; omega
 ·
  obtain ⟨res0, hres0, h1⟩ := bOk h; have hres0_eq : res0 = u := u256_copy_ok u res0 hres0; rw [hres0_eq] at h1; obtain ⟨⟨s1, res1⟩, hloop0, h2⟩ := bOk h1
  unfold math.u256_math.U256Muldiv.shift_left_loop0 at hloop0
  rw [loop] at hloop0
  change (math.u256_math.U256Muldiv.shift_left_loop0.body s u >>= _) = ok (s1, res1) at hloop0
  obtain ⟨r0, hr0, hrest0⟩ := bOk hloop0
  unfold math.u256_math.U256Muldiv.shift_left_loop0.body at hr0
  have hnotge : ¬ (s ≥ math.u256_math.U64_RESOLUTION) := by
   have : math.u256_math.U64_RESOLUTION.val = 64 := by simp [math.u256_math.U64_RESOLUTION]
   intro hge; have : math.u256_math.U64_RESOLUTION.val ≤ s.val := hge; omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hnotge)] at hr0; simp only [ok.injEq] at hr0; subst hr0; simp only [ok.injEq, Prod.mk.injEq] at hrest0
  rcases hrest0 with ⟨rfl, rfl⟩
  simp only [uncurry_apply_pair] at h2
  by_cases hs0 : s.val = 0
  ·
   have hs_eq : s = 0#u32 := UScalar.eq_of_val_eq hs0; rw [ite_eq_left_iff.mpr (fun h => absurd hs_eq h)] at h2; simp only [ok.injEq] at h2; subst h2
   simp [hs0]
  ·
   have hs_ne : s ≠ 0#u32 := fun he => hs0 (by rw [he]; rfl); rw [ite_eq_right_iff.mpr (fun h => absurd h hs_ne)] at h2; obtain ⟨i2, hi2, h3⟩ := bOk h2
   unfold core.iter.traits.iterator.Iterator.rev.trait_default at hi2
   have hi2' := Result.ok_injective hi2; subst hi2'; obtain ⟨res2, hloop1, h4⟩ := bOk h3
   unfold math.u256_math.U256Muldiv.shift_left_loop1 at hloop1
   have hres2 := loop_ok_induction
    (fun (iter1, res1) => math.u256_math.U256Muldiv.shift_left_loop1.body s iter1 res1)
    (fun (iter, res) =>
     (rangeStart iter.iter).val = 1 ∧ 1 ≤ (rangeEnd iter.iter).val ∧ (rangeEnd iter.iter).val ≤ 4 ∧
     (∀ j < (rangeEnd iter.iter).val, uW res j = uW u j) ∧
     (∀ j, (rangeEnd iter.iter).val ≤ j → j < 4 →
      uW res j = (uW u j * 2 ^ s.val) % 2 ^ 64 + uW u (j - 1) / 2 ^ (64 - s.val)))
    (fun res =>
     uW res 0 = uW u 0 ∧
     (∀ j, 1 ≤ j → j < 4 →
      uW res j = (uW u j * 2 ^ s.val) % 2 ^ 64 + uW u (j - 1) / 2 ^ (64 - s.val)))
    (fun (iter, _) => (rangeEnd iter.iter).val - 1)
    (by
     rintro ⟨iter, res⟩ r ⟨hs1, he1, he4, hlo, hhi⟩ hbody
     unfold math.u256_math.U256Muldiv.shift_left_loop1.body at hbody
     obtain ⟨⟨o, iter1⟩, hnext, hbody'⟩ := bOk hbody
     rcases rev_range_next_ok iter o iter1 hnext with
      ⟨hlt, ⟨v, rfl, hv1, hs1', he1'⟩⟩ | ⟨hge, rfl, rfl⟩
     ·
      obtain ⟨w1, hw1, hbody'⟩ := bOk hbody'; obtain ⟨_, hw1_val⟩ := aIdx res v w1 hw1; obtain ⟨w2, hw2, hbody'⟩ := bOk hbody'; have hw2_val := (u64_shl_ok w1 s w2 hw2).2; obtain ⟨vprev, hvprev, hbody'⟩ := bOk hbody'; have hvprev_val : vprev.val = v.val - 1 := (uSub hvprev).2
      obtain ⟨w4, hw4, hbody'⟩ := bOk hbody'; obtain ⟨_, hw4_val⟩ := aIdx res vprev w4 hw4; obtain ⟨srem, hsrem, hbody'⟩ := bOk hbody'
      have hsrem_val : srem.val = 64 - s.val := by
       have hsub := (uSub hsrem).2; have : math.u256_math.U64_RESOLUTION.val = 64 := by simp [math.u256_math.U64_RESOLUTION]
       omega
      obtain ⟨w6, hw6, hbody'⟩ := bOk hbody'; have hw6_val := (u64_shr_ok w4 srem w6 hw6).2; obtain ⟨w7, hw7, hbody'⟩ := bOk hbody'; simp only [lift, ok.injEq] at hw7; subst hw7; obtain ⟨a, ha, hbody'⟩ := bOk hbody'; have ha_w := (aUpd res v (w2 ||| w6) a ha).2
      simp only [ok.injEq] at hbody'; subst hbody'
      have hw7_val : (w2 ||| w6).val =
        (uW u v.val * 2 ^ s.val) % 2 ^ 64 + uW u (v.val - 1) / 2 ^ (64 - s.val) := by
       have hcomb := u64_shift_combine_left w1 w4 s.val (by omega) hs w2 w6 hw2_val (by rw [hw6_val, hsrem_val])
       rw [hcomb, hw2_val, hw6_val, hsrem_val, hw1_val, hw4_val, hvprev_val,
         hlo v.val (by omega), hlo (v.val - 1) (by omega)]
      refine ⟨⟨by rw [hs1', hs1], by omega, by omega, fun j hj => ?_, fun j hj1 hj2 => ?_⟩,
       by dsimp only; omega⟩
      ·
       rw [ha_w j (by omega), ite_eq_right_iff.mpr (by omega)]
       exact hlo j (by omega)
      ·
       by_cases hjv : j = v.val
       · subst hjv; rw [ha_w v.val (by omega), ite_eq_left_iff.mpr (by omega), hw7_val]
       ·
        rw [ha_w j (by omega), ite_eq_right_iff.mpr (by omega)]
        exact hhi j (by omega) hj2
     ·
      have h' := Result.ok_injective hbody'; subst h'; have he_eq1 : (rangeEnd iter1.iter).val = 1 := by omega
      exact ⟨hlo 0 (by omega), fun j hj1 hj2 => hhi j (by omega) hj2⟩)
    ({ iter := core.ops.range.Range.mk 1#usize math.u256_math.NUM_WORDS }, u) res2
    ⟨by simp [rangeStart], by simp [rangeEnd, nwC], by simp [rangeEnd, nwC],
     fun j hj => rfl, fun j hj1 hj2 => by simp [rangeEnd, nwC] at hj1; omega⟩ hloop1
   obtain ⟨w0, hw0, h4⟩ := bOk h4; obtain ⟨_, hw0_val⟩ := aIdx res2 0#usize w0 hw0; obtain ⟨w0s, hw0s, h4⟩ := bOk h4; have hw0s_val := (u64_shl_ok w0 s w0s hw0s).2; obtain ⟨a, ha, h4⟩ := bOk h4; have ha_w := (aUpd res2 0#usize w0s a ha).2; simp only [ok.injEq] at h4; subst h4
   have hw0' : uW ⟨a⟩ 0 = (uW u 0 * 2 ^ s.val) % 2 ^ 64 := by
    rw [ha_w 0 (by omega), ite_eq_left_iff.mpr (by simp), hw0s_val, hw0_val]
    exact congrArg (fun x => (x * 2 ^ s.val) % 2 ^ 64) hres2.1
   have hw1' : uW ⟨a⟩ 1 = (uW u 1 * 2 ^ s.val) % 2 ^ 64 + uW u 0 / 2 ^ (64 - s.val) := by
    rw [ha_w 1 (by omega), ite_eq_right_iff.mpr (by simp)]
    exact hres2.2 1 (by omega) (by omega)
   have hw2' : uW ⟨a⟩ 2 = (uW u 2 * 2 ^ s.val) % 2 ^ 64 + uW u 1 / 2 ^ (64 - s.val) := by
    rw [ha_w 2 (by omega), ite_eq_right_iff.mpr (by simp)]
    exact hres2.2 2 (by omega) (by omega)
   have hw3' : uW ⟨a⟩ 3 = (uW u 3 * 2 ^ s.val) % 2 ^ 64 + uW u 2 / 2 ^ (64 - s.val) := by
    rw [ha_w 3 (by omega), ite_eq_right_iff.mpr (by simp)]
    exact hres2.2 3 (by omega) (by omega)
   have hsplit : ∀ x : Nat, (x * 2 ^ s.val) % 2 ^ 64 + (x / 2 ^ (64 - s.val)) * 2 ^ 64 = x * 2 ^ s.val := by
    intro x
    have hpow : 2 ^ 64 = 2 ^ (64 - s.val) * 2 ^ s.val := by rw [← Nat.pow_add]; congr 1; omega
    have hdm := Nat.div_add_mod x (2 ^ (64 - s.val))
    have hmod : (x * 2 ^ s.val) % 2 ^ 64 = (x % 2 ^ (64 - s.val)) * 2 ^ s.val := by
     rw [hpow, Nat.mul_mod_mul_right]
    rw [hmod]
    calc (x % 2 ^ (64 - s.val)) * 2 ^ s.val + (x / 2 ^ (64 - s.val)) * 2 ^ 64
      = (x % 2 ^ (64 - s.val)) * 2 ^ s.val + (x / 2 ^ (64 - s.val)) * (2 ^ (64 - s.val) * 2 ^ s.val) := by rw [hpow]
     _ = (2 ^ (64 - s.val) * (x / 2 ^ (64 - s.val)) + x % 2 ^ (64 - s.val)) * 2 ^ s.val := by ring
     _ = x * 2 ^ s.val := by rw [hdm]
   rw [ite_eq_right_iff.mpr (fun h => absurd h hs0)]
   unfold uN
   rw [hw0', hw1', hw2', hw3']; have s0 := hsplit (uW u 0); have s1 := hsplit (uW u 1); have s2 := hsplit (uW u 2); have s3 := hsplit (uW u 3)
   calc (uW u 0 * 2 ^ s.val) % 2 ^ 64 +
      ((uW u 1 * 2 ^ s.val) % 2 ^ 64 + uW u 0 / 2 ^ (64 - s.val)) * 2 ^ 64 +
      ((uW u 2 * 2 ^ s.val) % 2 ^ 64 + uW u 1 / 2 ^ (64 - s.val)) * 2 ^ 128 +
      ((uW u 3 * 2 ^ s.val) % 2 ^ 64 + uW u 2 / 2 ^ (64 - s.val)) * 2 ^ 192 +
      uW u 3 / 2 ^ (64 - s.val) * 2 ^ 256
     = ((uW u 0 * 2 ^ s.val) % 2 ^ 64 + (uW u 0 / 2 ^ (64 - s.val)) * 2 ^ 64) +
      ((uW u 1 * 2 ^ s.val) % 2 ^ 64 + (uW u 1 / 2 ^ (64 - s.val)) * 2 ^ 64) * 2 ^ 64 +
      ((uW u 2 * 2 ^ s.val) % 2 ^ 64 + (uW u 2 / 2 ^ (64 - s.val)) * 2 ^ 64) * 2 ^ 128 +
      ((uW u 3 * 2 ^ s.val) % 2 ^ 64 + (uW u 3 / 2 ^ (64 - s.val)) * 2 ^ 64) * 2 ^ 192 := by ring
    _ = uW u 0 * 2 ^ s.val + uW u 1 * 2 ^ s.val * 2 ^ 64 +
      uW u 2 * 2 ^ s.val * 2 ^ 128 + uW u 3 * 2 ^ s.val * 2 ^ 192 := by rw [s0, s1, s2, s3]
    _ = (uW u 0 + uW u 1 * 2 ^ 64 + uW u 2 * 2 ^ 128 + uW u 3 * 2 ^ 192) * 2 ^ s.val := by ring
private theorem u256_shift_right_small_ok (u u' : U256) (s : Std.U32)
  (hs : s.val < 64)
  (h : math.u256_math.U256Muldiv.shift_right u s = ok u') :
  uN u' = uN u / 2 ^ s.val := by
 unfold math.u256_math.U256Muldiv.shift_right at h
 obtain ⟨i, hi, h⟩ := bOk h; simp only [lift, ok.injEq] at hi; subst hi; obtain ⟨i1, hi1, h⟩ := bOk h
 have hi1_val : i1.val = 256 := by
  have hmul := uMul hi1; have hres : math.u256_math.U64_RESOLUTION.val = 64 := by simp [math.u256_math.U64_RESOLUTION]
  have hcast : (UScalar.cast .U32 math.u256_math.NUM_WORDS).val = 4 := by
   rw [uscalar_cast_val_of_lt _ (by rw [nwC]; decide), nwC]
  rw [hmul, hres, hcast]
 split at h
 · rename_i hge; exfalso; have : i1.val ≤ s.val := hge; omega
 ·
  obtain ⟨res0, hres0, h1⟩ := bOk h; have hres0_eq : res0 = u := u256_copy_ok u res0 hres0; rw [hres0_eq] at h1; obtain ⟨⟨s1, res1⟩, hloop0, h2⟩ := bOk h1
  unfold math.u256_math.U256Muldiv.shift_right_loop0 at hloop0
  rw [loop] at hloop0
  change (math.u256_math.U256Muldiv.shift_right_loop0.body s u >>= _) = ok (s1, res1) at hloop0
  obtain ⟨r0, hr0, hrest0⟩ := bOk hloop0
  unfold math.u256_math.U256Muldiv.shift_right_loop0.body at hr0
  have hnotge : ¬ (s ≥ math.u256_math.U64_RESOLUTION) := by
   have : math.u256_math.U64_RESOLUTION.val = 64 := by simp [math.u256_math.U64_RESOLUTION]
   intro hge; have : math.u256_math.U64_RESOLUTION.val ≤ s.val := hge; omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hnotge)] at hr0; simp only [ok.injEq] at hr0; subst hr0; simp only [ok.injEq, Prod.mk.injEq] at hrest0
  rcases hrest0 with ⟨rfl, rfl⟩
  simp only [uncurry_apply_pair] at h2
  by_cases hs0 : s.val = 0
  ·
   have hs_eq : s = 0#u32 := UScalar.eq_of_val_eq hs0; rw [ite_eq_left_iff.mpr (fun h => absurd hs_eq h)] at h2; simp only [ok.injEq] at h2; subst h2
   simp [hs0]
  ·
   have hs_ne : s ≠ 0#u32 := fun he => hs0 (by rw [he]; rfl); rw [ite_eq_right_iff.mpr (fun h => absurd h hs_ne)] at h2; obtain ⟨i2, hi2, h3⟩ := bOk h2
   have hi2_val : i2.val = 3 := by
    have hsub := (uSub hi2).2; rw [nwC] at hsub
    change i2.val = 4 - 1 at hsub; omega
   obtain ⟨res2, hloop1, h4⟩ := bOk h3
   unfold math.u256_math.U256Muldiv.shift_right_loop1 at hloop1
   have hres2 := loop_ok_induction
    (fun (iter1, res1) => math.u256_math.U256Muldiv.shift_right_loop1.body s iter1 res1)
    (fun (iter, res) =>
     (rangeStart iter).val ≤ 3 ∧ (rangeEnd iter).val = 3 ∧
     (∀ j, (rangeStart iter).val ≤ j → j < 4 → uW res j = uW u j) ∧
     (∀ j < (rangeStart iter).val,
      uW res j = uW u j / 2 ^ s.val + (uW u (j + 1) * 2 ^ (64 - s.val)) % 2 ^ 64))
    (fun res =>
     uW res 3 = uW u 3 ∧
     (∀ j < 3,
      uW res j = uW u j / 2 ^ s.val + (uW u (j + 1) * 2 ^ (64 - s.val)) % 2 ^ 64))
    (fun (iter, _) => (rangeEnd iter).val - (rangeStart iter).val)
    (by
     rintro ⟨iter, res⟩ r ⟨hs_le, he_eq, hhi, hlo⟩ hbody
     unfold math.u256_math.U256Muldiv.shift_right_loop1.body at hbody
     obtain ⟨⟨o, iter1⟩, hnext, hbody'⟩ := bOk hbody
     rcases range_next_ok iter o iter1 hnext with
      ⟨hlt, rfl, hs1, he1⟩ | ⟨hge, rfl, rfl⟩
     ·
      obtain ⟨w1, hw1, hbody'⟩ := bOk hbody'; obtain ⟨_, hw1_val⟩ := aIdx res (rangeStart iter) w1 hw1; obtain ⟨w2, hw2, hbody'⟩ := bOk hbody'; have hw2_val := (u64_shr_ok w1 s w2 hw2).2; obtain ⟨inext, hinext, hbody'⟩ := bOk hbody'
      have hinext_val : inext.val = (rangeStart iter).val + 1 := uAdd hinext; obtain ⟨w4, hw4, hbody'⟩ := bOk hbody'; obtain ⟨_, hw4_val⟩ := aIdx res inext w4 hw4; obtain ⟨srem, hsrem, hbody'⟩ := bOk hbody'
      have hsrem_val : srem.val = 64 - s.val := by
       have hsub := (uSub hsrem).2; have : math.u256_math.U64_RESOLUTION.val = 64 := by simp [math.u256_math.U64_RESOLUTION]
       omega
      obtain ⟨w6, hw6, hbody'⟩ := bOk hbody'; have hw6_val := (u64_shl_ok w4 srem w6 hw6).2; obtain ⟨w7, hw7, hbody'⟩ := bOk hbody'; simp only [lift, ok.injEq] at hw7; subst hw7; obtain ⟨a, ha, hbody'⟩ := bOk hbody'; have ha_w := (aUpd res (rangeStart iter) (w2 ||| w6) a ha).2
      simp only [ok.injEq] at hbody'; subst hbody'
      have hw7_val : (w2 ||| w6).val =
        uW u (rangeStart iter).val / 2 ^ s.val +
        (uW u ((rangeStart iter).val + 1) * 2 ^ (64 - s.val)) % 2 ^ 64 := by
       have hcomm : (w2 ||| w6).val = (w6 ||| w2).val := by
        change (w2.bv ||| w6.bv).toNat = (w6.bv ||| w2.bv).toNat
        rw [BitVec.or_comm]
       have hcomb := u64_shift_combine_left w4 w1 (64 - s.val) (by omega) (by omega) w6 w2
        (by rw [hw6_val, hsrem_val])
        (by rw [hw2_val]; congr 2; omega)
       rw [hcomm, hcomb, hw6_val, hsrem_val, hw2_val, hw1_val, hw4_val, hinext_val,
         hhi (rangeStart iter).val (by omega) (by omega),
         hhi ((rangeStart iter).val + 1) (by omega) (by omega)]
       ring
      refine ⟨⟨by omega, by rw [he1, he_eq], fun j hj1 hj2 => ?_, fun j hj => ?_⟩,
       by dsimp only; rw [he1]; omega⟩
      ·
       rw [ha_w j (by omega), ite_eq_right_iff.mpr (by omega)]
       exact hhi j (by omega) hj2
      ·
       by_cases hjv : j = (rangeStart iter).val
       · subst hjv; rw [ha_w (rangeStart iter).val (by omega), ite_eq_left_iff.mpr (by omega), hw7_val]
       ·
        rw [ha_w j (by omega), ite_eq_right_iff.mpr (by omega)]
        exact hlo j (by omega)
     ·
      have h' := Result.ok_injective hbody'; subst h'; have hs3 : (rangeStart iter1).val = 3 := by omega
      exact ⟨hhi 3 (by omega) (by omega), fun j hj => hlo j (by omega)⟩)
    (core.ops.range.Range.mk 0#usize i2, u) res2
    ⟨by simp [rangeStart], by simp only [rangeEnd]; omega, fun j _ _ => rfl,
     fun j hj => by simp [rangeStart] at hj⟩ hloop1
   obtain ⟨w3, hw3, h4⟩ := bOk h4; obtain ⟨_, hw3_val⟩ := aIdx res2 3#usize w3 hw3; obtain ⟨w3s, hw3s, h4⟩ := bOk h4; have hw3s_val := (u64_shr_ok w3 s w3s hw3s).2; obtain ⟨a, ha, h4⟩ := bOk h4; have ha_w := (aUpd res2 3#usize w3s a ha).2; simp only [ok.injEq] at h4; subst h4
   have hw0' : uW ⟨a⟩ 0 = uW u 0 / 2 ^ s.val + (uW u 1 * 2 ^ (64 - s.val)) % 2 ^ 64 := by
    rw [ha_w 0 (by omega), ite_eq_right_iff.mpr (by simp)]
    exact hres2.2 0 (by omega)
   have hw1' : uW ⟨a⟩ 1 = uW u 1 / 2 ^ s.val + (uW u 2 * 2 ^ (64 - s.val)) % 2 ^ 64 := by
    rw [ha_w 1 (by omega), ite_eq_right_iff.mpr (by simp)]
    exact hres2.2 1 (by omega)
   have hw2' : uW ⟨a⟩ 2 = uW u 2 / 2 ^ s.val + (uW u 3 * 2 ^ (64 - s.val)) % 2 ^ 64 := by
    rw [ha_w 2 (by omega), ite_eq_right_iff.mpr (by simp)]
    exact hres2.2 2 (by omega)
   have hw3' : uW ⟨a⟩ 3 = uW u 3 / 2 ^ s.val := by
    rw [ha_w 3 (by omega), ite_eq_left_iff.mpr (by simp), hw3s_val, hw3_val]
    exact congrArg (fun x => x / 2 ^ s.val) hres2.1
   have hsplit : ∀ x : Nat, (x / 2 ^ s.val) * 2 ^ s.val + x % 2 ^ s.val = x := fun x => by
    have := Nat.div_add_mod x (2 ^ s.val); linarith
   have hmod_mul : ∀ x : Nat, ((x * 2 ^ (64 - s.val)) % 2 ^ 64) * 2 ^ s.val = (x % 2 ^ s.val) * 2 ^ 64 := by
    intro x
    have hpow : 2 ^ 64 = 2 ^ s.val * 2 ^ (64 - s.val) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, Nat.mul_mod_mul_right]; ring
   have heq : uN ⟨a⟩ * 2 ^ s.val + uW u 0 % 2 ^ s.val = uN u := by
    unfold uN
    rw [hw0', hw1', hw2', hw3']; have m1 := hmod_mul (uW u 1); have m2 := hmod_mul (uW u 2); have m3 := hmod_mul (uW u 3); have s0 := hsplit (uW u 0); have s1 := hsplit (uW u 1); have s2 := hsplit (uW u 2); have s3 := hsplit (uW u 3)
    calc (uW u 0 / 2 ^ s.val + (uW u 1 * 2 ^ (64 - s.val)) % 2 ^ 64 +
       (uW u 1 / 2 ^ s.val + (uW u 2 * 2 ^ (64 - s.val)) % 2 ^ 64) * 2 ^ 64 +
       (uW u 2 / 2 ^ s.val + (uW u 3 * 2 ^ (64 - s.val)) % 2 ^ 64) * 2 ^ 128 +
       uW u 3 / 2 ^ s.val * 2 ^ 192) * 2 ^ s.val + uW u 0 % 2 ^ s.val
      = (uW u 0 / 2 ^ s.val * 2 ^ s.val + uW u 0 % 2 ^ s.val) +
       (uW u 1 / 2 ^ s.val * 2 ^ s.val * 2 ^ 64 + ((uW u 1 * 2 ^ (64 - s.val)) % 2 ^ 64) * 2 ^ s.val) +
       (uW u 2 / 2 ^ s.val * 2 ^ s.val * 2 ^ 128 + ((uW u 2 * 2 ^ (64 - s.val)) % 2 ^ 64) * 2 ^ s.val * 2 ^ 64) +
       (uW u 3 / 2 ^ s.val * 2 ^ s.val * 2 ^ 192 + ((uW u 3 * 2 ^ (64 - s.val)) % 2 ^ 64) * 2 ^ s.val * 2 ^ 128) := by ring
     _ = uW u 0 +
       (uW u 1 / 2 ^ s.val * 2 ^ s.val + uW u 1 % 2 ^ s.val) * 2 ^ 64 +
       (uW u 2 / 2 ^ s.val * 2 ^ s.val + uW u 2 % 2 ^ s.val) * 2 ^ 128 +
       (uW u 3 / 2 ^ s.val * 2 ^ s.val + uW u 3 % 2 ^ s.val) * 2 ^ 192 := by
        rw [s0, m1, m2, m3]; ring
     _ = uW u 0 + uW u 1 * 2 ^ 64 + uW u 2 * 2 ^ 128 + uW u 3 * 2 ^ 192 := by
        rw [s1, s2, s3]
   have hpos : 0 < 2 ^ s.val := by positivity
   have hmod_lt : uW u 0 % 2 ^ s.val < 2 ^ s.val := Nat.mod_lt _ hpos
   rw [← heq, Nat.mul_comm (uN { items := a }) (2 ^ s.val),
     Nat.mul_add_div hpos, Nat.div_eq_of_lt hmod_lt]
   omega
private theorem u64_leading_zeros_spec (x : Std.U64) (hx : 0 < x.val) :
  let s := core.num.U64.leading_zeros x
  s.val < 64 ∧ 2 ^ 63 ≤ x.val * 2 ^ s.val ∧ x.val * 2 ^ s.val < 2 ^ 64 := by
 have hxbv : x.bv ≠ 0#64 := by
  intro h0
  have : x.val = 0 := by simp [UScalar.val, h0]
  omega
 have hlog_lt : Nat.log 2 x.val < 64 := by
  apply (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr
  exact x.bv.isLt
 have hs_val : (core.num.U64.leading_zeros x).val = 64 - Nat.log 2 x.val - 1 := by
  change (BitVec.ofNat 32 (BitVec.leadingZeros x.bv)).toNat = 64 - Nat.log 2 x.val - 1
  rw [BitVec.toNat_ofNat]
  unfold BitVec.leadingZeros
  have hne : ¬ (x.bv = 0) := hxbv; rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
  exact Nat.mod_eq_of_lt (by omega)
 dsimp only; rw [hs_val]; have hlo : 2 ^ Nat.log 2 x.val ≤ x.val := Nat.pow_log_le_self 2 (by omega); have hhi : x.val < 2 ^ (Nat.log 2 x.val + 1) := Nat.lt_pow_succ_log_self (by omega) x.val
 have hpow1 : 2 ^ 63 = 2 ^ Nat.log 2 x.val * 2 ^ (64 - Nat.log 2 x.val - 1) := by
  rw [← Nat.pow_add]; congr 1; omega
 have hpow2 : 2 ^ 64 = 2 ^ (Nat.log 2 x.val + 1) * 2 ^ (64 - Nat.log 2 x.val - 1) := by
  rw [← Nat.pow_add]; congr 1; omega
 refine ⟨by omega, ?_, ?_⟩
 · rw [hpow1]; exact Nat.mul_le_mul_right _ hlo
 · rw [hpow2]; exact Nat.mul_lt_mul_of_pos_right hhi (by positivity)
private theorem u128_wrapping_add_val (x y : Std.U128) :
  (core.num.U128.wrapping_add x y).val = (x.val + y.val) % 2 ^ 128 := by
 simp only [core.num.U128.wrapping_add, UScalar.wrapping_add, UScalar.val, BitVec.toNat_add]; rfl
private theorem u128_wrapping_sub_val (x y : Std.U128) :
  (core.num.U128.wrapping_sub x y).val = (2 ^ 128 - y.val + x.val) % 2 ^ 128 := by
 simp only [core.num.U128.wrapping_sub, UScalar.wrapping_sub, UScalar.val, BitVec.toNat_sub]; rfl
private theorem u128_wrapping_mul_val (x y : Std.U128) :
  (core.num.U128.wrapping_mul x y).val = (x.val * y.val) % 2 ^ 128 := by
 simp only [core.num.U128.wrapping_mul, UScalar.wrapping_mul, UScalar.val, BitVec.toNat_mul]; rfl
private theorem u64_wrapping_sub_val (x y : Std.U64) :
  (core.num.U64.wrapping_sub x y).val = (2 ^ 64 - y.val + x.val) % 2 ^ 64 := by
 simp only [core.num.U64.wrapping_sub, UScalar.wrapping_sub, UScalar.val, BitVec.toNat_sub]; rfl
private theorem div_loop0_ok (divisor dividend q0 q1 : U256)
  (m : Std.Usize) (k1 : Std.U128)
  (hm_le : m.val ≤ 4)
  (hd_pos : 0 < uW divisor 0)
  (hd_hi : ∀ j, 1 ≤ j → j < 4 → uW divisor j = 0)
  (hdiv_hi : ∀ j, m.val ≤ j → j < 4 → uW dividend j = 0)
  (hq0_zero : ∀ j < 4, uW q0 j = 0)
  (h : math.u256_math.U256Muldiv.div_loop0
   { iter := core.ops.range.Range.mk 0#usize m } divisor dividend q0 0#u128 = ok (q1, k1)) :
  uN q1 * uN divisor + k1.val = uN dividend ∧
  k1.val < uN divisor := by
 have hd_eq : uN divisor = uW divisor 0 := by
  unfold uN
  rw [hd_hi 1 (by omega) (by omega), hd_hi 2 (by omega) (by omega), hd_hi 3 (by omega) (by omega)]
  ring
 rw [hd_eq]
 let highSum : U256 → Nat → Nat := fun u e =>
  match e with
  | 0 => uN u
  | 1 => uW u 1 + uW u 2 * 2 ^ 64 + uW u 3 * 2 ^ 128
  | 2 => uW u 2 + uW u 3 * 2 ^ 64
  | 3 => uW u 3
  | _ => 0
 unfold math.u256_math.U256Muldiv.div_loop0 at h
 have hinv := loop_ok_induction
  (fun (iter1, quotient1, k) =>
   math.u256_math.U256Muldiv.div_loop0.body divisor dividend iter1 quotient1 k)
  (fun (iter, q, k) =>
   (rangeStart iter.iter).val = 0 ∧ (rangeEnd iter.iter).val ≤ 4 ∧
   k.val < uW divisor 0 ∧
   (∀ j < (rangeEnd iter.iter).val, uW q j = 0) ∧
   highSum q (rangeEnd iter.iter).val * uW divisor 0 + k.val =
    highSum dividend (rangeEnd iter.iter).val)
  (fun (q, k) =>
   uN q * uW divisor 0 + k.val = uN dividend ∧
   k.val < uW divisor 0)
  (fun (iter, _, _) => (rangeEnd iter.iter).val)
  (by
   rintro ⟨iter, q, k⟩ r ⟨hs0, he_le, hk_lt, hq_lo, hsum⟩ hbody
   unfold math.u256_math.U256Muldiv.div_loop0.body at hbody
   obtain ⟨⟨o, iter1⟩, hnext, hbody'⟩ := bOk hbody
   rcases rev_range_next_ok iter o iter1 hnext with
    ⟨hlt, ⟨v, rfl, hv1, hs1, he1⟩⟩ | ⟨hge, rfl, rfl⟩
   ·
    obtain ⟨klo, hklo, hbody'⟩ := bOk hbody'; obtain ⟨dv, hdv, hbody'⟩ := bOk hbody'; obtain ⟨d1, hd1, hbody'⟩ := bOk hbody'; obtain ⟨d2, hd2, hbody'⟩ := bOk hbody'; obtain ⟨qv, hqv, hbody'⟩ := bOk hbody'
    obtain ⟨i2, hi2, hbody'⟩ := bOk hbody'; obtain ⟨kn, hkn, hbody'⟩ := bOk hbody'; obtain ⟨qlo, hqlo, hbody'⟩ := bOk hbody'; obtain ⟨q', hq', hbody'⟩ := bOk hbody'; simp only [ok.injEq] at hbody'; subst hbody'; have hk_u64 : k.val < 2 ^ 64 := lt_trans hk_lt (uWLt divisor 0)
    have hklo_val : klo.val = k.val := by
     rw [lo_ok k klo hklo, Nat.mod_eq_of_lt hk_u64]
    have hdv_val : dv.val = uW dividend v.val := (gW dividend v dv hdv).2
    have hd1_val : d1.val = k.val * 2 ^ 64 + uW dividend v.val := by
     rw [hi_lo_ok klo dv d1 hd1, hklo_val, hdv_val]
    have hd2_val : d2.val = uW divisor 0 := (get_word_u128_ok divisor 0#usize d2 hd2).2; have hqv_val : qv.val = d1.val / d2.val := (uDiv hqv).2; have hi2_val : i2.val = d2.val * qv.val := uMul hi2; have hkn_val : kn.val = d1.val - i2.val := (uSub hkn).2
    have hqv_lt : qv.val < 2 ^ 64 := by
     rw [hqv_val, hd1_val, hd2_val]; have hdv_lt : uW dividend v.val < 2 ^ 64 := uWLt dividend v.val
     exact Nat.div_lt_of_lt_mul (by nlinarith)
    have hqlo_val : qlo.val = qv.val := by
     rw [lo_ok qv qlo hqlo, Nat.mod_eq_of_lt hqv_lt]
    have hq'_w := (uWOk q q' v qlo hq').2
    have hkn_lt : kn.val < uW divisor 0 := by
     rw [hkn_val, hi2_val, hqv_val, ← Nat.mod_eq_sub_mul_div, hd2_val]
     exact Nat.mod_lt _ hd_pos
    have hdm : qv.val * uW divisor 0 + kn.val = k.val * 2 ^ 64 + uW dividend v.val := by
     rw [hkn_val, hi2_val, hqv_val, hd2_val, ← hd1_val]
     have hle : uW divisor 0 * (d1.val / uW divisor 0) ≤ d1.val :=
      Nat.mul_div_le d1.val (uW divisor 0)
     rw [Nat.mul_comm (d1.val / uW divisor 0) (uW divisor 0)]
     exact Nat.add_sub_of_le hle
    refine ⟨⟨by rw [hs1, hs0], by omega, hkn_lt, fun j hj => ?_, ?_⟩, by dsimp only; omega⟩
    ·
     rw [hq'_w j (by omega), ite_eq_right_iff.mpr (by omega)]
     exact hq_lo j (by omega)
    ·
     rw [he1]; have hv_cases : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 := by omega
     rcases hv_cases with hv | hv | hv | hv
     ·
      have he_eq : (rangeEnd iter.iter).val = 1 := by omega
      simp only [he_eq, highSum] at hsum; simp only [hv, highSum]
      unfold uN
      rw [hq'_w 0 (by omega), ite_eq_left_iff.mpr (by omega),
        hq'_w 1 (by omega), ite_eq_right_iff.mpr (by omega),
        hq'_w 2 (by omega), ite_eq_right_iff.mpr (by omega),
        hq'_w 3 (by omega), ite_eq_right_iff.mpr (by omega), hqlo_val]
      rw [hv] at hdm
      calc (qv.val + uW q 1 * 2 ^ 64 + uW q 2 * 2 ^ 128 + uW q 3 * 2 ^ 192) *
         uW divisor 0 + kn.val
        = (uW q 1 + uW q 2 * 2 ^ 64 + uW q 3 * 2 ^ 128) *
         uW divisor 0 * 2 ^ 64 + (qv.val * uW divisor 0 + kn.val) := by ring
       _ = ((uW q 1 + uW q 2 * 2 ^ 64 + uW q 3 * 2 ^ 128) *
         uW divisor 0 + k.val) * 2 ^ 64 + uW dividend 0 := by rw [hdm]; ring
       _ = (uW dividend 1 + uW dividend 2 * 2 ^ 64 + uW dividend 3 * 2 ^ 128) *
         2 ^ 64 + uW dividend 0 := by rw [hsum]
       _ = uW dividend 0 + uW dividend 1 * 2 ^ 64 +
         uW dividend 2 * 2 ^ 128 + uW dividend 3 * 2 ^ 192 := by ring
     ·
      have he_eq : (rangeEnd iter.iter).val = 2 := by omega
      simp only [he_eq, highSum] at hsum; simp only [hv, highSum]
      rw [hq'_w 1 (by omega), ite_eq_left_iff.mpr (by omega),
        hq'_w 2 (by omega), ite_eq_right_iff.mpr (by omega),
        hq'_w 3 (by omega), ite_eq_right_iff.mpr (by omega), hqlo_val]
      rw [hv] at hdm
      calc (qv.val + uW q 2 * 2 ^ 64 + uW q 3 * 2 ^ 128) *
         uW divisor 0 + kn.val
        = (uW q 2 + uW q 3 * 2 ^ 64) * uW divisor 0 * 2 ^ 64 +
         (qv.val * uW divisor 0 + kn.val) := by ring
       _ = ((uW q 2 + uW q 3 * 2 ^ 64) * uW divisor 0 + k.val) * 2 ^ 64 +
         uW dividend 1 := by rw [hdm]; ring
       _ = (uW dividend 2 + uW dividend 3 * 2 ^ 64) * 2 ^ 64 +
         uW dividend 1 := by rw [hsum]
       _ = uW dividend 1 + uW dividend 2 * 2 ^ 64 + uW dividend 3 * 2 ^ 128 := by ring
     ·
      have he_eq : (rangeEnd iter.iter).val = 3 := by omega
      simp only [he_eq, highSum] at hsum; simp only [hv, highSum]
      rw [hq'_w 2 (by omega), ite_eq_left_iff.mpr (by omega),
        hq'_w 3 (by omega), ite_eq_right_iff.mpr (by omega), hqlo_val]
      rw [hv] at hdm
      calc (qv.val + uW q 3 * 2 ^ 64) * uW divisor 0 + kn.val
        = uW q 3 * uW divisor 0 * 2 ^ 64 + (qv.val * uW divisor 0 + kn.val) := by ring
       _ = (uW q 3 * uW divisor 0 + k.val) * 2 ^ 64 + uW dividend 2 := by rw [hdm]; ring
       _ = uW dividend 3 * 2 ^ 64 + uW dividend 2 := by rw [hsum]
       _ = uW dividend 2 + uW dividend 3 * 2 ^ 64 := by ring
     ·
      have he_eq : (rangeEnd iter.iter).val = 4 := by omega
      simp only [he_eq, highSum] at hsum; simp only [hv, highSum]; rw [hq'_w 3 (by omega), ite_eq_left_iff.mpr (by omega), hqlo_val]; rw [hv] at hdm; have hk0 : k.val = 0 := by omega
      rw [hk0] at hdm; simpa using hdm
   ·
    have h' := Result.ok_injective hbody'; subst h'; dsimp only; have he0 : (rangeEnd iter1.iter).val = 0 := by omega
    simp only [he0, highSum] at hsum
    exact ⟨hsum, hk_lt⟩)
  ({ iter := core.ops.range.Range.mk 0#usize m }, q0, 0#u128) (q1, k1)
  ⟨by simp [rangeStart], by simp only [rangeEnd]; omega, by simpa using hd_pos,
   fun j hj => hq0_zero j (by simp only [rangeEnd] at hj; omega), by
    simp only [rangeEnd]; have hm_cases : m.val = 0 ∨ m.val = 1 ∨ m.val = 2 ∨ m.val = 3 ∨ m.val = 4 := by omega
    rcases hm_cases with hm | hm | hm | hm | hm <;> simp only [hm, highSum]
    ·
     unfold uN
     rw [hq0_zero 0 (by omega), hq0_zero 1 (by omega), hq0_zero 2 (by omega), hq0_zero 3 (by omega),
       hdiv_hi 0 (by omega) (by omega), hdiv_hi 1 (by omega) (by omega),
       hdiv_hi 2 (by omega) (by omega), hdiv_hi 3 (by omega) (by omega)]
     norm_num
    ·
     rw [hq0_zero 1 (by omega), hq0_zero 2 (by omega), hq0_zero 3 (by omega),
       hdiv_hi 1 (by omega) (by omega), hdiv_hi 2 (by omega) (by omega), hdiv_hi 3 (by omega) (by omega)]
     norm_num
    ·
     rw [hq0_zero 2 (by omega), hq0_zero 3 (by omega),
       hdiv_hi 2 (by omega) (by omega), hdiv_hi 3 (by omega) (by omega)]
     norm_num
    ·
     rw [hq0_zero 3 (by omega), hdiv_hi 3 (by omega) (by omega)]
     norm_num
    · norm_num⟩ h
 exact hinv
private theorem div_loop_loop0_ok
  (d0 d1 d1_2 qhat rhat cmp1 cmp2 qhat1 : Std.U128) (d0_2 : Std.U64)
  (hd1_lo : 2 ^ 63 ≤ d1.val) (hd1_hi : d1.val < 2 ^ 64) (_hd1_2 : d1_2.val < 2 ^ 64)
  (hd0_lt : d0.val < (d1.val + 1) * 2 ^ 64)
  (hq_init : qhat.val ≤ 2 ^ 64 + 1)
  (hdiv_eq : qhat.val * d1.val + rhat.val = d0.val)
  (hrhat_lt : rhat.val < 2 ^ 64)
  (hcmp1 : cmp1.val = rhat.val * 2 ^ 64 + d0_2.val)
  (hcmp2 : cmp2.val = qhat.val * d1_2.val)
  (h : math.u256_math.div_loop_loop0 d1 qhat rhat d1_2 cmp1 cmp2 = ok qhat1) :
  qhat1.val < 2 ^ 64 ∧
  qhat1.val * d1.val ≤ d0.val ∧
  (2 ^ 64 ≤ d0.val - qhat1.val * d1.val ∨
   qhat1.val * d1_2.val ≤ (d0.val - qhat1.val * d1.val) * 2 ^ 64 + d0_2.val) ∧
  (∀ qt : Nat, qt ≤ qhat.val → qt < 2 ^ 64 →
   qt * (d1.val * 2 ^ 64 + d1_2.val) ≤ d0.val * 2 ^ 64 + d0_2.val →
   qt ≤ qhat1.val) := by
 unfold math.u256_math.div_loop_loop0 at h
 exact loop_ok_induction
  (fun (qh, rh, c1, c2) => math.u256_math.div_loop_loop0.body d1 d1_2 qh rh c1 c2)
  (fun (qh, rh, c1, c2) =>
   qh.val ≤ 2 ^ 64 + 1 ∧
   qh.val * d1.val + rh.val = d0.val ∧
   rh.val < 2 ^ 64 ∧
   c1.val = rh.val * 2 ^ 64 + d0_2.val ∧
   c2.val = qh.val * d1_2.val ∧
   (∀ qt : Nat, qt ≤ qhat.val → qt < 2 ^ 64 →
    qt * (d1.val * 2 ^ 64 + d1_2.val) ≤ d0.val * 2 ^ 64 + d0_2.val →
    qt ≤ qh.val))
  (fun qf =>
   qf.val < 2 ^ 64 ∧
   qf.val * d1.val ≤ d0.val ∧
   (2 ^ 64 ≤ d0.val - qf.val * d1.val ∨
    qf.val * d1_2.val ≤ (d0.val - qf.val * d1.val) * 2 ^ 64 + d0_2.val) ∧
   (∀ qt : Nat, qt ≤ qhat.val → qt < 2 ^ 64 →
    qt * (d1.val * 2 ^ 64 + d1_2.val) ≤ d0.val * 2 ^ 64 + d0_2.val →
    qt ≤ qf.val))
  (fun (qh, _, _, _) => qh.val)
  (by
   rintro ⟨qh, rh, c1, c2⟩ r ⟨hqh_le, hdm, hrh_lt, hc1, hc2, hqt_le⟩ hbody
   unfold math.u256_math.div_loop_loop0.body at hbody
   obtain ⟨qhi, hqhi, hbody'⟩ := bOk hbody; have hqhi_val : qhi.val = qh.val / 2 ^ 64 := hi_ok qh qhi hqhi
   have hstep_dec :
     ∀ (hcond : 2 ^ 64 ≤ qh.val ∨ c1.val < c2.val)
      (hrest : (do
       let qhat1 ← qh - 1#u128
       let rhat1 ← rh + d1
       let i1 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi rhat1
       if i1 != 0#u64 then ok (done qhat1)
       else do
        let i2 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo rhat1
        let i3 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo c1
        let cmp11 ← math.u256_math.hi_lo i2 i3
        let cmp21 ← c2 - d1_2
        ok (cont (qhat1, rhat1, cmp11, cmp21))) = ok r),
      match r with
      | cont a' =>
       (let (qh', rh', c1', c2') := a'
       qh'.val ≤ 2 ^ 64 + 1 ∧ qh'.val * d1.val + rh'.val = d0.val ∧
       rh'.val < 2 ^ 64 ∧ c1'.val = rh'.val * 2 ^ 64 + d0_2.val ∧
       c2'.val = qh'.val * d1_2.val ∧
       (∀ qt : Nat, qt ≤ qhat.val → qt < 2 ^ 64 →
        qt * (d1.val * 2 ^ 64 + d1_2.val) ≤ d0.val * 2 ^ 64 + d0_2.val →
        qt ≤ qh'.val)) ∧
       (let (qh', _, _, _) := a'; qh'.val) < qh.val
      | done qf =>
       qf.val < 2 ^ 64 ∧ qf.val * d1.val ≤ d0.val ∧
       (2 ^ 64 ≤ d0.val - qf.val * d1.val ∨
        qf.val * d1_2.val ≤ (d0.val - qf.val * d1.val) * 2 ^ 64 + d0_2.val) ∧
       (∀ qt : Nat, qt ≤ qhat.val → qt < 2 ^ 64 →
        qt * (d1.val * 2 ^ 64 + d1_2.val) ≤ d0.val * 2 ^ 64 + d0_2.val →
        qt ≤ qf.val) := by
    intro hcond hrest
    obtain ⟨qh1, hqh1, hrest⟩ := bOk hrest; obtain ⟨hqh_ge1, hqh1_val⟩ := uSub hqh1; obtain ⟨rh1, hrh1, hrest⟩ := bOk hrest; have hrh1_val : rh1.val = rh.val + d1.val := uAdd hrh1; obtain ⟨rhi, hrhi, hrest⟩ := bOk hrest; have hrhi_val : rhi.val = rh1.val / 2 ^ 64 := hi_ok rh1 rhi hrhi
    have hdm1 : qh1.val * d1.val + rh1.val = d0.val := by
     have h1 : qh.val = qh1.val + 1 := by change 1 ≤ qh.val at hqh_ge1; change qh1.val = qh.val - 1 at hqh1_val; omega
     rw [hrh1_val, ← hdm, h1]; ring
    have hqt1 : ∀ qt : Nat, qt ≤ qhat.val → qt < 2 ^ 64 →
      qt * (d1.val * 2 ^ 64 + d1_2.val) ≤ d0.val * 2 ^ 64 + d0_2.val →
      qt ≤ qh1.val := by
     intro qt hle1 hlt64 hbound
     have hqle := hqt_le qt hle1 hlt64 hbound
     have hne : qt ≠ qh.val := by
      intro heq
      rcases hcond with hge64 | hltc
      · omega
      ·
       rw [hc1, hc2] at hltc; rw [heq] at hbound; have hL : qh.val * (d1.val * 2 ^ 64 + d1_2.val) = (qh.val * d1.val) * 2 ^ 64 + qh.val * d1_2.val := by ring
       have hR : d0.val * 2 ^ 64 + d0_2.val = (qh.val * d1.val) * 2 ^ 64 + (rh.val * 2 ^ 64 + d0_2.val) := by
        rw [← hdm]; ring
       omega
     change qh1.val = qh.val - 1 at hqh1_val
     omega
    split at hrest
    ·
     rename_i hrhi_ne
     simp only [ok.injEq] at hrest; subst hrest
     have hrh1_ge : 2 ^ 64 ≤ rh1.val := by
      have : rhi.val ≠ 0 := by
       intro h0
       have hr0 : rhi = 0#u64 := UScalar.eq_of_val_eq h0
       simp [hr0] at hrhi_ne
      omega
     have hqh1_lt : qh1.val < 2 ^ 64 := by
      by_contra hge
      have hge' : 2 ^ 64 ≤ qh1.val := by omega
      have : (d1.val + 1) * 2 ^ 64 ≤ qh1.val * d1.val + rh1.val := by nlinarith
      omega
     refine ⟨hqh1_lt, by omega, Or.inl (by omega), hqt1⟩
    ·
     rename_i hrhi_eq
     obtain ⟨i2, hi2, hrest⟩ := bOk hrest; obtain ⟨i3, hi3, hrest⟩ := bOk hrest; obtain ⟨c11, hc11, hrest⟩ := bOk hrest; obtain ⟨c21, hc21, hrest⟩ := bOk hrest; simp only [ok.injEq] at hrest; subst hrest
     have hrh1_lt : rh1.val < 2 ^ 64 := by
      have : rhi.val = 0 := by simpa using hrhi_eq
      omega
     have hi2_val : i2.val = rh1.val := by
      rw [lo_ok rh1 i2 hi2, Nat.mod_eq_of_lt hrh1_lt]
     have hi3_val : i3.val = d0_2.val := by
      rw [lo_ok c1 i3 hi3, hc1, Nat.mul_add_mod_self_right]
      exact Nat.mod_eq_of_lt d0_2.bv.isLt
     have hc11_val : c11.val = rh1.val * 2 ^ 64 + d0_2.val := by
      rw [hi_lo_ok i2 i3 c11 hc11, hi2_val, hi3_val]
     have hc21_val : c21.val = qh1.val * d1_2.val := by
      have hsub := (uSub hc21).2; rw [hsub, hc2]; have h1 : qh.val = qh1.val + 1 := by change 1 ≤ qh.val at hqh_ge1; change qh1.val = qh.val - 1 at hqh1_val; omega
      rw [h1, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
     have hqh1_lt_qh : qh1.val < qh.val := by
      change 1 ≤ qh.val at hqh_ge1; change qh1.val = qh.val - 1 at hqh1_val; omega
     exact ⟨⟨by omega, hdm1, hrh1_lt, hc11_val, hc21_val, hqt1⟩, hqh1_lt_qh⟩
   split at hbody'
   ·
    rename_i hqhi_ne
    have hge64 : 2 ^ 64 ≤ qh.val := by
     have : qhi.val ≠ 0 := by
      intro h0
      have hq0 : qhi = 0#u64 := UScalar.eq_of_val_eq h0
      simp [hq0] at hqhi_ne
     omega
    have hres := hstep_dec (Or.inl hge64) hbody'
    cases r with
    | cont a' => exact hres
    | done b => exact hres
   ·
    rename_i hqhi_eq
    have hlt64 : qh.val < 2 ^ 64 := by
     have : qhi.val = 0 := by simpa using hqhi_eq
     omega
    split at hbody'
    ·
     rename_i hgt
     have hres := hstep_dec (Or.inr hgt) hbody'
     cases r with
     | cont a' => exact hres
     | done b => exact hres
    ·
     rename_i hle
     simp only [ok.injEq] at hbody'; subst hbody'; have hc2_le : c2.val ≤ c1.val := Nat.not_lt.mp hle
     refine ⟨hlt64, by omega, Or.inr ?_, hqt_le⟩
     have hr_eq : d0.val - qh.val * d1.val = rh.val := by omega
     rw [hr_eq, ← hc1, ← hc2]; exact hc2_le)
  (qhat, rhat, cmp1, cmp2) qhat1
  ⟨hq_init, hdiv_eq, hrhat_lt, hcmp1, hcmp2, fun qt hle _ _ => hle⟩ h
private def uP (u : U256) : Nat → Nat
 | 0 => 0
 | s + 1 => uP u s + uW u s * 2 ^ (64 * s)
private theorem uPEq (u : U256) (n : Nat)
  (hn : n ≤ 4) (hhi : ∀ j, n ≤ j → j < 4 → uW u j = 0) :
  uP u n = uN u := by
 unfold uN
 rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl | rfl | rfl | rfl | rfl
 ·
  simp [uP, hhi 0 (by omega) (by omega), hhi 1 (by omega) (by omega),
     hhi 2 (by omega) (by omega), hhi 3 (by omega) (by omega)]
 ·
  simp [uP, hhi 1 (by omega) (by omega), hhi 2 (by omega) (by omega),
     hhi 3 (by omega) (by omega)]
 · simp [uP, hhi 2 (by omega) (by omega), hhi 3 (by omega) (by omega)]
 · simp [uP, hhi 3 (by omega) (by omega)]
 · simp [uP]
private theorem u256ToNat_update_int (u u' : U256) (idx : Nat) (w : Nat)
  (hidx : idx < 4)
  (hw : ∀ j < 4, uW u' j = if j = idx then w else uW u j) :
  (uN u' : Int) - (uN u : Int) =
   ((w : Int) - (uW u idx : Int)) * (2 : Int) ^ (64 * idx) := by
 unfold uN
 have h0 := hw 0 (by omega); have h1 := hw 1 (by omega); have h2 := hw 2 (by omega); have h3 := hw 3 (by omega)
 rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 by omega) with rfl | rfl | rfl | rfl <;>
 ·
  simp only [h0, h1, h2, h3, ↓reduceIte, Nat.reduceEqDiff]
  push_cast
  ring
private theorem div_loop_loop1_ok
  (index n : Std.Usize) (dividend dividend1 divisor : U256)
  (qhat k1 : Std.U128)
  (hbound : index.val + n.val ≤ 4)
  (hq_lt : qhat.val < 2 ^ 64)
  (h : math.u256_math.div_loop_loop1
   (core.ops.range.Range.mk 0#usize n) index dividend divisor qhat 0#u128 =
   ok (dividend1, k1)) :
  k1.val < 2 ^ 64 ∧
  (uN dividend1 : Int) - (k1.val : Int) * (2 : Int) ^ (64 * (index.val + n.val)) =
   (uN dividend : Int) - (qhat.val : Int) * (uP divisor n.val : Int) * (2 : Int) ^ (64 * index.val) ∧
  (∀ j < 4, j < index.val ∨ index.val + n.val ≤ j → uW dividend1 j = uW dividend j) := by
 unfold math.u256_math.div_loop_loop1 at h
 exact loop_ok_induction
  (fun (iter1, div1, k) => math.u256_math.div_loop_loop1.body index divisor qhat iter1 div1 k)
  (fun (iter, div_cur, k) =>
   (rangeStart iter).val ≤ n.val ∧ rangeEnd iter = n ∧ k.val < 2 ^ 64 ∧
   (uN div_cur : Int) - (k.val : Int) * (2 : Int) ^ (64 * (index.val + (rangeStart iter).val)) =
    (uN dividend : Int) -
     (qhat.val : Int) * (uP divisor (rangeStart iter).val : Int) * (2 : Int) ^ (64 * index.val) ∧
   (∀ j < 4, j < index.val ∨ index.val + (rangeStart iter).val ≤ j →
    uW div_cur j = uW dividend j))
  (fun (div_f, kf) =>
   kf.val < 2 ^ 64 ∧
   (uN div_f : Int) - (kf.val : Int) * (2 : Int) ^ (64 * (index.val + n.val)) =
    (uN dividend : Int) - (qhat.val : Int) * (uP divisor n.val : Int) * (2 : Int) ^ (64 * index.val) ∧
   (∀ j < 4, j < index.val ∨ index.val + n.val ≤ j → uW div_f j = uW dividend j))
  (fun (iter, _, _) => (rangeEnd iter).val - (rangeStart iter).val)
  (by
   rintro ⟨iter, div_cur, k⟩ r ⟨hs_le, he_eq, hk_lt, hsum, hout⟩ hbody
   unfold math.u256_math.div_loop_loop1.body at hbody
   obtain ⟨⟨o, iter1⟩, hnext, hbody'⟩ := bOk hbody
   rcases range_next_ok iter o iter1 hnext with
    ⟨hlt, rfl, hs1, he1⟩ | ⟨hge, rfl, rfl⟩
   ·
    obtain ⟨w_d, hw_d, hbody'⟩ := bOk hbody'; obtain ⟨p, hp, hbody'⟩ := bOk hbody'; obtain ⟨i2, hi2, hbody'⟩ := bOk hbody'; obtain ⟨w_u, hw_u, hbody'⟩ := bOk hbody'; obtain ⟨i4, hi4, hbody'⟩ := bOk hbody'
    obtain ⟨i5, hi5, hbody'⟩ := bOk hbody'; obtain ⟨t, ht, hbody'⟩ := bOk hbody'; obtain ⟨i6, hi6, hbody'⟩ := bOk hbody'; obtain ⟨div_nxt, hdiv_nxt, hbody'⟩ := bOk hbody'; obtain ⟨i7, hi7, hbody'⟩ := bOk hbody'
    obtain ⟨i8, hi8, hbody'⟩ := bOk hbody'; obtain ⟨i9, hi9, hbody'⟩ := bOk hbody'; obtain ⟨i10, hi10, hbody'⟩ := bOk hbody'; obtain ⟨i11, hi11, hbody'⟩ := bOk hbody'; obtain ⟨k_nxt, hk_nxt, hbody'⟩ := bOk hbody'
    simp only [lift, ok.injEq] at hi4 ht hi8 hi10 hi11 hk_nxt hbody'; subst hi4; subst ht; subst hi8; subst hi10; subst hi11; subst hk_nxt; subst hbody'; have hwd_val : w_d.val = uW divisor (rangeStart iter).val := (get_word_u128_ok divisor _ w_d hw_d).2
    have hp_val : p.val = qhat.val * w_d.val := uMul hp; have hi2_val : i2.val = index.val + (rangeStart iter).val := uAdd hi2; have hwu_val : w_u.val = uW div_cur i2.val := (get_word_u128_ok div_cur i2 w_u hw_u).2; have hi5_val : i5.val = p.val % 2 ^ 64 := lo_u128_ok p i5 hi5
    have hi6_val : i6.val = (core.num.U128.wrapping_sub (core.num.U128.wrapping_sub w_u k) i5).val % 2 ^ 64 :=
     lo_ok _ i6 hi6
    have hdiv_w := (uWOk div_cur div_nxt i2 i6 hdiv_nxt).2; have hi7_val : i7.val = p.val / 2 ^ 64 := hi_u128_ok p i7 hi7
    have hi9_val : i9.val = (core.num.U128.wrapping_sub (core.num.U128.wrapping_sub w_u k) i5).val / 2 ^ 64 :=
     hi_u128_ok _ i9 hi9
    have hp_hi_lt : i7.val < 2 ^ 64 := by
     have h1 : w_d.val < 2 ^ 64 := by rw [hwd_val]; exact uWLt divisor _
     have h2 : p.val < 2 ^ 128 := by rw [hp_val]; nlinarith
     omega
    have hi9_lt : i9.val < 2 ^ 64 := by
     have : (core.num.U128.wrapping_sub (core.num.U128.wrapping_sub w_u k) i5).val < 2 ^ 128 :=
      (core.num.U128.wrapping_sub (core.num.U128.wrapping_sub w_u k) i5).bv.isLt
     omega
    have hwu_lt : w_u.val < 2 ^ 64 := by rw [hwu_val]; exact uWLt div_cur _
    have hi5_lt : i5.val < 2 ^ 64 := by omega
    have ht_val : (core.num.U128.wrapping_sub (core.num.U128.wrapping_sub w_u k) i5).val =
      (2 ^ 128 - i5.val + (2 ^ 128 - k.val + w_u.val) % 2 ^ 128) % 2 ^ 128 := by
     rw [u128_wrapping_sub_val, u128_wrapping_sub_val]
    have hstep_int :
      (i6.val : Int) - ((UScalar.cast .U128 (core.num.U64.wrapping_sub (UScalar.cast .U64 i7) (UScalar.cast .U64 i9))).val : Int) * 2 ^ 64 =
       (w_u.val : Int) - (k.val : Int) - (p.val : Int) := by
     rw [c64, u64_wrapping_sub_val,
       uscalar_cast_val_of_lt (ty1 := .U64) i7 hp_hi_lt,
       uscalar_cast_val_of_lt (ty1 := .U64) i9 hi9_lt]
     have hp_dm : (p.val : Int) = (i7.val : Int) * 2 ^ 64 + (i5.val : Int) := by
      have := Nat.div_add_mod p.val (2 ^ 64); omega
     have hp_bound : p.val + k.val ≤ (2 ^ 64 - 1) * 2 ^ 64 := by
      have hwd_le : w_d.val ≤ 2 ^ 64 - 1 := by
       have := uWLt divisor (rangeStart iter).val; omega
      have hq_le : qhat.val ≤ 2 ^ 64 - 1 := by omega
      have hk_le : k.val ≤ 2 ^ 64 - 1 := by omega
      rw [hp_val]; nlinarith
     have hi7_bound : i7.val * 2 ^ 64 + i5.val + k.val ≤ (2 ^ 64 - 1) * 2 ^ 64 := by omega
     by_cases hcase0 : k.val + i5.val ≤ w_u.val
     ·
      have ht_eq : (core.num.U128.wrapping_sub (core.num.U128.wrapping_sub w_u k) i5).val = w_u.val - k.val - i5.val := by
       rw [ht_val]; omega
      have hi9_0 : i9.val = 0 := by rw [hi9_val, ht_eq]; omega
      have hi6_eq : i6.val = w_u.val - k.val - i5.val := by rw [hi6_val, ht_eq]; omega
      rw [hi9_0, hi6_eq]; omega
     ·
      by_cases hcase1 : k.val + i5.val ≤ w_u.val + 2 ^ 64
      ·
       have ht_eq : (core.num.U128.wrapping_sub (core.num.U128.wrapping_sub w_u k) i5).val =
         2 ^ 128 + w_u.val - k.val - i5.val := by
        rw [ht_val]; omega
       have hi9_eq : i9.val = 2 ^ 64 - 1 := by rw [hi9_val, ht_eq]; omega
       have hi6_eq : i6.val = 2 ^ 64 + w_u.val - k.val - i5.val := by rw [hi6_val, ht_eq]; omega
       have hi7_lt : i7.val + 1 < 2 ^ 64 := by omega
       rw [hi9_eq, hi6_eq]
       have hwrap : (2 ^ 64 - (2 ^ 64 - 1) + i7.val) % 2 ^ 64 = i7.val + 1 := by omega
       rw [hwrap]; omega
      ·
       have ht_eq : (core.num.U128.wrapping_sub (core.num.U128.wrapping_sub w_u k) i5).val =
         2 ^ 128 + w_u.val - k.val - i5.val := by
        rw [ht_val]; omega
       have hi9_eq : i9.val = 2 ^ 64 - 2 := by rw [hi9_val, ht_eq]; omega
       have hi6_eq : i6.val = 2 * 2 ^ 64 + w_u.val - k.val - i5.val := by rw [hi6_val, ht_eq]; omega
       have hi7_lt : i7.val + 2 < 2 ^ 64 := by omega
       rw [hi9_eq, hi6_eq]
       have hwrap : (2 ^ 64 - (2 ^ 64 - 2) + i7.val) % 2 ^ 64 = i7.val + 2 := by omega
       rw [hwrap]; omega
    have hk_nxt_lt : (UScalar.cast .U128 (core.num.U64.wrapping_sub (UScalar.cast .U64 i7) (UScalar.cast .U64 i9))).val < 2 ^ 64 := by
     rw [c64]; exact (core.num.U64.wrapping_sub _ _).bv.isLt
    have hupd := u256ToNat_update_int div_cur div_nxt i2.val i6.val (by rw [hi2_val]; rw [he_eq] at hlt; omega) hdiv_w
    refine ⟨⟨by rw [he_eq] at hlt; omega, by rw [he1, he_eq], hk_nxt_lt, ?_, fun j hj hrange => ?_⟩,
     by dsimp only; rw [he1]; omega⟩
    ·
     rw [hs1]
     have hpow1 : (2 : Int) ^ (64 * (index.val + ((rangeStart iter).val + 1))) =
       (2 : Int) ^ 64 * (2 : Int) ^ (64 * (index.val + (rangeStart iter).val)) := by
      rw [← pow_add]; congr 1; omega
     have hpow2 : (2 : Int) ^ (64 * (index.val + (rangeStart iter).val)) =
       (2 : Int) ^ (64 * (rangeStart iter).val) * (2 : Int) ^ (64 * index.val) := by
      rw [← pow_add]; congr 1; omega
     have hpref : (uP divisor ((rangeStart iter).val + 1) : Int) =
       (uP divisor (rangeStart iter).val : Int) +
       (uW divisor (rangeStart iter).val : Int) * (2 : Int) ^ (64 * (rangeStart iter).val) := by
      simp only [uP]; push_cast; ring
     have hp_int : (p.val : Int) = (qhat.val : Int) * (uW divisor (rangeStart iter).val : Int) := by
      rw [hp_val, hwd_val]; push_cast; ring
     rw [hi2_val] at hupd hwu_val; rw [← hwu_val] at hupd; rw [hpow1, hpref]
     calc (uN div_nxt : Int) -
        ((UScalar.cast .U128 (core.num.U64.wrapping_sub (UScalar.cast .U64 i7) (UScalar.cast .U64 i9))).val : Int) *
         ((2 : Int) ^ 64 * (2 : Int) ^ (64 * (index.val + (rangeStart iter).val)))
       = (uN div_cur : Int) +
        ((i6.val : Int) - ((UScalar.cast .U128 (core.num.U64.wrapping_sub (UScalar.cast .U64 i7) (UScalar.cast .U64 i9))).val : Int) * 2 ^ 64 - (w_u.val : Int)) *
         (2 : Int) ^ (64 * (index.val + (rangeStart iter).val)) := by linarith [hupd]
      _ = (uN div_cur : Int) +
        (-(k.val : Int) - (p.val : Int)) * (2 : Int) ^ (64 * (index.val + (rangeStart iter).val)) := by
          rw [hstep_int]; ring
      _ = ((uN div_cur : Int) - (k.val : Int) * (2 : Int) ^ (64 * (index.val + (rangeStart iter).val))) -
        (p.val : Int) * (2 : Int) ^ (64 * (index.val + (rangeStart iter).val)) := by ring
      _ = ((uN dividend : Int) -
         (qhat.val : Int) * (uP divisor (rangeStart iter).val : Int) * (2 : Int) ^ (64 * index.val)) -
        ((qhat.val : Int) * (uW divisor (rangeStart iter).val : Int)) *
         ((2 : Int) ^ (64 * (rangeStart iter).val) * (2 : Int) ^ (64 * index.val)) := by
          rw [hsum, hp_int, hpow2]
      _ = (uN dividend : Int) -
        (qhat.val : Int) * ((uP divisor (rangeStart iter).val : Int) +
         (uW divisor (rangeStart iter).val : Int) * (2 : Int) ^ (64 * (rangeStart iter).val)) *
         (2 : Int) ^ (64 * index.val) := by ring
    ·
     rw [hs1] at hrange; rw [hdiv_w j hj, ite_eq_right_iff.mpr (by omega)]
     exact hout j hj (by omega)
   ·
    have h' := Result.ok_injective hbody'; subst h'; dsimp only; have hs_eq : (rangeStart iter1).val = n.val := by rw [he_eq] at hge; omega
    rw [hs_eq] at hsum hout
    exact ⟨hk_lt, hsum, hout⟩)
  (core.ops.range.Range.mk 0#usize n, dividend, 0#u128) (dividend1, k1)
  ⟨by simp [rangeStart], rfl, by decide, by simp [rangeStart, uP], fun j _ _ => rfl⟩ h
private theorem div_loop_loop2_ok
  (index n : Std.Usize) (dividend dividend1 divisor : U256)
  (t0 k1 : Std.U128)
  (hbound : index.val + n.val ≤ 4)
  (h : math.u256_math.div_loop_loop2
   (core.ops.range.Range.mk 0#usize n) index dividend divisor 0#u128 t0 =
   ok (dividend1, k1)) :
  k1.val ≤ 1 ∧
  (uN dividend1 : Int) + (k1.val : Int) * (2 : Int) ^ (64 * (index.val + n.val)) =
   (uN dividend : Int) + (uP divisor n.val : Int) * (2 : Int) ^ (64 * index.val) ∧
  (∀ j < 4, j < index.val ∨ index.val + n.val ≤ j → uW dividend1 j = uW dividend j) := by
 unfold math.u256_math.div_loop_loop2 at h
 exact loop_ok_induction
  (fun (iter1, div1, k, t) => math.u256_math.div_loop_loop2.body index divisor iter1 div1 k t)
  (fun (iter, div_cur, k, _) =>
   (rangeStart iter).val ≤ n.val ∧ rangeEnd iter = n ∧ k.val ≤ 1 ∧
   (uN div_cur : Int) + (k.val : Int) * (2 : Int) ^ (64 * (index.val + (rangeStart iter).val)) =
    (uN dividend : Int) +
     (uP divisor (rangeStart iter).val : Int) * (2 : Int) ^ (64 * index.val) ∧
   (∀ j < 4, j < index.val ∨ index.val + (rangeStart iter).val ≤ j →
    uW div_cur j = uW dividend j))
  (fun (div_f, kf) =>
   kf.val ≤ 1 ∧
   (uN div_f : Int) + (kf.val : Int) * (2 : Int) ^ (64 * (index.val + n.val)) =
    (uN dividend : Int) + (uP divisor n.val : Int) * (2 : Int) ^ (64 * index.val) ∧
   (∀ j < 4, j < index.val ∨ index.val + n.val ≤ j → uW div_f j = uW dividend j))
  (fun (iter, _, _, _) => (rangeEnd iter).val - (rangeStart iter).val)
  (by
   rintro ⟨iter, div_cur, k, t_cur⟩ r ⟨hs_le, he_eq, hk_le, hsum, hout⟩ hbody
   unfold math.u256_math.div_loop_loop2.body at hbody
   obtain ⟨⟨o, iter1⟩, hnext, hbody'⟩ := bOk hbody
   rcases range_next_ok iter o iter1 hnext with
    ⟨hlt, rfl, hs1, he1⟩ | ⟨hge, rfl, rfl⟩
   ·
    obtain ⟨i1, hi1, hbody'⟩ := bOk hbody'; obtain ⟨i2, hi2, hbody'⟩ := bOk hbody'; obtain ⟨i3, hi3, hbody'⟩ := bOk hbody'; obtain ⟨i4, hi4, hbody'⟩ := bOk hbody'; obtain ⟨t1, ht1, hbody'⟩ := bOk hbody'
    obtain ⟨i5, hi5, hbody'⟩ := bOk hbody'; obtain ⟨div_nxt, hdiv_nxt, hbody'⟩ := bOk hbody'; obtain ⟨k_nxt, hk_nxt, hbody'⟩ := bOk hbody'; simp only [lift, ok.injEq] at hi4 ht1 hbody'; subst hi4; subst ht1; subst hbody'; have hi1_val : i1.val = index.val + (rangeStart iter).val := uAdd hi1
    have hi2_val : i2.val = uW div_cur i1.val := (get_word_u128_ok div_cur i1 i2 hi2).2; have hi3_val : i3.val = uW divisor (rangeStart iter).val := (get_word_u128_ok divisor _ i3 hi3).2; have hi2_lt : i2.val < 2 ^ 64 := by rw [hi2_val]; exact uWLt div_cur _
    have hi3_lt : i3.val < 2 ^ 64 := by rw [hi3_val]; exact uWLt divisor _
    have ht1_val : (core.num.U128.wrapping_add (core.num.U128.wrapping_add i2 i3) k).val =
      i2.val + i3.val + k.val := by
     rw [u128_wrapping_add_val, u128_wrapping_add_val]; have h1 : (i2.val + i3.val) % 2 ^ 128 = i2.val + i3.val := Nat.mod_eq_of_lt (by omega); rw [h1]
     exact Nat.mod_eq_of_lt (by omega)
    have hi5_val : i5.val = (i2.val + i3.val + k.val) % 2 ^ 64 := by
     rw [lo_ok _ i5 hi5, ht1_val]
    have hk_nxt_val : k_nxt.val = (i2.val + i3.val + k.val) / 2 ^ 64 := by
     rw [hi_u128_ok _ k_nxt hk_nxt, ht1_val]
    have hdiv_w := (uWOk div_cur div_nxt i1 i5 hdiv_nxt).2; have hk_nxt_le : k_nxt.val ≤ 1 := by omega
    have hstep_int : (i5.val : Int) + (k_nxt.val : Int) * 2 ^ 64 = (i2.val : Int) + (i3.val : Int) + (k.val : Int) := by
     have := Nat.div_add_mod (i2.val + i3.val + k.val) (2 ^ 64); omega
    have hupd := u256ToNat_update_int div_cur div_nxt i1.val i5.val (by rw [hi1_val]; rw [he_eq] at hlt; omega) hdiv_w
    refine ⟨⟨by rw [he_eq] at hlt; omega, by rw [he1, he_eq], hk_nxt_le, ?_, fun j hj hrange => ?_⟩,
     by dsimp only; rw [he1]; omega⟩
    ·
     rw [hs1]
     have hpow1 : (2 : Int) ^ (64 * (index.val + ((rangeStart iter).val + 1))) =
       (2 : Int) ^ 64 * (2 : Int) ^ (64 * (index.val + (rangeStart iter).val)) := by
      rw [← pow_add]; congr 1; omega
     have hpow2 : (2 : Int) ^ (64 * (index.val + (rangeStart iter).val)) =
       (2 : Int) ^ (64 * (rangeStart iter).val) * (2 : Int) ^ (64 * index.val) := by
      rw [← pow_add]; congr 1; omega
     have hpref : (uP divisor ((rangeStart iter).val + 1) : Int) =
       (uP divisor (rangeStart iter).val : Int) +
       (uW divisor (rangeStart iter).val : Int) * (2 : Int) ^ (64 * (rangeStart iter).val) := by
      simp only [uP]; push_cast; ring
     rw [hi1_val] at hupd hi2_val; rw [← hi2_val] at hupd; rw [hpow1, hpref]
     calc (uN div_nxt : Int) +
        (k_nxt.val : Int) * ((2 : Int) ^ 64 * (2 : Int) ^ (64 * (index.val + (rangeStart iter).val)))
       = (uN div_cur : Int) +
        ((i5.val : Int) + (k_nxt.val : Int) * 2 ^ 64 - (i2.val : Int)) *
         (2 : Int) ^ (64 * (index.val + (rangeStart iter).val)) := by linarith [hupd]
      _ = (uN div_cur : Int) +
        ((i3.val : Int) + (k.val : Int)) * (2 : Int) ^ (64 * (index.val + (rangeStart iter).val)) := by
          rw [hstep_int]; ring
      _ = ((uN div_cur : Int) + (k.val : Int) * (2 : Int) ^ (64 * (index.val + (rangeStart iter).val))) +
        (uW divisor (rangeStart iter).val : Int) *
         ((2 : Int) ^ (64 * (rangeStart iter).val) * (2 : Int) ^ (64 * index.val)) := by
          rw [hi3_val, hpow2]; ring
      _ = (uN dividend : Int) +
        ((uP divisor (rangeStart iter).val : Int) +
         (uW divisor (rangeStart iter).val : Int) * (2 : Int) ^ (64 * (rangeStart iter).val)) *
         (2 : Int) ^ (64 * index.val) := by
          rw [hsum]; ring
    ·
     rw [hs1] at hrange; rw [hdiv_w j hj, ite_eq_right_iff.mpr (by omega)]
     exact hout j hj (by omega)
   ·
    have h' := Result.ok_injective hbody'; subst h'; dsimp only; have hs_eq : (rangeStart iter1).val = n.val := by rw [he_eq] at hge; omega
    rw [hs_eq] at hsum hout
    exact ⟨hk_le, hsum, hout⟩)
  (core.ops.range.Range.mk 0#usize n, dividend, 0#u128, t0) (dividend1, k1)
  ⟨by simp [rangeStart], rfl, by decide, by simp [rangeStart, uP], fun j _ _ => rfl⟩ h
private theorem u256_high_words_bounds (u : U256) (c : Nat) (k : Nat)
  (hk_ge : 2 ≤ k) (hk_le : k ≤ 4)
  (hhi_zero : ∀ j, k < j → j < 4 → uW u j = 0)
  (hc_zero : k < 4 → c = 0) :
  let d_hi := if k = 4 then c else uW u k
  let d0 := d_hi * 2 ^ 64 + uW u (k - 1)
  let d0_2 := uW u (k - 2)
  let U := c * 2 ^ 256 + uN u
  d0 * 2 ^ (64 * (k - 1)) + d0_2 * 2 ^ (64 * (k - 2)) ≤ U ∧
  U < (d0 * 2 ^ 64 + d0_2 + 1) * 2 ^ (64 * (k - 2)) := by
 have w0 := uWLt u 0; have w1 := uWLt u 1; have w2 := uWLt u 2; have w3 := uWLt u 3
 unfold uN
 rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl
 ·
  have hc0 := hc_zero (by omega); have hz3 := hhi_zero 3 (by omega) (by omega); dsimp only; rw [hc0, hz3]
  norm_num
  constructor <;> omega
 ·
  have hc0 := hc_zero (by omega); dsimp only; rw [hc0]
  norm_num
  constructor <;> omega
 ·
  dsimp only
  norm_num
  constructor <;> omega
private theorem pow64_mul (a b c : Nat) (h : a = b + c) :
  2 ^ (64 * a) = 2 ^ (64 * b) * 2 ^ (64 * c) := by
 rw [← Nat.pow_add, h, Nat.mul_add]
private theorem knuth_trial_bounds
  (U V d0 d0_2 d1 d1_2 qhat q1 idx n : Nat)
  (hn_ge : 2 ≤ n)
  (hd1_lo : 2 ^ 63 ≤ d1) (hd1_2_lt : d1_2 < 2 ^ 64) (hd0_2_lt : d0_2 < 2 ^ 64)
  (hV_lo : d1 * 2 ^ (64 * (n - 1)) + d1_2 * 2 ^ (64 * (n - 2)) ≤ V)
  (hV_hi : V < (d1 * 2 ^ 64 + d1_2 + 1) * 2 ^ (64 * (n - 2)))
  (hU_lo : d0 * 2 ^ (64 * (idx + n - 1)) + d0_2 * 2 ^ (64 * (idx + n - 2)) ≤ U)
  (hU_hi : U < (d0 * 2 ^ 64 + d0_2 + 1) * 2 ^ (64 * (idx + n - 2)))
  (hU_lt : U < V * 2 ^ (64 * (idx + 1)))
  (hqhat_eq : qhat = d0 / d1)
  (hq1_lt : q1 < 2 ^ 64)
  (hq1_le_d0 : q1 * d1 ≤ d0)
  (hq1_knuth : 2 ^ 64 ≤ d0 - q1 * d1 ∨ q1 * d1_2 ≤ (d0 - q1 * d1) * 2 ^ 64 + d0_2)
  (hq1_ge_qt : ∀ qt : Nat, qt ≤ qhat → qt < 2 ^ 64 →
   qt * (d1 * 2 ^ 64 + d1_2) ≤ d0 * 2 ^ 64 + d0_2 → qt ≤ q1) :
  0 < V ∧
  U / (V * 2 ^ (64 * idx)) ≤ q1 ∧
  q1 * (V * 2 ^ (64 * idx)) < U + V * 2 ^ (64 * idx) := by
 have hpow_n1 : 2 ^ (64 * (n - 1)) = 2 ^ 64 * 2 ^ (64 * (n - 2)) :=
  pow64_mul (n - 1) 1 (n - 2) (by omega)
 have hpow_i1 : 2 ^ (64 * (idx + n - 1)) = 2 ^ 64 * 2 ^ (64 * (idx + n - 2)) :=
  pow64_mul (idx + n - 1) 1 (idx + n - 2) (by omega)
 have hpow_idx1 : 2 ^ (64 * (idx + n - 1)) = 2 ^ (64 * (n - 1)) * 2 ^ (64 * idx) :=
  pow64_mul (idx + n - 1) (n - 1) idx (by omega)
 have hpow_idx2 : 2 ^ (64 * (idx + n - 2)) = 2 ^ (64 * (n - 2)) * 2 ^ (64 * idx) :=
  pow64_mul (idx + n - 2) (n - 2) idx (by omega)
 have hpow_idx_p1 : 2 ^ (64 * (idx + 1)) = 2 ^ (64 * idx) * 2 ^ 64 :=
  pow64_mul (idx + 1) idx 1 (by omega)
 have hV_ge_bn1 : 2 ^ (64 * (n - 1)) < V := by
  have hpos : 0 < 2 ^ (64 * (n - 1)) := by positivity
  have h1 : 2 ^ 63 * 2 ^ (64 * (n - 1)) ≤ d1 * 2 ^ (64 * (n - 1)) :=
   Nat.mul_le_mul_right _ hd1_lo
  have h2 : d1 * 2 ^ (64 * (n - 1)) ≤ V := Nat.le_trans (Nat.le_add_right _ _) hV_lo
  have h3 : 2 ^ (64 * (n - 1)) < 2 ^ 63 * 2 ^ (64 * (n - 1)) :=
   lt_mul_of_one_lt_left hpos (by decide)
  exact lt_of_lt_of_le h3 (Nat.le_trans h1 h2)
 have hV_pos : 0 < V := lt_of_le_of_lt (Nat.zero_le _) hV_ge_bn1
 set B_idx := 2 ^ (64 * idx)
 set qt := U / (V * B_idx)
 have hqt_lt : qt < 2 ^ 64 := by
  have hpow : V * 2 ^ (64 * (idx + 1)) = (V * B_idx) * 2 ^ 64 := by
   rw [hpow_idx_p1]; ring
  exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hU_lt)
 have hqt_mul_le : qt * (V * B_idx) ≤ U := by
  rw [Nat.mul_comm]; exact Nat.mul_div_le U (V * B_idx)
 have hqt_le_qhat : qt ≤ qhat := by
  rw [hqhat_eq]
  have hU_lt_d0 : U < (d0 + 1) * 2 ^ (64 * (idx + n - 1)) := by
   have hle : d0 * 2 ^ 64 + d0_2 + 1 ≤ (d0 + 1) * 2 ^ 64 := by nlinarith
   calc U < (d0 * 2 ^ 64 + d0_2 + 1) * 2 ^ (64 * (idx + n - 2)) := hU_hi
    _ ≤ (d0 + 1) * 2 ^ 64 * 2 ^ (64 * (idx + n - 2)) := Nat.mul_le_mul_right _ hle
    _ = (d0 + 1) * 2 ^ (64 * (idx + n - 1)) := by rw [hpow_i1]; ring
  have h1 : qt * d1 * 2 ^ (64 * (idx + n - 1)) < (d0 + 1) * 2 ^ (64 * (idx + n - 1)) := by
   calc qt * d1 * 2 ^ (64 * (idx + n - 1))
     = qt * (d1 * 2 ^ (64 * (n - 1))) * B_idx := by rw [hpow_idx1]; ring
    _ ≤ qt * V * B_idx :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_add_right _ _) hV_lo))
    _ = qt * (V * B_idx) := by ring
    _ ≤ U := hqt_mul_le
    _ < (d0 + 1) * 2 ^ (64 * (idx + n - 1)) := hU_lt_d0
  have h2 : qt * d1 ≤ d0 := by have := Nat.lt_of_mul_lt_mul_right h1; omega
  exact (Nat.le_div_iff_mul_le (by omega)).mpr h2
 have hqt_le_q1 : qt ≤ q1 := by
  apply hq1_ge_qt qt hqt_le_qhat hqt_lt
  have hV_ge2 : (d1 * 2 ^ 64 + d1_2) * 2 ^ (64 * (n - 2)) ≤ V := by
   have : (d1 * 2 ^ 64 + d1_2) * 2 ^ (64 * (n - 2)) =
     d1 * 2 ^ (64 * (n - 1)) + d1_2 * 2 ^ (64 * (n - 2)) := by rw [hpow_n1]; ring
   rw [this]; exact hV_lo
  have hlt : qt * (d1 * 2 ^ 64 + d1_2) * 2 ^ (64 * (idx + n - 2)) <
    (d0 * 2 ^ 64 + d0_2 + 1) * 2 ^ (64 * (idx + n - 2)) := by
   calc qt * (d1 * 2 ^ 64 + d1_2) * 2 ^ (64 * (idx + n - 2))
     = qt * ((d1 * 2 ^ 64 + d1_2) * 2 ^ (64 * (n - 2))) * B_idx := by rw [hpow_idx2]; ring
    _ ≤ qt * V * B_idx := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hV_ge2)
    _ = qt * (V * B_idx) := by ring
    _ ≤ U := hqt_mul_le
    _ < (d0 * 2 ^ 64 + d0_2 + 1) * 2 ^ (64 * (idx + n - 2)) := hU_hi
  have := Nat.lt_of_mul_lt_mul_right hlt
  omega
 have hq1_upper : q1 * (V * B_idx) < U + V * B_idx := by
  have hq1_V_lt : q1 * V < (q1 * d1 * 2 ^ 64 + q1 * d1_2) * 2 ^ (64 * (n - 2)) + V := by
   by_cases hq0 : q1 = 0
   · rw [hq0]; simp [hV_pos]
   ·
    have h1 : q1 * V < q1 * ((d1 * 2 ^ 64 + d1_2 + 1) * 2 ^ (64 * (n - 2))) :=
     Nat.mul_lt_mul_of_pos_left hV_hi (by omega)
    have hq_bn : q1 * 2 ^ (64 * (n - 2)) < V := by
     calc q1 * 2 ^ (64 * (n - 2)) < 2 ^ 64 * 2 ^ (64 * (n - 2)) :=
        Nat.mul_lt_mul_of_pos_right hq1_lt (by positivity)
      _ = 2 ^ (64 * (n - 1)) := hpow_n1.symm
      _ < V := hV_ge_bn1
    calc q1 * V < q1 * ((d1 * 2 ^ 64 + d1_2 + 1) * 2 ^ (64 * (n - 2))) := h1
     _ = (q1 * d1 * 2 ^ 64 + q1 * d1_2) * 2 ^ (64 * (n - 2)) + q1 * 2 ^ (64 * (n - 2)) := by ring
     _ < (q1 * d1 * 2 ^ 64 + q1 * d1_2) * 2 ^ (64 * (n - 2)) + V := Nat.add_lt_add_left hq_bn _
  have hcoeff_le : q1 * d1 * 2 ^ 64 + q1 * d1_2 ≤ d0 * 2 ^ 64 + d0_2 := by
   have h3 : q1 * d1 * 2 ^ 64 + (d0 - q1 * d1) * 2 ^ 64 = d0 * 2 ^ 64 := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hq1_le_d0]
   rcases hq1_knuth with hr_big | hknuth
   ·
    have h1 : q1 * d1_2 < 2 ^ 64 * 2 ^ 64 := by nlinarith
    have h2 : 2 ^ 64 * 2 ^ 64 ≤ (d0 - q1 * d1) * 2 ^ 64 := Nat.mul_le_mul_right _ hr_big
    omega
   · omega
  calc q1 * (V * B_idx) = (q1 * V) * B_idx := by ring
   _ < ((q1 * d1 * 2 ^ 64 + q1 * d1_2) * 2 ^ (64 * (n - 2)) + V) * B_idx :=
     Nat.mul_lt_mul_of_pos_right hq1_V_lt (by positivity)
   _ = (q1 * d1 * 2 ^ 64 + q1 * d1_2) * 2 ^ (64 * (idx + n - 2)) + V * B_idx := by
     rw [hpow_idx2]; ring
   _ ≤ (d0 * 2 ^ 64 + d0_2) * 2 ^ (64 * (idx + n - 2)) + V * B_idx :=
     Nat.add_le_add_right (Nat.mul_le_mul_right _ hcoeff_le) _
   _ = (d0 * 2 ^ (64 * (idx + n - 1)) + d0_2 * 2 ^ (64 * (idx + n - 2))) + V * B_idx := by
     rw [hpow_i1]; ring
   _ ≤ U + V * B_idx := Nat.add_le_add_right hU_lo _
 exact ⟨hV_pos, hqt_le_q1, hq1_upper⟩
set_option maxHeartbeats 400000 in
private theorem div_loop_ok
  (index n : Std.Usize) (dividend dividend' divisor quotient quotient1 : U256)
  (carry carry' : Std.U64)
  (hn_ge : 2 ≤ n.val) (hbound : index.val + n.val ≤ 4)
  (hdiv_hi : ∀ j, n.val ≤ j → j < 4 → uW divisor j = 0)
  (hnorm : 2 ^ 63 ≤ uW divisor (n.val - 1))
  (hU_lt : carry.val * 2 ^ 256 + uN dividend < uN divisor * 2 ^ (64 * (index.val + 1)))
  (h : math.u256_math.div_loop index n dividend carry divisor quotient =
   ok ((quotient1, dividend'), carry')) :
  let qd := uW quotient1 index.val
  (∀ j < 4, j ≠ index.val → uW quotient1 j = uW quotient j) ∧
  carry'.val * 2 ^ 256 + uN dividend' + qd * 2 ^ (64 * index.val) * uN divisor =
   carry.val * 2 ^ 256 + uN dividend ∧
  carry'.val * 2 ^ 256 + uN dividend' < uN divisor * 2 ^ (64 * index.val) := by
 obtain ⟨U, hU_def⟩ : ∃ U, U = carry.val * 2 ^ 256 + uN dividend := ⟨_, rfl⟩; obtain ⟨V, hV_def⟩ : ∃ V, V = uN divisor := ⟨_, rfl⟩; rw [← hU_def] at hU_lt ⊢; rw [← hV_def] at hU_lt ⊢
 have hV_pref : uP divisor n.val = V := by
  rw [hV_def]; exact uPEq divisor n.val (by omega) hdiv_hi
 have hV_bounds := u256_high_words_bounds divisor 0 n.val hn_ge (by omega)
  (fun j hj1 hj2 => hdiv_hi j (by omega) hj2) (fun _ => rfl)
 have hV_lo : uW divisor (n.val - 1) * 2 ^ (64 * (n.val - 1)) +
   uW divisor (n.val - 2) * 2 ^ (64 * (n.val - 2)) ≤ V := by
  have h1 := hV_bounds.1
  have hd_hi0 : (if n.val = 4 then 0 else uW divisor n.val) = 0 := by
   split
   · rfl
   · rename_i hne; exact hdiv_hi n.val (le_refl _) (by omega)
  rw [hd_hi0] at h1
  simpa [hV_def] using h1
 have hV_hi : V < (uW divisor (n.val - 1) * 2 ^ 64 + uW divisor (n.val - 2) + 1) * 2 ^ (64 * (n.val - 2)) := by
  have h2 := hV_bounds.2
  have hd_hi0 : (if n.val = 4 then 0 else uW divisor n.val) = 0 := by
   split
   · rfl
   · rename_i hne; exact hdiv_hi n.val (le_refl _) (by omega)
  rw [hd_hi0] at h2
  simpa [hV_def] using h2
 have hV_lt_pow : V < 2 ^ (64 * n.val) := by
  have w1 := uWLt divisor (n.val - 1); have w2 := uWLt divisor (n.val - 2)
  have hpow : 2 ^ (64 * n.val) = 2 ^ 64 * 2 ^ 64 * 2 ^ (64 * (n.val - 2)) := by
   rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hle : uW divisor (n.val - 1) * 2 ^ 64 + uW divisor (n.val - 2) + 1 ≤ 2 ^ 64 * 2 ^ 64 := by
   nlinarith
  calc V < (uW divisor (n.val - 1) * 2 ^ 64 + uW divisor (n.val - 2) + 1) * 2 ^ (64 * (n.val - 2)) := hV_hi
   _ ≤ (2 ^ 64 * 2 ^ 64) * 2 ^ (64 * (n.val - 2)) := Nat.mul_le_mul_right _ hle
   _ = 2 ^ (64 * n.val) := hpow.symm
 have hU_lt_pow : U < 2 ^ (64 * (index.val + n.val + 1)) := by
  have hpow : 2 ^ (64 * (index.val + n.val + 1)) = 2 ^ (64 * n.val) * 2 ^ (64 * (index.val + 1)) := by
   rw [← Nat.pow_add]; congr 1; omega
  calc U < V * 2 ^ (64 * (index.val + 1)) := hU_lt
   _ < 2 ^ (64 * n.val) * 2 ^ (64 * (index.val + 1)) := Nat.mul_lt_mul_of_pos_right hV_lt_pow (by positivity)
   _ = 2 ^ (64 * (index.val + n.val + 1)) := hpow.symm
 have hU_hi_zero : ∀ j, index.val + n.val < j → j < 4 → uW dividend j = 0 := by
  intro j hj1 hj2
  by_contra hne
  have hj_ge : 2 ^ (64 * j) ≤ U := by
   have : 1 ≤ uW dividend j := by omega
   have hsub : uW dividend j * 2 ^ (64 * j) ≤ uN dividend := by
    unfold uN
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> omega
   have : 2 ^ (64 * j) ≤ uW dividend j * 2 ^ (64 * j) := Nat.le_mul_of_pos_left _ (by omega)
   omega
  have hpow_le : 2 ^ (64 * (index.val + n.val + 1)) ≤ 2 ^ (64 * j) :=
   Nat.pow_le_pow_right (by omega) (by omega)
  omega
 have hc_zero : index.val + n.val < 4 → carry.val = 0 := by
  intro hlt
  by_contra hne
  have hge : 2 ^ 256 ≤ U := by
   have h1 : 1 ≤ carry.val := by omega
   have h2 : 2 ^ 256 ≤ carry.val * 2 ^ 256 := Nat.le_mul_of_pos_left _ h1; rw [hU_def]
   exact Nat.le_trans h2 (Nat.le_add_right _ _)
  have hpow_le : 2 ^ (64 * (index.val + n.val + 1)) ≤ 2 ^ 256 :=
   Nat.pow_le_pow_right (by omega) (by omega)
  exact absurd (lt_of_lt_of_le hU_lt_pow hpow_le) (Nat.not_lt.mpr hge)
 have hU_bounds := u256_high_words_bounds dividend carry.val (index.val + n.val) (by omega) hbound
  hU_hi_zero hc_zero
 unfold math.u256_math.div_loop at h
 obtain ⟨i, hi, h⟩ := bOk h; have hi_val : i.val = index.val + n.val := uAdd hi; obtain ⟨div_hi, hdiv_hi_eq, h⟩ := bOk h
 have hdiv_hi_val : div_hi.val = if index.val + n.val = 4 then carry.val else uW dividend (index.val + n.val) := by
  by_cases h4 : index.val + n.val = 4
  ·
   have hi4 : i = math.u256_math.NUM_WORDS := UScalar.eq_of_val_eq (by rw [hi_val, nwC, h4]); rw [ite_eq_left_iff.mpr (fun h' => absurd hi4 h')] at hdiv_hi_eq; simp only [ok.injEq] at hdiv_hi_eq; subst hdiv_hi_eq
   simp [h4]
  ·
   have hi_ne4 : i ≠ math.u256_math.NUM_WORDS := fun he => h4 (by rw [← hi_val, he, nwC]); rw [ite_eq_right_iff.mpr (fun h' => absurd h' hi_ne4)] at hdiv_hi_eq; rw [(gW dividend i div_hi hdiv_hi_eq).2, hi_val, ite_eq_right_iff.mpr (fun h' => absurd h' h4)]
 obtain ⟨i1, hi1, h⟩ := bOk h
 have hi1_val : i1.val = index.val + n.val - 1 := by
  have := (uSub hi1).2; change i1.val = i.val - 1 at this; omega
 obtain ⟨i2, hi2, h⟩ := bOk h
 have hi2_val : i2.val = uW dividend (index.val + n.val - 1) := by
  rw [(gW dividend i1 i2 hi2).2, hi1_val]
 obtain ⟨d0, hd0, h⟩ := bOk h
 have hd0_val : d0.val = div_hi.val * 2 ^ 64 + uW dividend (index.val + n.val - 1) := by
  rw [hi_lo_ok div_hi i2 d0 hd0, hi2_val]
 obtain ⟨i3, hi3, h⟩ := bOk h
 have hi3_val : i3.val = n.val - 1 := by
  have := (uSub hi3).2; change i3.val = n.val - 1 at this; exact this
 obtain ⟨d1, hd1, h⟩ := bOk h
 have hd1_val : d1.val = uW divisor (n.val - 1) := by
  rw [(get_word_u128_ok divisor i3 d1 hd1).2, hi3_val]
 obtain ⟨qhat, hqhat, h⟩ := bOk h; have hqhat_val : qhat.val = d0.val / d1.val := (uDiv hqhat).2; obtain ⟨i4, hi4, h⟩ := bOk h; have hi4_val : i4.val = d1.val * qhat.val := uMul hi4; obtain ⟨rhat, hrhat, h⟩ := bOk h
 have hrhat_val : rhat.val = d0.val - d1.val * qhat.val := by
  rw [(uSub hrhat).2, hi4_val]
 obtain ⟨i5, hi5, h⟩ := bOk h
 have hi5_val : i5.val = index.val + n.val - 2 := by
  have := (uSub hi5).2; change i5.val = i.val - 2 at this; omega
 obtain ⟨d0_2, hd0_2, h⟩ := bOk h
 have hd0_2_val : d0_2.val = uW dividend (index.val + n.val - 2) := by
  rw [(gW dividend i5 d0_2 hd0_2).2, hi5_val]
 obtain ⟨i6, hi6, h⟩ := bOk h
 have hi6_val : i6.val = n.val - 2 := by
  have := (uSub hi6).2; change i6.val = n.val - 2 at this; exact this
 obtain ⟨d1_2, hd1_2, h⟩ := bOk h
 have hd1_2_val : d1_2.val = uW divisor (n.val - 2) := by
  rw [(get_word_u128_ok divisor i6 d1_2 hd1_2).2, hi6_val]
 obtain ⟨i7, hi7, h⟩ := bOk h; obtain ⟨cmp1, hcmp1, h⟩ := bOk h; obtain ⟨cmp2, hcmp2, h⟩ := bOk h; simp only [lift, ok.injEq] at hcmp2; subst hcmp2; obtain ⟨qhat1, hqhat1, h⟩ := bOk h; have hd1_lo : 2 ^ 63 ≤ d1.val := by rw [hd1_val]; exact hnorm
 have hd1_hi : d1.val < 2 ^ 64 := by rw [hd1_val]; exact uWLt divisor _
 have hd1_2_lt : d1_2.val < 2 ^ 64 := by rw [hd1_2_val]; exact uWLt divisor _
 have hd0_lo_U : d0.val * 2 ^ (64 * (index.val + n.val - 1)) + d0_2.val * 2 ^ (64 * (index.val + n.val - 2)) ≤ U := by
  have h1 := hU_bounds.1; rw [← hU_def] at h1; rw [hd0_val, hdiv_hi_val, hd0_2_val]; exact h1
 have hd0_hi_U : U < (d0.val * 2 ^ 64 + d0_2.val + 1) * 2 ^ (64 * (index.val + n.val - 2)) := by
  have h2 := hU_bounds.2; rw [← hU_def] at h2; rw [hd0_val, hdiv_hi_val, hd0_2_val]; exact h2
 have hd0_lt : d0.val < (d1.val + 1) * 2 ^ 64 := by
  have hpow : 2 ^ (64 * (index.val + n.val - 1)) = 2 ^ (64 * (n.val - 1)) * 2 ^ (64 * index.val) :=
   pow64_mul _ _ _ (by omega)
  have hpow2 : 2 ^ (64 * (index.val + 1)) = 2 ^ 64 * 2 ^ (64 * index.val) :=
   pow64_mul (index.val + 1) 1 index.val (by omega)
  have hV_upper : V < (d1.val + 1) * 2 ^ (64 * (n.val - 1)) := by
   have hpow3 : 2 ^ (64 * (n.val - 1)) = 2 ^ 64 * 2 ^ (64 * (n.val - 2)) :=
    pow64_mul (n.val - 1) 1 (n.val - 2) (by omega)
   have hle : d1.val * 2 ^ 64 + d1_2.val + 1 ≤ (d1.val + 1) * 2 ^ 64 := by
    have := hd1_2_lt; nlinarith
   calc V < (d1.val * 2 ^ 64 + d1_2.val + 1) * 2 ^ (64 * (n.val - 2)) := by rw [hd1_val, hd1_2_val]; exact hV_hi
    _ ≤ (d1.val + 1) * 2 ^ 64 * 2 ^ (64 * (n.val - 2)) := Nat.mul_le_mul_right _ hle
    _ = (d1.val + 1) * 2 ^ (64 * (n.val - 1)) := by rw [hpow3]; ring
  have hprod : d0.val * 2 ^ (64 * (index.val + n.val - 1)) <
    ((d1.val + 1) * 2 ^ 64) * 2 ^ (64 * (index.val + n.val - 1)) := by
   calc d0.val * 2 ^ (64 * (index.val + n.val - 1)) ≤ U :=
      Nat.le_trans (Nat.le_add_right _ _) hd0_lo_U
    _ < V * 2 ^ (64 * (index.val + 1)) := hU_lt
    _ < ((d1.val + 1) * 2 ^ (64 * (n.val - 1))) * 2 ^ (64 * (index.val + 1)) :=
      Nat.mul_lt_mul_of_pos_right hV_upper (by positivity)
    _ = ((d1.val + 1) * 2 ^ 64) * 2 ^ (64 * (index.val + n.val - 1)) := by
      rw [hpow, hpow2]; ring
  exact Nat.lt_of_mul_lt_mul_right hprod
 have hq_init : qhat.val ≤ 2 ^ 64 + 1 := by
  rw [hqhat_val]; have hlt : d0.val < d1.val * (2 ^ 64 + 2) := by linarith only [hd0_lt, hd1_lo]
  have := Nat.div_lt_of_lt_mul hlt
  omega
 have hdiv_eq : qhat.val * d1.val + rhat.val = d0.val := by
  rw [hrhat_val, hqhat_val, Nat.mul_comm (d0.val / d1.val) d1.val]
  exact Nat.add_sub_of_le (Nat.mul_div_le d0.val d1.val)
 have hrhat_lt : rhat.val < 2 ^ 64 := by
  have : rhat.val = d0.val % d1.val := by
   rw [hrhat_val, hqhat_val, ← Nat.mod_eq_sub_mul_div]
  have : rhat.val < d1.val := by rw [this]; exact Nat.mod_lt _ (by omega)
  omega
 have hi7_val : i7.val = rhat.val := by
  rw [lo_ok rhat i7 hi7, Nat.mod_eq_of_lt hrhat_lt]
 have hcmp1_val : cmp1.val = rhat.val * 2 ^ 64 + d0_2.val := by
  rw [hi_lo_ok i7 d0_2 cmp1 hcmp1, hi7_val]
 have hcmp2_val : (core.num.U128.wrapping_mul qhat d1_2).val = qhat.val * d1_2.val := by
  rw [u128_wrapping_mul_val]
  exact Nat.mod_eq_of_lt (by nlinarith only [hq_init, hd1_2_lt])
 obtain ⟨hq1_lt, hq1_le_d0, hq1_knuth, hq1_ge_qt⟩ :=
  div_loop_loop0_ok d0 d1 d1_2 qhat rhat cmp1 _ qhat1 d0_2
   hd1_lo hd1_hi hd1_2_lt hd0_lt hq_init hdiv_eq hrhat_lt hcmp1_val hcmp2_val hqhat1
 obtain ⟨B_idx, hB_idx_def⟩ : ∃ B_idx, B_idx = 2 ^ (64 * index.val) := ⟨_, rfl⟩; obtain ⟨qt, hqt_def⟩ : ∃ qt, qt = U / (V * B_idx) := ⟨_, rfl⟩; have hknuth_res := knuth_trial_bounds U V d0.val d0_2.val d1.val d1_2.val qhat.val qhat1.val
  index.val n.val hn_ge hd1_lo hd1_2_lt d0_2.bv.isLt
  (by rw [hd1_val, hd1_2_val]; exact hV_lo)
  (by rw [hd1_val, hd1_2_val]; exact hV_hi)
  hd0_lo_U hd0_hi_U hU_lt hqhat_val hq1_lt hq1_le_d0 hq1_knuth hq1_ge_qt
 obtain ⟨hV_pos, hqt_le_q1, hq1_upper⟩ := hknuth_res; rw [← hB_idx_def] at hqt_le_q1 hq1_upper; rw [← hqt_def] at hqt_le_q1; have hB_pos : 0 < B_idx := by rw [hB_idx_def]; positivity
 have hVB_pos : 0 < V * B_idx := Nat.mul_pos hV_pos hB_pos
 have hqt_mul_le : qt * (V * B_idx) ≤ U := by
  rw [hqt_def, Nat.mul_comm]; exact Nat.mul_div_le U (V * B_idx)
 obtain ⟨⟨dividend1, k⟩, hloop1, h⟩ := bOk h; simp only [uncurry_apply_pair] at h
 obtain ⟨hk_lt, hloop1_eq, hloop1_out⟩ :=
  div_loop_loop1_ok index n dividend dividend1 divisor qhat1 k hbound hq1_lt hloop1
 rw [hV_pref] at hloop1_eq; obtain ⟨d_head, hd_head, h⟩ := bOk h
 have hd_head_val : d_head.val = div_hi.val := by
  by_cases h4 : index.val + n.val = 4
  ·
   have hi4 : i = math.u256_math.NUM_WORDS := UScalar.eq_of_val_eq (by rw [hi_val, nwC, h4]); rw [ite_eq_left_iff.mpr (fun h' => absurd hi4 h')] at hd_head; simp only [ok.injEq] at hd_head; subst hd_head; rw [c64, hdiv_hi_val, ite_eq_left_iff.mpr (fun h' => absurd h4 h')]
  ·
   have hi_ne4 : i ≠ math.u256_math.NUM_WORDS := fun he => h4 (by rw [← hi_val, he, nwC]); rw [ite_eq_right_iff.mpr (fun h' => absurd h' hi_ne4)] at hd_head; obtain ⟨i8, hi8, hd_head⟩ := bOk hd_head; have hi8_val : i8.val = index.val + n.val := uAdd hi8
   have hgw := (get_word_u128_ok dividend1 i8 d_head hd_head).2
   rw [hgw, hi8_val, hloop1_out (index.val + n.val) (by omega) (Or.inr (le_refl _)),
     hdiv_hi_val, ite_eq_right_iff.mpr (fun h' => absurd h' h4)]
 obtain ⟨t, ht, h⟩ := bOk h; simp only [lift, ok.injEq] at ht; subst ht; obtain ⟨⟨dividend2, carry1⟩, hupd_head, h⟩ := bOk h; simp only [uncurry_apply_pair] at h; have hd_head_lt : d_head.val < 2 ^ 64 := by rw [hd_head_val]; exact div_hi.bv.isLt
 have hhead_eq :
   ((carry1.val : Int) * (2 : Int) ^ 256 + (uN dividend2 : Int)) =
    (U : Int) - (qhat1.val : Int) * (V : Int) * (B_idx : Int) +
     ((((core.num.U128.wrapping_sub d_head k).val % 2 ^ 64 : Nat) : Int) - ((d_head.val : Int) - (k.val : Int))) *
      (2 : Int) ^ (64 * (index.val + n.val)) := by
  by_cases h4 : index.val + n.val = 4
  ·
   have hi4 : i = math.u256_math.NUM_WORDS := UScalar.eq_of_val_eq (by rw [hi_val, nwC, h4]); rw [ite_eq_left_iff.mpr (fun h' => absurd hi4 h')] at hupd_head; obtain ⟨c2, hc2, hupd_head⟩ := bOk hupd_head; simp only [ok.injEq, Prod.mk.injEq] at hupd_head
   rcases hupd_head with ⟨rfl, rfl⟩
   have hc2_val : c2.val = (core.num.U128.wrapping_sub d_head k).val % 2 ^ 64 := lo_ok _ c2 hc2; have hd_c : d_head.val = carry.val := by rw [hd_head_val, hdiv_hi_val, ite_eq_left_iff.mpr (fun h' => absurd h4 h')]
   rw [h4, hc2_val, hU_def, hB_idx_def, hd_c]
   have hpow256 : (2 : Int) ^ (64 * 4) = (2 : Int) ^ 256 := rfl; rw [hpow256]; rw [h4] at hloop1_eq; rw [hpow256] at hloop1_eq
   push_cast
   linarith only [hloop1_eq]
  ·
   have hi_ne4 : i ≠ math.u256_math.NUM_WORDS := fun he => h4 (by rw [← hi_val, he, nwC]); rw [ite_eq_right_iff.mpr (fun h' => absurd h' hi_ne4)] at hupd_head; obtain ⟨i8, hi8, hupd_head⟩ := bOk hupd_head; have hi8_val : i8.val = index.val + n.val := uAdd hi8
   obtain ⟨i9, hi9, hupd_head⟩ := bOk hupd_head; have hi9_val : i9.val = (core.num.U128.wrapping_sub d_head k).val % 2 ^ 64 := lo_ok _ i9 hi9; obtain ⟨div3, hdiv3, hupd_head⟩ := bOk hupd_head; simp only [ok.injEq, Prod.mk.injEq] at hupd_head
   rcases hupd_head with ⟨rfl, rfl⟩
   have hdiv3_w := (uWOk dividend1 div3 i8 i9 hdiv3).2; have hupd := u256ToNat_update_int dividend1 div3 i8.val i9.val (by rw [hi8_val]; omega) hdiv3_w
   have hw_old : uW dividend1 (index.val + n.val) = d_head.val := by
    rw [hloop1_out (index.val + n.val) (by omega) (Or.inr (le_refl _)),
      hd_head_val, hdiv_hi_val, ite_eq_right_iff.mpr (fun h' => absurd h' h4)]
   have hc0 : carry.val = 0 := hc_zero (by omega); rw [hi8_val, hw_old, hi9_val] at hupd; rw [hU_def, hc0, hB_idx_def]; simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, zero_mul, zero_add]
   linarith only [hupd, hloop1_eq]
 split at h
 ·
  rename_i hk_gt
  have hk_gt_val : d_head.val < k.val := hk_gt; obtain ⟨qhat2, hqhat2, h⟩ := bOk h; obtain ⟨hq1_ge1, hqhat2_val⟩ := uSub hqhat2; have hq2_val : qhat2.val = qhat1.val - 1 := hqhat2_val; obtain ⟨⟨dividend3, k1⟩, hloop2, h⟩ := bOk h; simp only [uncurry_apply_pair] at h
  obtain ⟨hk1_le, hloop2_eq, hloop2_out⟩ :=
   div_loop_loop2_ok index n dividend2 dividend3 divisor _ k1 hbound hloop2
  rw [hV_pref] at hloop2_eq; obtain ⟨i8, hi8, h⟩ := bOk h; have hi8_val : i8.val = index.val + n.val := uAdd hi8; obtain ⟨i9, hi9, h⟩ := bOk h; obtain ⟨hi8_lt4, hi9_val⟩ := get_word_u128_ok dividend3 i8 i9 hi9; have hlt4 : index.val + n.val < 4 := by omega
  have hi_ne4 : i ≠ math.u256_math.NUM_WORDS := fun he => by rw [← hi_val, he, nwC] at hlt4; omega
  have hc0 : carry.val = 0 := hc_zero hlt4
  have hc1_0 : carry1.val = 0 := by
   rw [ite_eq_right_iff.mpr (fun h' => absurd h' hi_ne4)] at hupd_head; obtain ⟨_, _, hupd_head⟩ := bOk hupd_head; obtain ⟨_, _, hupd_head⟩ := bOk hupd_head; obtain ⟨_, _, hupd_head⟩ := bOk hupd_head; simp only [ok.injEq, Prod.mk.injEq] at hupd_head; rw [← hupd_head.2]; exact hc0
  obtain ⟨i10, hi10, h⟩ := bOk h; simp only [lift, ok.injEq] at hi10; subst hi10; obtain ⟨new_carry, hnc, h⟩ := bOk h; obtain ⟨⟨dividend4, carry2⟩, hupd2, h⟩ := bOk h; simp only [uncurry_apply_pair] at h
  rw [ite_eq_right_iff.mpr (fun h' => absurd h' hi_ne4)] at hupd2; obtain ⟨i11, hi11, hupd2⟩ := bOk hupd2; obtain ⟨i12, hi12, hupd2⟩ := bOk hupd2; simp only [lift, ok.injEq] at hi12; subst hi12; obtain ⟨i13, hi13, hupd2⟩ := bOk hupd2
  obtain ⟨div5, hdiv5, hupd2⟩ := bOk hupd2; simp only [ok.injEq, Prod.mk.injEq] at hupd2
  rcases hupd2 with ⟨rfl, rfl⟩
  obtain ⟨qlo, hqlo, h⟩ := bOk h; obtain ⟨q', hq', h⟩ := bOk h; simp only [ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
  have ht_lo_val : (core.num.U128.wrapping_sub d_head k).val % 2 ^ 64 = 2 ^ 64 + d_head.val - k.val := by
   rw [u128_wrapping_sub_val]; have : (2 ^ 128 - k.val + d_head.val) % 2 ^ 128 = 2 ^ 128 + d_head.val - k.val := by omega
   rw [this]; omega
  have hdiv2_eq : (uN dividend2 : Int) =
    (U : Int) - (qhat1.val : Int) * (V : Int) * (B_idx : Int) + (2 : Int) ^ (64 * (index.val + n.val + 1)) := by
   rw [ht_lo_val, hc1_0] at hhead_eq
   have hpow : (2 : Int) ^ (64 * (index.val + n.val + 1)) = (2 : Int) ^ 64 * (2 : Int) ^ (64 * (index.val + n.val)) := by
    rw [← pow_add]; congr 1; omega
   rw [hpow]
   have : ((2 ^ 64 + d_head.val - k.val : Nat) : Int) - ((d_head.val : Int) - (k.val : Int)) = (2 : Int) ^ 64 := by
    omega
   rw [this] at hhead_eq
   simpa only [Nat.cast_zero, zero_mul, zero_add] using hhead_eq
  have hdiv3_eq : (uN dividend3 : Int) + (k1.val : Int) * (2 : Int) ^ (64 * (index.val + n.val)) =
    (U : Int) - (qhat2.val : Int) * (V : Int) * (B_idx : Int) + (2 : Int) ^ (64 * (index.val + n.val + 1)) := by
   have hq1_eq : (qhat1.val : Int) = (qhat2.val : Int) + 1 := by
    change 1 ≤ qhat1.val at hq1_ge1; omega
   have hB_int : (B_idx : Int) = (2 : Int) ^ (64 * index.val) := by
    rw [hB_idx_def]; simp only [Nat.cast_pow, Nat.cast_ofNat]
   rw [← hB_int] at hloop2_eq
   linarith only [hloop2_eq, hdiv2_eq, show (qhat1.val : Int) * (V : Int) * (B_idx : Int) =
    (qhat2.val : Int) * (V : Int) * (B_idx : Int) + (V : Int) * (B_idx : Int) by rw [hq1_eq]; ring]
  have hi11_val : i11.val = 2 ^ 64 + d_head.val - k.val := by
   have h1 := (get_word_u128_ok dividend3 i8 i11 hi11).2; rw [h1, hi8_val, hloop2_out (index.val + n.val) (by omega) (Or.inr (le_refl _))]; rw [ite_eq_right_iff.mpr (fun h' => absurd h' hi_ne4)] at hupd_head; obtain ⟨j8, hj8, hupd_head⟩ := bOk hupd_head
   have hj8_val : j8.val = index.val + n.val := uAdd hj8; obtain ⟨j9, hj9, hupd_head⟩ := bOk hupd_head; have hj9_val : j9.val = 2 ^ 64 + d_head.val - k.val := by rw [lo_ok _ j9 hj9, ht_lo_val]
   obtain ⟨d3', hd3', hupd_head⟩ := bOk hupd_head; simp only [ok.injEq, Prod.mk.injEq] at hupd_head; rw [← hupd_head.1]; have hw := (uWOk dividend1 d3' j8 j9 hd3').2 (index.val + n.val) (by omega); rw [hw, ite_eq_left_iff.mpr (by omega), hj9_val]
  have hdiv2_lt : uN dividend2 < 2 ^ (64 * (index.val + n.val + 1)) := by
   have hdiv2_hi : ∀ j, index.val + n.val < j → j < 4 → uW dividend2 j = 0 := by
    intro j hj1 hj2
    rw [ite_eq_right_iff.mpr (fun h' => absurd h' hi_ne4)] at hupd_head; obtain ⟨j8, hj8, hupd_head⟩ := bOk hupd_head; have hj8_val : j8.val = index.val + n.val := uAdd hj8
    obtain ⟨j9, _, hupd_head⟩ := bOk hupd_head; obtain ⟨d3', hd3', hupd_head⟩ := bOk hupd_head; simp only [ok.injEq, Prod.mk.injEq] at hupd_head
    rw [← hupd_head.1, (uWOk dividend1 d3' j8 j9 hd3').2 j hj2,
      ite_eq_right_iff.mpr (by omega), hloop1_out j hj2 (Or.inr (by omega)), hU_hi_zero j hj1 hj2]
   have w0 := uWLt dividend2 0; have w1 := uWLt dividend2 1; have w2 := uWLt dividend2 2; have w3 := uWLt dividend2 3
   unfold uN
   rcases (show index.val + n.val = 2 ∨ index.val + n.val = 3 by omega) with hsum | hsum
   · rw [hsum, hdiv2_hi 3 (by omega) (by omega)]; omega
   · rw [hsum]; omega
  have hU_lt_q1V : U < qhat1.val * (V * B_idx) := by
   have hlt_i : (uN dividend2 : Int) < (2 : Int) ^ (64 * (index.val + n.val + 1)) := by exact_mod_cast hdiv2_lt
   have hU_i : (U : Int) < (qhat1.val : Int) * (V : Int) * (B_idx : Int) := by linarith only [hdiv2_eq, hlt_i]
   have hU_n : U < qhat1.val * V * B_idx := by exact_mod_cast hU_i
   linarith only [hU_n, show qhat1.val * (V * B_idx) = qhat1.val * V * B_idx by ring]
  have hq2_eq_qt : qhat2.val = qt := by
   have h1 : qhat1.val ≤ qt + 1 := by
    have hlt_mul : qhat1.val * (V * B_idx) < (qt + 2) * (V * B_idx) := by
     have hdm := Nat.div_add_mod U (V * B_idx); have hmod := Nat.mod_lt U hVB_pos
     have hU_lt_qt1 : U < (qt + 1) * (V * B_idx) := by
      rw [hqt_def]; nlinarith only [hdm, hmod]
     linarith only [hq1_upper, hU_lt_qt1, show (qt + 1) * (V * B_idx) + V * B_idx = (qt + 2) * (V * B_idx) by ring]
    have := Nat.lt_of_mul_lt_mul_right hlt_mul
    omega
   have h2 : qt < qhat1.val := by
    by_contra hge
    have : qhat1.val * (V * B_idx) ≤ U := by
     calc qhat1.val * (V * B_idx) ≤ qt * (V * B_idx) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ U := hqt_mul_le
    omega
   omega
  have hdiv3_hi : ∀ j, index.val + n.val < j → j < 4 → uW dividend3 j = 0 := by
   intro j hj1 hj2
   rw [hloop2_out j hj2 (Or.inr (by omega))]; rw [ite_eq_right_iff.mpr (fun h' => absurd h' hi_ne4)] at hupd_head; obtain ⟨j8, hj8, hupd_head⟩ := bOk hupd_head; have hj8_val : j8.val = index.val + n.val := uAdd hj8
   obtain ⟨j9, _, hupd_head⟩ := bOk hupd_head; obtain ⟨d3', hd3', hupd_head⟩ := bOk hupd_head; simp only [ok.injEq, Prod.mk.injEq] at hupd_head
   rw [← hupd_head.1, (uWOk dividend1 d3' j8 j9 hd3').2 j hj2,
     ite_eq_right_iff.mpr (by omega), hloop1_out j hj2 (Or.inr (by omega)), hU_hi_zero j hj1 hj2]
  have hdiv3_lt_hi : uN dividend3 < (i11.val + 1) * 2 ^ (64 * (index.val + n.val)) := by
   have hw_i : uW dividend3 (index.val + n.val) = i11.val := by
    have := (get_word_u128_ok dividend3 i8 i11 hi11).2; rw [hi8_val] at this; exact this.symm
   have w0 := uWLt dividend3 0; have w1 := uWLt dividend3 1; have w2 := uWLt dividend3 2
   unfold uN
   rcases (show index.val + n.val = 2 ∨ index.val + n.val = 3 by omega) with hsum | hsum
   ·
    rw [hsum, hdiv3_hi 3 (by omega) (by omega)]; rw [hsum] at hw_i; rw [hw_i]; omega
   ·
    rw [hsum]; rw [hsum] at hw_i; rw [hw_i]; omega
  have hsum_ge64 : 2 ^ 64 ≤ i11.val + k1.val := by
   by_contra hlt64
   have hle : i11.val + 1 + k1.val ≤ 2 ^ 64 := by omega
   have h1 : uN dividend3 + k1.val * 2 ^ (64 * (index.val + n.val)) <
     2 ^ (64 * (index.val + n.val + 1)) := by
    have hpow : 2 ^ (64 * (index.val + n.val + 1)) = 2 ^ 64 * 2 ^ (64 * (index.val + n.val)) := by
     rw [← Nat.pow_add]; congr 1; omega
    calc uN dividend3 + k1.val * 2 ^ (64 * (index.val + n.val))
      < (i11.val + 1) * 2 ^ (64 * (index.val + n.val)) + k1.val * 2 ^ (64 * (index.val + n.val)) :=
       Nat.add_lt_add_right hdiv3_lt_hi _
     _ = (i11.val + 1 + k1.val) * 2 ^ (64 * (index.val + n.val)) := by ring
     _ ≤ 2 ^ 64 * 2 ^ (64 * (index.val + n.val)) := Nat.mul_le_mul_right _ hle
     _ = 2 ^ (64 * (index.val + n.val + 1)) := hpow.symm
   have h1_int : (uN dividend3 : Int) + (k1.val : Int) * (2 : Int) ^ (64 * (index.val + n.val)) <
     (2 : Int) ^ (64 * (index.val + n.val + 1)) := by exact_mod_cast h1
   have hge_int : (qhat2.val : Int) * (V : Int) * (B_idx : Int) ≤ (U : Int) := by
    rw [hq2_eq_qt]; exact_mod_cast (by linarith only [hqt_mul_le, show qt * (V * B_idx) = qt * V * B_idx by ring] : qt * V * B_idx ≤ U)
   linarith only [hdiv3_eq, h1_int, hge_int]
  have hi13_val : i13.val = i11.val + k1.val - 2 ^ 64 := by
   rw [lo_ok _ i13 hi13, u128_wrapping_add_val]; have hlt128 : i11.val + k1.val < 2 ^ 128 := by omega
   rw [Nat.mod_eq_of_lt hlt128]
   omega
  have hdiv5_w := (uWOk dividend3 div5 i8 i13 hdiv5).2; have hupd5 := u256ToNat_update_int dividend3 div5 i8.val i13.val (by rw [hi8_val]; omega) hdiv5_w
  have hw3_i : uW dividend3 (index.val + n.val) = i11.val := by
   have := (get_word_u128_ok dividend3 i8 i11 hi11).2; rw [hi8_val] at this; exact this.symm
  rw [hi8_val, hw3_i] at hupd5
  have hdiv5_int : (uN div5 : Int) = (U : Int) - (qhat2.val : Int) * (V : Int) * (B_idx : Int) := by
   have hpow : (2 : Int) ^ (64 * (index.val + n.val + 1)) = (2 : Int) ^ 64 * (2 : Int) ^ (64 * (index.val + n.val)) := by
    rw [← pow_add]; congr 1; omega
   have hdiff : ((i13.val : Int) - (i11.val : Int)) = (k1.val : Int) - (2 : Int) ^ 64 := by
    rw [hi13_val]; omega
   rw [hdiff] at hupd5; rw [hpow] at hdiv3_eq
   linarith only [hupd5, hdiv3_eq]
  have hqlo_val : qlo.val = qhat2.val := by
   rw [lo_ok qhat2 qlo hqlo, Nat.mod_eq_of_lt (by omega)]
  have hq'_w := (uWOk quotient q' index qlo hq').2
  have hq'_idx : uW q' index.val = qhat2.val := by
   rw [hq'_w index.val (by omega), ite_eq_left_iff.mpr (fun h => absurd rfl h), hqlo_val]
  have hdiv5_nat : uN div5 + qhat2.val * B_idx * V = U := by
   have : (uN div5 : Int) + (qhat2.val : Int) * (B_idx : Int) * (V : Int) = (U : Int) := by
    linarith only [hdiv5_int, show (qhat2.val : Int) * (V : Int) * (B_idx : Int) = (qhat2.val : Int) * (B_idx : Int) * (V : Int) by ring]
   exact_mod_cast this
  refine ⟨fun j hj hne => by rw [hq'_w j hj, ite_eq_right_iff.mpr (fun h => absurd h hne)], ?_, ?_⟩
  ·
   rw [hc1_0, hq'_idx, zero_mul, zero_add, ← hB_idx_def]
   exact hdiv5_nat
  ·
   rw [hc1_0, zero_mul, zero_add, ← hB_idx_def]; have hdm := Nat.div_add_mod U (V * B_idx); have hmod := Nat.mod_lt U hVB_pos; rw [hq2_eq_qt] at hdiv5_nat
   have : uN div5 = U % (V * B_idx) := by
    rw [hqt_def] at hdiv5_nat
    linarith only [hdm, hdiv5_nat, show (U / (V * B_idx)) * B_idx * V = (V * B_idx) * (U / (V * B_idx)) by ring]
   rw [this]; exact hmod
 ·
  rename_i hk_le
  have hk_le_val : k.val ≤ d_head.val := Nat.not_lt.mp hk_le; obtain ⟨qlo, hqlo, h⟩ := bOk h; obtain ⟨q', hq', h⟩ := bOk h; simp only [ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
  have ht_lo_val : (core.num.U128.wrapping_sub d_head k).val % 2 ^ 64 = d_head.val - k.val := by
   rw [u128_wrapping_sub_val]; have : (2 ^ 128 - k.val + d_head.val) % 2 ^ 128 = d_head.val - k.val := by omega
   rw [this]; exact Nat.mod_eq_of_lt (by omega)
  have hrem_int : (carry1.val : Int) * (2 : Int) ^ 256 + (uN dividend2 : Int) =
    (U : Int) - (qhat1.val : Int) * (V : Int) * (B_idx : Int) := by
   rw [ht_lo_val] at hhead_eq; have : ((d_head.val - k.val : Nat) : Int) - ((d_head.val : Int) - (k.val : Int)) = 0 := by omega
   rw [this, zero_mul, add_zero] at hhead_eq
   exact hhead_eq
  have hrem_nat : carry1.val * 2 ^ 256 + uN dividend2 + qhat1.val * B_idx * V = U := by
   have : (carry1.val : Int) * (2 : Int) ^ 256 + (uN dividend2 : Int) +
     (qhat1.val : Int) * (B_idx : Int) * (V : Int) = (U : Int) := by
    linarith only [hrem_int, show (qhat1.val : Int) * (V : Int) * (B_idx : Int) = (qhat1.val : Int) * (B_idx : Int) * (V : Int) by ring]
   exact_mod_cast this
  have hqlo_val : qlo.val = qhat1.val := by
   rw [lo_ok qhat1 qlo hqlo, Nat.mod_eq_of_lt hq1_lt]
  have hq'_w := (uWOk quotient q' index qlo hq').2
  have hq'_idx : uW q' index.val = qhat1.val := by
   rw [hq'_w index.val (by omega), ite_eq_left_iff.mpr (fun h => absurd rfl h), hqlo_val]
  have hq1_eq_qt : qhat1.val = qt := by
   have hle_U : qhat1.val * (V * B_idx) ≤ U := by
    linarith only [hrem_nat, show qhat1.val * (V * B_idx) = qhat1.val * B_idx * V by ring]
   have hle_qt : qhat1.val ≤ qt := by rw [hqt_def]; exact (Nat.le_div_iff_mul_le hVB_pos).mpr hle_U
   omega
  refine ⟨fun j hj hne => by rw [hq'_w j hj, ite_eq_right_iff.mpr (fun h => absurd h hne)], ?_, ?_⟩
  · rw [hq'_idx, ← hB_idx_def]; exact hrem_nat
  ·
   rw [← hB_idx_def]; have hdm := Nat.div_add_mod U (V * B_idx); have hmod := Nat.mod_lt U hVB_pos; rw [hq1_eq_qt] at hrem_nat
   have : carry1.val * 2 ^ 256 + uN dividend2 = U % (V * B_idx) := by
    rw [hqt_def] at hrem_nat
    linarith only [hdm, hrem_nat, show (U / (V * B_idx)) * B_idx * V = (V * B_idx) * (U / (V * B_idx)) by ring]
   rw [this]; exact hmod
private theorem div_loop1_ok
  (divisor dividend0 q0 dividend_f q_f : U256)
  (n k_end : Std.Usize) (carry0 : Std.U64)
  (hn_ge : 2 ≤ n.val) (hk_bound : k_end.val + n.val ≤ 5) (hk_pos : 1 ≤ k_end.val)
  (hdiv_hi : ∀ j, n.val ≤ j → j < 4 → uW divisor j = 0)
  (hnorm : 2 ^ 63 ≤ uW divisor (n.val - 1))
  (hq0_zero : ∀ j < 4, uW q0 j = 0)
  (hU_lt : carry0.val * 2 ^ 256 + uN dividend0 < uN divisor * 2 ^ (64 * k_end.val))
  (h : math.u256_math.U256Muldiv.div_loop1
   { iter := core.ops.range.Range.mk 0#usize k_end } divisor dividend0 q0 n carry0 =
   ok (dividend_f, q_f)) :
  uN q_f * uN divisor + uN dividend_f =
   carry0.val * 2 ^ 256 + uN dividend0 ∧
  uN dividend_f < uN divisor := by
 unfold math.u256_math.U256Muldiv.div_loop1 at h
 exact loop_ok_induction
  (fun (iter1, div1, q1, c1) =>
   math.u256_math.U256Muldiv.div_loop1.body divisor n iter1 div1 q1 c1)
  (fun (iter, div_cur, q_cur, c_cur) =>
   (rangeStart iter.iter).val = 0 ∧ (rangeEnd iter.iter).val ≤ k_end.val ∧
   (∀ j < (rangeEnd iter.iter).val, uW q_cur j = 0) ∧
   uN q_cur * uN divisor + (c_cur.val * 2 ^ 256 + uN div_cur) =
    carry0.val * 2 ^ 256 + uN dividend0 ∧
   c_cur.val * 2 ^ 256 + uN div_cur < uN divisor * 2 ^ (64 * (rangeEnd iter.iter).val))
  (fun (div_end, q_end) =>
   uN q_end * uN divisor + uN div_end =
    carry0.val * 2 ^ 256 + uN dividend0 ∧
   uN div_end < uN divisor)
  (fun (iter, _, _, _) => (rangeEnd iter.iter).val)
  (by
   rintro ⟨iter, div_cur, q_cur, c_cur⟩ r ⟨hs0, he_le, hq_lo, hsum, hlt_rem⟩ hbody
   unfold math.u256_math.U256Muldiv.div_loop1.body at hbody
   obtain ⟨⟨o, iter1⟩, hnext, hbody'⟩ := bOk hbody
   rcases rev_range_next_ok iter o iter1 hnext with
    ⟨hlt, ⟨v, rfl, hv1, hs1, he1⟩⟩ | ⟨hge, rfl, rfl⟩
   ·
    obtain ⟨⟨⟨q_nxt, div_nxt⟩, c_nxt⟩, hdl, hbody'⟩ := bOk hbody'; simp only [uncurry_apply_pair, ok.injEq] at hbody'; subst hbody'; have hv_lt : v.val + n.val ≤ 4 := by omega
    rw [← hv1] at hlt_rem
    obtain ⟨hq_other, hdl_eq, hdl_lt⟩ :=
     div_loop_ok v n div_cur div_nxt divisor q_cur q_nxt c_cur c_nxt
      hn_ge hv_lt hdiv_hi hnorm hlt_rem hdl
    have hq_upd : uN q_nxt = uN q_cur + uW q_nxt v.val * 2 ^ (64 * v.val) := by
     have hq_v0 : uW q_cur v.val = 0 := hq_lo v.val (by omega)
     have hw : ∀ j < 4, uW q_nxt j = if j = v.val then uW q_nxt v.val else uW q_cur j := by
      intro j hj
      by_cases hjv : j = v.val
      · subst hjv; simp
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hjv)]; exact hq_other j hj hjv
     have hint := u256ToNat_update_int q_cur q_nxt v.val (uW q_nxt v.val) (by omega) hw; rw [hq_v0] at hint; simp only [Nat.cast_zero, sub_zero] at hint
     have : (uN q_nxt : Int) = (uN q_cur : Int) + (uW q_nxt v.val : Int) * (2 : Int) ^ (64 * v.val) := by
      linarith only [hint]
     exact_mod_cast this
    refine ⟨⟨by rw [hs1, hs0], by omega, fun j hj => ?_, ?_, by rw [he1]; exact hdl_lt⟩,
     by dsimp only; omega⟩
    ·
     rw [hq_other j (by omega) (by omega)]
     exact hq_lo j (by omega)
    ·
     rw [hq_upd]
     have h1 : (uN q_cur + uW q_nxt v.val * 2 ^ (64 * v.val)) * uN divisor +
       (c_nxt.val * 2 ^ 256 + uN div_nxt) =
       uN q_cur * uN divisor +
       (c_nxt.val * 2 ^ 256 + uN div_nxt + uW q_nxt v.val * 2 ^ (64 * v.val) * uN divisor) := by
      ring
     rw [h1, hdl_eq, hsum]
   ·
    have h' := Result.ok_injective hbody'; subst h'; dsimp only; have he0 : (rangeEnd iter1.iter).val = 0 := by omega
    rw [he0] at hlt_rem; simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one] at hlt_rem
    have hc0 : c_cur.val = 0 := by
     have hd_lt := uNLt divisor
     by_contra hne
     have h1 : 1 ≤ c_cur.val := by omega
     have h2 : 2 ^ 256 ≤ c_cur.val * 2 ^ 256 := Nat.le_mul_of_pos_left _ h1
     omega
    rw [hc0, zero_mul, zero_add] at hsum hlt_rem
    exact ⟨hsum, hlt_rem⟩)
  ({ iter := core.ops.range.Range.mk 0#usize k_end }, dividend0, q0, carry0) (dividend_f, q_f)
  ⟨by simp [rangeStart], by simp [rangeEnd], fun j hj => hq0_zero j (by simp only [rangeEnd] at hj; omega),
   by
    have hq0 : uN q0 = 0 := by
     unfold uN
     rw [hq0_zero 0 (by omega), hq0_zero 1 (by omega), hq0_zero 2 (by omega), hq0_zero 3 (by omega)]
     norm_num
    rw [hq0, zero_mul, zero_add],
   by simpa [rangeEnd] using hU_lt⟩ h
private theorem u256_div_ok (self divisor q r : U256) (return_remainder : Bool)
  (h : math.u256_math.U256Muldiv.div self divisor return_remainder = ok (q, r)) :
  0 < uN divisor ∧
  uN q = uN self / uN divisor ∧
  (return_remainder = true → uN r = uN self % uN divisor) := by
 unfold math.u256_math.U256Muldiv.div at h
 obtain ⟨dividend, hcopy, h1⟩ := bOk h; have hdiv_eq : dividend = self := u256_copy_ok self dividend hcopy; rw [hdiv_eq] at h1; obtain ⟨q0, hq0, h1⟩ := bOk h1; obtain ⟨hq0_nat, hq0_0, hq0_1, hq0_2, hq0_3⟩ := u256_new_ok 0#u128 0#u128 q0 hq0
 have hq0_zero : ∀ j < 4, uW q0 j = 0 := by
  intro j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · simpa using hq0_0
  · simpa using hq0_1
  · simpa using hq0_2
  · simpa using hq0_3
 have hq0_nat0 : uN q0 = 0 := by simpa using hq0_nat
 obtain ⟨m, hm, h1⟩ := bOk h1; obtain ⟨n, hn, h1⟩ := bOk h1; obtain ⟨_, hassert, h1⟩ := bOk h1
 have hn_ne0 : n.val ≠ 0 := by
  rw [massert_ok] at hassert
  intro hz; apply hassert; exact UScalar.eq_of_val_eq hz
 obtain ⟨hm_le, hm_hi, hm_pos⟩ := u256_num_words_ok self m hm; obtain ⟨hn_le, hn_hi, hn_pos⟩ := u256_num_words_ok divisor n hn; obtain ⟨hm_lt, hm_ge⟩ := u256_num_words_bounds self m hm; obtain ⟨hn_lt, hn_ge⟩ := u256_num_words_bounds divisor n hn
 have hdiv_pos : 0 < uN divisor := by
  have hge := hn_ge (by omega); have : 0 < 2 ^ (64 * (n.val - 1)) := by positivity
  omega
 split at h1
 ·
  rename_i hm0
  simp only [ok.injEq, Prod.mk.injEq] at h1
  rcases h1 with ⟨rfl, rfl⟩
  have hm0_val : m.val = 0 := by rw [hm0]; rfl
  have hself0 : uN self = 0 := by rw [hm0_val] at hm_lt; omega
  rw [hq0_nat0, hself0]
  exact ⟨hdiv_pos, by simp, fun _ => by simp⟩
 ·
  rename_i hm_ne0
  have hm_pos_val : 0 < m.val := by
   have : m.val ≠ 0 := fun hz => hm_ne0 (UScalar.eq_of_val_eq hz)
   omega
  split at h1
  ·
   rename_i hlt_mn
   have hself_lt_div : uN self < uN divisor := by
    have hlt_mn' : m.val < n.val := hlt_mn
    have hpow : 2 ^ (64 * m.val) ≤ 2 ^ (64 * (n.val - 1)) :=
     Nat.pow_le_pow_right (by omega) (by omega)
    exact lt_of_lt_of_le hm_lt (Nat.le_trans hpow (hn_ge (by omega)))
   cases return_remainder with
   | true =>
    simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    exact ⟨hdiv_pos, by rw [hq0_nat0, Nat.div_eq_of_lt hself_lt_div],
     fun _ => (Nat.mod_eq_of_lt hself_lt_div).symm⟩
   | false =>
    simp only [bf, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    exact ⟨hdiv_pos, by rw [hq0_nat0, Nat.div_eq_of_lt hself_lt_div], fun hc => by cases hc⟩
  ·
   rename_i hge_mn
   have hn_le_m : n.val ≤ m.val := Nat.not_lt.mp hge_mn
   split at h1
   ·
    rename_i hm_lt3
    obtain ⟨r_self, hr_self, h1⟩ := bOk h1; obtain ⟨self128, hself128, h1⟩ := bOk h1; obtain ⟨r_div, hr_div, h1⟩ := bOk h1; obtain ⟨div128, hdiv128, h1⟩ := bOk h1; obtain ⟨q128, hq128, h1⟩ := bOk h1
    have hself_ok : r_self = Ok self128 := by
     cases r_self with
     | Ok v =>
      unfold core.result.Result.unwrap at hself128
      simp only [ok.injEq] at hself128; subst hself128; rfl
     | Err e =>
      unfold core.result.Result.unwrap at hself128
      simp at hself128
    have hdiv_ok : r_div = Ok div128 := by
     cases r_div with
     | Ok v =>
      unfold core.result.Result.unwrap at hdiv128
      simp only [ok.injEq] at hdiv128; subst hdiv128; rfl
     | Err e =>
      unfold core.result.Result.unwrap at hdiv128
      simp at hdiv128
    rw [hself_ok] at hr_self; rw [hdiv_ok] at hr_div; have hself_eq : uN self = self128.val := u256_try_into_u128_ok self self128 hr_self; have hdiv_eq' : uN divisor = div128.val := u256_try_into_u128_ok divisor div128 hr_div; have hq128_val : q128.val = self128.val / div128.val := (uDiv hq128).2
    cases return_remainder with
    | true =>
     simp only [↓reduceIte] at h1; obtain ⟨rem128, hrem128, h1⟩ := bOk h1; obtain ⟨um, hum, h1⟩ := bOk h1; obtain ⟨um1, hum1, h1⟩ := bOk h1; simp only [ok.injEq, Prod.mk.injEq] at h1
     rcases h1 with ⟨rfl, rfl⟩
     have hrem128_val : rem128.val = self128.val % div128.val := (uRem hrem128).2; have hum_val : uN um = q128.val := by simpa using (u256_new_ok 0#u128 q128 um hum).1
     have hum1_val : uN um1 = rem128.val := by simpa using (u256_new_ok 0#u128 rem128 um1 hum1).1
     exact ⟨hdiv_pos, by rw [hum_val, hq128_val, hself_eq, hdiv_eq'],
      fun _ => by rw [hum1_val, hrem128_val, hself_eq, hdiv_eq']⟩
    | false =>
     simp only [bf, ↓reduceIte] at h1; obtain ⟨um, hum, h1⟩ := bOk h1; simp only [ok.injEq, Prod.mk.injEq] at h1
     rcases h1 with ⟨rfl, rfl⟩
     have hum_val : uN um = q128.val := by simpa using (u256_new_ok 0#u128 q128 um hum).1
     exact ⟨hdiv_pos, by rw [hum_val, hq128_val, hself_eq, hdiv_eq'], fun hc => by cases hc⟩
   ·
    rename_i hm_ge3
    split at h1
    ·
     rename_i hn1
     have hn1_val : n.val = 1 := by rw [hn1]; rfl
     obtain ⟨iter0, hiter0, h1⟩ := bOk h1
     unfold core.iter.traits.iterator.Iterator.rev.trait_default at hiter0
     have hiter0' := Result.ok_injective hiter0; subst hiter0'; obtain ⟨⟨q1, k1⟩, hdl0, h1⟩ := bOk h1; simp only [uncurry_apply_pair] at h1
     have hd0_pos : 0 < uW divisor 0 := by
      have := hn_pos (by omega); rw [hn1_val] at this; exact this
     have hd_hi1 : ∀ j, 1 ≤ j → j < 4 → uW divisor j = 0 := by
      intro j hj1 hj2; exact hn_hi j (by omega) hj2
     obtain ⟨heq, hlt⟩ := div_loop0_ok divisor self q0 q1 m k1 hm_le hd0_pos hd_hi1 hm_hi hq0_zero hdl0
     have hq1_eq : uN q1 = uN self / uN divisor := by
      rw [← heq, Nat.mul_comm (uN q1), Nat.mul_add_div hdiv_pos, Nat.div_eq_of_lt hlt, add_zero]
     have hk1_eq : k1.val = uN self % uN divisor := by
      rw [← heq, Nat.mul_comm (uN q1), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
     cases return_remainder with
     | true =>
      simp only [↓reduceIte] at h1; obtain ⟨um, hum, h1⟩ := bOk h1; simp only [ok.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      have hum_val : uN um = k1.val := by simpa using (u256_new_ok 0#u128 k1 um hum).1
      exact ⟨hdiv_pos, hq1_eq, fun _ => by rw [hum_val, hk1_eq]⟩
     | false =>
      simp only [bf, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      exact ⟨hdiv_pos, hq1_eq, fun hc => by cases hc⟩
    ·
     rename_i hn_ne1
     have hn_ge2 : 2 ≤ n.val := by
      have : n.val ≠ 1 := fun h1' => hn_ne1 (UScalar.eq_of_val_eq h1')
      omega
     obtain ⟨i_n1, hi_n1, h1⟩ := bOk h1
     have hi_n1_val : i_n1.val = n.val - 1 := by
      have := (uSub hi_n1).2; change i_n1.val = n.val - 1 at this; exact this
     obtain ⟨w_div_hi, hw_div_hi, h1⟩ := bOk h1
     have hw_div_hi_val : w_div_hi.val = uW divisor (n.val - 1) := by
      rw [(gW divisor i_n1 w_div_hi hw_div_hi).2, hi_n1_val]
     obtain ⟨s, hs, h1⟩ := bOk h1; simp only [lift, ok.injEq] at hs; subst hs; obtain ⟨hs_lt, hs_lo, hs_hi⟩ := u64_leading_zeros_spec w_div_hi (by rw [hw_div_hi_val]; exact hn_pos (by omega)); obtain ⟨i_m1, hi_m1, h1⟩ := bOk h1
     have hi_m1_val : i_m1.val = m.val - 1 := by
      have := (uSub hi_m1).2; change i_m1.val = m.val - 1 at this; exact this
     obtain ⟨w_self_hi, hw_self_hi, h1⟩ := bOk h1
     have hw_self_hi_val : w_self_hi.val = uW self (m.val - 1) := by
      rw [(gW self i_m1 w_self_hi hw_self_hi).2, hi_m1_val]
     obtain ⟨b, hb, h1⟩ := bOk h1; simp only [lift, ok.injEq] at hb; subst hb; obtain ⟨hb_lt, hb_lo, hb_hi⟩ := u64_leading_zeros_spec w_self_hi (by rw [hw_self_hi_val]; exact hm_pos hm_pos_val); obtain ⟨⟨div1, carry0⟩, hcarry, h1⟩ := bOk h1; simp only [uncurry_apply_pair] at h1
     have hcarry_spec : div1 = self ∧
       carry0.val = if (core.num.U64.leading_zeros w_div_hi).val = 0 then 0
        else uW self 3 / 2 ^ (64 - (core.num.U64.leading_zeros w_div_hi).val) := by
      set s0 := core.num.U64.leading_zeros w_div_hi
      set b0 := core.num.U64.leading_zeros w_self_hi
      by_cases hm4 : m.val = 4
      ·
       have hm4' : m = math.u256_math.NUM_WORDS := UScalar.eq_of_val_eq (by rw [hm4, nwC]); rw [ite_eq_left_iff.mpr (fun h' => absurd hm4' h')] at hcarry
       by_cases hbs : b0.val < s0.val
       ·
        have hbs' : b0 < s0 := hbs; rw [ite_eq_left_iff.mpr (fun h' => absurd hbs' h')] at hcarry; obtain ⟨i4, hi4, hcarry⟩ := bOk hcarry; obtain ⟨_, hi4_val⟩ := aIdx self i_m1 i4 hi4; obtain ⟨i5, hi5, hcarry⟩ := bOk hcarry
        have hi5_val : i5.val = 64 - s0.val := by
         have hsub := (uSub hi5).2; have : math.u256_math.U64_RESOLUTION.val = 64 := by simp [math.u256_math.U64_RESOLUTION]
         omega
        obtain ⟨c1, hc1, hcarry⟩ := bOk hcarry
        have hc1_val : c1.val = i4.val / 2 ^ (64 - s0.val) := by
         rw [(u64_shr_ok i4 i5 c1 hc1).2, hi5_val]
        simp only [ok.injEq, Prod.mk.injEq] at hcarry
        rcases hcarry with ⟨rfl, rfl⟩
        have hs0_ne : s0.val ≠ 0 := by omega
        refine ⟨rfl, ?_⟩
        rw [ite_eq_right_iff.mpr (fun h' => absurd h' hs0_ne), hc1_val, hi4_val, hi_m1_val, hm4]
       ·
        have hbs' : ¬ (b0 < s0) := hbs; rw [ite_eq_right_iff.mpr (fun h' => absurd h' hbs')] at hcarry; simp only [ok.injEq, Prod.mk.injEq] at hcarry
        rcases hcarry with ⟨rfl, rfl⟩
        refine ⟨rfl, ?_⟩
        by_cases hs0_0 : s0.val = 0
        · rw [ite_eq_left_iff.mpr (fun h' => absurd hs0_0 h')]; rfl
        ·
         rw [ite_eq_right_iff.mpr (fun h' => absurd h' hs0_0)]; have hle : s0.val ≤ b0.val := by omega
         have hw3_lt : uW self 3 < 2 ^ (64 - s0.val) := by
          have h1 : w_self_hi.val * 2 ^ b0.val < 2 ^ 64 := hb_hi
          have hpow : 2 ^ 64 = 2 ^ (64 - s0.val) * 2 ^ s0.val := by
           rw [← Nat.pow_add]; congr 1; omega
          have h2 : w_self_hi.val * 2 ^ s0.val < 2 ^ (64 - s0.val) * 2 ^ s0.val := by
           calc w_self_hi.val * 2 ^ s0.val ≤ w_self_hi.val * 2 ^ b0.val :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hle)
            _ < 2 ^ 64 := h1
            _ = 2 ^ (64 - s0.val) * 2 ^ s0.val := hpow
          have h3 := Nat.lt_of_mul_lt_mul_right h2; rw [hw_self_hi_val, hm4] at h3; exact h3
         exact (Nat.div_eq_of_lt hw3_lt).symm
      ·
       have hm4' : m ≠ math.u256_math.NUM_WORDS := fun he => hm4 (by rw [he, nwC]); rw [ite_eq_right_iff.mpr (fun h' => absurd h' hm4')] at hcarry; simp only [ok.injEq, Prod.mk.injEq] at hcarry
       rcases hcarry with ⟨rfl, rfl⟩
       refine ⟨rfl, ?_⟩
       have hw3_0 : uW self 3 = 0 := hm_hi 3 (by omega) (by omega)
       split <;> simp [hw3_0]
     obtain ⟨hdiv1_eq, hcarry0_val⟩ := hcarry_spec; rw [hdiv1_eq] at h1; obtain ⟨div2, hshl_div, h1⟩ := bOk h1; obtain ⟨divisor1, hshl_d, h1⟩ := bOk h1
     have hdiv2_eq : uN div2 + carry0.val * 2 ^ 256 = uN self * 2 ^ (core.num.U64.leading_zeros w_div_hi).val := by
      have := u256_shift_left_small_ok self div2 _ hs_lt hshl_div; rw [← hcarry0_val] at this; exact this
     have hdivisor1_eq : uN divisor1 = uN divisor * 2 ^ (core.num.U64.leading_zeros w_div_hi).val := by
      have hsh := u256_shift_left_small_ok divisor divisor1 _ hs_lt hshl_d
      have htop0 : (if (core.num.U64.leading_zeros w_div_hi).val = 0 then 0
        else uW divisor 3 / 2 ^ (64 - (core.num.U64.leading_zeros w_div_hi).val)) = 0 := by
       split
       · rfl
       ·
        rename_i hs_ne0
        by_cases hn4 : n.val = 4
        ·
         have hw3_lt : uW divisor 3 < 2 ^ (64 - (core.num.U64.leading_zeros w_div_hi).val) := by
          have hpow : 2 ^ 64 = 2 ^ (64 - (core.num.U64.leading_zeros w_div_hi).val) *
            2 ^ (core.num.U64.leading_zeros w_div_hi).val := by
           rw [← Nat.pow_add]; congr 1; omega
          have hlt : w_div_hi.val * 2 ^ (core.num.U64.leading_zeros w_div_hi).val <
            2 ^ (64 - (core.num.U64.leading_zeros w_div_hi).val) *
            2 ^ (core.num.U64.leading_zeros w_div_hi).val := by rw [← hpow]; exact hs_hi
          have := Nat.lt_of_mul_lt_mul_right hlt; rw [hw_div_hi_val, hn4] at this; exact this
         exact Nat.div_eq_of_lt hw3_lt
        · rw [hn_hi 3 (by omega) (by omega)]; simp
      rw [htop0, zero_mul, add_zero] at hsh
      exact hsh
     have hdivisor1_lt : uN divisor1 < 2 ^ (64 * n.val) := by
      rw [hdivisor1_eq]
      have h1 : uN divisor < (w_div_hi.val + 1) * 2 ^ (64 * (n.val - 1)) := by
       have hwb := u256_high_words_bounds divisor 0 n.val hn_ge2 hn_le
        (fun j hj1 hj2 => hn_hi j (by omega) hj2) (fun _ => rfl)
       have h2 := hwb.2
       have hd_hi0 : (if n.val = 4 then 0 else uW divisor n.val) = 0 := by
        split
        · rfl
        · rename_i hne; exact hn_hi n.val (le_refl _) (by omega)
       rw [hd_hi0] at h2
       have hpow : 2 ^ (64 * (n.val - 1)) = 2 ^ 64 * 2 ^ (64 * (n.val - 2)) :=
        pow64_mul (n.val - 1) 1 (n.val - 2) (by omega)
       have hw2 := uWLt divisor (n.val - 2)
       have hle : uW divisor (n.val - 1) * 2 ^ 64 + uW divisor (n.val - 2) + 1 ≤
         (uW divisor (n.val - 1) + 1) * 2 ^ 64 := by omega
       rw [hw_div_hi_val]
       calc uN divisor
         < (uW divisor (n.val - 1) * 2 ^ 64 + uW divisor (n.val - 2) + 1) *
           2 ^ (64 * (n.val - 2)) := by simpa using h2
        _ ≤ (uW divisor (n.val - 1) + 1) * 2 ^ 64 * 2 ^ (64 * (n.val - 2)) :=
           Nat.mul_le_mul_right _ hle
        _ = (uW divisor (n.val - 1) + 1) * 2 ^ (64 * (n.val - 1)) := by rw [hpow]; ring
      have hpow_n : 2 ^ (64 * n.val) = 2 ^ 64 * 2 ^ (64 * (n.val - 1)) :=
       pow64_mul n.val 1 (n.val - 1) (by omega)
      have hle_mul : (w_div_hi.val + 1) * 2 ^ (core.num.U64.leading_zeros w_div_hi).val ≤ 2 ^ 64 := by
       have hpow : 2 ^ 64 = 2 ^ (64 - (core.num.U64.leading_zeros w_div_hi).val) *
         2 ^ (core.num.U64.leading_zeros w_div_hi).val := by
        rw [← Nat.pow_add]; congr 1; omega
       have hlt' : w_div_hi.val < 2 ^ (64 - (core.num.U64.leading_zeros w_div_hi).val) :=
        Nat.lt_of_mul_lt_mul_right (by rw [← hpow]; exact hs_hi)
       rw [hpow]; exact Nat.mul_le_mul_right _ (by omega)
      calc uN divisor * 2 ^ (core.num.U64.leading_zeros w_div_hi).val
        < ((w_div_hi.val + 1) * 2 ^ (64 * (n.val - 1))) * 2 ^ (core.num.U64.leading_zeros w_div_hi).val :=
         Nat.mul_lt_mul_of_pos_right h1 (by positivity)
       _ = ((w_div_hi.val + 1) * 2 ^ (core.num.U64.leading_zeros w_div_hi).val) * 2 ^ (64 * (n.val - 1)) := by ring
       _ ≤ 2 ^ 64 * 2 ^ (64 * (n.val - 1)) := Nat.mul_le_mul_right _ hle_mul
       _ = 2 ^ (64 * n.val) := hpow_n.symm
     have hdivisor1_hi : ∀ j, n.val ≤ j → j < 4 → uW divisor1 j = 0 := by
      intro j hj1 hj2
      by_contra hne
      have h1 : 2 ^ (64 * j) ≤ uN divisor1 := by
       have hsub : uW divisor1 j * 2 ^ (64 * j) ≤ uN divisor1 := by
        unfold uN
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> omega
       exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) hsub
      have hpow : 2 ^ (64 * n.val) ≤ 2 ^ (64 * j) := Nat.pow_le_pow_right (by omega) (by omega)
      exact absurd (lt_of_lt_of_le hdivisor1_lt hpow) (Nat.not_lt.mpr h1)
     have hdivisor1_norm : 2 ^ 63 ≤ uW divisor1 (n.val - 1) := by
      have hge : 2 ^ 63 * 2 ^ (64 * (n.val - 1)) ≤ uN divisor1 := by
       rw [hdivisor1_eq]
       have hsub : w_div_hi.val * 2 ^ (64 * (n.val - 1)) ≤ uN divisor := by
        rw [hw_div_hi_val]
        unfold uN
        rcases (show n.val = 2 ∨ n.val = 3 ∨ n.val = 4 by omega) with h2 | h3 | h4
        · rw [h2]; norm_num; linarith only []
        · rw [h3]; norm_num; linarith only []
        · rw [h4]; norm_num
       calc 2 ^ 63 * 2 ^ (64 * (n.val - 1))
         ≤ (w_div_hi.val * 2 ^ (core.num.U64.leading_zeros w_div_hi).val) * 2 ^ (64 * (n.val - 1)) :=
          Nat.mul_le_mul_right _ hs_lo
        _ = (w_div_hi.val * 2 ^ (64 * (n.val - 1))) * 2 ^ (core.num.U64.leading_zeros w_div_hi).val := by ring
        _ ≤ uN divisor * 2 ^ (core.num.U64.leading_zeros w_div_hi).val :=
          Nat.mul_le_mul_right _ hsub
      by_contra hlt
      have hle : uW divisor1 (n.val - 1) + 1 ≤ 2 ^ 63 := by omega
      have hwb := u256_high_words_bounds divisor1 0 n.val hn_ge2 hn_le
       (fun j hj1 hj2 => hdivisor1_hi j (by omega) hj2) (fun _ => rfl)
      have h2 := hwb.2
      have hd_hi0 : (if n.val = 4 then 0 else uW divisor1 n.val) = 0 := by
       split
       · rfl
       · rename_i hne; exact hdivisor1_hi n.val (le_refl _) (by omega)
      rw [hd_hi0] at h2
      have hpow : 2 ^ (64 * (n.val - 1)) = 2 ^ 64 * 2 ^ (64 * (n.val - 2)) :=
       pow64_mul (n.val - 1) 1 (n.val - 2) (by omega)
      have hw2 := uWLt divisor1 (n.val - 2)
      have hlt2 : uN divisor1 < 2 ^ 63 * 2 ^ (64 * (n.val - 1)) := by
       calc uN divisor1
         < (uW divisor1 (n.val - 1) * 2 ^ 64 + uW divisor1 (n.val - 2) + 1) *
           2 ^ (64 * (n.val - 2)) := by simpa using h2
        _ ≤ (uW divisor1 (n.val - 1) + 1) * 2 ^ 64 * 2 ^ (64 * (n.val - 2)) :=
           Nat.mul_le_mul_right _ (by omega)
        _ = (uW divisor1 (n.val - 1) + 1) * 2 ^ (64 * (n.val - 1)) := by rw [hpow]; ring
        _ ≤ 2 ^ 63 * 2 ^ (64 * (n.val - 1)) := Nat.mul_le_mul_right _ hle
      exact absurd hlt2 (Nat.not_lt.mpr hge)
     obtain ⟨i4, hi4, h1⟩ := bOk h1; have hi4_val : i4.val = m.val - n.val := (uSub hi4).2; obtain ⟨i5, hi5, h1⟩ := bOk h1
     have hi5_val : i5.val = m.val - n.val + 1 := by
      have := uAdd hi5; change i5.val = i4.val + 1 at this; omega
     obtain ⟨iter0, hiter0, h1⟩ := bOk h1
     unfold core.iter.traits.iterator.Iterator.rev.trait_default at hiter0
     have hiter0' := Result.ok_injective hiter0; subst hiter0'; obtain ⟨⟨div3, q1⟩, hdl1, h1⟩ := bOk h1; simp only [uncurry_apply_pair] at h1
     have hU_init_lt : carry0.val * 2 ^ 256 + uN div2 < uN divisor1 * 2 ^ (64 * i5.val) := by
      rw [Nat.add_comm, hdiv2_eq, hdivisor1_eq]
      have hpow : 2 ^ (64 * m.val) = 2 ^ (64 * (n.val - 1)) * 2 ^ (64 * i5.val) :=
       pow64_mul m.val (n.val - 1) i5.val (by omega)
      have h1' : 2 ^ (64 * m.val) ≤ uN divisor * 2 ^ (64 * i5.val) := by
       rw [hpow]; exact Nat.mul_le_mul_right _ (hn_ge (by omega))
      calc uN self * 2 ^ (core.num.U64.leading_zeros w_div_hi).val
        < 2 ^ (64 * m.val) * 2 ^ (core.num.U64.leading_zeros w_div_hi).val :=
         Nat.mul_lt_mul_of_pos_right hm_lt (by positivity)
       _ ≤ (uN divisor * 2 ^ (64 * i5.val)) * 2 ^ (core.num.U64.leading_zeros w_div_hi).val :=
         Nat.mul_le_mul_right _ h1'
       _ = uN divisor * 2 ^ (core.num.U64.leading_zeros w_div_hi).val * 2 ^ (64 * i5.val) := by ring
     obtain ⟨hdl1_eq, hdl1_lt⟩ :=
      div_loop1_ok divisor1 div2 q0 div3 q1 n i5 carry0
       hn_ge2 (by omega) (by omega) hdivisor1_hi hdivisor1_norm hq0_zero hU_init_lt hdl1
     have hdiv3_mul : uN q1 * (uN divisor * 2 ^ (core.num.U64.leading_zeros w_div_hi).val) +
       uN div3 = uN self * 2 ^ (core.num.U64.leading_zeros w_div_hi).val := by
      rw [← hdivisor1_eq, ← hdiv2_eq, Nat.add_comm (uN div2), hdl1_eq]
     have hpow_s_pos : 0 < 2 ^ (core.num.U64.leading_zeros w_div_hi).val := by positivity
     have hdiv3_lt_scaled : uN div3 < uN divisor * 2 ^ (core.num.U64.leading_zeros w_div_hi).val := by
      rw [← hdivisor1_eq]; exact hdl1_lt
     have hdiv3_dvd : uN div3 % 2 ^ (core.num.U64.leading_zeros w_div_hi).val = 0 := by
      set P := 2 ^ (core.num.U64.leading_zeros w_div_hi).val
      have h1 : (uN q1 * uN divisor) * P + uN div3 = uN self * P := by
       linarith only [hdiv3_mul, show uN q1 * (uN divisor * P) = (uN q1 * uN divisor) * P by ring]
      have hmod := congrArg (· % P) h1; rw [Nat.mul_mod_left, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod] at hmod
      exact hmod
     have hdiv3_unscaled :
       uN q1 * uN divisor + uN div3 / 2 ^ (core.num.U64.leading_zeros w_div_hi).val =
        uN self ∧
       uN div3 / 2 ^ (core.num.U64.leading_zeros w_div_hi).val < uN divisor := by
      set P := 2 ^ (core.num.U64.leading_zeros w_div_hi).val
      have hdm := Nat.div_add_mod (uN div3) P; rw [hdiv3_dvd, add_zero] at hdm
      have hmul_eq : (uN q1 * uN divisor + uN div3 / P) * P = uN self * P := by
       calc (uN q1 * uN divisor + uN div3 / P) * P
         = uN q1 * (uN divisor * P) + P * (uN div3 / P) := by ring
        _ = uN q1 * (uN divisor * P) + uN div3 := by rw [hdm]
        _ = uN self * P := hdiv3_mul
      refine ⟨Nat.eq_of_mul_eq_mul_right hpow_s_pos hmul_eq, ?_⟩
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hdiv3_lt_scaled)
     have hq1_eq : uN q1 = uN self / uN divisor := by
      rw [← hdiv3_unscaled.1, Nat.mul_comm (uN q1), Nat.mul_add_div hdiv_pos,
        Nat.div_eq_of_lt hdiv3_unscaled.2, add_zero]
     have hr_eq : uN div3 / 2 ^ (core.num.U64.leading_zeros w_div_hi).val = uN self % uN divisor := by
      rw [← hdiv3_unscaled.1, Nat.mul_comm (uN q1), Nat.mul_add_mod, Nat.mod_eq_of_lt hdiv3_unscaled.2]
     cases return_remainder with
     | true =>
      simp only [↓reduceIte] at h1; obtain ⟨div4, hshr, h1⟩ := bOk h1; simp only [ok.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      have hdiv4_val := u256_shift_right_small_ok div3 div4 _ hs_lt hshr
      exact ⟨hdiv_pos, hq1_eq, fun _ => by rw [hdiv4_val, hr_eq]⟩
     | false =>
      simp only [bf, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      exact ⟨hdiv_pos, hq1_eq, fun hc => by cases hc⟩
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
private theorem drU256
  (n d : U256) (round_up : Bool) (res : Std.U128)
  (h : math.bit_math.div_round_up_if_u256 n d round_up = ok (Ok res)) :
  0 < uN d ∧
  (round_up = false → res.val = uN n / uN d) ∧
  (round_up = true →
   uN n ≤ res.val * uN d ∧
   res.val * uN d < uN n + uN d) := by
 unfold math.bit_math.div_round_up_if_u256 at h
 obtain ⟨⟨q, rem⟩, hdiv, h⟩ := bOk h; simp only [uncurry_apply_pair] at h; obtain ⟨hd_pos, hq_eq, hrem_eq⟩ := u256_div_ok n d q rem round_up hdiv; obtain ⟨r_u256, hr_u256, htry⟩ := bOk h; have hres_eq : uN r_u256 = res.val := u256_try_into_u128_ok r_u256 res htry
 cases round_up with
 | false =>
  simp only [bf, ↓reduceIte, ok.injEq] at hr_u256; subst hr_u256
  exact ⟨hd_pos, fun _ => by rw [← hres_eq, hq_eq], fun hc => by cases hc⟩
 | true =>
  simp only [↓reduceIte] at hr_u256; obtain ⟨b, hb, hr_u256⟩ := bOk hr_u256; have hb_iff : b = true ↔ uN rem = 0 := u256_is_zero_ok rem b hb; have hrem_mod : uN rem = uN n % uN d := hrem_eq rfl; have hdm := Nat.div_add_mod (uN n) (uN d); have hlt := Nat.mod_lt (uN n) hd_pos
  cases b with
  | true =>
   simp only [↓reduceIte, ok.injEq] at hr_u256; subst hr_u256; have hrem0 : uN n % uN d = 0 := by rw [← hrem_mod]; exact hb_iff.mp rfl
   refine ⟨hd_pos, (fun hc => by cases hc), fun _ => ?_⟩
   rw [← hres_eq, hq_eq]; rw [hrem0, add_zero] at hdm; rw [Nat.mul_comm (uN n / uN d), hdm]
   exact ⟨le_refl _, Nat.lt_add_of_pos_right hd_pos⟩
  | false =>
   simp only [bf, ↓reduceIte] at hr_u256; obtain ⟨one, hone, hr_u256⟩ := bOk hr_u256
   have hone_val : uN one = 1 := by
    have h1 := (u256_new_ok 0#u128 1#u128 one hone).1
    rw [show (0#u128 : Std.U128).val = 0 from rfl, show (1#u128 : Std.U128).val = 1 from rfl,
      Nat.zero_mul, Nat.zero_add] at h1
    exact h1
   have hadd_val : uN r_u256 = (uN q + uN one) % 2 ^ 256 :=
    u256_add_ok q one r_u256 hr_u256
   have hrem_ne : uN n % uN d ≠ 0 := by
    intro h0; rw [← hrem_mod] at h0; exact Bool.false_ne_true (hb_iff.mpr h0)
   have hnowrap := u256_div_add_one_no_wrap (uNLt n) hd_pos hrem_ne
   have hres_q1 : res.val = uN n / uN d + 1 := by
    rw [← hres_eq, hadd_val, hq_eq, hone_val, Nat.mod_eq_of_lt hnowrap]
   refine ⟨hd_pos, (fun hc => by cases hc), fun _ => ?_⟩
   rw [hres_q1, Nat.add_mul, Nat.one_mul, Nat.mul_comm (uN n / uN d)]
   constructor
   ·
    conv_lhs => rw [← hdm]
    exact Nat.add_le_add_left (Nat.le_of_lt hlt) _
   ·
    have hpos_rem : 0 < uN n % uN d := Nat.pos_of_ne_zero hrem_ne
    calc uN d * (uN n / uN d) + uN d
      < uN d * (uN n / uN d) + uN d + uN n % uN d :=
       Nat.lt_add_of_pos_right hpos_rem
     _ = uN d * (uN n / uN d) + uN n % uN d + uN d :=
       Nat.add_right_comm _ _ _
     _ = uN n + uN d := by rw [hdm]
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
  cases res_u128 with
  | Err e => simp at h
  | Ok r1 =>
   obtain ⟨i, hi_cast, h⟩ := bOk h; simp only [lift, ok.injEq] at hi_cast; subst hi_cast
   split at h
   · simp at h
   ·
    rename_i hle_max
    obtain ⟨i1, hi1, h⟩ := bOk h; simp only [lift, ok.injEq] at hi1; subst hi1
    simp only [ok.injEq, Ok.injEq,
     math.token_math.AmountDeltaU64.Valid.injEq] at h
    subst h
    have hr1_lt : r1.val < 2 ^ 64 := by
     have hnotgt : ¬ ((UScalar.cast .U128 core.num.U64.MAX).val < r1.val) := hle_max
     have hmax : (UScalar.cast .U128 core.num.U64.MAX).val = 2 ^ 64 - 1 := by
      rw [c64]; decide
     omega
    have hv_eq : (UScalar.cast .U64 r1).val = r1.val := uscalar_cast_val_of_lt (ty1 := .U64) r1 hr1_lt; have hdm := Nat.div_add_mod (uN num) (uN den); have hlt := Nat.mod_lt (uN num) hden_pos; rw [hden_val] at hden_pos; rw [hnum_val, hden_val] at hq_eq hrem_eq hdm hlt
    cases round_up with
    | false =>
     simp only [bf, ↓reduceIte] at hres_u128; have hr1_val : uN q = r1.val := u256_try_into_u128_ok q r1 hres_u128
     refine ⟨hden_pos, fun _ => ?_, (fun hc => by cases hc)⟩
     rw [hv_eq, ← hr1_val, hq_eq]
     constructor
     · rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
     ·
      have hmul : (L.val * (max p0.val p1.val - min p0.val p1.val) * 2 ^ 64 /
        (max p0.val p1.val * min p0.val p1.val) + 1) * (max p0.val p1.val * min p0.val p1.val) =
        (max p0.val p1.val * min p0.val p1.val) *
        (L.val * (max p0.val p1.val - min p0.val p1.val) * 2 ^ 64 /
        (max p0.val p1.val * min p0.val p1.val)) + (max p0.val p1.val * min p0.val p1.val) := by ring
      rw [hmul]; linarith only [hdm, hlt]
    | true =>
     simp only [↓reduceIte] at hres_u128; obtain ⟨b, hb, hres_u128⟩ := bOk hres_u128; have hb_iff : b = true ↔ uN rem = 0 := u256_is_zero_ok rem b hb
     have hrem_mod : uN rem =
       L.val * (max p0.val p1.val - min p0.val p1.val) * 2 ^ 64 %
       (max p0.val p1.val * min p0.val p1.val) := hrem_eq rfl
     cases b with
     | true =>
      simp only [↓reduceIte] at hres_u128; have hr1_val : uN q = r1.val := u256_try_into_u128_ok q r1 hres_u128
      have hrem0 : L.val * (max p0.val p1.val - min p0.val p1.val) * 2 ^ 64 %
        (max p0.val p1.val * min p0.val p1.val) = 0 := by
       rw [← hrem_mod]; exact hb_iff.mp rfl
      refine ⟨hden_pos, (fun hc => by cases hc), fun _ => ?_⟩
      rw [hrem0, add_zero] at hdm; rw [hv_eq, ← hr1_val, hq_eq]; rw [Nat.mul_comm _ (max p0.val p1.val * min p0.val p1.val), hdm]
      exact ⟨le_refl _, Nat.lt_add_of_pos_right hden_pos⟩
     | false =>
      simp only [bf, ↓reduceIte] at hres_u128; obtain ⟨one, hone, hres_u128⟩ := bOk hres_u128; obtain ⟨um2, hum2, hres_u128⟩ := bOk hres_u128
      have hone_val : uN one = 1 := by
       have h1 := (u256_new_ok 0#u128 1#u128 one hone).1
       rw [show (0#u128 : Std.U128).val = 0 from rfl, show (1#u128 : Std.U128).val = 1 from rfl,
         Nat.zero_mul, Nat.zero_add] at h1
       exact h1
      have hum2_add : uN um2 = (uN q + uN one) % 2 ^ 256 :=
       u256_add_ok q one um2 hum2
      have hr1_val : uN um2 = r1.val := u256_try_into_u128_ok um2 r1 hres_u128
      have hrem_ne : L.val * (max p0.val p1.val - min p0.val p1.val) * 2 ^ 64 %
        (max p0.val p1.val * min p0.val p1.val) ≠ 0 := by
       intro h0; rw [← hrem_mod] at h0; exact Bool.false_ne_true (hb_iff.mpr h0)
      have hnowrap := u256_div_add_one_no_wrap (by rw [← hnum_val]; exact uNLt num) hden_pos hrem_ne
      have hr1_q1 : r1.val = L.val * (max p0.val p1.val - min p0.val p1.val) * 2 ^ 64 /
        (max p0.val p1.val * min p0.val p1.val) + 1 := by
       rw [← hr1_val, hum2_add, hq_eq, hone_val, Nat.mod_eq_of_lt hnowrap]
      refine ⟨hden_pos, (fun hc => by cases hc), fun _ => ?_⟩
      rw [hv_eq, hr1_q1]
      have hmul : (L.val * (max p0.val p1.val - min p0.val p1.val) * 2 ^ 64 /
        (max p0.val p1.val * min p0.val p1.val) + 1) * (max p0.val p1.val * min p0.val p1.val) =
        (max p0.val p1.val * min p0.val p1.val) *
        (L.val * (max p0.val p1.val - min p0.val p1.val) * 2 ^ 64 /
        (max p0.val p1.val * min p0.val p1.val)) + (max p0.val p1.val * min p0.val p1.val) := by ring
      rw [hmul]
      have hpos_rem : 0 < L.val * (max p0.val p1.val - min p0.val p1.val) * 2 ^ 64 %
        (max p0.val p1.val * min p0.val p1.val) := Nat.pos_of_ne_zero hrem_ne
      exact ⟨by linarith only [hdm, hlt], by linarith only [hdm, hpos_rem]⟩
theorem gDA
  (p0 p1 L : Std.U128) (round_up : Bool) (v : Std.U64)
  (h : math.token_math.get_amount_delta_a p0 p1 L round_up =
   ok (Ok v)) :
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
 unfold math.token_math.get_amount_delta_a at h
 obtain ⟨r, hr, h⟩ := bOk h
 cases r with
 | Err e => simp at h
 | Ok adu =>
  cases adu with
  | ExceedsMax e => simp at h
  | Valid w =>
   simp only [ok.injEq, Ok.injEq] at h; subst h
   exact tgDA p0 p1 L round_up w hr
theorem get_next_sqrt_price_from_a_input_spec
  (p L : Std.U128) (amount : Std.U64) (p_next : Std.U128)
  (h : math.token_math.get_next_sqrt_price_from_a_round_up p L amount true =
   ok (Ok p_next)) :
  p_next.val ≤ p.val ∧
  L.val * (p.val - p_next.val) * 2 ^ 64 ≤ amount.val * (p.val * p_next.val) := by
 unfold math.token_math.get_next_sqrt_price_from_a_round_up at h
 split at h
 ·
  simp only [ok.injEq, Ok.injEq] at h; subst h
  simp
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
   obtain ⟨um1, hum1, h⟩ := bOk h; obtain ⟨_, hum1_0, hum1_1, hum1_2, hum1_3⟩ := u256_new_ok 0#u128 L um1 hum1; obtain ⟨lshl, hlshl, h⟩ := bOk h
   have hlshl_val : uN lshl = L.val * 2 ^ 64 := by
    obtain ⟨s0, s1, s2, s3⟩ := u256_shift_word_left_ok um1 lshl hlshl
    unfold uN
    rw [s0, s1, s2, s3, hum1_0, hum1_1, hum1_2]; have hdm := Nat.div_add_mod L.val (2 ^ 64); have h0 : (0#u128).val % 2 ^ 64 = 0 := Nat.zero_mod _; rw [h0]
    calc 0 + L.val % 2 ^ 64 * 2 ^ 64 + L.val / 2 ^ 64 * 2 ^ 128 + 0 * 2 ^ 192
      = (2 ^ 64 * (L.val / 2 ^ 64) + L.val % 2 ^ 64) * 2 ^ 64 := by ring
     _ = L.val * 2 ^ 64 := by rw [hdm]
   simp only [↓reduceIte] at h; obtain ⟨den, hden, h⟩ := bOk h
   have hden_val : uN den = L.val * 2 ^ 64 + p.val * amount.val := by
    rw [u256_add_ok lshl prod den hden, hlshl_val, hprod_val]; have hL_lt : L.val < 2 ^ 128 := L.bv.isLt; have hp_lt : p.val < 2 ^ 128 := p.bv.isLt; have ham_lt : amount.val < 2 ^ 64 := amount.bv.isLt
    have hsum_lt : L.val * 2 ^ 64 + p.val * amount.val < 2 ^ 256 := by
     have hpow192 : 2 ^ 128 * 2 ^ 64 = 2 ^ 192 := by
      rw [← Nat.pow_add]
     have h1 : L.val * 2 ^ 64 < 2 ^ 192 := by
      rw [← hpow192]; exact Nat.mul_lt_mul_of_pos_right hL_lt (by positivity)
     have h2 : p.val * amount.val < 2 ^ 192 := by
      rw [← hpow192]; exact Nat.mul_lt_mul'' hp_lt ham_lt
     have hpow193 : 2 ^ 192 + 2 ^ 192 = 2 ^ 193 := by
      rw [← Nat.two_mul, Nat.mul_comm, ← Nat.pow_succ]
     have hle256 : 2 ^ 193 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by omega) (by omega)
     calc L.val * 2 ^ 64 + p.val * amount.val
       < 2 ^ 192 + 2 ^ 192 := Nat.add_lt_add h1 h2
      _ = 2 ^ 193 := hpow193
      _ ≤ 2 ^ 256 := hle256
    exact Nat.mod_eq_of_lt hsum_lt
   obtain ⟨r1, hr1, h⟩ := bOk h; obtain ⟨cf1, hcf1, h⟩ := bOk h
   cases cf1 with
   | Break res => exact False.elim (frNe h)
   | Continue val1 =>
    dsimp only at h; have hr1_ok := tbOk hcf1; rw [hr1_ok] at hr1; obtain ⟨hden_pos, _, hceil⟩ := drU256 num den true val1 hr1; obtain ⟨hceil_lo, hceil_hi⟩ := hceil rfl; rw [hden_val] at hden_pos; rw [hnum_val, hden_val] at hceil_lo hceil_hi
    split at h
    · simp at h
    ·
     rename_i hge_min
     split at h
     · simp at h
     ·
      simp only [ok.injEq, Ok.injEq] at h; subst h
      have hval1_pos : 0 < val1.val := by
       have hmin : math.tick_math.MIN_SQRT_PRICE_X64.val = 4295048016 := by
        simp [math.tick_math.MIN_SQRT_PRICE_X64]
       have : ¬ (val1.val < math.tick_math.MIN_SQRT_PRICE_X64.val) := hge_min
       omega
      have hp_pos : 0 < p.val := by
       by_contra hp0
       have hpz : p.val = 0 := by omega
       rw [hpz] at hceil_hi; simp only [mul_zero, zero_mul, add_zero, zero_add] at hceil_hi; have : val1.val * (L.val * 2 ^ 64) < 1 * (L.val * 2 ^ 64) := by simpa using hceil_hi
       have hL64_pos : 0 < L.val * 2 ^ 64 := by rw [hpz, zero_mul, add_zero] at hden_pos; exact hden_pos
       have := Nat.lt_of_mul_lt_mul_right this
       omega
      have hval1_le_p : val1.val ≤ p.val := by
       have hnum_lt : L.val * p.val * 2 ^ 64 < p.val * (L.val * 2 ^ 64 + p.val * amount.val) := by
        have hpa_pos : 0 < p.val * (p.val * amount.val) := Nat.mul_pos hp_pos (Nat.mul_pos hp_pos ham_pos)
        have heq : p.val * (L.val * 2 ^ 64 + p.val * amount.val) =
          L.val * p.val * 2 ^ 64 + p.val * (p.val * amount.val) := by ring
        linarith only [hpa_pos, heq]
       have hlt_mul : val1.val * (L.val * 2 ^ 64 + p.val * amount.val) <
         (p.val + 1) * (L.val * 2 ^ 64 + p.val * amount.val) := by
        have heq : (p.val + 1) * (L.val * 2 ^ 64 + p.val * amount.val) =
          p.val * (L.val * 2 ^ 64 + p.val * amount.val) + (L.val * 2 ^ 64 + p.val * amount.val) := by ring
        linarith only [hceil_hi, hnum_lt, heq]
       have hlt1 := Nat.lt_of_mul_lt_mul_right hlt_mul
       exact Nat.le_of_lt_succ hlt1
      refine ⟨hval1_le_p, ?_⟩
      have hsub : L.val * (p.val - val1.val) * 2 ^ 64 + val1.val * (L.val * 2 ^ 64) = L.val * p.val * 2 ^ 64 := by
       have h1 : (p.val - val1.val) + val1.val = p.val := Nat.sub_add_cancel hval1_le_p
       calc L.val * (p.val - val1.val) * 2 ^ 64 + val1.val * (L.val * 2 ^ 64)
         = L.val * ((p.val - val1.val) + val1.val) * 2 ^ 64 := by ring
        _ = L.val * p.val * 2 ^ 64 := by rw [h1]
      have hmul_rhs : val1.val * (L.val * 2 ^ 64 + p.val * amount.val) =
        val1.val * (L.val * 2 ^ 64) + amount.val * (p.val * val1.val) := by ring
      rw [hmul_rhs] at hceil_lo
      linarith only [hsub, hceil_lo]
private theorem fee_rate_lt_mul_value (fee_rate : Std.U16) :
  fee_rate.val < math.token_math.FEE_RATE_MUL_VALUE.val := by
 have hlt : fee_rate.val < 2 ^ 16 := fee_rate.bv.isLt
 have hmul : math.token_math.FEE_RATE_MUL_VALUE.val = 1000000 := by
  simp [math.token_math.FEE_RATE_MUL_VALUE]
 omega
private theorem fee_arith_of_in_le_calc {a_in R F f : Nat}
  (hf : f < F) (hin : a_in ≤ R * (F - f) / F) :
  a_in ≤ R ∧
  a_in * f ≤ (R - a_in) * (F - f) ∧
  (∀ fee, fee * (F - f) < a_in * f + (F - f) → a_in + fee ≤ R) := by
 have hF_pos : 0 < F := by omega
 have hFf_pos : 0 < F - f := by omega
 have hmul_le : a_in * F ≤ R * (F - f) :=
  calc a_in * F ≤ (R * (F - f) / F) * F := Nat.mul_le_mul_right F hin
   _ = F * (R * (F - f) / F) := Nat.mul_comm _ _
   _ ≤ R * (F - f) := Nat.mul_div_le _ _
 have ha_le_R : a_in ≤ R := by
  have h1 : a_in * F ≤ R * F :=
   le_trans hmul_le (Nat.mul_le_mul_left R (Nat.sub_le F f))
  exact Nat.le_of_mul_le_mul_right h1 hF_pos
 have hfee_rem : a_in * f ≤ (R - a_in) * (F - f) := by
  have hF_split : (F - f) + f = F := Nat.sub_add_cancel (Nat.le_of_lt hf); have hR_split : (R - a_in) + a_in = R := Nat.sub_add_cancel ha_le_R
  have hlhs : a_in * (F - f) + a_in * f = a_in * F := by
   calc a_in * (F - f) + a_in * f = a_in * ((F - f) + f) := by ring
    _ = a_in * F := by rw [hF_split]
  have hrhs : (R - a_in) * (F - f) + a_in * (F - f) = R * (F - f) := by
   calc (R - a_in) * (F - f) + a_in * (F - f) = ((R - a_in) + a_in) * (F - f) := by ring
    _ = R * (F - f) := by rw [hR_split]
  linarith only [hmul_le, hlhs, hrhs]
 refine ⟨ha_le_R, hfee_rem, fun fee hfee => ?_⟩
 have hlt : fee * (F - f) < (R - a_in + 1) * (F - f) := by
  have heq : (R - a_in + 1) * (F - f) = (R - a_in) * (F - f) + (F - f) := by ring
  linarith only [hfee, hfee_rem, heq]
 have hfee_le : fee ≤ R - a_in := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hlt)
 omega
private theorem fee_ceil_block_ok
  (amount_in amount_out1 : Std.U64) (fee_rate : Std.U16) (next_price : Std.U128)
  (res : math.swap_math.SwapStepComputation)
  (h :
   (do
    let i3 ← lift (UScalar.cast .U128 amount_in)
    let i4 ← lift (UScalar.cast .U128 fee_rate)
    let i5 ← lift (UScalar.cast .U128 fee_rate)
    let i6 ← math.token_math.FEE_RATE_MUL_VALUE - i5
    let r5 ← math.bit_math.checked_mul_div_round_up i3 i4 i6
    let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
    match cf5 with
    | core.ops.control_flow.ControlFlow.Continue val5 =>
     let r6 ← U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from val5
     let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
     match cf6 with
     | core.ops.control_flow.ControlFlow.Continue val6 =>
      ok (Ok
       { amount_in, amount_out := amount_out1, next_price, fee_amount := val6 })
     | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
       math.swap_math.SwapStepComputation
       errors.ErrorCode.Insts.CoreConvertFromTryFromIntError residual
    | core.ops.control_flow.ControlFlow.Break residual =>
     core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      math.swap_math.SwapStepComputation
      (core.convert.FromSame errors.ErrorCode) residual) =
   ok (Ok res)) :
  res.amount_in = amount_in ∧
  res.amount_out = amount_out1 ∧
  res.next_price = next_price ∧
  amount_in.val * fee_rate.val ≤
   res.fee_amount.val * (math.token_math.FEE_RATE_MUL_VALUE.val - fee_rate.val) ∧
  res.fee_amount.val * (math.token_math.FEE_RATE_MUL_VALUE.val - fee_rate.val) <
   amount_in.val * fee_rate.val + (math.token_math.FEE_RATE_MUL_VALUE.val - fee_rate.val) := by
 obtain ⟨i3, hi3, h⟩ := bOk h; simp only [lift, ok.injEq] at hi3; subst hi3; obtain ⟨i4, hi4, h⟩ := bOk h; simp only [lift, ok.injEq] at hi4; subst hi4; obtain ⟨i5, hi5, h⟩ := bOk h; simp only [lift, ok.injEq] at hi5; subst hi5; obtain ⟨i6, hi6, h⟩ := bOk h
 have hi6_val : i6.val = math.token_math.FEE_RATE_MUL_VALUE.val - fee_rate.val := by
  rw [(uSub hi6).2, c16]
 obtain ⟨r5, hr5, h⟩ := bOk h; obtain ⟨cf5, hcf5, h⟩ := bOk h
 cases cf5 with
 | Break residual => exact False.elim (frNe h)
 | Continue val5 =>
  dsimp only at h; have hr5_ok := tbOk hcf5; rw [hr5_ok] at hr5; obtain ⟨_, hlo, hhi⟩ := cmdRU _ _ i6 val5 hr5; rw [c64, c16, hi6_val] at hlo hhi; obtain ⟨r6, hr6, h⟩ := bOk h; obtain ⟨cf6, hcf6, h⟩ := bOk h
  cases cf6 with
  | Break residual => exact False.elim (frNe h)
  | Continue val6 =>
   dsimp only at h; have hr6_ok := tbOk hcf6; rw [hr6_ok] at hr6; have hval6_eq : val6.val = val5.val := tf64 hr6; simp only [ok.injEq, Ok.injEq] at h; subst h
   refine ⟨rfl, rfl, rfl, ?_, ?_⟩
   · simpa only [hval6_eq] using hlo
   · simpa only [hval6_eq] using hhi
private theorem tgFD
  (p0 p1 L : Std.U128) (isIn a_to_b : Bool) (v : Std.U64)
  (h : math.swap_math.try_get_amount_fixed_delta p0 p1 L isIn a_to_b =
   ok (Ok (math.token_math.AmountDeltaU64.Valid v))) :
  let p_lo := min p0.val p1.val
  let p_hi := max p0.val p1.val
  let dp := p_hi - p_lo
  (isIn = true →
   (a_to_b = true →
    0 < p_hi * p_lo ∧
    L.val * dp * 2 ^ 64 ≤ v.val * (p_hi * p_lo) ∧
    v.val * (p_hi * p_lo) < L.val * dp * 2 ^ 64 + p_hi * p_lo) ∧
   (a_to_b = false →
    L.val * dp ≤ v.val * 2 ^ 64 ∧
    v.val * 2 ^ 64 < L.val * dp + 2 ^ 64)) ∧
  (isIn = false →
   (a_to_b = true → v.val * 2 ^ 64 ≤ L.val * dp) ∧
   (a_to_b = false → v.val * (p_hi * p_lo) ≤ L.val * dp * 2 ^ 64)) := by
 unfold math.swap_math.try_get_amount_fixed_delta at h
 cases isIn <;> cases a_to_b
 ·
  simp only [↓reduceIte] at h; obtain ⟨_, hdn, _⟩ := tgDA p0 p1 L false v h
  exact ⟨(fun hc => by cases hc), fun _ => ⟨(fun hc => by cases hc), fun _ => (hdn rfl).1⟩⟩
 ·
  simp only [Bool.true_eq_false, ↓reduceIte] at h; obtain ⟨hdn, _⟩ := tgDB p0 p1 L false v h
  exact ⟨(fun hc => by cases hc), fun _ => ⟨fun _ => (hdn rfl).1, (fun hc => by cases hc)⟩⟩
 ·
  simp only [bf, ↓reduceIte] at h; obtain ⟨_, hup⟩ := tgDB p0 p1 L true v h
  exact ⟨fun _ => ⟨(fun hc => by cases hc), fun _ => hup rfl⟩, (fun hc => by cases hc)⟩
 ·
  simp only [↓reduceIte] at h; obtain ⟨hpos, _, hup⟩ := tgDA p0 p1 L true v h
  exact ⟨fun _ => ⟨fun _ => ⟨hpos, (hup rfl).1, (hup rfl).2⟩, (fun hc => by cases hc)⟩, (fun hc => by cases hc)⟩
private theorem gFD
  (p0 p1 L : Std.U128) (isIn a_to_b : Bool) (v : Std.U64)
  (h : math.swap_math.get_amount_fixed_delta p0 p1 L isIn a_to_b =
   ok (Ok v)) :
  let p_lo := min p0.val p1.val
  let p_hi := max p0.val p1.val
  let dp := p_hi - p_lo
  (isIn = true →
   (a_to_b = true →
    0 < p_hi * p_lo ∧
    L.val * dp * 2 ^ 64 ≤ v.val * (p_hi * p_lo) ∧
    v.val * (p_hi * p_lo) < L.val * dp * 2 ^ 64 + p_hi * p_lo) ∧
   (a_to_b = false →
    L.val * dp ≤ v.val * 2 ^ 64 ∧
    v.val * 2 ^ 64 < L.val * dp + 2 ^ 64)) ∧
  (isIn = false →
   (a_to_b = true → v.val * 2 ^ 64 ≤ L.val * dp) ∧
   (a_to_b = false → v.val * (p_hi * p_lo) ≤ L.val * dp * 2 ^ 64)) := by
 unfold math.swap_math.get_amount_fixed_delta at h
 cases isIn <;> cases a_to_b
 ·
  simp only [↓reduceIte] at h; obtain ⟨_, hdn, _⟩ := gDA p0 p1 L false v h
  exact ⟨(fun hc => by cases hc), fun _ => ⟨(fun hc => by cases hc), fun _ => (hdn rfl).1⟩⟩
 ·
  simp only [Bool.true_eq_false, ↓reduceIte] at h; obtain ⟨hdn, _⟩ := gDB p0 p1 L false v h
  exact ⟨(fun hc => by cases hc), fun _ => ⟨fun _ => (hdn rfl).1, (fun hc => by cases hc)⟩⟩
 ·
  simp only [bf, ↓reduceIte] at h; obtain ⟨_, hup⟩ := gDB p0 p1 L true v h
  exact ⟨fun _ => ⟨(fun hc => by cases hc), fun _ => hup rfl⟩, (fun hc => by cases hc)⟩
 ·
  simp only [↓reduceIte] at h; obtain ⟨hpos, _, hup⟩ := gDA p0 p1 L true v h
  exact ⟨fun _ => ⟨fun _ => ⟨hpos, (hup rfl).1, (hup rfl).2⟩, (fun hc => by cases hc)⟩, (fun hc => by cases hc)⟩
private theorem gUD
  (p0 p1 L : Std.U128) (isIn a_to_b : Bool) (v : Std.U64)
  (h : math.swap_math.get_amount_unfixed_delta p0 p1 L isIn a_to_b =
   ok (Ok v)) :
  let p_lo := min p0.val p1.val
  let p_hi := max p0.val p1.val
  let dp := p_hi - p_lo
  (isIn = true →
   (a_to_b = true → v.val * 2 ^ 64 ≤ L.val * dp) ∧
   (a_to_b = false → v.val * (p_hi * p_lo) ≤ L.val * dp * 2 ^ 64)) ∧
  (isIn = false →
   (a_to_b = true → L.val * dp * 2 ^ 64 ≤ v.val * (p_hi * p_lo)) ∧
   (a_to_b = false → L.val * dp ≤ v.val * 2 ^ 64)) := by
 unfold math.swap_math.get_amount_unfixed_delta at h
 cases isIn <;> cases a_to_b
 ·
  simp only [↓reduceIte] at h; obtain ⟨_, hup⟩ := gDB p0 p1 L true v h
  exact ⟨(fun hc => by cases hc), fun _ => ⟨(fun hc => by cases hc), fun _ => (hup rfl).1⟩⟩
 ·
  simp only [Bool.true_eq_false, ↓reduceIte] at h; obtain ⟨_, _, hup⟩ := gDA p0 p1 L true v h
  exact ⟨(fun hc => by cases hc), fun _ => ⟨fun _ => (hup rfl).1, (fun hc => by cases hc)⟩⟩
 ·
  simp only [bf, ↓reduceIte] at h; obtain ⟨_, hdn, _⟩ := gDA p0 p1 L false v h
  exact ⟨fun _ => ⟨(fun hc => by cases hc), fun _ => (hdn rfl).1⟩, (fun hc => by cases hc)⟩
 ·
  simp only [↓reduceIte] at h; obtain ⟨hdn, _⟩ := gDB p0 p1 L false v h
  exact ⟨fun _ => ⟨fun _ => (hdn rfl).1, (fun hc => by cases hc)⟩, (fun hc => by cases hc)⟩
private theorem get_next_sqrt_price_input_delta_le
  (p_cur L : Std.U128) (amount_calc : Std.U64) (a_to_b : Bool) (p_next : Std.U128) (v : Std.U64)
  (hnext : math.token_math.get_next_sqrt_price p_cur L amount_calc true a_to_b =
   ok (Ok p_next))
  (hfix :
   let p_lo := min p_cur.val p_next.val
   let p_hi := max p_cur.val p_next.val
   let dp := p_hi - p_lo
   (a_to_b = true →
    0 < p_hi * p_lo ∧
    L.val * dp * 2 ^ 64 ≤ v.val * (p_hi * p_lo) ∧
    v.val * (p_hi * p_lo) < L.val * dp * 2 ^ 64 + p_hi * p_lo) ∧
   (a_to_b = false →
    L.val * dp ≤ v.val * 2 ^ 64 ∧
    v.val * 2 ^ 64 < L.val * dp + 2 ^ 64)) :
  v.val ≤ amount_calc.val := by
 unfold math.token_math.get_next_sqrt_price at hnext
 cases a_to_b with
 | true =>
  simp only [↓reduceIte] at hnext; obtain ⟨hle, hbound⟩ := get_next_sqrt_price_from_a_input_spec p_cur L amount_calc p_next hnext; obtain ⟨_, _, hv_hi⟩ := hfix.1 rfl; have hlo : min p_cur.val p_next.val = p_next.val := Nat.min_eq_right hle
  have hhi : max p_cur.val p_next.val = p_cur.val := Nat.max_eq_left hle; rw [hlo, hhi] at hv_hi
  have hlt : v.val * (p_cur.val * p_next.val) < (amount_calc.val + 1) * (p_cur.val * p_next.val) := by
   have heq : (amount_calc.val + 1) * (p_cur.val * p_next.val) =
     amount_calc.val * (p_cur.val * p_next.val) + p_cur.val * p_next.val := by ring
   linarith only [hv_hi, hbound, heq]
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hlt)
 | false =>
  simp only [Bool.true_eq_false, ↓reduceIte] at hnext; obtain ⟨hle, hbound⟩ := get_next_sqrt_price_from_b_input_spec p_cur L amount_calc p_next hnext; obtain ⟨_, hv_hi⟩ := hfix.2 rfl; have hlo : min p_cur.val p_next.val = p_cur.val := Nat.min_eq_left hle
  have hhi : max p_cur.val p_next.val = p_next.val := Nat.max_eq_right hle; rw [hlo, hhi] at hv_hi
  have hlt : v.val * 2 ^ 64 < (amount_calc.val + 1) * 2 ^ 64 := by
   have heq : (amount_calc.val + 1) * 2 ^ 64 = amount_calc.val * 2 ^ 64 + 2 ^ 64 := by ring
   linarith only [hv_hi, hbound, heq]
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hlt)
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
private theorem u256_try_into_u128_err_ge (u : U256) (e : errors.ErrorCode)
  (h : u.try_into_u128 = ok (Err e)) : 2 ^ 128 ≤ uN u := by
 unfold math.u256_math.U256Muldiv.try_into_u128 at h
 obtain ⟨nw, hnw, h⟩ := bOk h; obtain ⟨_, hge⟩ := u256_num_words_bounds u nw hnw
 split at h
 · rename_i hgt
   have h3 : 3 ≤ nw.val := by have : 2 < nw.val := hgt; omega
   exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (hge (by omega))
 · obtain ⟨_, _, h⟩ := bOk h; obtain ⟨_, _, h⟩ := bOk h; obtain ⟨_, _, h⟩ := bOk h
   obtain ⟨_, _, h⟩ := bOk h; obtain ⟨_, _, h⟩ := bOk h; obtain ⟨_, _, h⟩ := bOk h
   simp at h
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
   obtain ⟨um1, hum1, h⟩ := bOk h; obtain ⟨_, hum1_0, hum1_1, hum1_2, _⟩ := u256_new_ok 0#u128 L um1 hum1; obtain ⟨lshl, hlshl, h⟩ := bOk h
   have hlshl_val : uN lshl = L.val * 2 ^ 64 := by
    obtain ⟨s0, s1, s2, s3⟩ := u256_shift_word_left_ok um1 lshl hlshl
    unfold uN
    rw [s0, s1, s2, s3, hum1_0, hum1_1, hum1_2]; have hdm := Nat.div_add_mod L.val (2 ^ 64); have h0 : (0#u128).val % 2 ^ 64 = 0 := Nat.zero_mod _; rw [h0]
    calc 0 + L.val % 2 ^ 64 * 2 ^ 64 + L.val / 2 ^ 64 * 2 ^ 128 + 0 * 2 ^ 192
      = (2 ^ 64 * (L.val / 2 ^ 64) + L.val % 2 ^ 64) * 2 ^ 64 := by ring
     _ = L.val * 2 ^ 64 := by rw [hdm]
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
      have h1 := (u256_new_ok 0#u128 1#u128 one hone).1
      rw [show (0#u128 : Std.U128).val = 0 from rfl, show (1#u128 : Std.U128).val = 1 from rfl,
        Nat.zero_mul, Nat.zero_add] at h1
      exact h1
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
private theorem next_price_between_of_lte_false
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
  -- exact_in = false, a_to_b = false: Token A, round_up = false, p ≤ target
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
  -- exact_in = false, a_to_b = true: Token B, round_up = false, target ≤ p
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
  -- exact_in = true, a_to_b = false: Token B, round_up = true, p ≤ target
  simp only [Bool.true_eq_false, bf, ↓reduceIte] at hdir htry hnext ⊢; have hgt_b := (try_get_amount_delta_b_lte_false p target L true val limit htry hlte).1 rfl
  rw [Nat.min_eq_left hdir, Nat.max_eq_right hdir] at hgt_b; obtain ⟨hp_le, hbound⟩ := get_next_sqrt_price_from_b_input_spec p L limit p_next hnext
  refine ⟨hp_le, ?_⟩
  by_contra hgt
  have hle_dp : target.val - p.val ≤ p_next.val - p.val := by omega
  have h1 : L.val * (target.val - p.val) ≤ L.val * (p_next.val - p.val) :=
   Nat.mul_le_mul_left _ hle_dp
  linarith only [hgt_b, h1, hbound]
 ·
  -- exact_in = true, a_to_b = true: Token A, round_up = true, target ≤ p
  simp only [↓reduceIte] at hdir htry hnext ⊢; have hgt_a := (try_get_amount_delta_a_lte_false p target L true val limit htry hlte).2.1 rfl; rw [Nat.min_eq_right hdir, Nat.max_eq_left hdir] at hgt_a; obtain ⟨hpn_le, hbound⟩ := get_next_sqrt_price_from_a_input_spec p L limit p_next hnext
  refine ⟨?_, hpn_le⟩
  by_contra hlt
  have hpn_lt : p_next.val < target.val := by omega
  have hsub1 : (p.val - target.val) + (target.val - p_next.val) = p.val - p_next.val := by omega
  have h1 : L.val * (p.val - target.val) * 2 ^ 64 ≤ L.val * (p.val - p_next.val) * 2 ^ 64 :=
   Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have h2 : limit.val * (p.val * p_next.val) ≤ limit.val * (p.val * target.val) :=
   Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_lt hpn_lt))
  linarith only [hgt_a, h1, hbound, h2]
private theorem csTC
  (aRem : Std.U64) (fee_rate : Std.U16)
  (liquidity pCur next_price : Std.U128)
  (a_to_b : Bool) (fixed_delta unfixed_delta : Std.U64)
  (res : math.swap_math.SwapStepComputation)
  (hfix :
   let p_lo := min pCur.val next_price.val
   let p_hi := max pCur.val next_price.val
   let dp := p_hi - p_lo
   (a_to_b = true → liquidity.val * dp * 2 ^ 64 ≤ fixed_delta.val * (p_hi * p_lo)) ∧
   (a_to_b = false → liquidity.val * dp ≤ fixed_delta.val * 2 ^ 64))
  (hunfix :
   let p_lo := min pCur.val next_price.val
   let p_hi := max pCur.val next_price.val
   let dp := p_hi - p_lo
   (a_to_b = true → unfixed_delta.val * 2 ^ 64 ≤ liquidity.val * dp) ∧
   (a_to_b = false → unfixed_delta.val * (p_hi * p_lo) ≤ liquidity.val * dp * 2 ^ 64))
  (hcalc : fixed_delta.val ≤
   aRem.val * (math.token_math.FEE_RATE_MUL_VALUE.val - fee_rate.val) /
    math.token_math.FEE_RATE_MUL_VALUE.val)
  (h :
   (do
    let (amount_in, amount_out) ← ok (fixed_delta, unfixed_delta)
    let amount_out1 ← ok amount_out
    let i3 ← lift (UScalar.cast .U128 amount_in)
    let i4 ← lift (UScalar.cast .U128 fee_rate)
    let i5 ← lift (UScalar.cast .U128 fee_rate)
    let i6 ← math.token_math.FEE_RATE_MUL_VALUE - i5
    let r5 ← math.bit_math.checked_mul_div_round_up i3 i4 i6
    let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
    match cf5 with
    | core.ops.control_flow.ControlFlow.Continue val5 =>
     let r6 ← U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from val5
     let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
     match cf6 with
     | core.ops.control_flow.ControlFlow.Continue val6 =>
      ok (Ok
       { amount_in, amount_out := amount_out1, next_price, fee_amount := val6 })
     | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
       math.swap_math.SwapStepComputation
       errors.ErrorCode.Insts.CoreConvertFromTryFromIntError residual
    | core.ops.control_flow.ControlFlow.Break residual =>
     core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      math.swap_math.SwapStepComputation
      (core.convert.FromSame errors.ErrorCode) residual) =
   ok (Ok res)) :
  let p_lo := min pCur.val res.next_price.val
  let p_hi := max pCur.val res.next_price.val
  let dp := p_hi - p_lo
  (a_to_b = true → liquidity.val * dp * 2 ^ 64 ≤ res.amount_in.val * (p_hi * p_lo)) ∧
  (a_to_b = false → liquidity.val * dp ≤ res.amount_in.val * 2 ^ 64) ∧
  (a_to_b = true → res.amount_out.val * 2 ^ 64 ≤ liquidity.val * dp) ∧
  (a_to_b = false → res.amount_out.val * (p_hi * p_lo) ≤ liquidity.val * dp * 2 ^ 64) ∧
  res.amount_in.val * fee_rate.val ≤
   res.fee_amount.val * (math.token_math.FEE_RATE_MUL_VALUE.val - fee_rate.val) ∧
  res.amount_in.val + res.fee_amount.val ≤ aRem.val ∧
  res.next_price = next_price := by
 obtain ⟨⟨amount_in, amount_out⟩, hp, h⟩ := bOk h; simp only [ok.injEq, Prod.mk.injEq] at hp
 rcases hp with ⟨rfl, rfl⟩
 simp only [uncurry_apply_pair] at h; obtain ⟨amount_out1, hout1, h⟩ := bOk h; simp only [ok.injEq] at hout1; subst hout1
 obtain ⟨_, _, hfee_ceil_le⟩ :=
  fee_arith_of_in_le_calc (fee_rate_lt_mul_value fee_rate) hcalc
 obtain ⟨hin_eq, hout_eq, hnp_eq, hfee_lo, hfee_hi⟩ :=
  fee_ceil_block_ok fixed_delta unfixed_delta fee_rate next_price res h
 rw [hin_eq, hout_eq, hnp_eq]
 exact ⟨hfix.1, hfix.2, hunfix.1, hunfix.2, hfee_lo, hfee_ceil_le res.fee_amount.val hfee_hi, rfl⟩
private theorem csTS
  (aRem : Std.U64) (fee_rate : Std.U16)
  (liquidity pCur next_price : Std.U128)
  (a_to_b : Bool) (fixed_delta unfixed_delta : Std.U64)
  (res : math.swap_math.SwapStepComputation)
  (hfix :
   let p_lo := min pCur.val next_price.val
   let p_hi := max pCur.val next_price.val
   let dp := p_hi - p_lo
   (a_to_b = true → liquidity.val * dp * 2 ^ 64 ≤ fixed_delta.val * (p_hi * p_lo)) ∧
   (a_to_b = false → liquidity.val * dp ≤ fixed_delta.val * 2 ^ 64))
  (hunfix :
   let p_lo := min pCur.val next_price.val
   let p_hi := max pCur.val next_price.val
   let dp := p_hi - p_lo
   (a_to_b = true → unfixed_delta.val * 2 ^ 64 ≤ liquidity.val * dp) ∧
   (a_to_b = false → unfixed_delta.val * (p_hi * p_lo) ≤ liquidity.val * dp * 2 ^ 64))
  (hcalc : fixed_delta.val ≤
   aRem.val * (math.token_math.FEE_RATE_MUL_VALUE.val - fee_rate.val) /
    math.token_math.FEE_RATE_MUL_VALUE.val)
  (h :
   (do
    let (amount_in, amount_out) ← ok (fixed_delta, unfixed_delta)
    let amount_out1 ← ok amount_out
    let fee_amount ← aRem - amount_in
    ok (Ok
     { amount_in, amount_out := amount_out1, next_price, fee_amount })) =
   ok (Ok res :
    core.result.Result math.swap_math.SwapStepComputation errors.ErrorCode)) :
  let p_lo := min pCur.val res.next_price.val
  let p_hi := max pCur.val res.next_price.val
  let dp := p_hi - p_lo
  (a_to_b = true → liquidity.val * dp * 2 ^ 64 ≤ res.amount_in.val * (p_hi * p_lo)) ∧
  (a_to_b = false → liquidity.val * dp ≤ res.amount_in.val * 2 ^ 64) ∧
  (a_to_b = true → res.amount_out.val * 2 ^ 64 ≤ liquidity.val * dp) ∧
  (a_to_b = false → res.amount_out.val * (p_hi * p_lo) ≤ liquidity.val * dp * 2 ^ 64) ∧
  res.amount_in.val * fee_rate.val ≤
   res.fee_amount.val * (math.token_math.FEE_RATE_MUL_VALUE.val - fee_rate.val) ∧
  res.amount_in.val + res.fee_amount.val ≤ aRem.val ∧
  res.next_price = next_price := by
 obtain ⟨⟨amount_in, amount_out⟩, hp, h⟩ := bOk h; simp only [ok.injEq, Prod.mk.injEq] at hp
 rcases hp with ⟨rfl, rfl⟩
 simp only [uncurry_apply_pair] at h; obtain ⟨amount_out1, hout1, h⟩ := bOk h; simp only [ok.injEq] at hout1; subst hout1
 obtain ⟨ha_le_R, hfee_rem, _⟩ :=
  fee_arith_of_in_le_calc (fee_rate_lt_mul_value fee_rate) hcalc
 obtain ⟨fee_amount, hsub, h⟩ := bOk h; obtain ⟨_, hfee_val⟩ := uSub hsub; simp only [ok.injEq, Ok.injEq] at h; subst h
 refine ⟨hfix.1, hfix.2, hunfix.1, hunfix.2, ?_, ?_, rfl⟩
 · dsimp only; rw [hfee_val]; exact hfee_rem
 · dsimp only; rw [hfee_val]; omega
private theorem csF
  (aRem : Std.U64) (fee_rate : Std.U16)
  (liquidity pCur next_price : Std.U128)
  (a_to_b : Bool) (fixed_delta unfixed_delta : Std.U64)
  (res : math.swap_math.SwapStepComputation)
  (hfix :
   let p_lo := min pCur.val next_price.val
   let p_hi := max pCur.val next_price.val
   let dp := p_hi - p_lo
   (a_to_b = true → fixed_delta.val * 2 ^ 64 ≤ liquidity.val * dp) ∧
   (a_to_b = false → fixed_delta.val * (p_hi * p_lo) ≤ liquidity.val * dp * 2 ^ 64))
  (hunfix :
   let p_lo := min pCur.val next_price.val
   let p_hi := max pCur.val next_price.val
   let dp := p_hi - p_lo
   (a_to_b = true → liquidity.val * dp * 2 ^ 64 ≤ unfixed_delta.val * (p_hi * p_lo)) ∧
   (a_to_b = false → liquidity.val * dp ≤ unfixed_delta.val * 2 ^ 64))
  (h :
   (do
    let (amount_in, amount_out) ← ok (unfixed_delta, fixed_delta)
    let amount_out1 ←
     if amount_out > aRem then ok aRem else ok amount_out
    let i3 ← lift (UScalar.cast .U128 amount_in)
    let i4 ← lift (UScalar.cast .U128 fee_rate)
    let i5 ← lift (UScalar.cast .U128 fee_rate)
    let i6 ← math.token_math.FEE_RATE_MUL_VALUE - i5
    let r5 ← math.bit_math.checked_mul_div_round_up i3 i4 i6
    let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
    match cf5 with
    | core.ops.control_flow.ControlFlow.Continue val5 =>
     let r6 ← U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from val5
     let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
     match cf6 with
     | core.ops.control_flow.ControlFlow.Continue val6 =>
      ok (Ok
       { amount_in, amount_out := amount_out1, next_price, fee_amount := val6 })
     | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
       math.swap_math.SwapStepComputation
       errors.ErrorCode.Insts.CoreConvertFromTryFromIntError residual
    | core.ops.control_flow.ControlFlow.Break residual =>
     core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      math.swap_math.SwapStepComputation
      (core.convert.FromSame errors.ErrorCode) residual) =
   ok (Ok res)) :
  let p_lo := min pCur.val res.next_price.val
  let p_hi := max pCur.val res.next_price.val
  let dp := p_hi - p_lo
  (a_to_b = true → liquidity.val * dp * 2 ^ 64 ≤ res.amount_in.val * (p_hi * p_lo)) ∧
  (a_to_b = false → liquidity.val * dp ≤ res.amount_in.val * 2 ^ 64) ∧
  (a_to_b = true → res.amount_out.val * 2 ^ 64 ≤ liquidity.val * dp) ∧
  (a_to_b = false → res.amount_out.val * (p_hi * p_lo) ≤ liquidity.val * dp * 2 ^ 64) ∧
  res.amount_in.val * fee_rate.val ≤
   res.fee_amount.val * (math.token_math.FEE_RATE_MUL_VALUE.val - fee_rate.val) ∧
  res.amount_out.val ≤ aRem.val ∧
  res.next_price = next_price := by
 obtain ⟨⟨amount_in, amount_out⟩, hp, h⟩ := bOk h; simp only [ok.injEq, Prod.mk.injEq] at hp
 rcases hp with ⟨rfl, rfl⟩
 simp only [uncurry_apply_pair] at h; obtain ⟨amount_out1, hout1, h⟩ := bOk h
 have hout1_bounds : amount_out1.val ≤ fixed_delta.val ∧ amount_out1.val ≤ aRem.val := by
  split at hout1
  ·
   rename_i hgt
   simp only [ok.injEq] at hout1; subst hout1; have : aRem.val < fixed_delta.val := hgt
   exact ⟨Nat.le_of_lt this, le_refl _⟩
  ·
   rename_i hle
   simp only [ok.injEq] at hout1; subst hout1; have : ¬ (aRem.val < fixed_delta.val) := hle
   exact ⟨le_refl _, by omega⟩
 obtain ⟨hin_eq, hout_eq, hnp_eq, hfee_lo, _⟩ :=
  fee_ceil_block_ok unfixed_delta amount_out1 fee_rate next_price res h
 rw [hin_eq, hout_eq, hnp_eq]
 refine ⟨hunfix.1, hunfix.2, ?_, ?_, hfee_lo, hout1_bounds.2, rfl⟩
 ·
  intro hab
  exact le_trans (Nat.mul_le_mul_right _ hout1_bounds.1) (hfix.1 hab)
 ·
  intro hab
  exact le_trans (Nat.mul_le_mul_right _ hout1_bounds.1) (hfix.2 hab)
theorem compute_swap_spec
  (aRem : Std.U64) (fee_rate : Std.U16) (liquidity : Std.U128)
  (pCur pTgt : Std.U128)
  (isIn a_to_b : Bool)
  (res : math.swap_math.SwapStepComputation)
  (hp_pos : 0 < pCur.val)
  (hdir : if a_to_b then pTgt.val ≤ pCur.val
   else pCur.val ≤ pTgt.val)
  (h : math.swap_math.compute_swap aRem fee_rate liquidity
   pCur pTgt isIn a_to_b =
   ok (Ok res)) :
  let p_lo := min pCur.val res.next_price.val
  let p_hi := max pCur.val res.next_price.val
  let dp := p_hi - p_lo
  (a_to_b = true → liquidity.val * dp * 2 ^ 64 ≤ res.amount_in.val * (p_hi * p_lo)) ∧
  (a_to_b = false → liquidity.val * dp ≤ res.amount_in.val * 2 ^ 64) ∧
  (a_to_b = true → res.amount_out.val * 2 ^ 64 ≤ liquidity.val * dp) ∧
  (a_to_b = false → res.amount_out.val * (p_hi * p_lo) ≤ liquidity.val * dp * 2 ^ 64) ∧
  res.amount_in.val * fee_rate.val ≤
   res.fee_amount.val * (math.token_math.FEE_RATE_MUL_VALUE.val - fee_rate.val) ∧
  (isIn = true →
   res.amount_in.val + res.fee_amount.val ≤ aRem.val) ∧
  (isIn = false →
   res.amount_out.val ≤ aRem.val) ∧
  (if a_to_b then pTgt.val ≤ res.next_price.val ∧ res.next_price.val ≤ pCur.val
   else pCur.val ≤ res.next_price.val ∧ res.next_price.val ≤ pTgt.val) := by
 unfold math.swap_math.compute_swap at h
 obtain ⟨r, hr, h⟩ := bOk h; obtain ⟨cf, hcf, h⟩ := bOk h
 cases cf with
 | Break residual => exact False.elim (frNe h)
 | Continue val =>
  dsimp only at h; have hr_ok := tbOk hcf; rw [hr_ok] at hr
  cases isIn with
  | true =>
   simp only [↓reduceIte] at h; obtain ⟨i, hi, h⟩ := bOk h; simp only [lift, ok.injEq] at hi; subst hi; obtain ⟨i1, hi1, h⟩ := bOk h; simp only [lift, ok.injEq] at hi1; subst hi1; obtain ⟨i2, hi2, h⟩ := bOk h
   have hi2_val : i2.val = math.token_math.FEE_RATE_MUL_VALUE.val - fee_rate.val := by
    rw [(uSub hi2).2, c16]
   obtain ⟨r1, hr1, h⟩ := bOk h; obtain ⟨cf1, hcf1, h⟩ := bOk h
   cases cf1 with
   | Break residual => exact False.elim (frNe h)
   | Continue val1 =>
    dsimp only at h; have hr1_ok := tbOk hcf1; rw [hr1_ok] at hr1; obtain ⟨_, hval1_eq⟩ := cmdS _ i2 _ val1 hr1; rw [c64, hi2_val] at hval1_eq; obtain ⟨r2, hr2, h⟩ := bOk h; obtain ⟨cf2, hcf2, h⟩ := bOk h
    cases cf2 with
    | Break residual => exact False.elim (frNe h)
    | Continue val2 =>
     dsimp only at h; have hr2_ok := tbOk hcf2; rw [hr2_ok] at hr2
     have hval2_eq : val2.val =
       aRem.val * (math.token_math.FEE_RATE_MUL_VALUE.val - fee_rate.val) /
        math.token_math.FEE_RATE_MUL_VALUE.val := by
      rw [tf64 hr2, hval1_eq]
     obtain ⟨b, hb, h⟩ := bOk h
     cases b with
     | true =>
      simp only [↓reduceIte] at h
      cases val with
      | ExceedsMax e => simp [math.token_math.AmountDeltaU64.lte] at hb
      | Valid v =>
       simp only [math.token_math.AmountDeltaU64.lte, ok.injEq, decide_eq_true_eq] at hb; have hv_le : v.val ≤ val2.val := hb; obtain ⟨r3, hr3, h⟩ := bOk h; obtain ⟨cf3, hcf3, h⟩ := bOk h
       cases cf3 with
       | Break residual => exact False.elim (frNe h)
       | Continue val3 =>
        dsimp only at h; have hr3_ok := tbOk hcf3; rw [hr3_ok] at hr3
        have hunfix := (gUD pCur pTgt
         liquidity true a_to_b val3 hr3).1 rfl
        have hfix_full := (tgFD pCur
         pTgt liquidity true a_to_b v hr).1 rfl
        have hfix : (a_to_b = true → liquidity.val * (max pCur.val pTgt.val -
          min pCur.val pTgt.val) * 2 ^ 64 ≤
          v.val * (max pCur.val pTgt.val *
           min pCur.val pTgt.val)) ∧
         (a_to_b = false → liquidity.val * (max pCur.val pTgt.val -
          min pCur.val pTgt.val) ≤ v.val * 2 ^ 64) :=
         ⟨fun hab => (hfix_full.1 hab).2.1, fun hab => (hfix_full.2 hab).1⟩
        obtain ⟨b1, hb1, h⟩ := bOk h; simp only [math.token_math.AmountDeltaU64.exceeds_max, ok.injEq] at hb1; subst hb1; simp only [bf, ↓reduceIte] at h; obtain ⟨afd, hafd, h⟩ := bOk h; simp only [math.token_math.AmountDeltaU64.value, ok.injEq] at hafd; subst hafd
        obtain ⟨h1, h2, h3, h4, h5, h6, hnp⟩ :=
         csTC aRem fee_rate liquidity pCur
          pTgt a_to_b v val3 res hfix hunfix
          (by rw [← hval2_eq]; exact hv_le) h
        exact ⟨h1, h2, h3, h4, h5, fun _ => h6, (fun hc => by cases hc), by
         rw [hnp]; cases a_to_b
         · simp only [bf, ↓reduceIte] at hdir ⊢; exact ⟨hdir, le_refl _⟩
         · simp only [↓reduceIte] at hdir ⊢; exact ⟨le_refl _, hdir⟩⟩
     | false =>
      simp only [bf, ↓reduceIte] at h; obtain ⟨r3, hr3, h⟩ := bOk h; obtain ⟨cf3, hcf3, h⟩ := bOk h
      cases cf3 with
      | Break residual => exact False.elim (frNe h)
      | Continue val3 =>
       dsimp only at h; have hr3_ok := tbOk hcf3; rw [hr3_ok] at hr3; have hnp_b := next_price_between_of_lte_false pCur pTgt
        liquidity val2 true a_to_b val val3 hp_pos hdir hr hb hr3
       obtain ⟨r4, hr4, h⟩ := bOk h; obtain ⟨cf4, hcf4, h⟩ := bOk h
       cases cf4 with
       | Break residual => exact False.elim (frNe h)
       | Continue val4 =>
        dsimp only at h; have hr4_ok := tbOk hcf4; rw [hr4_ok] at hr4
        have hunfix := (gUD pCur val3
         liquidity true a_to_b val4 hr4).1 rfl
        split at h
        ·
         rename_i hnp_eq
         obtain ⟨b1, hb1, h⟩ := bOk h
         cases b1 with
         | true =>
          simp only [↓reduceIte] at h; obtain ⟨r5, hr5, h⟩ := bOk h; obtain ⟨cf5, hcf5, h⟩ := bOk h
          cases cf5 with
          | Break residual => exact False.elim (frNe h)
          | Continue val5 =>
           dsimp only at h; have hr5_ok := tbOk hcf5; rw [hr5_ok] at hr5
           have hfix_full := (gFD pCur val3
            liquidity true a_to_b val5 hr5).1 rfl
           have hval5_le := get_next_sqrt_price_input_delta_le pCur
            liquidity val2 a_to_b val3 val5 hr3 hfix_full
           have hfix : _ ∧ _ := ⟨fun hab => (hfix_full.1 hab).2.1, fun hab => (hfix_full.2 hab).1⟩
           obtain ⟨h1, h2, h3, h4, h5, h6, hnp⟩ :=
            csTC aRem fee_rate liquidity pCur
             val3 a_to_b val5 val4 res hfix hunfix
             (by rw [← hval2_eq]; exact hval5_le) h
           exact ⟨h1, h2, h3, h4, h5, fun _ => h6, (fun hc => by cases hc), by rw [hnp]; exact hnp_b⟩
         | false =>
          simp only [bf, ↓reduceIte] at h
          cases val with
          | ExceedsMax e => simp [math.token_math.AmountDeltaU64.exceeds_max] at hb1
          | Valid v =>
           obtain ⟨afd, hafd, h⟩ := bOk h; simp only [math.token_math.AmountDeltaU64.value, ok.injEq] at hafd; subst hafd; rw [← hnp_eq] at hr
           have hfix_full := (tgFD pCur val3
            liquidity true a_to_b v hr).1 rfl
           have hv_le := get_next_sqrt_price_input_delta_le pCur
            liquidity val2 a_to_b val3 v hr3 hfix_full
           have hfix : _ ∧ _ := ⟨fun hab => (hfix_full.1 hab).2.1, fun hab => (hfix_full.2 hab).1⟩
           obtain ⟨h1, h2, h3, h4, h5, h6, hnp⟩ :=
            csTC aRem fee_rate liquidity pCur
             val3 a_to_b v val4 res hfix hunfix
             (by rw [← hval2_eq]; exact hv_le) h
           exact ⟨h1, h2, h3, h4, h5, fun _ => h6, (fun hc => by cases hc), by rw [hnp]; exact hnp_b⟩
        ·
         obtain ⟨r5, hr5, h⟩ := bOk h; obtain ⟨cf5, hcf5, h⟩ := bOk h
         cases cf5 with
         | Break residual => exact False.elim (frNe h)
         | Continue val5 =>
          dsimp only at h; have hr5_ok := tbOk hcf5; rw [hr5_ok] at hr5
          have hfix_full := (gFD pCur val3
           liquidity true a_to_b val5 hr5).1 rfl
          have hval5_le := get_next_sqrt_price_input_delta_le pCur
           liquidity val2 a_to_b val3 val5 hr3 hfix_full
          have hfix : _ ∧ _ := ⟨fun hab => (hfix_full.1 hab).2.1, fun hab => (hfix_full.2 hab).1⟩
          obtain ⟨h1, h2, h3, h4, h5, h6, hnp⟩ :=
           csTS aRem fee_rate liquidity pCur
            val3 a_to_b val5 val4 res hfix hunfix
            (by rw [← hval2_eq]; exact hval5_le) h
          exact ⟨h1, h2, h3, h4, h5, fun _ => h6, (fun hc => by cases hc), by rw [hnp]; exact hnp_b⟩
  | false =>
   simp only [bf, ↓reduceIte] at h; obtain ⟨b, hb, h⟩ := bOk h
   cases b with
   | true =>
    simp only [↓reduceIte] at h
    cases val with
    | ExceedsMax e => simp [math.token_math.AmountDeltaU64.lte] at hb
    | Valid v =>
     obtain ⟨r1, hr1, h⟩ := bOk h; obtain ⟨cf1, hcf1, h⟩ := bOk h
     cases cf1 with
     | Break residual => exact False.elim (frNe h)
     | Continue val1 =>
      dsimp only at h; have hr1_ok := tbOk hcf1; rw [hr1_ok] at hr1
      have hunfix := (gUD pCur pTgt
       liquidity false a_to_b val1 hr1).2 rfl
      have hfix := (tgFD pCur
       pTgt liquidity false a_to_b v hr).2 rfl
      obtain ⟨b1, hb1, h⟩ := bOk h; simp only [math.token_math.AmountDeltaU64.exceeds_max, ok.injEq] at hb1; subst hb1; simp only [bf, ↓reduceIte] at h; obtain ⟨afd, hafd, h⟩ := bOk h; simp only [math.token_math.AmountDeltaU64.value, ok.injEq] at hafd; subst hafd
      obtain ⟨h1, h2, h3, h4, h5, h6, hnp⟩ :=
       csF aRem fee_rate liquidity pCur
        pTgt a_to_b v val1 res hfix hunfix h
      exact ⟨h1, h2, h3, h4, h5, (fun hc => by cases hc), fun _ => h6, by
       rw [hnp]; cases a_to_b
       · simp only [bf, ↓reduceIte] at hdir ⊢; exact ⟨hdir, le_refl _⟩
       · simp only [↓reduceIte] at hdir ⊢; exact ⟨le_refl _, hdir⟩⟩
   | false =>
    simp only [bf, ↓reduceIte] at h; obtain ⟨r1, hr1, h⟩ := bOk h; obtain ⟨cf1, hcf1, h⟩ := bOk h
    cases cf1 with
    | Break residual => exact False.elim (frNe h)
    | Continue val1 =>
     dsimp only at h; have hr1_ok := tbOk hcf1; rw [hr1_ok] at hr1; have hnp_b := next_price_between_of_lte_false pCur pTgt
      liquidity aRem false a_to_b val val1 hp_pos hdir hr hb hr1
     obtain ⟨r2, hr2, h⟩ := bOk h; obtain ⟨cf2, hcf2, h⟩ := bOk h
     cases cf2 with
     | Break residual => exact False.elim (frNe h)
     | Continue val2 =>
      dsimp only at h; have hr2_ok := tbOk hcf2; rw [hr2_ok] at hr2
      have hunfix := (gUD pCur val1
       liquidity false a_to_b val2 hr2).2 rfl
      split at h
      ·
       rename_i hnp_eq
       obtain ⟨b1, hb1, h⟩ := bOk h
       cases b1 with
       | true =>
        simp only [↓reduceIte] at h; obtain ⟨r3, hr3, h⟩ := bOk h; obtain ⟨cf3, hcf3, h⟩ := bOk h
        cases cf3 with
        | Break residual => exact False.elim (frNe h)
        | Continue val3 =>
         dsimp only at h; have hr3_ok := tbOk hcf3; rw [hr3_ok] at hr3
         have hfix := (gFD pCur val1
          liquidity false a_to_b val3 hr3).2 rfl
         obtain ⟨h1, h2, h3, h4, h5, h6, hnp⟩ :=
          csF aRem fee_rate liquidity pCur
           val1 a_to_b val3 val2 res hfix hunfix h
         exact ⟨h1, h2, h3, h4, h5, (fun hc => by cases hc), fun _ => h6, by rw [hnp]; exact hnp_b⟩
       | false =>
        simp only [bf, ↓reduceIte] at h
        cases val with
        | ExceedsMax e => simp [math.token_math.AmountDeltaU64.exceeds_max] at hb1
        | Valid v =>
         obtain ⟨afd, hafd, h⟩ := bOk h; simp only [math.token_math.AmountDeltaU64.value, ok.injEq] at hafd; subst hafd; rw [← hnp_eq] at hr
         have hfix := (tgFD pCur val1
          liquidity false a_to_b v hr).2 rfl
         obtain ⟨h1, h2, h3, h4, h5, h6, hnp⟩ :=
          csF aRem fee_rate liquidity pCur
           val1 a_to_b v val2 res hfix hunfix h
         exact ⟨h1, h2, h3, h4, h5, (fun hc => by cases hc), fun _ => h6, by rw [hnp]; exact hnp_b⟩
      ·
       obtain ⟨r3, hr3, h⟩ := bOk h; obtain ⟨cf3, hcf3, h⟩ := bOk h
       cases cf3 with
       | Break residual => exact False.elim (frNe h)
       | Continue val3 =>
        dsimp only at h; have hr3_ok := tbOk hcf3; rw [hr3_ok] at hr3
        have hfix := (gFD pCur val1
         liquidity false a_to_b val3 hr3).2 rfl
        obtain ⟨h1, h2, h3, h4, h5, h6, hnp⟩ :=
         csF aRem fee_rate liquidity pCur
          val1 a_to_b val3 val2 res hfix hunfix h
        exact ⟨h1, h2, h3, h4, h5, (fun hc => by cases hc), fun _ => h6, by rw [hnp]; exact hnp_b⟩
end PreProofB033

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
  have hp_pos : 0 < price.val := by omega
  let _ := htarget
  obtain ⟨hinA, hinB, houtB, houtA, hfee, hlimIn, hlimOut, hnp⟩ :=
    PreProofB033.compute_swap_spec amount fee_rate liquidity price target exact_in a_to_b s hp_pos hdir h
  have hfee_mul : orca_whirlpool_math.math.token_math.FEE_RATE_MUL_VALUE.val = 1000000 := by
    simp [orca_whirlpool_math.math.token_math.FEE_RATE_MUL_VALUE]
  rw [hfee_mul] at hfee
  refine ⟨hnp, ?_, ?_, hfee⟩
  · cases a_to_b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hinB rfl, by rw [Nat.mul_assoc s.amount_out.val]; exact houtA rfl⟩
    · simp only [↓reduceIte]
      exact ⟨by rw [Nat.mul_assoc s.amount_in.val]; exact hinA rfl, houtB rfl⟩
  · cases exact_in
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hlimOut rfl
    · simp only [↓reduceIte]; exact hlimIn rfl
