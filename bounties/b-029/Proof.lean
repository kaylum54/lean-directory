import SplStakePoolCore

namespace B029Helpers

open Aeneas Aeneas.Std Result spl_stake_pool_core

private theorem floor_div_mul_add_div_add_le (d S L : Nat) (hS : 0 < S) :
    ((d * S / L) * (L + d)) / (S + d * S / L) ≤ d := by
  set p := d * S / L
  have h1 : p * L ≤ d * S := Nat.div_mul_le_self (d * S) L
  have h2 : p * (L + d) ≤ d * (S + p) := by
    calc
      p * (L + d) = p * L + p * d := Nat.mul_add p L d
      _ ≤ d * S + p * d := Nat.add_le_add_right h1 (p * d)
      _ = d * S + d * p := by rw [Nat.mul_comm p d]
      _ = d * (S + p) := (Nat.mul_add d S p).symm
  have hpos : 0 < S + p := Nat.add_pos_left hS p
  have h3 : (p * (L + d)) / (S + p) ≤ (d * (S + p)) / (S + p) :=
    Nat.div_le_div_right h2
  simpa [Nat.mul_div_cancel d hpos] using h3

private theorem mul_self_div_add_le (d S : Nat) :
    (d * d) / (S + d) ≤ d := by
  cases Nat.eq_zero_or_pos d with
  | inl hd =>
    subst hd
    simp
  | inr hd =>
    have h1 : d * d ≤ d * (S + d) := Nat.mul_le_mul_left d (Nat.le_add_left d S)
    have hpos : 0 < S + d := Nat.add_pos_right S hd
    have h2 : (d * d) / (S + d) ≤ (d * (S + d)) / (S + d) :=
      Nat.div_le_div_right h1
    simpa [Nat.mul_div_cancel d hpos] using h2

private theorem cast_u64_to_u128_val (x : Std.U64) :
    (UScalar.cast .U128 x).val = x.val := by
  have h := UScalar.cast_inBounds_spec (src_ty := .U64) (tgt_ty := .U128) x (by scalar_tac)
  simp only [lift, WP.spec_ok] at h
  exact h

private theorem cast_u128_to_u64_val (x : Std.U128) (hx : x.val ≤ UScalar.max .U64) :
    (UScalar.cast .U64 x).val = x.val := by
  have h := UScalar.cast_inBounds_spec (src_ty := .U128) (tgt_ty := .U64) x (by scalar_tac)
  simp only [lift, WP.spec_ok] at h
  exact h

private theorem u64_val_le_max (x : Std.U64) : x.val ≤ UScalar.max .U64 := by
  scalar_tac

private theorem u64_mul_u128_le_max (a b : Std.U64) :
    (UScalar.cast .U128 a).val * (UScalar.cast .U128 b).val ≤ U128.max := by
  rw [cast_u64_to_u128_val, cast_u64_to_u128_val]
  have ha : a.val ≤ U64.max := by scalar_tac
  have hb : b.val ≤ U64.max := by scalar_tac
  have hmul : a.val * b.val ≤ U64.max * U64.max := Nat.mul_le_mul ha hb
  have hmax : U64.max * U64.max ≤ U128.max := by
    simp [U64.max, U128.max, U64.numBits, U128.numBits]
  exact Nat.le_trans hmul hmax

private theorem calc_pool_tokens_for_deposit_val
    (self : state.StakePool) (stake_lamports pool_tokens : Std.U64)
    (hdep : state.StakePool.calc_pool_tokens_for_deposit self stake_lamports = ok (some pool_tokens)) :
    (self.total_lamports = 0#u64 ∨ self.pool_token_supply = 0#u64) ∧ pool_tokens = stake_lamports ∨
    (self.total_lamports.val ≠ 0 ∧ self.pool_token_supply.val ≠ 0 ∧
      pool_tokens.val = (stake_lamports.val * self.pool_token_supply.val) / self.total_lamports.val) := by
  unfold state.StakePool.calc_pool_tokens_for_deposit at hdep
  by_cases hL : self.total_lamports = 0#u64
  · simp only [hL, ↓reduceIte, ok.injEq, Option.some.injEq] at hdep
    exact Or.inl ⟨Or.inl hL, hdep.symm⟩
  · simp only [hL, ↓reduceIte] at hdep
    by_cases hS : self.pool_token_supply = 0#u64
    · simp only [hS, ↓reduceIte, ok.injEq, Option.some.injEq] at hdep
      exact Or.inl ⟨Or.inr hS, hdep.symm⟩
    · simp only [hS, ↓reduceIte, lift, bind_ok] at hdep
      have hL_nz : self.total_lamports.val ≠ 0 := by scalar_tac
      have hS_nz : self.pool_token_supply.val ≠ 0 := by scalar_tac
      have hmul := U128.checked_mul_bv_spec (UScalar.cast .U128 stake_lamports)
        (UScalar.cast .U128 self.pool_token_supply)
      cases hmo : U128.checked_mul (UScalar.cast .U128 stake_lamports)
          (UScalar.cast .U128 self.pool_token_supply) with
      | none =>
        rw [hmo] at hmul
        have hle := u64_mul_u128_le_max stake_lamports self.pool_token_supply
        omega
      | some val =>
        rw [hmo] at hmul hdep
        rcases hmul with ⟨_, hval_eq, _⟩
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok] at hdep
        have hdiv := U128.checked_div_bv_spec val (UScalar.cast .U128 self.total_lamports)
        cases hdo : U128.checked_div val (UScalar.cast .U128 self.total_lamports) with
        | none =>
          rw [hdo] at hdiv
          rw [cast_u64_to_u128_val] at hdiv
          exact absurd hdiv hL_nz
        | some val1 =>
          rw [hdo] at hdiv hdep
          rcases hdiv with ⟨_, hval1_eq, _⟩
          simp only [bind_ok,
            U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
            core.num.tryFromUScalar] at hdep
          by_cases hfit : val1.val ≤ UScalar.max .U64
          · simp only [hfit, ↓reduceIte, bind_ok, core.result.Result.ok,
              ok.injEq, Option.some.injEq] at hdep
            refine Or.inr ⟨hL_nz, hS_nz, ?_⟩
            rw [← hdep, cast_u128_to_u64_val val1 hfit, hval1_eq, hval_eq,
              cast_u64_to_u128_val, cast_u64_to_u128_val, cast_u64_to_u128_val]
          · simp only [hfit, ↓reduceIte, bind_ok, core.result.Result.ok,
              ok.injEq, reduceCtorEq] at hdep

private theorem calc_lamports_withdraw_amount_spec
    (self : state.StakePool) (pool_tokens : Std.U64)
    (hbound : self.pool_token_supply.val ≠ 0 →
      (pool_tokens.val * self.total_lamports.val) / self.pool_token_supply.val ≤ UScalar.max .U64) :
    ∃ withdrawn : Std.U64,
      state.StakePool.calc_lamports_withdraw_amount self pool_tokens = ok (some withdrawn) ∧
      ((pool_tokens.val * self.total_lamports.val < self.pool_token_supply.val ∨
          self.pool_token_supply.val = 0) ∧ withdrawn = 0#u64 ∨
       (self.pool_token_supply.val ≠ 0 ∧
          withdrawn.val = (pool_tokens.val * self.total_lamports.val) / self.pool_token_supply.val)) := by
  unfold state.StakePool.calc_lamports_withdraw_amount
  simp only [lift, bind_ok]
  have hmul := U128.checked_mul_bv_spec (UScalar.cast .U128 pool_tokens)
    (UScalar.cast .U128 self.total_lamports)
  cases hmo : U128.checked_mul (UScalar.cast .U128 pool_tokens)
      (UScalar.cast .U128 self.total_lamports) with
  | none =>
    rw [hmo] at hmul
    have hle := u64_mul_u128_le_max pool_tokens self.total_lamports
    omega
  | some val =>
    rw [hmo] at hmul
    rcases hmul with ⟨_, hval_eq, _⟩
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
    have hval_nat : val.val = pool_tokens.val * self.total_lamports.val := by
      rw [hval_eq, cast_u64_to_u128_val, cast_u64_to_u128_val]
    have hden_nat : (UScalar.cast .U128 self.pool_token_supply).val = self.pool_token_supply.val :=
      cast_u64_to_u128_val self.pool_token_supply
    by_cases hlt : val < UScalar.cast .U128 self.pool_token_supply
    · simp only [hlt, ↓reduceIte]
      refine ⟨0#u64, rfl, Or.inl ⟨Or.inl ?_, rfl⟩⟩
      have hlt' : val.val < (UScalar.cast .U128 self.pool_token_supply).val := by scalar_tac
      omega
    · simp only [hlt, ↓reduceIte]
      by_cases hden0 : UScalar.cast .U128 self.pool_token_supply = 0#u128
      · simp only [hden0, ↓reduceIte]
        refine ⟨0#u64, rfl, Or.inl ⟨Or.inr ?_, rfl⟩⟩
        have hden0' : (UScalar.cast .U128 self.pool_token_supply).val = 0 := by scalar_tac
        omega
      · simp only [hden0, ↓reduceIte]
        have hS_nz : self.pool_token_supply.val ≠ 0 := by
          intro h0
          apply hden0
          scalar_tac
        have hdiv := U128.checked_div_bv_spec val (UScalar.cast .U128 self.pool_token_supply)
        cases hdo : U128.checked_div val (UScalar.cast .U128 self.pool_token_supply) with
        | none =>
          rw [hdo] at hdiv
          omega
        | some val1 =>
          rw [hdo] at hdiv
          rcases hdiv with ⟨_, hval1_eq, _⟩
          simp only [bind_ok,
            U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
            core.num.tryFromUScalar]
          have hval1_nat :
              val1.val = (pool_tokens.val * self.total_lamports.val) / self.pool_token_supply.val := by
            rw [hval1_eq, hval_nat, hden_nat]
          have hfit : val1.val ≤ UScalar.max .U64 := by
            rw [hval1_nat]
            exact hbound hS_nz
          simp only [hfit, ↓reduceIte, bind_ok, core.result.Result.ok]
          refine ⟨UScalar.cast .U64 val1, rfl, Or.inr ⟨hS_nz, ?_⟩⟩
          rw [cast_u128_to_u64_val val1 hfit, hval1_nat]

theorem deposit_then_withdraw_updated_val_le
    (self self' : state.StakePool) (stake_lamports pool_tokens withdrawn : Std.U64)
    (hempty : self.pool_token_supply.val = 0 → self.total_lamports.val = 0)
    (hdep : state.StakePool.calc_pool_tokens_for_deposit self stake_lamports = ok (some pool_tokens))
    (hL : self'.total_lamports.val = self.total_lamports.val + stake_lamports.val)
    (hS : self'.pool_token_supply.val = self.pool_token_supply.val + pool_tokens.val)
    (hwdr : state.StakePool.calc_lamports_withdraw_amount self' pool_tokens = ok (some withdrawn)) :
    withdrawn.val ≤ stake_lamports.val := by
  have hdep_val := calc_pool_tokens_for_deposit_val self stake_lamports pool_tokens hdep
  rcases hdep_val with ⟨hzero, hpt⟩ | ⟨_, hS_nz, hpt_val⟩
  · subst pool_tokens
    have hL0 : self.total_lamports.val = 0 := by
      rcases hzero with hL0 | hS0
      · scalar_tac
      · exact hempty (by scalar_tac)
    have hle_d : (stake_lamports.val * self'.total_lamports.val) / self'.pool_token_supply.val ≤
        stake_lamports.val := by
      rw [hL, hS, hL0, Nat.zero_add]
      exact mul_self_div_add_le stake_lamports.val self.pool_token_supply.val
    have hbound : self'.pool_token_supply.val ≠ 0 →
        (stake_lamports.val * self'.total_lamports.val) / self'.pool_token_supply.val ≤ UScalar.max .U64 := by
      intro _
      exact Nat.le_trans hle_d (u64_val_le_max stake_lamports)
    rcases calc_lamports_withdraw_amount_spec self' stake_lamports hbound with ⟨w, hw, hspec⟩
    rw [hw] at hwdr
    simp only [ok.injEq, Option.some.injEq] at hwdr
    subst hwdr
    rcases hspec with ⟨_, hw0⟩ | ⟨_, hw_val⟩
    · subst w
      scalar_tac
    · rw [hw_val]
      exact hle_d
  · have hS_pos : 0 < self.pool_token_supply.val := Nat.pos_of_ne_zero hS_nz
    have hle_d : (pool_tokens.val * self'.total_lamports.val) / self'.pool_token_supply.val ≤
        stake_lamports.val := by
      rw [hL, hS, hpt_val]
      exact floor_div_mul_add_div_add_le stake_lamports.val self.pool_token_supply.val
        self.total_lamports.val hS_pos
    have hbound : self'.pool_token_supply.val ≠ 0 →
        (pool_tokens.val * self'.total_lamports.val) / self'.pool_token_supply.val ≤ UScalar.max .U64 := by
      intro _
      exact Nat.le_trans hle_d (u64_val_le_max stake_lamports)
    rcases calc_lamports_withdraw_amount_spec self' pool_tokens hbound with ⟨w, hw, hspec⟩
    rw [hw] at hwdr
    simp only [ok.injEq, Option.some.injEq] at hwdr
    subst hwdr
    rcases hspec with ⟨_, hw0⟩ | ⟨_, hw_val⟩
    · subst w
      scalar_tac
    · rw [hw_val]
      exact hle_d

end B029Helpers

theorem spl_stake_pool_core.state.StakePool.deposit_then_withdraw_no_profit
    (pool pool' : spl_stake_pool_core.state.StakePool) (lamports tokens out : Aeneas.Std.U64)
    (hempty : pool.pool_token_supply.val = 0 → pool.total_lamports.val = 0)
    (hdeposit : spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit pool lamports =
      Aeneas.Std.Result.ok (some tokens))
    (hlamports : pool'.total_lamports.val = pool.total_lamports.val + lamports.val)
    (hsupply : pool'.pool_token_supply.val = pool.pool_token_supply.val + tokens.val)
    (hwithdraw : spl_stake_pool_core.state.StakePool.calc_lamports_withdraw_amount pool' tokens =
      Aeneas.Std.Result.ok (some out)) :
    out.val ≤ lamports.val := by
  exact B029Helpers.deposit_then_withdraw_updated_val_le
    pool pool' lamports tokens out hempty hdeposit hlamports hsupply hwithdraw
