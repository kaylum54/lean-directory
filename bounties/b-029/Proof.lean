import SplStakePoolCore

open Aeneas Aeneas.Std Result

set_option maxHeartbeats 2000000

namespace SplStakePoolDepositWithdraw

private theorem zero_u64_val : (0#u64).val = 0 := by
  simp [UScalar.ofNatCore_val_eq]

private theorem zero_u128_val : (0#u128).val = 0 := by
  simp [UScalar.ofNatCore_val_eq]

private theorem ok_some_eq {α} {a b : α}
    (h : Result.ok (some a) = Result.ok (some b)) : a = b := by
  simpa using Result.ok_injective h

private theorem ok_none_ne_some {α} {a : α}
    (h : Result.ok (none : Option α) = Result.ok (some a)) : False := by
  cases Result.ok_injective h

private theorem cast_u128_u64_val (x : U128) (h : x.val ≤ UScalar.max .U64) :
    (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have h64 : UScalarTy.numBits .U64 = 64 := rfl
  rw [h64]
  apply Nat.mod_eq_of_lt
  rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq] at h
  have hlt : 18446744073709551615 < 2 ^ 64 := by decide
  omega

private theorem floor_no_profit (t T L S : Nat) (h : t * T ≤ L * S) :
    t * (T + L) / (S + t) ≤ L := by
  have hprod : t * (T + L) ≤ (S + t) * L := by
    calc
      t * (T + L) = t * T + t * L := by rw [Nat.mul_add]
      _ ≤ L * S + t * L := Nat.add_le_add_right h (t * L)
      _ = L * S + L * t := by rw [Nat.mul_comm t L]
      _ = L * (S + t) := by rw [← Nat.mul_add]
      _ = (S + t) * L := by rw [Nat.mul_comm]
  exact Nat.div_le_of_le_mul hprod

private theorem deposit_preserves_product
    (pool : spl_stake_pool_core.state.StakePool) (lamports tokens : U64)
    (hempty : pool.pool_token_supply.val = 0 → pool.total_lamports.val = 0)
    (hdeposit : spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit pool lamports =
      Result.ok (some tokens)) :
    tokens.val * pool.total_lamports.val ≤ lamports.val * pool.pool_token_supply.val := by
  unfold spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit at hdeposit
  by_cases hT : pool.total_lamports = 0#u64
  · simp only [ite_eq_left hT] at hdeposit
    have htok : tokens = lamports := (ok_some_eq hdeposit).symm
    have hTv : pool.total_lamports.val = 0 := by
      simpa [zero_u64_val] using congrArg UScalar.val hT
    rw [htok, hTv, Nat.mul_zero]
    exact Nat.zero_le _
  · by_cases hS : pool.pool_token_supply = 0#u64
    · simp only [ite_eq_right hT, ite_eq_left hS] at hdeposit
      have hSv : pool.pool_token_supply.val = 0 := by
        simpa [zero_u64_val] using congrArg UScalar.val hS
      have hTv : pool.total_lamports.val = 0 := hempty hSv
      have hTeq : pool.total_lamports = 0#u64 := by
        apply UScalar.eq_of_val_eq
        rw [hTv, zero_u64_val]
      exact absurd hTeq hT
    · simp only [ite_eq_right hT, ite_eq_right hS, lift, bind_ok] at hdeposit
      cases hmul : U128.checked_mul (UScalar.cast .U128 lamports)
          (UScalar.cast .U128 pool.pool_token_supply) with
      | none =>
        simp only [hmul, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
          bind_ok] at hdeposit
        cases ok_none_ne_some hdeposit
      | some z =>
        simp only [hmul, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok] at hdeposit
        cases hdiv : U128.checked_div z (UScalar.cast .U128 pool.total_lamports) with
        | none =>
          simp only [hdiv,
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
            bind_ok] at hdeposit
          cases ok_none_ne_some hdeposit
        | some q =>
          simp only [hdiv, bind_ok] at hdeposit
          by_cases hle : q.val ≤ UScalar.max .U64
          · simp only [U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
              core.num.tryFromUScalar, ite_eq_left hle, bind_ok, core.result.Result.ok] at hdeposit
            have htok : tokens = UScalar.cast .U64 q := (ok_some_eq hdeposit).symm
            have hms := U128.checked_mul_bv_spec (UScalar.cast .U128 lamports)
              (UScalar.cast .U128 pool.pool_token_supply)
            rw [hmul] at hms
            simp only at hms
            rcases hms with ⟨_, hzval, _⟩
            simp only [U64.cast_U128_val_eq] at hzval
            have hds := U128.checked_div_bv_spec z (UScalar.cast .U128 pool.total_lamports)
            rw [hdiv] at hds
            simp only at hds
            rcases hds with ⟨_, hqval, _⟩
            simp only [U64.cast_U128_val_eq] at hqval
            have hformula :
                tokens.val = lamports.val * pool.pool_token_supply.val / pool.total_lamports.val := by
              rw [htok, cast_u128_u64_val q hle, hqval, hzval]
            rw [hformula]
            exact Nat.div_mul_le_self (lamports.val * pool.pool_token_supply.val)
              pool.total_lamports.val
          · simp only [U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
              core.num.tryFromUScalar, ite_eq_right hle, bind_ok, core.result.Result.ok] at hdeposit
            cases ok_none_ne_some hdeposit

private theorem withdraw_is_floor
    (pool : spl_stake_pool_core.state.StakePool) (tokens out : U64)
    (hwithdraw : spl_stake_pool_core.state.StakePool.calc_lamports_withdraw_amount pool tokens =
      Result.ok (some out)) :
    out.val = tokens.val * pool.total_lamports.val / pool.pool_token_supply.val := by
  unfold spl_stake_pool_core.state.StakePool.calc_lamports_withdraw_amount at hwithdraw
  simp only [lift, bind_ok] at hwithdraw
  cases hmul : U128.checked_mul (UScalar.cast .U128 tokens)
      (UScalar.cast .U128 pool.total_lamports) with
  | none =>
    simp only [hmul, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      bind_ok] at hwithdraw
    cases ok_none_ne_some hwithdraw
  | some z =>
    simp only [hmul, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok] at hwithdraw
    have hms := U128.checked_mul_bv_spec (UScalar.cast .U128 tokens)
      (UScalar.cast .U128 pool.total_lamports)
    rw [hmul] at hms
    simp only at hms
    rcases hms with ⟨_, hzval, _⟩
    simp only [U64.cast_U128_val_eq] at hzval
    by_cases hlt : z < UScalar.cast .U128 pool.pool_token_supply
    · simp only [ite_eq_left hlt] at hwithdraw
      have hout : out = 0#u64 := (ok_some_eq hwithdraw).symm
      have hltv : tokens.val * pool.total_lamports.val < pool.pool_token_supply.val := by
        have hzlt : z.val < pool.pool_token_supply.val := by
          simpa [UScalar.lt_equiv, U64.cast_U128_val_eq] using hlt
        simpa [hzval] using hzlt
      rw [hout, zero_u64_val, Nat.div_eq_zero_iff.mpr (Or.inr hltv)]
    · simp only [ite_eq_right hlt] at hwithdraw
      by_cases hzero : UScalar.cast .U128 pool.pool_token_supply = 0#u128
      · simp only [ite_eq_left hzero] at hwithdraw
        have hout : out = 0#u64 := (ok_some_eq hwithdraw).symm
        have hs0 : pool.pool_token_supply.val = 0 := by
          have := congrArg UScalar.val hzero
          simpa [U64.cast_U128_val_eq, zero_u128_val] using this
        rw [hout, zero_u64_val, hs0, Nat.div_zero]
      · simp only [ite_eq_right hzero] at hwithdraw
        cases hdiv : U128.checked_div z (UScalar.cast .U128 pool.pool_token_supply) with
        | none =>
          simp only [hdiv,
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
            bind_ok] at hwithdraw
          cases ok_none_ne_some hwithdraw
        | some q =>
          simp only [hdiv, bind_ok] at hwithdraw
          by_cases hle : q.val ≤ UScalar.max .U64
          · simp only [U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
              core.num.tryFromUScalar, ite_eq_left hle, bind_ok, core.result.Result.ok] at hwithdraw
            have hout : out = UScalar.cast .U64 q := (ok_some_eq hwithdraw).symm
            have hds := U128.checked_div_bv_spec z (UScalar.cast .U128 pool.pool_token_supply)
            rw [hdiv] at hds
            simp only at hds
            rcases hds with ⟨_, hqval, _⟩
            simp only [U64.cast_U128_val_eq] at hqval
            rw [hout, cast_u128_u64_val q hle, hqval, hzval]
          · simp only [U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
              core.num.tryFromUScalar, ite_eq_right hle, bind_ok, core.result.Result.ok] at hwithdraw
            cases ok_none_ne_some hwithdraw

end SplStakePoolDepositWithdraw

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
  have hratio := SplStakePoolDepositWithdraw.deposit_preserves_product pool lamports tokens hempty hdeposit
  have hout := SplStakePoolDepositWithdraw.withdraw_is_floor pool' tokens out hwithdraw
  rw [hout, hlamports, hsupply]
  exact SplStakePoolDepositWithdraw.floor_no_profit tokens.val pool.total_lamports.val
    lamports.val pool.pool_token_supply.val hratio
