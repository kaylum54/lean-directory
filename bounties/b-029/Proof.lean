import SplStakePoolCore

open Aeneas Aeneas.Std Result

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
  have hdep : tokens.val * pool.total_lamports.val ≤
      lamports.val * pool.pool_token_supply.val := by
    unfold spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit at hdeposit
    split at hdeposit
    · rename_i hT
      have hTv : pool.total_lamports.val = 0 := by rw [hT]; rfl
      rw [hTv]; simp
    · split at hdeposit
      · rename_i hT hS
        have hSv : pool.pool_token_supply.val = 0 := by rw [hS]; rfl
        rw [hempty hSv]; simp
      · rename_i hT hS
        simp only [lift, bind_ok] at hdeposit
        cases hmul : U128.checked_mul (UScalar.cast UScalarTy.U128 lamports)
            (UScalar.cast UScalarTy.U128 pool.pool_token_supply) with
        | none =>
          rw [hmul] at hdeposit
          simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at hdeposit
        | some val =>
          have hval := U128.checked_mul_bv_spec (UScalar.cast UScalarTy.U128 lamports)
            (UScalar.cast UScalarTy.U128 pool.pool_token_supply)
          rw [hmul] at hval hdeposit
          simp only [U64.cast_U128_val_eq] at hval
          simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok] at hdeposit
          cases hdiv : val.checked_div (UScalar.cast UScalarTy.U128 pool.total_lamports) with
          | none =>
            rw [hdiv] at hdeposit
            simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at hdeposit
          | some val1 =>
            have hval1 := U128.checked_div_bv_spec val (UScalar.cast UScalarTy.U128 pool.total_lamports)
            rw [hdiv] at hval1 hdeposit
            simp only [U64.cast_U128_val_eq] at hval1
            simp only [bind_ok] at hdeposit
            unfold U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
              core.num.tryFromUScalar at hdeposit
            split at hdeposit
            · rename_i hle
              simp only [bind_ok, core.result.Result.ok, Result.ok.injEq, Option.some.injEq] at hdeposit
              have htok : tokens.val = val1.val := by
                rw [← hdeposit]
                simp only [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
                apply Nat.mod_eq_of_lt
                scalar_tac
              rw [htok, hval1.2.1, hval.2.1]
              exact Nat.div_mul_le_self _ _
            · simp [core.result.Result.ok] at hdeposit
  have hw : out.val = 0 ∨ (0 < pool'.pool_token_supply.val ∧
      out.val * pool'.pool_token_supply.val ≤ tokens.val * pool'.total_lamports.val) := by
    unfold spl_stake_pool_core.state.StakePool.calc_lamports_withdraw_amount at hwithdraw
    simp only [lift, bind_ok] at hwithdraw
    cases hmul : U128.checked_mul (UScalar.cast UScalarTy.U128 tokens)
        (UScalar.cast UScalarTy.U128 pool'.total_lamports) with
    | none =>
      rw [hmul] at hwithdraw
      simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at hwithdraw
    | some val =>
      have hval := U128.checked_mul_bv_spec (UScalar.cast UScalarTy.U128 tokens)
        (UScalar.cast UScalarTy.U128 pool'.total_lamports)
      rw [hmul] at hval hwithdraw
      simp only [U64.cast_U128_val_eq] at hval
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok] at hwithdraw
      split at hwithdraw
      · left
        simp only [Result.ok.injEq, Option.some.injEq] at hwithdraw
        rw [← hwithdraw]; rfl
      · split at hwithdraw
        · left
          simp only [Result.ok.injEq, Option.some.injEq] at hwithdraw
          rw [← hwithdraw]; rfl
        · cases hdiv : val.checked_div (UScalar.cast UScalarTy.U128 pool'.pool_token_supply) with
          | none =>
            rw [hdiv] at hwithdraw
            simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at hwithdraw
          | some val1 =>
            have hval1 := U128.checked_div_bv_spec val
              (UScalar.cast UScalarTy.U128 pool'.pool_token_supply)
            rw [hdiv] at hval1 hwithdraw
            simp only [U64.cast_U128_val_eq] at hval1
            simp only [bind_ok] at hwithdraw
            unfold U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
              core.num.tryFromUScalar at hwithdraw
            split at hwithdraw
            · rename_i hle
              simp only [bind_ok, core.result.Result.ok, Result.ok.injEq, Option.some.injEq] at hwithdraw
              have hout : out.val = val1.val := by
                rw [← hwithdraw]
                simp only [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
                apply Nat.mod_eq_of_lt
                scalar_tac
              right
              refine ⟨Nat.pos_of_ne_zero hval1.1, ?_⟩
              rw [hout, hval1.2.1, hval.2.1]
              exact Nat.div_mul_le_self _ _
            · simp [core.result.Result.ok] at hwithdraw
  rcases hw with h0 | ⟨hpos, hw⟩
  · omega
  · rw [hsupply] at hw hpos
    rw [hlamports] at hw
    apply Nat.le_of_mul_le_mul_right (c := pool.pool_token_supply.val + tokens.val) _ hpos
    calc out.val * (pool.pool_token_supply.val + tokens.val)
        ≤ tokens.val * (pool.total_lamports.val + lamports.val) := hw
      _ = tokens.val * pool.total_lamports.val + tokens.val * lamports.val :=
          Nat.left_distrib _ _ _
      _ ≤ lamports.val * pool.pool_token_supply.val + tokens.val * lamports.val :=
          Nat.add_le_add_right hdep _
      _ = lamports.val * (pool.pool_token_supply.val + tokens.val) := by
          rw [Nat.mul_comm tokens.val lamports.val, ← Nat.left_distrib]
