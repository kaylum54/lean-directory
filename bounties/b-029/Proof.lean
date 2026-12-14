import SplStakePoolCore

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
  -- Deposit: either the pool is empty and tokens are minted one-for-one
  -- (with `hempty` forcing `total = 0` also when `supply = 0`), or
  -- `tokens = ⌊lamports * supply / total⌋`, so `tokens * total ≤ lamports * supply`.
  have hdep : (tokens.val = lamports.val ∧ pool.total_lamports.val = 0) ∨
      (tokens.val * pool.total_lamports.val ≤ lamports.val * pool.pool_token_supply.val ∧
       0 < pool.pool_token_supply.val) := by
    simp [spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      core.result.Result.ok,
      U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
      Aeneas.Std.core.num.tryFromUScalar] at hdeposit
    split_ifs at hdeposit with hT hS
    · left
      simp at hdeposit
      exact ⟨by rw [hdeposit], by scalar_tac⟩
    · left
      simp at hdeposit
      refine ⟨by rw [hdeposit], hempty ?_⟩
      scalar_tac
    · simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hdeposit
      cases hm : Aeneas.Std.U128.checked_mul
          (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 lamports)
          (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 pool.pool_token_supply) with
      | none => rw [hm] at hdeposit; simp at hdeposit
      | some val =>
        rw [hm] at hdeposit
        simp only [Aeneas.Std.bind_ok] at hdeposit
        cases hd : val.checked_div
            (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 pool.total_lamports) with
        | none => rw [hd] at hdeposit; simp at hdeposit
        | some val1 =>
          rw [hd] at hdeposit
          simp only [Aeneas.Std.bind_ok] at hdeposit
          split_ifs at hdeposit with hb
          · right
            have hmul : val.val = lamports.val * pool.pool_token_supply.val := by
              have hspec := Aeneas.Std.U128.checked_mul_bv_spec
                (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 lamports)
                (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 pool.pool_token_supply)
              rw [hm] at hspec
              rw [hspec.2.1, Aeneas.Std.U64.cast_U128_val_eq, Aeneas.Std.U64.cast_U128_val_eq]
            have hdiv : val1.val = val.val / pool.total_lamports.val := by
              have hspec := Aeneas.Std.U128.checked_div_bv_spec val
                (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 pool.total_lamports)
              rw [hd] at hspec
              rw [hspec.2.1, Aeneas.Std.U64.cast_U128_val_eq]
            have htok : tokens.val = val1.val := by
              simp at hdeposit
              rw [← hdeposit]
              apply Aeneas.Std.UScalar.cast_val_mod_pow_of_inBounds_eq
              simp only [Aeneas.Std.UScalarTy.U64_numBits_eq]
              rw [Aeneas.Std.U64.max_eq] at hb
              omega
            constructor
            · rw [htok, hdiv, hmul]
              exact Nat.div_mul_le_self _ _
            · scalar_tac
          · simp at hdeposit
  -- Withdraw: either nothing is paid out, or
  -- `out = ⌊tokens * total' / supply'⌋`, so `out * supply' ≤ tokens * total'`.
  have hwd : out.val = 0 ∨
      (out.val * pool'.pool_token_supply.val ≤ tokens.val * pool'.total_lamports.val ∧
       0 < pool'.pool_token_supply.val) := by
    simp [spl_stake_pool_core.state.StakePool.calc_lamports_withdraw_amount,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      core.result.Result.ok,
      U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
      Aeneas.Std.core.num.tryFromUScalar] at hwithdraw
    simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hwithdraw
    cases hm : Aeneas.Std.U128.checked_mul
        (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 tokens)
        (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 pool'.total_lamports) with
    | none => rw [hm] at hwithdraw; simp at hwithdraw
    | some val =>
      rw [hm] at hwithdraw
      simp only [Aeneas.Std.bind_ok] at hwithdraw
      split_ifs at hwithdraw with hlt hden
      · left; simp at hwithdraw; rw [← hwithdraw]; rfl
      · left; simp at hwithdraw; rw [← hwithdraw]; rfl
      · cases hd : val.checked_div
            (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 pool'.pool_token_supply) with
        | none => rw [hd] at hwithdraw; simp at hwithdraw
        | some val1 =>
          rw [hd] at hwithdraw
          simp only [Aeneas.Std.bind_ok] at hwithdraw
          split_ifs at hwithdraw with hb
          · right
            have hmul : val.val = tokens.val * pool'.total_lamports.val := by
              have hspec := Aeneas.Std.U128.checked_mul_bv_spec
                (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 tokens)
                (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 pool'.total_lamports)
              rw [hm] at hspec
              rw [hspec.2.1, Aeneas.Std.U64.cast_U128_val_eq, Aeneas.Std.U64.cast_U128_val_eq]
            have hdiv : val1.val = val.val / pool'.pool_token_supply.val := by
              have hspec := Aeneas.Std.U128.checked_div_bv_spec val
                (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 pool'.pool_token_supply)
              rw [hd] at hspec
              rw [hspec.2.1, Aeneas.Std.U64.cast_U128_val_eq]
            have hsupply' : 0 < pool'.pool_token_supply.val := by
              have hspec := Aeneas.Std.U128.checked_div_bv_spec val
                (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U128 pool'.pool_token_supply)
              rw [hd] at hspec
              rw [Aeneas.Std.U64.cast_U128_val_eq] at hspec
              omega
            have hout : out.val = val1.val := by
              simp at hwithdraw
              rw [← hwithdraw]
              apply Aeneas.Std.UScalar.cast_val_mod_pow_of_inBounds_eq
              simp only [Aeneas.Std.UScalarTy.U64_numBits_eq]
              rw [Aeneas.Std.U64.max_eq] at hb
              omega
            constructor
            · rw [hout, hdiv, hmul]
              exact Nat.div_mul_le_self _ _
            · exact hsupply'
          · simp at hwithdraw
  rcases hwd with h0 | ⟨hwdle, hsupply'⟩
  · omega
  · rw [hlamports, hsupply] at hwdle
    rw [hsupply] at hsupply'
    rcases hdep with ⟨hK, hT⟩ | ⟨hdepLe, hS⟩
    · -- Empty pool: `tokens = lamports`, `total = 0`. If `out ≥ lamports + 1` then
      -- `(lamports+1) * (supply+lamports) ≤ out * (supply+lamports) ≤ lamports * lamports`,
      -- impossible since `supply + lamports > 0`.
      by_contra hcon
      have hcon : lamports.val < out.val := Nat.lt_of_not_ge hcon
      rw [hK, hT] at hwdle
      rw [hK] at hsupply'
      simp only [zero_add] at hwdle
      have h1 : (lamports.val + 1) * (pool.pool_token_supply.val + lamports.val) ≤
          out.val * (pool.pool_token_supply.val + lamports.val) :=
        Nat.mul_le_mul_right _ hcon
      have e : (lamports.val + 1) * (pool.pool_token_supply.val + lamports.val) =
          lamports.val * pool.pool_token_supply.val + lamports.val * lamports.val +
            pool.pool_token_supply.val + lamports.val := by ring
      omega
    · -- Nonempty pool: if `out ≥ lamports + 1` then
      -- `(lamports+1) * (supply+tokens) ≤ out * (supply+tokens)
      --    ≤ tokens * (total+lamports)`,
      -- but the left side exceeds the right by at least `supply + tokens > 0`
      -- using `tokens * total ≤ lamports * supply`.
      by_contra hcon
      have hcon : lamports.val < out.val := Nat.lt_of_not_ge hcon
      have h1 : (lamports.val + 1) * (pool.pool_token_supply.val + tokens.val) ≤
          out.val * (pool.pool_token_supply.val + tokens.val) :=
        Nat.mul_le_mul_right _ hcon
      have e1 : (lamports.val + 1) * (pool.pool_token_supply.val + tokens.val) =
          lamports.val * pool.pool_token_supply.val + pool.pool_token_supply.val +
            lamports.val * tokens.val + tokens.val := by ring
      have e2 : tokens.val * (pool.total_lamports.val + lamports.val) =
          tokens.val * pool.total_lamports.val + tokens.val * lamports.val := by ring
      have e3 : tokens.val * lamports.val = lamports.val * tokens.val := Nat.mul_comm _ _
      omega
