import TokenSwap
open TokenSwap

private theorem share_after_deposit (x y a b s l : Nat)
    (hlx : l * x ≤ a * s) (hly : l * y ≤ b * s) :
    x * y * (s + l) ^ 2 ≤ (x + a) * (y + b) * s ^ 2 := by
  have hx : x * (s + l) ≤ (x + a) * s := by
    calc
      x * (s + l) = x * s + l * x := by rw [Nat.mul_add, Nat.mul_comm x l]
      _ ≤ x * s + a * s := Nat.add_le_add_left hlx _
      _ = (x + a) * s := by rw [Nat.add_mul]
  have hy : y * (s + l) ≤ (y + b) * s := by
    calc
      y * (s + l) = y * s + l * y := by rw [Nat.mul_add, Nat.mul_comm y l]
      _ ≤ y * s + b * s := Nat.add_le_add_left hly _
      _ = (y + b) * s := by rw [Nat.add_mul]
  calc
    x * y * (s + l) ^ 2 = (x * (s + l)) * (y * (s + l)) := by
      simp [Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ ((x + a) * s) * ((y + b) * s) := Nat.mul_le_mul hx hy
    _ = (x + a) * (y + b) * s ^ 2 := by
      simp [Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

private theorem share_after_withdraw (x y s m a b : Nat)
    (hax : a * s ≤ m * x) (hby : b * s ≤ m * y) :
    x * y * (s - m) ^ 2 ≤ (x - a) * (y - b) * s ^ 2 := by
  have hx : x * (s - m) ≤ (x - a) * s := by
    rw [Nat.mul_sub_left_distrib, Nat.sub_mul]
    exact Nat.sub_le_sub_left (by simpa [Nat.mul_comm] using hax) (x * s)
  have hy : y * (s - m) ≤ (y - b) * s := by
    rw [Nat.mul_sub_left_distrib, Nat.sub_mul]
    exact Nat.sub_le_sub_left (by simpa [Nat.mul_comm] using hby) (y * s)
  calc
    x * y * (s - m) ^ 2 = (x * (s - m)) * (y * (s - m)) := by
      simp [Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ ((x - a) * s) * ((y - b) * s) := Nat.mul_le_mul hx hy
    _ = (x - a) * (y - b) * s ^ 2 := by
      simp [Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  cases hs with
  | deposit w w' amountA amountB minimumLpOut h =>
      unfold TokenSwap.depositLiquidity TokenSwap.depositAndMint at h
      ok_facts h
      all_goals try subst pool'
      case inl =>
        simp only [TokenSwap.Pool.effectiveA, TokenSwap.Pool.effectiveB]
        let x := pool.vaultA - pool.owedA
        let y := pool.vaultB - pool.owedB
        let s := pool.lpSupply + MINIMUM_LIQUIDITY
        let b := amountA * y / x
        let l := min (amountA * s / x) (b * s / y)
        have hOA := hp.owedA_le
        have hOB := hp.owedB_le
        have hx : 0 < x := by simpa [x, TokenSwap.Pool.effectiveA] using hp.effectiveA_pos
        have hy : 0 < y := by simpa [y, TokenSwap.Pool.effectiveB] using hp.effectiveB_pos
        have hLx : l * x ≤ amountA * s := by
          apply (Nat.le_div_iff_mul_le hx).1
          dsimp [l, s]
          exact Nat.min_le_left _ _
        have hLy : l * y ≤ b * s := by
          apply (Nat.le_div_iff_mul_le hy).1
          dsimp [l, s, b]
          exact Nat.min_le_right _ _
        have hA : pool.vaultA + amountA - pool.owedA = x + amountA := by
          dsimp [x]
          omega
        have hB : pool.vaultB + b - pool.owedB = y + b := by
          rw [Nat.add_comm pool.vaultB b, Nat.add_sub_assoc hOB b]
          dsimp [y]
          rw [Nat.add_comm b (pool.vaultB - pool.owedB)]
        have hS : pool.lpSupply + l + MINIMUM_LIQUIDITY = s + l := by
          dsimp [s]
          omega
        rw [hA, hB, hS]
        exact share_after_deposit x y amountA b s l hLx hLy
      case inr =>
        simp only [TokenSwap.Pool.effectiveA, TokenSwap.Pool.effectiveB]
        let x := pool.vaultA - pool.owedA
        let y := pool.vaultB - pool.owedB
        let s := pool.lpSupply + MINIMUM_LIQUIDITY
        let a := amountB * x / y
        let l := min (a * s / x) (amountB * s / y)
        have hOA := hp.owedA_le
        have hOB := hp.owedB_le
        have hx : 0 < x := by simpa [x, TokenSwap.Pool.effectiveA] using hp.effectiveA_pos
        have hy : 0 < y := by simpa [y, TokenSwap.Pool.effectiveB] using hp.effectiveB_pos
        have hLx : l * x ≤ a * s := by
          apply (Nat.le_div_iff_mul_le hx).1
          dsimp [l, s, a]
          exact Nat.min_le_left _ _
        have hLy : l * y ≤ amountB * s := by
          apply (Nat.le_div_iff_mul_le hy).1
          dsimp [l, s]
          exact Nat.min_le_right _ _
        have hA : pool.vaultA + a - pool.owedA = x + a := by
          rw [Nat.add_comm pool.vaultA a, Nat.add_sub_assoc hOA a]
          dsimp [x]
          rw [Nat.add_comm a (pool.vaultA - pool.owedA)]
        have hB : pool.vaultB + amountB - pool.owedB = y + amountB := by
          rw [Nat.add_comm pool.vaultB amountB, Nat.add_sub_assoc hOB amountB]
          dsimp [y]
          rw [Nat.add_comm amountB (pool.vaultB - pool.owedB)]
        have hS : pool.lpSupply + l + MINIMUM_LIQUIDITY = s + l := by
          dsimp [s]
          omega
        rw [hA, hB, hS]
        exact share_after_deposit x y a amountB s l hLx hLy
  | withdraw w w' amount minimumAOut minimumBOut h =>
      unfold TokenSwap.withdrawLiquidity at h
      ok_facts h
      all_goals try subst pool'
      all_goals
        simp only [TokenSwap.Pool.effectiveA, TokenSwap.Pool.effectiveB]
        let x := pool.vaultA - pool.owedA
        let y := pool.vaultB - pool.owedB
        let s := pool.lpSupply + MINIMUM_LIQUIDITY
        let outA := amount * x / s
        let outB := amount * y / s
        have hLp : amount ≤ pool.lpSupply := by assumption
        have hOA := hp.owedA_le
        have hOB := hp.owedB_le
        have hAout : outA * s ≤ amount * x := by
          dsimp [outA, s, x]
          simpa [Nat.mul_comm] using Nat.div_mul_le_self (amount * (pool.vaultA - pool.owedA))
            (pool.lpSupply + MINIMUM_LIQUIDITY)
        have hBout : outB * s ≤ amount * y := by
          dsimp [outB, s, y]
          simpa [Nat.mul_comm] using Nat.div_mul_le_self (amount * (pool.vaultB - pool.owedB))
            (pool.lpSupply + MINIMUM_LIQUIDITY)
        have hA : pool.vaultA - outA - pool.owedA = x - outA := by
          dsimp [x]
          omega
        have hB : pool.vaultB - outB - pool.owedB = y - outB := by
          dsimp [y]
          omega
        have hS : pool.lpSupply - amount + MINIMUM_LIQUIDITY = s - amount := by
          dsimp [s]
          omega
        rw [hA, hB, hS]
        exact share_after_withdraw x y s amount outA outB hAout hBout
  | swap w w' inputIsA input minimumOutput h =>
      unfold TokenSwap.swapTokens at h
      ok_facts h
      all_goals try subst pool'
      all_goals
        simp only [TokenSwap.Pool.effectiveA, TokenSwap.Pool.effectiveB]
        apply Nat.mul_le_mul_right
        assumption
  | claim w w' h =>
      unfold TokenSwap.claimAdminFees at h
      ok_facts h
      all_goals try subst pool'
      case inl.inl =>
        simp [TokenSwap.Pool.effectiveA, TokenSwap.Pool.effectiveB]
      case inl.inr =>
        have hB0 : pool.owedB = 0 := by omega
        simp [TokenSwap.Pool.effectiveA, TokenSwap.Pool.effectiveB, hB0]
      case inr.inl =>
        have hA0 : pool.owedA = 0 := by omega
        simp [TokenSwap.Pool.effectiveA, TokenSwap.Pool.effectiveB, hA0]
      case inr.inr =>
        have hA0 : pool.owedA = 0 := by omega
        have hB0 : pool.owedB = 0 := by omega
        simp [TokenSwap.Pool.effectiveA, TokenSwap.Pool.effectiveB, hA0, hB0]

