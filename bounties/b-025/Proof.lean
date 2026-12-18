-- Candidate 1 for b-025 — DRAFT, text only.
-- NOT compiled, NOT copied into the package Proof.lean, NOT committed, NOT pushed.
-- Status: b-025 "open" (verified live 2026-12-18 18:57 WIB, lean.directory/bounties/b-025.md),
-- reward 771,977.389371 $LDR, repo Solizardking/lean-solana-client at pinned commit
-- a16a33fe887a584437cdd47c3b9a3e061af6d0bb (verified: local clone master HEAD is
-- exactly that commit, read from .git/refs/heads/master), toolchain leanprover/lean4:v4.36.0,
-- CI build 32s, heavy_dependencies [].
-- COMPETITION: HOT — 25+ OPEN PRs titled "bounty b-025" on kaylum54/lean-directory
-- (earliest 2026-12-18 10:09 UTC, latest 11:57 UTC at last check). Status is still
-- "open" (no proof recorded as in review, none paid), so first passing proof wins
-- and speed matters. Parent must move fast to fork CI.
-- LOCAL BUILD: BLOCKED, not attempted. The clone/build step failed an execution-risk
-- check (cloning/building runs third-party code); it needs Will's explicit acceptance
-- naming the code-execution risk (as he gave for b-029) before any `lake build` /
-- `lake env lean` is run on this repo. lake-manifest.json has packages: [] and the
-- lakefile declares no external dependencies, so a local build is plausible in ~32s
-- once that acceptance is given — that would replace 6-minute CI iterations.
-- PATTERN: the winner pattern learned from b-029 (winner-b029-Proof.lean, PR 67):
-- small standalone helper lemmas first, then pure-Nat composition; unfold + split
-- on the definitions; simp/show with INSTANTIATED equalities (here: `show` with the
-- min already reduced, `rw` with the instantiated mint equality). This proof is
-- pure Nat — no Aeneas, no Mathlib — and it reuses the repo's own checked patterns:
-- `removeLiq_le_reserves` (Poc/Amm.lean:191) for Nat.div_le_of_le_mul,
-- `addLiq_reserves` (proofs/AmmInvariants.lean) for unfold + split + rfl,
-- `removeLiq_le_reserves_all` for Nat.min_le_right / Nat.min_eq_left.
-- LEMMA NAMES VERIFIED in the repo's own checked proofs (all in
-- ~/workspace/lean-directory-b025/clawd-lean-solana-client):
--   Nat.div_le_of_le_mul — Poc/Amm.lean: feeAfter_le, quoteOut_le, removeLiq_le_reserves
--   Nat.mul_le_mul — Poc/Amm.lean: removeLiq_le_reserves (Nat.mul_le_mul hsh (Nat.le_refl _))
--   Nat.mul_add, Nat.add_mul — Poc/Amm.lean: quoteOut_le, k_grows_aux
--   Nat.mul_comm — Poc/Amm.lean: quoteOut_le, k_grows_aux
--   Nat.div_mul_le_self — Poc/Amm.lean: swap_k_nondecreasing (Nat.div_mul_le_self _ _)
--   Nat.min_eq_left — Poc/Amm.lean: removeLiq_le_reserves (Nat.min_eq_left hsh)
--   Nat.min_le_right — proofs/AmmInvariants.lean: removeLiq_le_reserves_all
--   Nat.min_le_left — core Lean, symmetric to the verified Nat.min_le_right
--   Nat.le_refl — used throughout both files
--   omega — used in Poc/Amm.lean (swap_out_lt_reserve) and AmmInvariants.lean
-- MATH: let S = p.shares, R0/R1 reserves, m = minted shares, q = addLiq pool.
-- q.r0 = R0 + a0, q.r1 = R1 + a1, and removeLiq burns min m q.shares = m (m <= q.shares
-- in both branches), paying m * q.r0 / q.shares and m * q.r1 / q.shares.
-- Empty branch (S = 0): hempty gives R0 = R1 = 0, so q = (a0, a1, sqrt(a0*a1));
-- payout = m * a0 / m <= a0 by div_le_of_le_mul + le_refl (works even for m = 0).
-- Non-empty branch: m = min (a0*S/R0) (a1*S/R1), so m * R0 <= (a0*S/R0) * R0 <= a0*S
-- (Nat.mul_le_mul + Nat.div_mul_le_self); then m * (R0 + a0) <= (S + m) * a0, so the
-- payout m * (R0 + a0) / (S + m) <= a0 by Nat.div_le_of_le_mul. Same for token 1.
-- LEAST-SURE STEP: `addLiq_facts` — whether `unfold addLiq; split` leaves the
-- `.2` / `.1.shares` components provable by plain `rfl` (the repo's own
-- addLiq_reserves proves the r0/r1 parts this way, but the .2/shares parts are
-- new here). Next most sure-to-check: the `show` in `removeLiq_payout`
-- (repo's removeLiq_le_reserves uses the identical `show` for the .2.1/.2.2
-- projections, so this is the same defeq).
import Poc.Amm

open Poc.Amm

namespace B025

/-- addLiq, by branch: reserves always grow by the deposited amounts; the empty
    branch mints Nat.sqrt (a0 * a1), the non-empty branch mints the
    min-proportional amount. Pattern copied from AmmInvariants.addLiq_reserves
    (unfold + split, rfl). -/
theorem addLiq_facts (p : Pool) (a0 a1 : Nat) :
    (addLiq p a0 a1).1.r0 = p.r0 + a0 ∧
    (addLiq p a0 a1).1.r1 = p.r1 + a1 ∧
    ((p.shares = 0 ∧ (addLiq p a0 a1).2 = Nat.sqrt (a0 * a1) ∧
        (addLiq p a0 a1).1.shares = Nat.sqrt (a0 * a1)) ∨
      (p.shares ≠ 0 ∧ (addLiq p a0 a1).2 = min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) ∧
        (addLiq p a0 a1).1.shares = p.shares + (addLiq p a0 a1).2)) := by
  unfold addLiq
  split
  · rename_i h
    exact ⟨rfl, rfl, Or.inl ⟨h, rfl, rfl⟩⟩
  · rename_i h
    exact ⟨rfl, rfl, Or.inr ⟨h, rfl, rfl⟩⟩

/-- removeLiq payout formula when the burn does not exceed the supply: the
    clamped `min m q.shares` is just `m`. The `show` is the same defeq the
    repo's own removeLiq_le_reserves uses for the .2.1 / .2.2 projections. -/
theorem removeLiq_payout (q : Pool) (m : Nat) (hm : m ≤ q.shares) :
    (removeLiq q m).2.1 = m * q.r0 / q.shares ∧
    (removeLiq q m).2.2 = m * q.r1 / q.shares := by
  have hmin : min m q.shares = m := Nat.min_eq_left hm
  constructor
  · show min m q.shares * q.r0 / q.shares = m * q.r0 / q.shares
    rw [hmin]
  · show min m q.shares * q.r1 / q.shares = m * q.r1 / q.shares
    rw [hmin]

/-- The min-proportional mint is bounded against each reserve:
    m * R0 ≤ a0 * S and m * R1 ≤ a1 * S. The key step is
    (a0 * S / R0) * R0 ≤ a0 * S (Nat.div_mul_le_self). -/
theorem min_mint_bound (m S R0 R1 a0 a1 : Nat)
    (hm : m = min (a0 * S / R0) (a1 * S / R1)) :
    m * R0 ≤ a0 * S ∧ m * R1 ≤ a1 * S := by
  have hm0 : m ≤ a0 * S / R0 := by rw [hm]; exact Nat.min_le_left _ _
  have hm1 : m ≤ a1 * S / R1 := by rw [hm]; exact Nat.min_le_right _ _
  constructor
  · calc m * R0 ≤ (a0 * S / R0) * R0 := Nat.mul_le_mul hm0 (Nat.le_refl R0)
      _ ≤ a0 * S := Nat.div_mul_le_self _ _
  · calc m * R1 ≤ (a1 * S / R1) * R1 := Nat.mul_le_mul hm1 (Nat.le_refl R1)
      _ ≤ a1 * S := Nat.div_mul_le_self _ _

/-- Pure-Nat payout bound: if m * R0 ≤ a0 * S and m * R1 ≤ a1 * S, then
    burning m shares of a pool (R0 + a0, R1 + a1, S + m) pays at most a0 / a1.
    Via Nat.div_le_of_le_mul: m * (R0 + a0) ≤ (S + m) * a0. -/
theorem payout_bound (m S R0 R1 a0 a1 : Nat)
    (hR0 : m * R0 ≤ a0 * S) (hR1 : m * R1 ≤ a1 * S) :
    m * (R0 + a0) / (S + m) ≤ a0 ∧ m * (R1 + a1) / (S + m) ≤ a1 := by
  constructor
  · apply Nat.div_le_of_le_mul
    have h1 : m * (R0 + a0) = m * R0 + m * a0 := Nat.mul_add _ _ _
    have h2 : (S + m) * a0 = S * a0 + m * a0 := Nat.add_mul _ _ _
    have hc1 : S * a0 = a0 * S := Nat.mul_comm _ _
    omega
  · apply Nat.div_le_of_le_mul
    have h1 : m * (R1 + a1) = m * R1 + m * a1 := Nat.mul_add _ _ _
    have h2 : (S + m) * a1 = S * a1 + m * a1 := Nat.add_mul _ _ _
    have hc1 : S * a1 = a1 * S := Nat.mul_comm _ _
    omega

end B025

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  obtain ⟨hr0, hr1, hor⟩ := B025.addLiq_facts p a0 a1
  rcases hor with ⟨hS0, hm, hshares⟩ | ⟨_hSne, hm, hshares⟩
  · -- Empty pool: hempty gives r0 = r1 = 0, so the new pool is (a0, a1, sqrt).
    have hR := hempty hS0
    have hq0 : (addLiq p a0 a1).1.r0 = a0 := by omega
    have hq1 : (addLiq p a0 a1).1.r1 = a1 := by omega
    have hmle : (addLiq p a0 a1).2 ≤ (addLiq p a0 a1).1.shares := by omega
    obtain ⟨hp0, hp1⟩ := B025.removeLiq_payout _ _ hmle
    rw [hp0, hp1, hq0, hq1, hshares, hm]
    exact ⟨Nat.div_le_of_le_mul (Nat.le_refl _), Nat.div_le_of_le_mul (Nat.le_refl _)⟩
  · -- Non-empty pool: min-proportional mint, pro-rata burn.
    have hmle : (addLiq p a0 a1).2 ≤ (addLiq p a0 a1).1.shares := by omega
    obtain ⟨hp0, hp1⟩ := B025.removeLiq_payout _ _ hmle
    obtain ⟨hR0, hR1⟩ := B025.min_mint_bound _ _ _ _ _ _ hm
    obtain ⟨hb0, hb1⟩ := B025.payout_bound _ _ _ _ _ _ hR0 hR1
    rw [hp0, hp1, hr0, hr1, hshares]
    exact ⟨hb0, hb1⟩
