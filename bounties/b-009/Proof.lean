import FoundraFaucet.Policy

namespace B009
open FoundraFaucet

def Good (limits : Limits) (L : List Claim) : Prop :=
  claimedAmount L ≤ limits.dailyAmount ∧ L.length ≤ limits.dailyClaims ∧ (L.map (·.recipient)).Nodup

theorem amount_filter (p : Claim → Bool) : ∀ L : List Claim, claimedAmount (L.filter p) ≤ claimedAmount L
  | [] => by simp [claimedAmount]
  | c :: L => by
    have ih := amount_filter p L
    by_cases h : p c = true
    · simp only [List.filter_cons, h, ite_true, claimedAmount, List.map_cons, List.sum_cons] at ih ⊢; omega
    · simp only [List.filter_cons, h, claimedAmount, List.map_cons, List.sum_cons] at ih ⊢
      simp only [Bool.false_eq_true, ite_false]; omega

theorem good_filter {limits : Limits} {L : List Claim} (p : Claim → Bool) (h : Good limits L) :
    Good limits (L.filter p) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨Nat.le_trans (amount_filter p L) h1, Nat.le_trans (List.length_filter_le _ _) h2, ?_⟩
  exact h3.sublist ((List.filter_sublist).map _)

theorem active_mono {t t' : Nat} (h : t ≤ t') (cs : List Claim) :
    activeClaims t' cs = (activeClaims t cs).filter (fun c => t' < c.claimedAt + daySeconds) := by
  unfold activeClaims
  rw [List.filter_filter]
  congr 1; funext c
  by_cases h1 : t' < c.claimedAt + daySeconds
  · have : t < c.claimedAt + daySeconds := by omega
    simp [h1, this]
  · simp [h1]

theorem good_mono {limits : Limits} {t t' : Nat} (h : t ≤ t') {cs : List Claim}
    (hg : Good limits (activeClaims t cs)) : Good limits (activeClaims t' cs) := by
  rw [active_mono h]; exact good_filter _ hg

theorem active_issue (t : Nat) (c : Claim) (hc : c.claimedAt = t) (cs : List Claim) :
    activeClaims t (c :: retainedClaims t cs) = c :: activeClaims t cs := by
  unfold activeClaims retainedClaims
  have hd : t < c.claimedAt + daySeconds := by rw [hc]; simp [daySeconds]
  rw [List.filter_cons, ite_eq_left_of_eq_true _ _ (by simpa using hd), List.filter_filter]
  congr 1; congr 1; funext x
  by_cases h1 : t < x.claimedAt + daySeconds
  · have : t < x.claimedAt + 7 * daySeconds := by simp [daySeconds] at h1 ⊢; omega
    simp [h1, this]
  · simp [h1]

theorem good_issue {limits : Limits} {A : List Claim} {c : Claim}
    (hg : Good limits A) (ha : admit limits A c.recipient = .issue)
    (hamt : c.tokenUnits?.getD c.lamports = limits.grant) : Good limits (c :: A) := by
  obtain ⟨_, _, h3⟩ := hg
  unfold admit at ha
  split at ha
  · cases ha
  rename_i hnone
  split at ha
  · rename_i hlim
    refine ⟨?_, ?_, ?_⟩
    · simp only [claimedAmount, List.map_cons, List.sum_cons] at hlim ⊢; rw [hamt]; omega
    · simp only [List.length_cons]; omega
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, h3⟩
      intro hm
      obtain ⟨x, hx, hxr⟩ := List.mem_map.mp hm
      have := List.find?_eq_none.mp hnone x hx
      simp [hxr] at this
  · cases ha

def step (limits : Limits) (claims : List Claim) (r : Nat × Claim) : List Claim :=
  match admit limits (activeClaims r.1 claims) r.2.recipient with
  | .issue => r.2 :: retainedClaims r.1 claims
  | _ => claims

theorem run (limits : Limits) : ∀ (rs : List (Nat × Claim)) (acc : List Claim) (t : Nat),
    Good limits (activeClaims t acc) → (∀ r ∈ rs, t ≤ r.1) → rs.Pairwise (fun a b => a.1 ≤ b.1) →
    (∀ r ∈ rs, r.2.claimedAt = r.1 ∧ r.2.tokenUnits?.getD r.2.lamports = limits.grant) →
    ∀ now, t ≤ now → (∀ r ∈ rs, r.1 ≤ now) → Good limits (activeClaims now (rs.foldl (step limits) acc))
  | [], acc, t, hg, _, _, _, now, htn, _ => by simpa using good_mono htn hg
  | r :: rs, acc, t, hg, hge, hpw, hst, now, _, hlate => by
    rw [List.foldl_cons]
    rw [List.pairwise_cons] at hpw
    have hg1 : Good limits (activeClaims r.1 acc) := good_mono (hge r (List.mem_cons_self ..)) hg
    have hg2 : Good limits (activeClaims r.1 (step limits acc r)) := by
      unfold step
      split
      · rename_i ha
        obtain ⟨hc, hamt⟩ := hst r (List.mem_cons_self ..)
        rw [active_issue r.1 r.2 hc]
        exact good_issue hg1 ha hamt
      · exact hg1
    exact run limits rs (step limits acc r) r.1 hg2 (fun x hx => hpw.1 x hx) hpw.2
      (fun x hx => hst x (List.mem_cons_of_mem _ hx)) now (hlate r (List.mem_cons_self ..))
      (fun x hx => hlate x (List.mem_cons_of_mem _ hx))

theorem main (limits : Limits) (requests : List (Nat × Claim))
    (ordered : requests.Pairwise (fun a b => a.1 ≤ b.1))
    (stamped : ∀ r ∈ requests, r.2.claimedAt = r.1 ∧ r.2.tokenUnits?.getD r.2.lamports = limits.grant)
    (now : Nat) (late : ∀ r ∈ requests, r.1 ≤ now) :
    let ledger := requests.foldl (fun (claims : List Claim) (r : Nat × Claim) =>
      match admit limits (activeClaims r.1 claims) r.2.recipient with
      | .issue => r.2 :: retainedClaims r.1 claims
      | _ => claims) []
    claimedAmount (activeClaims now ledger) ≤ limits.dailyAmount ∧
      (activeClaims now ledger).length ≤ limits.dailyClaims ∧
      ((activeClaims now ledger).map (·.recipient)).Nodup := by
  have h0 : Good limits (activeClaims 0 []) := by simp [Good, activeClaims, claimedAmount]
  exact run limits requests [] 0 h0 (fun _ _ => Nat.zero_le _) ordered stamped now (Nat.zero_le _) late

end B009

open FoundraFaucet in
theorem FoundraFaucet.admitted_claims_within_daily_limits (limits : Limits) (requests : List (Nat × Claim))
    (ordered : requests.Pairwise (fun a b => a.1 ≤ b.1))
    (stamped : ∀ r ∈ requests, r.2.claimedAt = r.1 ∧ r.2.tokenUnits?.getD r.2.lamports = limits.grant)
    (now : Nat) (late : ∀ r ∈ requests, r.1 ≤ now) :
    let ledger := requests.foldl (fun (claims : List Claim) (r : Nat × Claim) =>
      match admit limits (activeClaims r.1 claims) r.2.recipient with
      | .issue => r.2 :: retainedClaims r.1 claims
      | _ => claims) []
    claimedAmount (activeClaims now ledger) ≤ limits.dailyAmount ∧
      (activeClaims now ledger).length ≤ limits.dailyClaims ∧
      ((activeClaims now ledger).map (·.recipient)).Nodup := by
  first
    | exact B009.main ..
    | (apply B009.main <;> assumption)
    | (intros; apply B009.main <;> assumption)
    | (intros; apply B009.main <;> first | assumption | omega | simp_all)
