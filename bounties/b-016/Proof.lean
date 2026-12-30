import Postbasis.Policy

namespace B016
open Postbasis.Policy

theorem step_eq (s : State) (a : Action) (f : Facts) :
    step s a f = if check s a f = 0 then commit s a else { code := check s a f, effect := 0, state := s } := by
  unfold step; dsimp only; simp only [beq_iff_eq]

theorem step_fail {s : State} {a : Action} {f : Facts} (h : (step s a f).code ≠ 0) :
    (step s a f).state = s := by
  rw [step_eq] at *
  by_cases hc : check s a f = 0
  · rw [if_pos hc] at h; exact absurd rfl h
  · rw [if_neg hc]

theorem step_ok {s : State} {a : Action} {f : Facts} (h : (step s a f).code = 0) :
    check s a f = 0 ∧ step s a f = commit s a := by
  rw [step_eq] at *
  by_cases hc : check s a f = 0
  · rw [if_pos hc]; exact ⟨hc, rfl⟩
  · rw [if_neg hc] at h; exact absurd h hc

theorem nz {c : Prop} [Decidable c] {x y : UInt64} (hx : c → x ≠ 0) (hy : ¬c → y ≠ 0) :
    (if c then x else y) ≠ 0 := by
  by_cases h : c
  · rw [if_pos h]; exact hx h
  · rw [if_neg h]; exact hy h

theorem k {x : UInt64} (hx : x ≠ 0) {c : Prop} : c → x ≠ 0 := fun _ => hx

theorem check_valid {s : State} {a : Action} {f : Facts} (h : check s a f = 0) : s.pending ≤ 1 := by
  by_cases hv : validState s = true
  · unfold validState at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.2
  · exfalso; unfold check at h
    rw [if_pos (by simpa using hv)] at h; exact absurd h (by decide)

theorem check_pending {s : State} {a : Action} {f : Facts} (h : check s a f = 0) (hp : s.pending = 1) :
    a.op = 4 ∨ a.op = 6 := by
  by_cases h4 : a.op = 4
  · exact Or.inl h4
  by_cases h6 : a.op = 6
  · exact Or.inr h6
  exfalso; revert h; show check s a f ≠ 0
  unfold check checkAuthorized
  refine nz (k (by decide)) fun _ => nz (k (by decide)) fun _ => nz (k (by decide)) fun _ =>
    nz (fun hc => absurd (by simpa using hc) h6) fun _ => ?_
  refine nz (k (by decide)) fun _ => nz (k (by decide)) fun _ => nz (k (by decide)) fun _ =>
    nz (k (by decide)) fun _ => nz (k (by decide)) fun _ => nz (k (by decide)) fun hc => ?_
  exact absurd (by simp [hp, h4]) hc

theorem check_op3 {s : State} {a : Action} {f : Facts} (h : check s a f = 0) (hop : a.op = 3) :
    a.slot ≤ maxNonce - s.delay := by
  by_cases hs : a.slot ≤ maxNonce - s.delay
  · exact hs
  exfalso; revert h; show check s a f ≠ 0
  have hgt : a.slot > maxNonce - s.delay := UInt64.not_le.mp hs
  unfold check checkAuthorized
  refine nz (k (by decide)) fun _ => nz (k (by decide)) fun _ => nz (k (by decide)) fun _ =>
    nz (fun hc => absurd (by simpa using hc) (by simp [hop])) fun _ => ?_
  refine nz (k (by decide)) fun _ => nz (k (by decide)) fun _ => nz (k (by decide)) fun _ =>
    nz (k (by decide)) fun _ => nz (k (by decide)) fun _ => nz (k (by decide)) fun _ =>
    nz (k (by decide)) fun _ => ?_
  refine nz (fun hc => absurd (by simpa using hc) (by simp [hop])) fun _ =>
    nz (k (by decide)) fun _ => nz (fun hc => absurd (by simpa using hc) (by simp [hop])) fun _ =>
    nz (k (by decide)) fun _ => nz (k (by decide)) fun _ => ?_
  refine nz (fun _ => nz (k (by decide)) fun hn => absurd hgt hn) fun hc => absurd (by simp [hop]) hc

theorem check_op6 {s : State} {a : Action} {f : Facts} (h : check s a f = 0) (hop : a.op = 6) :
    s.pending ≠ 0 ∧ s.readyAt ≤ a.slot := by
  by_cases hp : s.pending = 0
  · exfalso; revert h; show check s a f ≠ 0
    unfold check checkCompletion
    refine nz (k (by decide)) fun _ => nz (k (by decide)) fun _ => nz (k (by decide)) fun _ =>
      nz (fun _ => nz (k (by decide)) fun hc => absurd (by simp [hp]) hc) fun hc => absurd (by simp [hop]) hc
  by_cases hr : s.readyAt ≤ a.slot
  · exact ⟨hp, hr⟩
  exfalso; revert h; show check s a f ≠ 0
  have hlt : a.slot < s.readyAt := UInt64.not_le.mp hr
  unfold check checkCompletion
  refine nz (k (by decide)) fun _ => nz (k (by decide)) fun _ => nz (k (by decide)) fun _ =>
    nz (fun _ => nz (k (by decide)) fun _ => nz (k (by decide)) fun hc => absurd hlt (by simpa using hc))
      fun hc => absurd (by simp [hop]) hc

def F (st : State) (af : Action × Facts) : State := (step st af.1 af.2).state

theorem inv (s : State) (hs : s.pending = 0) (tr : List (Action × Facts)) :
    (tr.foldl F s).delay = s.delay ∧
    ((tr.foldl F s).pending ≠ 0 → ∃ pre req post, tr = pre ++ req :: post ∧ req.1.op = 3 ∧
      (step (pre.foldl F s) req.1 req.2).code = 0 ∧
      (tr.foldl F s).readyAt = req.1.slot + s.delay ∧ req.1.slot ≤ maxNonce - s.delay) := by
  rw [← List.reverse_reverse tr]
  generalize tr.reverse = r
  induction r with
  | nil => exact ⟨rfl, fun h => absurd hs h⟩
  | cons x r ih =>
    rw [List.reverse_cons]
    generalize r.reverse = l at ih ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨ihd, ihp⟩ := ih
    by_cases hc : (step (l.foldl F s) x.1 x.2).code = 0
    · obtain ⟨hck, hst⟩ := step_ok hc
      have hFx : F (l.foldl F s) x = (step (l.foldl F s) x.1 x.2).state := rfl
      have hd : (F (l.foldl F s) x).delay = s.delay := by
        rw [hFx, hst]; exact ihd
      refine ⟨hd, fun hp => ?_⟩
      by_cases h3 : x.1.op = 3
      · refine ⟨l, x, [], rfl, h3, hc, ?_, ?_⟩
        · rw [hFx, hst]; simp [commit, h3, ihd]
        · rw [← ihd]; exact check_op3 hck h3
      · by_cases h46 : x.1.op = 4 ∨ x.1.op = 6
        · exfalso; apply hp; rw [hFx, hst]
          rcases h46 with h | h <;> simp [commit, h]
        · exfalso
          have hpend : (F (l.foldl F s) x).pending = (l.foldl F s).pending := by
            rw [hFx, hst]
            simp [commit, h3, not_or.mp h46 |>.1, not_or.mp h46 |>.2]
          rw [hpend] at hp
          have hle := check_valid hck
          have h1 : (l.foldl F s).pending = 1 := by
            have := UInt64.le_iff_toNat_le.mp hle
            have h0 : (l.foldl F s).pending.toNat ≠ 0 := fun e => hp (UInt64.toNat_inj.mp (by simpa using e))
            apply UInt64.toNat_inj.mp; simp at this ⊢; omega
          exact h46 (check_pending hck h1)
    · have hf := step_fail hc
      have heq : F (l.foldl F s) x = l.foldl F s := hf
      rw [heq]
      refine ⟨ihd, fun hp => ?_⟩
      obtain ⟨pre, req, post, hl, h3, hok, hr, hsl⟩ := ihp hp
      exact ⟨pre, req, post ++ [x], by rw [hl]; simp, h3, hok, hr, hsl⟩

theorem main (s : State) (tr : List (Action × Facts)) (a : Action) (f : Facts)
    (hs : s.pending = 0) (hop : a.op = 6)
    (hdone : (step (tr.foldl (fun st af => (step st af.1 af.2).state) s) a f).code = 0) :
    ∃ pre req post, tr = pre ++ req :: post ∧ req.1.op = 3 ∧
      (step (pre.foldl (fun st af => (step st af.1 af.2).state) s) req.1 req.2).code = 0 ∧
      req.1.slot.toNat + s.delay.toNat ≤ a.slot.toNat := by
  have hF : (fun st af => (step st af.1 af.2).state) = F := rfl
  rw [hF] at hdone ⊢
  obtain ⟨hck, -⟩ := step_ok hdone
  obtain ⟨hp, hr⟩ := check_op6 hck hop
  obtain ⟨-, hinv⟩ := inv s hs tr
  obtain ⟨pre, req, post, htr, h3, hok, hra, hsl⟩ := hinv hp
  refine ⟨pre, req, post, htr, h3, hok, ?_⟩
  rw [hra] at hr
  have h1 := UInt64.le_iff_toNat_le.mp hsl
  have h2 := UInt64.le_iff_toNat_le.mp hr
  have hmax : maxNonce.toNat = 18446744073709551615 := rfl
  have hd : s.delay.toNat < 2 ^ 64 := s.delay.toNat_lt
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hmax]; omega)), hmax] at h1
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)] at h2
  exact h2

end B016

theorem Postbasis.Policy.recovery_completes_only_after_delay (s : Postbasis.Policy.State)
    (tr : List (Postbasis.Policy.Action × Postbasis.Policy.Facts))
    (a : Postbasis.Policy.Action) (f : Postbasis.Policy.Facts)
    (hs : s.pending = 0) (hop : a.op = 6)
    (hdone : (Postbasis.Policy.step (tr.foldl (fun st af => (Postbasis.Policy.step st af.1 af.2).state) s) a f).code = 0) :
    ∃ pre req post, tr = pre ++ req :: post ∧ req.1.op = 3 ∧
      (Postbasis.Policy.step (pre.foldl (fun st af => (Postbasis.Policy.step st af.1 af.2).state) s) req.1 req.2).code = 0 ∧
      req.1.slot.toNat + s.delay.toNat ≤ a.slot.toNat := by
  first
    | exact B016.main ..
    | (apply B016.main <;> assumption)
    | (intros; apply B016.main <;> assumption)
    | (intros; apply B016.main <;> first | assumption | omega | simp_all)
