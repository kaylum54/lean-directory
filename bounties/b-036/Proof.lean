import AmmMath.TickMath

open AmmMath.TickMath

namespace B036

/-- Numerator of the factor for bit `k` (denominator `2^64`); `2^64` past bit 18. -/
def f : Nat → Nat
  | 0 => 0xfffcb933bd6fb800
  | 1 => 0xfff97272373d4000
  | 2 => 0xfff2e50f5f657000
  | 3 => 0xffe5caca7e10f000
  | 4 => 0xffcb9843d60f7000
  | 5 => 0xff973b41fa98e800
  | 6 => 0xff2ea16466c9b000
  | 7 => 0xfe5dee046a9a3800
  | 8 => 0xfcbe86c7900bb000
  | 9 => 0xf987a7253ac65800
  | 10 => 0xf3392b0822bb6000
  | 11 => 0xe7159475a2caf000
  | 12 => 0xd097f3bdfd2f2000
  | 13 => 0xa9f746462d9f8000
  | 14 => 0x70d869a156f31c00
  | 15 => 0x31be135f97ed3200
  | 16 => 0x9aa508b5b85a500
  | 17 => 0x5d6af8dedc582c
  | 18 => 0x2216e584f5fa
  | _ => 2 ^ 64

/-- Exact rational factor for bit `k`. -/
def c (k : Nat) : Rat := (f k : Rat) / (2 ^ 64 : Rat)

/-- Step bound at level `k`: `c k` with a slack that shrinks as `k` grows,
so the carry defect `c (k+1)` vs `c k ^ 2` is absorbed. -/
def rho (k : Nat) : Rat := c k * (1 + ((18 - k : Nat) : Rat) / 100000000000)

/-- Exact product of the factors of the set bits of `a`, seen from level `k`:
`G k a` multiplies `c k` iff `a` is odd, then recurses on `a / 2` at level `k+1`. -/
def G : Nat → Nat → Rat
  | _, 0 => 1
  | k, a + 1 => (if (a + 1) % 2 = 1 then c k else 1) * G (k + 1) ((a + 1) / 2)
termination_by _ a => a

/-- `applyBits` over the rationals, with no flooring. -/
def exactApply (a : Nat) : List (Nat × Nat) → Rat → Rat
  | [], r => r
  | (i, cn) :: rest, r =>
      exactApply a rest (if a.testBit i then r * ((cn : Rat) / (2 ^ 64 : Rat)) else r)

/-- The exact (unfloored) ratio for `|tick| = a`, including the bit-0 factor. -/
def exactVal (a : Nat) : Rat :=
  exactApply a ((0, BIT0_FACTOR) :: FACTORS) ((Q64 : Nat) : Rat)

theorem G_zero (k : Nat) : G k 0 = 1 := by simp only [G]

theorem G_succ (k a : Nat) :
    G k (a + 1) = (if (a + 1) % 2 = 1 then c k else 1) * G (k + 1) ((a + 1) / 2) := by
  simp only [G]

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  by_cases hb0 : b = 0
  · subst hb0; simp [Rat.div_def]
  · exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr (by grind)))

theorem f_pos (k : Nat) : 0 < f k := by
  unfold f
  split <;> decide

theorem f_of_ge {k : Nat} (hk : 19 ≤ k) : f k = 2 ^ 64 := by
  unfold f
  split <;> omega

theorem c_pos (k : Nat) : 0 < c k := by
  unfold c
  apply rat_div_pos
  · exact_mod_cast f_pos k
  · grind

theorem c_of_ge {k : Nat} (hk : 19 ≤ k) : c k = 1 := by
  unfold c
  rw [f_of_ge hk]
  grind

theorem rho_pos (k : Nat) : 0 < rho k := by
  unfold rho
  apply Rat.mul_pos (c_pos k)
  grind

theorem c_le_rho (k : Nat) : c k ≤ rho k := by
  unfold rho
  have h1 : (1 : Rat) ≤ 1 + ((18 - k : Nat) : Rat) / 100000000000 := by grind
  calc c k = c k * 1 := by grind
    _ ≤ c k * (1 + ((18 - k : Nat) : Rat) / 100000000000) :=
        Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (c_pos k))

theorem rho_succ_le {k : Nat} (hk : k ≤ 17) : rho (k + 1) ≤ rho k * c k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
      k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 := by
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [rho, c, f]; grind)

theorem G_pos : ∀ a k, 0 < G k a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro k
    cases a with
    | zero => rw [G_zero]; grind
    | succ a =>
      rw [G_succ]
      apply Rat.mul_pos _ (ih _ (by omega) _)
      split
      · exact c_pos k
      · grind

theorem G_of_ge : ∀ a k, 19 ≤ k → G k a = 1 := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro k hk
    cases a with
    | zero => rw [G_zero]
    | succ a =>
      rw [G_succ]
      rw [ih _ (by omega) _ (by omega), c_of_ge hk]
      split <;> simp

theorem G_even (k m : Nat) : G k (2 * m) = G (k + 1) m := by
  cases m with
  | zero => rw [G_zero, G_zero]
  | succ m =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1, G_succ]
    have h2 : (2 * m + 1 + 1) % 2 = 0 := by omega
    have h3 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [h2, h3]
    simp

theorem G_odd (k m : Nat) : G k (2 * m + 1) = c k * G (k + 1) m := by
  have h1 : 2 * m + 1 = (2 * m) + 1 := by omega
  rw [h1, G_succ]
  have h2 : (2 * m + 1) % 2 = 1 := by omega
  have h3 : (2 * m + 1) / 2 = m := by omega
  rw [h2, h3]
  simp

/-- One step up in `a` multiplies the exact product by at most `rho k`,
as long as `a + 1` still fits in the remaining bits. -/
theorem G_step : ∀ a k, k ≤ 18 → a + 1 < 2 ^ (19 - k) → G k (a + 1) ≤ rho k * G k a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro k hk hbound
    have hpar : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases hpar with hpar | hpar
    · obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m := ⟨a / 2, by omega⟩
      have h1 : G k (2 * m + 1) = c k * G (k + 1) m := G_odd k m
      have h2 : G k (2 * m) = G (k + 1) m := G_even k m
      rw [h1, h2]
      exact Rat.mul_le_mul_of_nonneg_right (c_le_rho k) (Rat.le_of_lt (G_pos m (k + 1)))
    · obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m + 1 := ⟨a / 2, by omega⟩
      have hk17 : k ≤ 17 := by
        rcases Nat.lt_or_eq_of_le hk with h | h
        · omega
        · subst h
          have h2pow : 2 ^ (19 - 18) = 2 := rfl
          omega
      have hpow : 2 ^ (19 - k) = 2 * 2 ^ (19 - (k + 1)) := by
        have h : 19 - k = (19 - (k + 1)) + 1 := by omega
        rw [h, Nat.pow_succ]
        grind
      have hbound' : m + 1 < 2 ^ (19 - (k + 1)) := by omega
      have hih : G (k + 1) (m + 1) ≤ rho (k + 1) * G (k + 1) m :=
        ih m (by omega) (k + 1) (by omega) hbound'
      have h1 : G k (2 * m + 1 + 1) = G (k + 1) (m + 1) := by
        have h : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        rw [h]
        exact G_even k (m + 1)
      have h2 : G k (2 * m + 1) = c k * G (k + 1) m := G_odd k m
      rw [h1, h2]
      calc G (k + 1) (m + 1) ≤ rho (k + 1) * G (k + 1) m := hih
        _ ≤ (rho k * c k) * G (k + 1) m :=
            Rat.mul_le_mul_of_nonneg_right (rho_succ_le hk17)
              (Rat.le_of_lt (G_pos m (k + 1)))
        _ = rho k * (c k * G (k + 1) m) := by grind

theorem mulShift_rat_le (r cn : Nat) :
    ((mulShift r cn : Nat) : Rat) ≤ (r : Rat) * ((cn : Rat) / (2 ^ 64 : Rat)) := by
  unfold mulShift Q64
  have h := Nat.div_mul_le_self (r * cn) (2 ^ 64)
  have h2 : (((r * cn / 2 ^ 64) * 2 ^ 64 : Nat) : Rat) ≤ ((r * cn : Nat) : Rat) := by
    exact_mod_cast h
  push_cast at h2
  grind

theorem rat_lt_mulShift_add_one (r cn : Nat) :
    (r : Rat) * ((cn : Rat) / (2 ^ 64 : Rat)) < ((mulShift r cn : Nat) : Rat) + 1 := by
  unfold mulShift Q64
  have hmod := Nat.mod_lt (r * cn) (show 0 < 2 ^ 64 by decide)
  have h := Nat.div_add_mod (r * cn) (2 ^ 64)
  have h2 : ((2 ^ 64 * (r * cn / 2 ^ 64) + (r * cn) % (2 ^ 64) : Nat) : Rat)
      = ((r * cn : Nat) : Rat) := by exact_mod_cast h
  push_cast at h2
  have h3 : (((r * cn) % (2 ^ 64) : Nat) : Rat) < (2 ^ 64 : Rat) := by
    exact_mod_cast hmod
  grind

/-- Flooring loses at most `1` per factor step: the exact value stays within
`e + l.length` above the floored value, given it started within `e` above. -/
theorem exactApply_bounds :
    ∀ (l : List (Nat × Nat)), (∀ p ∈ l, p.2 ≤ Q64) →
      ∀ (a rNat : Nat) (rRat e : Rat), 0 ≤ e → (rNat : Rat) ≤ rRat →
        rRat ≤ (rNat : Rat) + e →
        ((applyBits a l rNat : Nat) : Rat) ≤ exactApply a l rRat ∧
          exactApply a l rRat ≤ ((applyBits a l rNat : Nat) : Rat) + e + l.length := by
  intro l
  induction l with
  | nil =>
    intro _ a rNat rRat e _ hle hup
    simp only [applyBits, exactApply, List.length_nil]
    constructor <;> grind
  | cons p rest ih =>
    obtain ⟨i, cn⟩ := p
    intro hl a rNat rRat e he hle hup
    have hcn : cn ≤ Q64 := hl (i, cn) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hfac_nonneg : (0 : Rat) ≤ (cn : Rat) / (2 ^ 64 : Rat) := by
      apply rat_div_nonneg
      · exact Rat.natCast_nonneg
      · grind
    have hfac_le : (cn : Rat) / (2 ^ 64 : Rat) ≤ 1 := by
      have hcast : (cn : Rat) ≤ (2 ^ 64 : Rat) := by
        have : cn ≤ 2 ^ 64 := hcn
        exact_mod_cast this
      grind
    by_cases hb : a.testBit i = true
    · have hstep_le : ((mulShift rNat cn : Nat) : Rat)
          ≤ rRat * ((cn : Rat) / (2 ^ 64 : Rat)) :=
        Rat.le_trans (mulShift_rat_le rNat cn)
          (Rat.mul_le_mul_of_nonneg_right hle hfac_nonneg)
      have hstep_up : rRat * ((cn : Rat) / (2 ^ 64 : Rat))
          ≤ ((mulShift rNat cn : Nat) : Rat) + (e + 1) := by
        have h1 : rRat * ((cn : Rat) / (2 ^ 64 : Rat))
            ≤ ((rNat : Rat) + e) * ((cn : Rat) / (2 ^ 64 : Rat)) :=
          Rat.mul_le_mul_of_nonneg_right hup hfac_nonneg
        have h2 : e * ((cn : Rat) / (2 ^ 64 : Rat)) ≤ e := by
          calc e * ((cn : Rat) / (2 ^ 64 : Rat)) ≤ e * 1 :=
                Rat.mul_le_mul_of_nonneg_left hfac_le he
            _ = e := by grind
        have h3 := rat_lt_mulShift_add_one rNat cn
        have h4 : ((rNat : Rat) + e) * ((cn : Rat) / (2 ^ 64 : Rat))
            = (rNat : Rat) * ((cn : Rat) / (2 ^ 64 : Rat))
              + e * ((cn : Rat) / (2 ^ 64 : Rat)) := by grind
        grind
      have h := ih hrest a (mulShift rNat cn)
        (rRat * ((cn : Rat) / (2 ^ 64 : Rat))) (e + 1) (by grind) hstep_le hstep_up
      simp only [applyBits, exactApply, hb, ite_true, List.length_cons]
      push_cast
      constructor
      · exact h.1
      · have := h.2
        grind
    · have hb' : a.testBit i = false := by
        cases hbit : a.testBit i with
        | false => rfl
        | true => exact absurd hbit hb
      have h := ih hrest a rNat rRat e he hle hup
      simp only [applyBits, exactApply, hb', Bool.false_eq_true, ite_false,
        List.length_cons]
      push_cast
      constructor
      · exact h.1
      · have := h.2
        grind

/-- The factor list from level `k`, `n` entries long. -/
def listFrom (k n : Nat) : List (Nat × Nat) :=
  (List.range' k n).map (fun i => (i, f i))

theorem exactApply_eq_G :
    ∀ (n k : Nat), k + n = 19 → ∀ (a : Nat) (r : Rat),
      exactApply a (listFrom k n) r = r * G k (a / 2 ^ k) := by
  intro n
  induction n with
  | zero =>
    intro k hk a r
    have hk19 : k = 19 := by omega
    subst hk19
    simp [listFrom, exactApply, G_of_ge]
  | succ n ih =>
    intro k hk a r
    have hlist : listFrom k (n + 1) = (k, f k) :: listFrom (k + 1) n := by
      unfold listFrom
      rw [List.range'_succ]
      simp
    rw [hlist]
    show exactApply a (listFrom (k + 1) n)
        (if a.testBit k then r * ((f k : Rat) / (2 ^ 64 : Rat)) else r)
      = r * G k (a / 2 ^ k)
    rw [ih (k + 1) (by omega) a]
    have htest : a.testBit k = decide ((a / 2 ^ k) % 2 = 1) :=
      Nat.testBit_eq_decide_div_mod_eq
    have hdiv : a / 2 ^ (k + 1) = (a / 2 ^ k) / 2 := by
      have h : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      rw [h, Nat.div_div_eq_div_mul]
    rw [hdiv]
    rcases Nat.eq_zero_or_pos (a / 2 ^ k) with hx | hx
    · have hpar : ¬ ((a / 2 ^ k) % 2 = 1) := by omega
      have hbit : a.testBit k = false := by
        rw [htest]
        simp [hpar]
      rw [hx]
      simp [hbit, G]
    · obtain ⟨y, hy⟩ : ∃ y, a / 2 ^ k = y + 1 := ⟨a / 2 ^ k - 1, by omega⟩
      rw [hy, G_succ]
      by_cases hpar : (y + 1) % 2 = 1
      · have hbit : a.testBit k = true := by
          rw [htest, hy]
          simp [hpar]
        simp only [hbit, ite_true, hpar, ite_true]
        unfold c
        grind
      · have hbit : a.testBit k = false := by
          rw [htest, hy]
          simp [hpar]
        simp only [hbit, Bool.false_eq_true, ite_false, hpar, ite_false]
        grind

theorem exactVal_eq (a : Nat) : exactVal a = (Q64 : Rat) * G 0 a := by
  have hlist : (0, BIT0_FACTOR) :: FACTORS = listFrom 0 19 := rfl
  unfold exactVal
  rw [hlist, exactApply_eq_G 19 0 rfl a]
  simp

theorem factors_le_all : ∀ p ∈ (0, BIT0_FACTOR) :: FACTORS, p.2 ≤ Q64 := by
  intro p hp
  simp only [FACTORS, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h <;> (subst h; decide)

theorem applyBits_all_eq_ratio (a : Nat) :
    applyBits a ((0, BIT0_FACTOR) :: FACTORS) Q64 = ratioAtAbsTick a := by
  show applyBits a FACTORS (if a.testBit 0 then mulShift Q64 BIT0_FACTOR else Q64)
    = ratioAtAbsTick a
  unfold ratioAtAbsTick
  have h : mulShift Q64 BIT0_FACTOR = BIT0_FACTOR := rfl
  rw [h]

theorem exactVal_bounds (a : Nat) :
    (ratioAtAbsTick a : Rat) ≤ exactVal a ∧
      exactVal a ≤ (ratioAtAbsTick a : Rat) + 19 := by
  have h := exactApply_bounds ((0, BIT0_FACTOR) :: FACTORS) factors_le_all a Q64
    ((Q64 : Nat) : Rat) 0 (by grind) (by grind) (by grind)
  rw [applyBits_all_eq_ratio a] at h
  unfold exactVal
  constructor
  · exact h.1
  · have h2 := h.2
    have hlen : ((0, BIT0_FACTOR) :: FACTORS).length = 19 := rfl
    rw [hlen] at h2
    push_cast at h2
    grind

theorem mulShift_le_self (r cn : Nat) (hcn : cn ≤ Q64) : mulShift r cn ≤ r :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm Q64 r]; exact Nat.mul_le_mul_left r hcn)

theorem mulShift_mono (r r' cn : Nat) (h : r ≤ r') : mulShift r cn ≤ mulShift r' cn :=
  Nat.div_le_div_right (Nat.mul_le_mul_right cn h)

theorem applyBits_ge (a : Nat) (l : List (Nat × Nat)) (hl : ∀ p ∈ l, p.2 ≤ Q64)
    (r r' : Nat) (h : r' ≤ r) : applyAll l r' ≤ applyBits a l r := by
  induction l generalizing r r' with
  | nil => exact h
  | cons p rest ih =>
    obtain ⟨i, cn⟩ := p
    have hcn : cn ≤ Q64 := hl (i, cn) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyAll, applyBits]
    apply ih hrest
    split
    · exact mulShift_mono _ _ _ h
    · exact Nat.le_trans (mulShift_le_self _ _ hcn) h

theorem ratio_ge (a : Nat) : 76162531 ≤ ratioAtAbsTick a := by
  have hinit : BIT0_FACTOR ≤ (if a.testBit 0 then BIT0_FACTOR else Q64) := by
    split
    · exact Nat.le_refl _
    · unfold BIT0_FACTOR Q64; omega
  have h := applyBits_ge a FACTORS
    (fun p hp => factors_le_all p (List.mem_cons_of_mem _ hp)) _ _ hinit
  have hall : applyAll FACTORS BIT0_FACTOR = 76162531 := rfl
  unfold ratioAtAbsTick
  omega

theorem ratio_step {a : Nat} (ha : a < 443636) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  have hb1 := exactVal_bounds (a + 1)
  have hb0 := exactVal_bounds a
  have hG : G 0 (a + 1) ≤ rho 0 * G 0 a := by
    apply G_step a 0 (by omega)
    have h : 2 ^ (19 - 0) = 524288 := rfl
    omega
  have hchain : (ratioAtAbsTick (a + 1) : Rat) ≤ rho 0 * ((ratioAtAbsTick a : Rat) + 19) := by
    calc (ratioAtAbsTick (a + 1) : Rat) ≤ exactVal (a + 1) := hb1.1
      _ = (Q64 : Rat) * G 0 (a + 1) := exactVal_eq _
      _ ≤ (Q64 : Rat) * (rho 0 * G 0 a) :=
          Rat.mul_le_mul_of_nonneg_left hG (by
            unfold Q64
            exact_mod_cast Nat.zero_le _)
      _ = rho 0 * exactVal a := by rw [exactVal_eq a]; grind
      _ ≤ rho 0 * ((ratioAtAbsTick a : Rat) + 19) :=
          Rat.mul_le_mul_of_nonneg_left hb0.2 (Rat.le_of_lt (rho_pos 0))
  have hfinal : rho 0 * ((ratioAtAbsTick a : Rat) + 19) < (ratioAtAbsTick a : Rat) := by
    have hge : (76162531 : Rat) ≤ (ratioAtAbsTick a : Rat) := by
      exact_mod_cast ratio_ge a
    simp only [rho, c, f]
    grind
  have hlt : (ratioAtAbsTick (a + 1) : Rat) < (ratioAtAbsTick a : Rat) := by
    grind
  exact_mod_cast hlt

theorem ratio_antitone : ∀ a b : Nat, a < b → b ≤ 443636 →
    ratioAtAbsTick b < ratioAtAbsTick a := by
  intro a b
  induction b with
  | zero => intro h _; omega
  | succ b ih =>
    intro h hb
    by_cases hab : a < b
    · have h1 := ih hab (by omega)
      have h2 := ratio_step (a := b) (by omega)
      omega
    · have : a = b := by omega
      subst this
      exact ratio_step (by omega)

theorem ratio_le_of_le {a b : Nat} (h : a ≤ b) (hb : b ≤ 443636) :
    ratioAtAbsTick b ≤ ratioAtAbsTick a := by
  rcases Nat.lt_or_eq_of_le h with hlt | heq
  · have := ratio_antitone a b hlt hb; omega
  · subst heq; exact Nat.le_refl _

theorem div_lt_div_of_lt {x y : Nat} (hy : 0 < y) (h : y < x) (hx : x ≤ 2 ^ 64) :
    U128_MAX / x < U128_MAX / y := by
  have hxpos : 0 < x := by omega
  have hqx : (U128_MAX / x) * x ≤ U128_MAX := Nat.div_mul_le_self _ _
  have hxy : x * y ≤ U128_MAX * (x - y) := by
    have h1 : x * y ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
      Nat.mul_le_mul hx (by omega)
    have h2 : U128_MAX * 1 ≤ U128_MAX * (x - y) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : 2 ^ 64 * (2 ^ 64 - 1) < U128_MAX := by
      unfold U128_MAX
      decide
    omega
  have hmul : x * ((U128_MAX / x + 1) * y) ≤ x * U128_MAX := by
    calc x * ((U128_MAX / x + 1) * y)
        = y * ((U128_MAX / x) * x) + x * y := by grind
      _ ≤ y * U128_MAX + U128_MAX * (x - y) :=
          Nat.add_le_add (Nat.mul_le_mul_left y hqx) hxy
      _ = x * U128_MAX := by
          have e2 : U128_MAX * y + U128_MAX * (x - y) = U128_MAX * x := by
            rw [← Nat.left_distrib]
            congr 1
            omega
          have e3 : y * U128_MAX = U128_MAX * y := Nat.mul_comm _ _
          have e4 : U128_MAX * x = x * U128_MAX := Nat.mul_comm _ _
          omega
  have hle : U128_MAX / x + 1 ≤ U128_MAX / y := by
    rw [Nat.le_div_iff_mul_le hy]
    exact Nat.le_of_mul_le_mul_left hmul hxpos
  omega

end B036

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  unfold MIN_TICK at hlo
  unfold MAX_TICK at hhi
  by_cases ht' : t' ≤ 0
  · have ht : t ≤ 0 := by omega
    unfold sqrtPriceAtTick
    rw [ite_eq_right (by omega : ¬ 0 < t), ite_eq_right (by omega : ¬ 0 < t')]
    exact B036.ratio_antitone t'.natAbs t.natAbs (by omega) (by omega)
  · by_cases ht : t ≤ 0
    · have hle : sqrtPriceAtTick t ≤ Q64 :=
        (sqrt_price_at_tick_well_defined t).2.2.2.1 ht
      have hpos : 0 < ratioAtAbsTick t'.natAbs :=
        (sqrt_price_at_tick_well_defined t').1
      have hratio : ratioAtAbsTick t'.natAbs ≤ BIT0_FACTOR := by
        have h1 : ratioAtAbsTick 1 = BIT0_FACTOR := rfl
        rw [← h1]
        exact B036.ratio_le_of_le (by omega) (by omega)
      have hgt : Q64 < sqrtPriceAtTick t' := by
        unfold sqrtPriceAtTick
        rw [ite_eq_left (by omega : 0 < t')]
        calc Q64 < U128_MAX / BIT0_FACTOR := by decide
          _ ≤ U128_MAX / ratioAtAbsTick t'.natAbs :=
              Nat.div_le_div_left hratio hpos
      omega
    · unfold sqrtPriceAtTick
      rw [ite_eq_left (by omega : 0 < t), ite_eq_left (by omega : 0 < t')]
      have hy : 0 < ratioAtAbsTick t'.natAbs :=
        (sqrt_price_at_tick_well_defined t').1
      have hx : ratioAtAbsTick t.natAbs ≤ 2 ^ 64 :=
        (sqrt_price_at_tick_well_defined t).2.1
      have hlt' : ratioAtAbsTick t'.natAbs < ratioAtAbsTick t.natAbs :=
        B036.ratio_antitone t.natAbs t'.natAbs (by omega) (by omega)
      exact B036.div_lt_div_of_lt hy hlt' hx
