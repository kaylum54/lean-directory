import AmmMath.TickMath

open AmmMath.TickMath

private def b036D : Nat := 137438953472
private def b036C1 : Nat := 137432082039
private def b036C2 : Nat := 137432082040

/-- Sum of `2^i` over set bits `i` in the list. -/
private def b036E : List Nat → Nat → Nat
  | [], _ => 0
  | i :: rest, a => (if a.testBit i then 2 ^ i else 0) + b036E rest a

private theorem b036E_map_succ (l : List Nat) (a : Nat) :
    b036E (l.map Nat.succ) a = 2 * b036E l (a / 2) := by
  induction l with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, b036E, ih, Nat.testBit_succ]
    split <;> simp [Nat.pow_succ] <;> omega

private theorem b036E_range : ∀ (n a : Nat), a < 2 ^ n → b036E (List.range n) a = a := by
  intro n
  induction n with
  | zero =>
    intro a ha
    have ha0 : a = 0 := by omega
    rw [ha0]
    rfl
  | succ n ih =>
    intro a ha
    rw [List.range_succ_eq_map]
    simp only [b036E, Nat.testBit_zero]
    have ha2 : a / 2 < 2 ^ n := by
      rw [Nat.pow_succ] at ha
      exact (Nat.div_lt_iff_lt_mul (by omega)).2 ha
    rw [b036E_map_succ, ih (a / 2) ha2]
    split <;> simp_all <;> omega

private theorem b036_applyBits_bounds (a : Nat) :
    ∀ (l : List (Nat × Nat)),
      (∀ p ∈ l, b036C1 ^ (2 ^ p.1) * Q64 ≤ p.2 * b036D ^ (2 ^ p.1) ∧
        p.2 * b036D ^ (2 ^ p.1) ≤ b036C2 ^ (2 ^ p.1) * Q64) →
      ∀ r : Nat,
        applyBits a l r * b036D ^ (b036E (l.map Prod.fst) a) ≤
          r * b036C2 ^ (b036E (l.map Prod.fst) a) ∧
        r * b036C1 ^ (b036E (l.map Prod.fst) a) ≤
          (applyBits a l r + l.length) * b036D ^ (b036E (l.map Prod.fst) a) := by
  intro l
  induction l with
  | nil => intro _ r; simp [applyBits, b036E]
  | cons p rest ih =>
    intro hl r
    obtain ⟨i, c⟩ := p
    have hpc := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, b036C1 ^ (2 ^ q.1) * Q64 ≤ q.2 * b036D ^ (2 ^ q.1) ∧
        q.2 * b036D ^ (2 ^ q.1) ≤ b036C2 ^ (2 ^ q.1) * Q64 :=
      fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, b036E, List.length_cons]
    by_cases hbit : a.testBit i = true
    · rw [ite_eq_left hbit]
      have happly : applyBits a ((i, c) :: rest) r = applyBits a rest (mulShift r c) := by
        simp [applyBits, hbit]
      rw [happly]
      obtain ⟨ihU, ihL⟩ := ih hrest (mulShift r c)
      have hQ : 0 < Q64 := by unfold Q64; omega
      -- key upper: mulShift r c * D^(2^i) ≤ r * C2^(2^i)
      have keyU : mulShift r c * b036D ^ (2 ^ i) ≤ r * b036C2 ^ (2 ^ i) := by
        apply Nat.le_of_mul_le_mul_right (c := Q64) _ hQ
        have h1 : mulShift r c * Q64 ≤ r * c := Nat.div_mul_le_self _ _
        have h2 : (mulShift r c * b036D ^ (2 ^ i)) * Q64 ≤ (r * c) * b036D ^ (2 ^ i) := by
          have := Nat.mul_le_mul_right (b036D ^ (2 ^ i)) h1
          calc (mulShift r c * b036D ^ (2 ^ i)) * Q64
              = (mulShift r c * Q64) * b036D ^ (2 ^ i) := by grind
            _ ≤ (r * c) * b036D ^ (2 ^ i) := this
        have h3 : (r * c) * b036D ^ (2 ^ i) ≤ (r * b036C2 ^ (2 ^ i)) * Q64 := by
          have := Nat.mul_le_mul_left r hpc.2
          calc (r * c) * b036D ^ (2 ^ i) = r * (c * b036D ^ (2 ^ i)) := by grind
            _ ≤ r * (b036C2 ^ (2 ^ i) * Q64) := this
            _ = (r * b036C2 ^ (2 ^ i)) * Q64 := by grind
        exact Nat.le_trans h2 h3
      -- key lower: r * C1^(2^i) ≤ (mulShift r c + 1) * D^(2^i)
      have keyL : r * b036C1 ^ (2 ^ i) ≤ (mulShift r c + 1) * b036D ^ (2 ^ i) := by
        apply Nat.le_of_mul_le_mul_right (c := Q64) _ hQ
        have h1 : r * c ≤ (mulShift r c + 1) * Q64 := by
          have hdm := Nat.div_add_mod (r * c) Q64
          have hmod : (r * c) % Q64 < Q64 := Nat.mod_lt _ hQ
          unfold mulShift
          have hexp : (r * c / Q64 + 1) * Q64 = Q64 * (r * c / Q64) + Q64 := by grind
          omega
        have h2 : (r * b036C1 ^ (2 ^ i)) * Q64 ≤ (r * c) * b036D ^ (2 ^ i) := by
          have := Nat.mul_le_mul_left r hpc.1
          calc (r * b036C1 ^ (2 ^ i)) * Q64 = r * (b036C1 ^ (2 ^ i) * Q64) := by grind
            _ ≤ r * (c * b036D ^ (2 ^ i)) := this
            _ = (r * c) * b036D ^ (2 ^ i) := by grind
        have h3 : (r * c) * b036D ^ (2 ^ i) ≤ ((mulShift r c + 1) * b036D ^ (2 ^ i)) * Q64 := by
          have := Nat.mul_le_mul_right (b036D ^ (2 ^ i)) h1
          calc (r * c) * b036D ^ (2 ^ i) ≤ ((mulShift r c + 1) * Q64) * b036D ^ (2 ^ i) := this
            _ = ((mulShift r c + 1) * b036D ^ (2 ^ i)) * Q64 := by grind
        exact Nat.le_trans h2 h3
      constructor
      · calc applyBits a rest (mulShift r c) * b036D ^ (2 ^ i + b036E (rest.map Prod.fst) a)
            = (applyBits a rest (mulShift r c) * b036D ^ (b036E (rest.map Prod.fst) a)) *
                b036D ^ (2 ^ i) := by rw [Nat.pow_add]; grind
          _ ≤ (mulShift r c * b036C2 ^ (b036E (rest.map Prod.fst) a)) * b036D ^ (2 ^ i) :=
              Nat.mul_le_mul_right _ ihU
          _ = (mulShift r c * b036D ^ (2 ^ i)) * b036C2 ^ (b036E (rest.map Prod.fst) a) := by
              grind
          _ ≤ (r * b036C2 ^ (2 ^ i)) * b036C2 ^ (b036E (rest.map Prod.fst) a) :=
              Nat.mul_le_mul_right _ keyU
          _ = r * b036C2 ^ (2 ^ i + b036E (rest.map Prod.fst) a) := by
              rw [Nat.pow_add]; grind
      · have hC1D : b036C1 ^ (b036E (rest.map Prod.fst) a) ≤
            b036D ^ (b036E (rest.map Prod.fst) a) :=
          Nat.pow_le_pow_left (by unfold b036C1 b036D; omega) _
        have hmid : (mulShift r c + 1) * b036C1 ^ (b036E (rest.map Prod.fst) a) ≤
            (applyBits a rest (mulShift r c) + (rest.length + 1)) *
              b036D ^ (b036E (rest.map Prod.fst) a) := by
          have hR : (applyBits a rest (mulShift r c) + (rest.length + 1)) *
                b036D ^ (b036E (rest.map Prod.fst) a) =
              (applyBits a rest (mulShift r c) + rest.length) *
                b036D ^ (b036E (rest.map Prod.fst) a) + b036D ^ (b036E (rest.map Prod.fst) a) := by
            grind
          rw [hR, Nat.add_mul, Nat.one_mul]
          omega
        calc r * b036C1 ^ (2 ^ i + b036E (rest.map Prod.fst) a)
            = (r * b036C1 ^ (2 ^ i)) * b036C1 ^ (b036E (rest.map Prod.fst) a) := by
              rw [Nat.pow_add]; grind
          _ ≤ ((mulShift r c + 1) * b036D ^ (2 ^ i)) *
                b036C1 ^ (b036E (rest.map Prod.fst) a) := Nat.mul_le_mul_right _ keyL
          _ = ((mulShift r c + 1) * b036C1 ^ (b036E (rest.map Prod.fst) a)) *
                b036D ^ (2 ^ i) := by grind
          _ ≤ ((applyBits a rest (mulShift r c) + (rest.length + 1)) *
                b036D ^ (b036E (rest.map Prod.fst) a)) * b036D ^ (2 ^ i) :=
              Nat.mul_le_mul_right _ hmid
          _ = (applyBits a rest (mulShift r c) + (rest.length + 1)) *
                b036D ^ (2 ^ i + b036E (rest.map Prod.fst) a) := by
              rw [Nat.pow_add]; grind
    · have hbit' : ¬ a.testBit i = true := hbit
      rw [ite_eq_right hbit']
      have happly : applyBits a ((i, c) :: rest) r = applyBits a rest r := by
        simp [applyBits, hbit']
      rw [happly]
      simp only [Nat.zero_add]
      obtain ⟨ihU, ihL⟩ := ih hrest r
      constructor
      · simpa using ihU
      · refine Nat.le_trans ihL ?_
        apply Nat.mul_le_mul_right
        omega

private def b036L19 : List (Nat × Nat) := (0, BIT0_FACTOR) :: FACTORS

set_option exponentiation.threshold 1000000 in
set_option maxRecDepth 1000000 in
private theorem b036_factor_bounds :
    ∀ p ∈ b036L19, b036C1 ^ (2 ^ p.1) * Q64 ≤ p.2 * b036D ^ (2 ^ p.1) ∧
      p.2 * b036D ^ (2 ^ p.1) ≤ b036C2 ^ (2 ^ p.1) * Q64 := by
  intro p hp
  simp only [b036L19, FACTORS, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (subst h; constructor <;> decide)

private theorem b036_ratio_bounds (a : Nat) (ha : a < 524288) :
    ratioAtAbsTick a * b036D ^ a ≤ Q64 * b036C2 ^ a ∧
    Q64 * b036C1 ^ a ≤ (ratioAtAbsTick a + 19) * b036D ^ a := by
  have hratio : ratioAtAbsTick a = applyBits a b036L19 Q64 := by
    unfold ratioAtAbsTick b036L19
    simp only [applyBits]
    by_cases h0 : a.testBit 0 = true
    · rw [ite_eq_left h0, ite_eq_left h0]
      unfold mulShift
      rw [Nat.mul_div_cancel_left _ (by unfold Q64; omega : 0 < Q64)]
    · rw [ite_eq_right h0, ite_eq_right h0]
  have hE : b036E (b036L19.map Prod.fst) a = a := by
    have hmap : b036L19.map Prod.fst = List.range 19 := by decide
    rw [hmap]
    exact b036E_range 19 a (by omega)
  have hlen : b036L19.length = 19 := by decide
  obtain ⟨hU, hL⟩ := b036_applyBits_bounds a b036L19 b036_factor_bounds Q64
  rw [hE] at hU hL
  rw [hlen] at hL
  rw [hratio]
  exact ⟨hU, hL⟩

private theorem b036_C2_pow : ∀ a : Nat, a ≤ 443636 →
    b036C2 ^ a * b036C1 ≤ b036C1 ^ a * (b036C1 + 2 * a) := by
  intro a
  induction a with
  | zero => intro _; simp [b036C1]
  | succ a ih =>
    intro ha
    have ih' := ih (by omega)
    have hC1pos : 0 < b036C1 ^ a := Nat.pow_pos (by unfold b036C1; omega)
    calc b036C2 ^ (a + 1) * b036C1 = (b036C2 ^ a * b036C1) * b036C2 := by
          rw [Nat.pow_succ]; grind
      _ ≤ (b036C1 ^ a * (b036C1 + 2 * a)) * b036C2 := Nat.mul_le_mul_right _ ih'
      _ = b036C1 ^ a * ((b036C1 + 2 * a) * b036C2) := by grind
      _ ≤ b036C1 ^ a * (b036C1 * (b036C1 + 2 * a + 2)) := by
          apply Nat.mul_le_mul_left
          unfold b036C1 b036C2
          omega
      _ = b036C1 ^ (a + 1) * (b036C1 + 2 * (a + 1)) := by
          rw [Nat.pow_succ]; grind

set_option exponentiation.threshold 1000000 in
set_option maxRecDepth 1000000 in
private theorem b036_D_chunk : b036D ^ 10000 ≤ 2 * b036C1 ^ 10000 := by decide

set_option exponentiation.threshold 1000000 in
private theorem b036_D_pow (a : Nat) (ha : a ≤ 443636) :
    b036D ^ a ≤ 2 ^ 45 * b036C1 ^ a := by
  obtain ⟨m, r, hm, hr, har⟩ : ∃ m r, m ≤ 44 ∧ r < 10000 ∧ a = 10000 * m + r :=
    ⟨a / 10000, a % 10000, by omega, Nat.mod_lt _ (by omega), by omega⟩
  have hDr : b036D ^ r ≤ 2 * b036C1 ^ r := by
    apply Nat.le_of_mul_le_mul_right (c := b036C1 ^ (10000 - r))
      _ (Nat.pow_pos (by unfold b036C1; omega))
    calc b036D ^ r * b036C1 ^ (10000 - r)
        ≤ b036D ^ r * b036D ^ (10000 - r) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold b036C1 b036D; omega) _)
      _ = b036D ^ 10000 := by
          rw [← Nat.pow_add]
          congr 1
          omega
      _ ≤ 2 * b036C1 ^ 10000 := b036_D_chunk
      _ = (2 * b036C1 ^ r) * b036C1 ^ (10000 - r) := by
          rw [show (10000 : Nat) = r + (10000 - r) by omega, Nat.pow_add]; grind
  subst har
  calc b036D ^ (10000 * m + r) = (b036D ^ 10000) ^ m * b036D ^ r := by
        rw [Nat.pow_add, Nat.pow_mul]
    _ ≤ (2 * b036C1 ^ 10000) ^ m * (2 * b036C1 ^ r) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left b036_D_chunk m) hDr
    _ = 2 ^ (m + 1) * b036C1 ^ (10000 * m + r) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.pow_add, Nat.pow_succ]
        grind
    _ ≤ 2 ^ 45 * b036C1 ^ (10000 * m + r) := by
        apply Nat.mul_le_mul_right
        apply Nat.pow_le_pow_right (by omega)
        omega

private theorem b036_key2 (a : Nat) (ha : a ≤ 443636) :
    Q64 * b036C2 ^ (a + 1) + 20 * b036D ^ (a + 1) ≤ Q64 * b036D * b036C1 ^ a := by
  apply Nat.le_of_mul_le_mul_right (c := b036C1) _ (by unfold b036C1; omega)
  have h1 : (Q64 * b036C2 ^ (a + 1)) * b036C1 ≤
      b036C1 ^ a * (Q64 * b036C2 * (b036C1 + 2 * a)) := by
    calc (Q64 * b036C2 ^ (a + 1)) * b036C1
        = (Q64 * b036C2) * (b036C2 ^ a * b036C1) := by rw [Nat.pow_succ]; grind
      _ ≤ (Q64 * b036C2) * (b036C1 ^ a * (b036C1 + 2 * a)) :=
          Nat.mul_le_mul_left _ (b036_C2_pow a ha)
      _ = b036C1 ^ a * (Q64 * b036C2 * (b036C1 + 2 * a)) := by grind
  have h2 : (20 * b036D ^ (a + 1)) * b036C1 ≤
      b036C1 ^ a * (20 * b036D * b036C1 * 2 ^ 45) := by
    calc (20 * b036D ^ (a + 1)) * b036C1 = (20 * b036D * b036C1) * b036D ^ a := by
          rw [Nat.pow_succ]; grind
      _ ≤ (20 * b036D * b036C1) * (2 ^ 45 * b036C1 ^ a) :=
          Nat.mul_le_mul_left _ (b036_D_pow a ha)
      _ = b036C1 ^ a * (20 * b036D * b036C1 * 2 ^ 45) := by grind
  have hbracket : Q64 * b036C2 * (b036C1 + 2 * a) + 20 * b036D * b036C1 * 2 ^ 45 ≤
      Q64 * b036D * b036C1 := by
    unfold Q64 b036C1 b036C2 b036D
    omega
  calc (Q64 * b036C2 ^ (a + 1) + 20 * b036D ^ (a + 1)) * b036C1
      = (Q64 * b036C2 ^ (a + 1)) * b036C1 + (20 * b036D ^ (a + 1)) * b036C1 := by grind
    _ ≤ b036C1 ^ a * (Q64 * b036C2 * (b036C1 + 2 * a)) +
          b036C1 ^ a * (20 * b036D * b036C1 * 2 ^ 45) := Nat.add_le_add h1 h2
    _ = b036C1 ^ a * (Q64 * b036C2 * (b036C1 + 2 * a) + 20 * b036D * b036C1 * 2 ^ 45) := by
        grind
    _ ≤ b036C1 ^ a * (Q64 * b036D * b036C1) := Nat.mul_le_mul_left _ hbracket
    _ = (Q64 * b036D * b036C1 ^ a) * b036C1 := by grind

private theorem b036_key (a b : Nat) (hab : a < b) (ha : a ≤ 443636) :
    Q64 * b036C2 ^ b * b036D ^ a + 20 * b036D ^ (a + b) ≤ Q64 * b036C1 ^ a * b036D ^ b := by
  obtain ⟨k, hk⟩ : ∃ k, b = a + 1 + k := ⟨b - (a + 1), by omega⟩
  subst hk
  have hC2k : b036C2 ^ k ≤ b036D ^ k :=
    Nat.pow_le_pow_left (by unfold b036C2 b036D; omega) _
  calc Q64 * b036C2 ^ (a + 1 + k) * b036D ^ a + 20 * b036D ^ (a + (a + 1 + k))
      = b036D ^ a * (Q64 * b036C2 ^ (a + 1) * b036C2 ^ k + 20 * b036D ^ (a + 1) * b036D ^ k) := by
        rw [Nat.pow_add, show a + (a + 1 + k) = a + (a + 1 + k) from rfl,
          Nat.pow_add, Nat.pow_add]
        grind
    _ ≤ b036D ^ a * (Q64 * b036C2 ^ (a + 1) * b036D ^ k + 20 * b036D ^ (a + 1) * b036D ^ k) := by
        apply Nat.mul_le_mul_left
        apply Nat.add_le_add_right
        exact Nat.mul_le_mul_left _ hC2k
    _ = b036D ^ (a + k) * (Q64 * b036C2 ^ (a + 1) + 20 * b036D ^ (a + 1)) := by
        rw [Nat.pow_add]; grind
    _ ≤ b036D ^ (a + k) * (Q64 * b036D * b036C1 ^ a) :=
        Nat.mul_le_mul_left _ (b036_key2 a ha)
    _ = Q64 * b036C1 ^ a * b036D ^ (a + 1 + k) := by
        rw [show a + 1 + k = (a + k) + 1 from by omega, Nat.pow_succ]; grind

private theorem b036_ratio_strictAnti (a b : Nat) (hab : a < b) (hb : b ≤ 443636) :
    ratioAtAbsTick b < ratioAtAbsTick a := by
  obtain ⟨hUa, hLa⟩ := b036_ratio_bounds a (by omega)
  obtain ⟨hUb, hLb⟩ := b036_ratio_bounds b (by omega)
  have hmain : (ratioAtAbsTick b + 1) * b036D ^ (a + b) + 19 * b036D ^ (a + b) ≤
      ratioAtAbsTick a * b036D ^ (a + b) + 19 * b036D ^ (a + b) := by
    calc (ratioAtAbsTick b + 1) * b036D ^ (a + b) + 19 * b036D ^ (a + b)
        = (ratioAtAbsTick b * b036D ^ b) * b036D ^ a + 20 * b036D ^ (a + b) := by
          rw [Nat.pow_add]; grind
      _ ≤ (Q64 * b036C2 ^ b) * b036D ^ a + 20 * b036D ^ (a + b) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hUb) _
      _ = Q64 * b036C2 ^ b * b036D ^ a + 20 * b036D ^ (a + b) := by grind
      _ ≤ Q64 * b036C1 ^ a * b036D ^ b := b036_key a b hab (by omega)
      _ ≤ ((ratioAtAbsTick a + 19) * b036D ^ a) * b036D ^ b :=
          Nat.mul_le_mul_right _ hLa
      _ = ratioAtAbsTick a * b036D ^ (a + b) + 19 * b036D ^ (a + b) := by
          rw [Nat.pow_add]; grind
  have h2 : (ratioAtAbsTick b + 1) * b036D ^ (a + b) ≤
      ratioAtAbsTick a * b036D ^ (a + b) := by omega
  have h3 : ratioAtAbsTick b + 1 ≤ ratioAtAbsTick a :=
    Nat.le_of_mul_le_mul_right h2 (Nat.pow_pos (by unfold b036D; omega))
  omega

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  unfold MIN_TICK at hlo
  unfold MAX_TICK at hhi
  by_cases ht' : t' ≤ 0
  · have h1 : sqrtPriceAtTick t = ratioAtAbsTick t.natAbs := by
      unfold sqrtPriceAtTick; rw [ite_eq_right (by omega)]
    have h2 : sqrtPriceAtTick t' = ratioAtAbsTick t'.natAbs := by
      unfold sqrtPriceAtTick; rw [ite_eq_right (by omega)]
    rw [h1, h2]
    exact b036_ratio_strictAnti t'.natAbs t.natAbs (by omega) (by omega)
  · have ht'pos : 0 < t' := by omega
    by_cases ht : 0 < t
    · have h1 : sqrtPriceAtTick t = U128_MAX / ratioAtAbsTick t.natAbs := by
        unfold sqrtPriceAtTick; rw [ite_eq_left ht]
      have h2 : sqrtPriceAtTick t' = U128_MAX / ratioAtAbsTick t'.natAbs := by
        unfold sqrtPriceAtTick; rw [ite_eq_left ht'pos]
      rw [h1, h2]
      have hanti : ratioAtAbsTick t'.natAbs < ratioAtAbsTick t.natAbs := b036_ratio_strictAnti t.natAbs t'.natAbs (by omega) (by omega)
      have hwell := sqrt_price_at_tick_well_defined t'
      have hwellt := sqrt_price_at_tick_well_defined t
      have hrapos : 0 < ratioAtAbsTick t'.natAbs := hwell.1
      have hrbpos : 0 < ratioAtAbsTick t.natAbs := hwellt.1
      have hraQ : ratioAtAbsTick t'.natAbs ≤ Q64 := hwell.2.1
      have hrbQ : ratioAtAbsTick t.natAbs ≤ Q64 := hwellt.2.1
      have hprod : ratioAtAbsTick t'.natAbs * ratioAtAbsTick t.natAbs ≤ U128_MAX := by
        refine Nat.le_trans (Nat.mul_le_mul (show ratioAtAbsTick t'.natAbs ≤ Q64 - 1 by omega) hrbQ) ?_
        unfold U128_MAX Q64; omega
      have hle : U128_MAX / ratioAtAbsTick t.natAbs + 1 ≤ U128_MAX / ratioAtAbsTick t'.natAbs := by
        rw [Nat.le_div_iff_mul_le hrapos]
        apply Nat.le_of_mul_le_mul_right (c := ratioAtAbsTick t.natAbs) _ hrbpos
        calc (U128_MAX / ratioAtAbsTick t.natAbs + 1) * ratioAtAbsTick t'.natAbs * ratioAtAbsTick t.natAbs
            = (U128_MAX / ratioAtAbsTick t.natAbs * ratioAtAbsTick t.natAbs) * ratioAtAbsTick t'.natAbs + ratioAtAbsTick t'.natAbs * ratioAtAbsTick t.natAbs := by grind
          _ ≤ U128_MAX * ratioAtAbsTick t'.natAbs + ratioAtAbsTick t'.natAbs * ratioAtAbsTick t.natAbs :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)) _
          _ ≤ U128_MAX * ratioAtAbsTick t'.natAbs + U128_MAX := Nat.add_le_add_left hprod _
          _ = U128_MAX * (ratioAtAbsTick t'.natAbs + 1) := by grind
          _ ≤ U128_MAX * ratioAtAbsTick t.natAbs := Nat.mul_le_mul_left _ (by omega)
      omega
    · have ht0 : t ≤ 0 := by omega
      have h2 : sqrtPriceAtTick t' = U128_MAX / ratioAtAbsTick t'.natAbs := by
        unfold sqrtPriceAtTick; rw [ite_eq_left ht'pos]
      by_cases htzero : t = 0
      · subst htzero
        rw [h2, sqrt_price_at_extreme_ticks.2.1]
        have hwell := sqrt_price_at_tick_well_defined t'
        have hrapos : 0 < ratioAtAbsTick t'.natAbs := hwell.1
        have hanti : ratioAtAbsTick t'.natAbs < ratioAtAbsTick 0 :=
          b036_ratio_strictAnti 0 t'.natAbs (by omega) (by omega)
        have hr0 : ratioAtAbsTick 0 = Q64 := rfl
        have hle : Q64 + 1 ≤ U128_MAX / ratioAtAbsTick t'.natAbs := by
          rw [Nat.le_div_iff_mul_le hrapos]
          refine Nat.le_trans (Nat.mul_le_mul_left _ (show ratioAtAbsTick t'.natAbs ≤ Q64 - 1 by omega)) ?_
          unfold U128_MAX Q64; omega
        omega
      · have htneg : t < 0 := by omega
        have h1 : sqrtPriceAtTick t = ratioAtAbsTick t.natAbs := by
          unfold sqrtPriceAtTick; rw [ite_eq_right (by omega)]
        have hle1 : ratioAtAbsTick t.natAbs ≤ BIT0_FACTOR := by
          by_cases hone : t.natAbs = 1
          · rw [hone]
            exact Nat.le_refl _
          · have hanti : ratioAtAbsTick t.natAbs < ratioAtAbsTick 1 :=
              b036_ratio_strictAnti 1 t.natAbs (by omega) (by omega)
            have hr1 : ratioAtAbsTick 1 = BIT0_FACTOR := rfl
            omega
        have hwell := sqrt_price_at_tick_well_defined t'
        have hge : Q64 - 1 ≤ sqrtPriceAtTick t' := hwell.2.2.2.2 ht'pos
        rw [h1]
        unfold BIT0_FACTOR at hle1
        unfold Q64 at hge
        omega
