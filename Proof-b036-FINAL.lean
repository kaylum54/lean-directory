import AmmMath.TickMath

namespace AmmMath.TickMath

/-! Lean Directory bounty b-036: Raydium CLMM `sqrtPriceAtTick` strictly
    increases over every valid tick.

    Target: kaylum54/lean-directory@bbbce3e (packages/amm-math).
    Statement SHA-256: 978e4164bc8dc504bd4d99a1d926401118e5039dd3e74d1bf2b73d558d18faa7.

    Strategy: prove `ratioAtAbsTick` strictly antitone on [0, 443636] via a
    consecutive-step argument (trailing-ones case split + gap propagation
    through the factor fold), then assemble the three sign cases. -/

private theorem mulShift_le_self' (r c : Nat) (hc : c ≤ Q64) : mulShift r c ≤ r :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm Q64 r]; exact Nat.mul_le_mul_left r hc)

private theorem mulShift_mono' (r r' c : Nat) (h : r ≤ r') : mulShift r c ≤ mulShift r' c :=
  Nat.div_le_div_right (Nat.mul_le_mul_right c h)

private theorem applyBits_mono_seed (l : List (Nat × Nat)) (a : Nat) (r r' : Nat)
    (h : r ≤ r') : applyBits a l r ≤ applyBits a l r' := by
  induction l generalizing r r' with
  | nil => exact h
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [applyBits]
    split
    · exact ih _ _ (mulShift_mono' _ _ _ h)
    · exact ih _ _ h

private theorem applyBits_le' (a : Nat) (l : List (Nat × Nat))
    (hl : ∀ p ∈ l, p.2 ≤ Q64) (r : Nat) : applyBits a l r ≤ r := by
  induction l generalizing r with
  | nil => exact Nat.le_refl _
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    simp only [applyBits]
    refine Nat.le_trans (ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _) ?_
    split
    · exact mulShift_le_self' _ _ hc
    · exact Nat.le_refl _

private theorem applyBits_ge' (a : Nat) (l : List (Nat × Nat))
    (hl : ∀ p ∈ l, p.2 ≤ Q64) (r r' : Nat) (h : r' ≤ r) :
    applyAll l r' ≤ applyBits a l r := by
  induction l generalizing r r' with
  | nil => exact h
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyAll, applyBits]
    apply ih hrest
    split
    · exact mulShift_mono' _ _ _ h
    · exact Nat.le_trans (mulShift_le_self' _ _ hc) h

/-- One extra unit of seed grows the folded value by at most one. -/
private theorem applyBits_succ_seed (l : List (Nat × Nat))
    (hl : ∀ p ∈ l, p.2 ≤ Q64) (a : Nat) (x : Nat) :
    applyBits a l (x + 1) ≤ applyBits a l x + 1 := by
  induction l generalizing x with
  | nil => exact Nat.le_refl _
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyBits]
    split
    · have hstep : mulShift (x + 1) c ≤ mulShift x c + 1 := by
        have h1 : (x + 1) * c ≤ x * c + Q64 := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (x * c + Q64) / Q64 = x * c / Q64 + 1 := by
          have hmod : (x * c) % Q64 < Q64 := Nat.mod_lt _ (by decide : 0 < Q64)
          have h3 := Nat.add_div (a := x * c) (b := Q64) (c := Q64) (by decide : 0 < Q64)
          rw [Nat.div_self (by decide : 0 < Q64), Nat.mod_self] at h3
          have hif : (if Q64 ≤ x * c % Q64 + 0 then (1 : Nat) else 0) = 0 := by
            rw [ite_eq_right (by omega : ¬ Q64 ≤ (x * c) % Q64 + 0)]
          rw [hif, Nat.add_zero] at h3
          exact h3
        calc mulShift (x + 1) c = (x + 1) * c / Q64 := rfl
          _ ≤ (x * c + Q64) / Q64 := Nat.div_le_div_right h1
          _ = x * c / Q64 + 1 := h2
          _ = mulShift x c + 1 := rfl
      calc applyBits a rest (mulShift (x + 1) c)
          ≤ applyBits a rest (mulShift x c + 1) :=
            applyBits_mono_seed _ _ _ _ hstep
        _ ≤ applyBits a rest (mulShift x c) + 1 := ih hrest _
    · exact ih hrest _

/-- Two folds over the same bit pattern: the gap between the seeds survives
    (up to one unit of slack per factor, for the floors). -/
private theorem applyBits_gap (l : List (Nat × Nat)) (hl : ∀ p ∈ l, p.2 ≤ Q64)
    (a a' : Nat) (hbits : ∀ p ∈ l, a.testBit p.1 = a'.testBit p.1)
    (r r' : Nat) (h : r' ≤ r) :
    applyBits a' l r' + applyBits a l (r - r') ≤ applyBits a l r + l.length := by
  induction l generalizing r r' with
  | nil =>
    simp only [applyBits, List.length_nil]
    omega
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hbits' : ∀ q ∈ rest, a.testBit q.1 = a'.testBit q.1 :=
      fun q hq => hbits q (List.mem_cons_of_mem _ hq)
    have hbit : a.testBit i = a'.testBit i := hbits (i, c) (List.mem_cons_self ..)
    have hi' : a'.testBit i = a.testBit i := hbit.symm
    simp only [applyBits]
    by_cases hi : a.testBit i = true
    · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left (hi' ▸ hi)]
      have key : mulShift r' c + mulShift (r - r') c ≤ mulShift r c + 1 := by
        have hprod : r' * c + (r - r') * c = r * c := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' h]
        have h2 := Nat.add_div (a := r' * c) (b := (r - r') * c) (c := Q64)
          (by decide : 0 < Q64)
        rw [hprod] at h2
        unfold mulShift
        omega
      have hle : mulShift (r - r') c ≤ mulShift r c - mulShift r' c + 1 := by omega
      have hmono : applyBits a rest (mulShift (r - r') c)
          ≤ applyBits a rest (mulShift r c - mulShift r' c) + 1 := by
        calc applyBits a rest (mulShift (r - r') c)
            ≤ applyBits a rest (mulShift r c - mulShift r' c + 1) :=
              applyBits_mono_seed _ _ _ _ hle
          _ ≤ applyBits a rest (mulShift r c - mulShift r' c) + 1 :=
              applyBits_succ_seed _ hrest _ _
      have h1 := ih hrest hbits' (mulShift r c) (mulShift r' c) (mulShift_mono' r' r c h)
      simp only [List.length_cons]
      omega
    · have hi2 : a.testBit i = false := Bool.eq_false_iff.mpr hi
      have hi2' : a'.testBit i = false := by rw [hi']; exact hi2
      rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right (by simp [hi2'])]
      have h1 := ih hrest hbits' r r' h
      simp only [List.length_cons]
      omega

/-- If two numbers agree on all bits mentioned in the list, the folds agree. -/
private theorem applyBits_agree (l : List (Nat × Nat)) (a a' : Nat)
    (hbits : ∀ p ∈ l, a.testBit p.1 = a'.testBit p.1) (r : Nat) :
    applyBits a l r = applyBits a' l r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hbit : a.testBit i = a'.testBit i := hbits (i, c) (List.mem_cons_self ..)
    have hbits' : ∀ q ∈ rest, a.testBit q.1 = a'.testBit q.1 :=
      fun q hq => hbits q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, hbit]
    split
    · exact ih hbits' _
    · exact ih hbits' _

/-- The fold splits over a list append. -/
private theorem applyBits_append (l₁ l₂ : List (Nat × Nat)) (a r : Nat) :
    applyBits a (l₁ ++ l₂) r = applyBits a l₂ (applyBits a l₁ r) := by
  induction l₁ generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [List.cons_append, applyBits]
    split
    · exact ih _
    · exact ih _

/-- Least zero bit of `a` below `n` (or `n` if all bits below `n` are set). -/
private def lzb : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, a => if a.testBit 0 then lzb n (a / 2) + 1 else 0

private theorem lzb_le (n a : Nat) : lzb n a ≤ n := by
  induction n generalizing a with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [lzb]
    split
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.zero_le _

private theorem lzb_testBit (n a : Nat) (h : lzb n a < n) :
    a.testBit (lzb n a) = false := by
  induction n generalizing a with
  | zero => simp only [lzb] at h; omega
  | succ n ih =>
    simp only [lzb] at h ⊢
    by_cases hb : a.testBit 0 = true
    · rw [ite_eq_left hb] at h ⊢
      have h' : lzb n (a / 2) < n := by omega
      have h2 : a.testBit (lzb n (a / 2) + 1) = (a / 2).testBit (lzb n (a / 2)) :=
        Nat.testBit_succ _ _
      rw [h2]
      exact ih (a / 2) h'
    · rw [ite_eq_right hb] at h ⊢
      exact Bool.eq_false_iff.mpr hb

private theorem lzb_lt (n a : Nat) (i : Nat) (hi : i < lzb n a) :
    a.testBit i = true := by
  induction n generalizing a i with
  | zero => simp only [lzb] at hi; omega
  | succ n ih =>
    simp only [lzb] at hi
    by_cases hb : a.testBit 0 = true
    · rw [ite_eq_left hb] at hi
      rcases i with _ | j
      · exact hb
      · have h' : j < lzb n (a / 2) := by omega
        have h2 := ih (a / 2) j h'
        have h3 : a.testBit (j + 1) = (a / 2).testBit j := Nat.testBit_succ _ _
        rw [h3]; exact h2
    · rw [ite_eq_right hb] at hi
      omega

/-- If all bits below `n` are set, then `a ≥ 2^n - 1`. -/
private theorem all_bits_true_lower (n a : Nat) (h : ∀ i < n, a.testBit i = true) :
    2 ^ n - 1 ≤ a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have h0 : a.testBit 0 = true := h 0 (by omega)
    have hrest : ∀ i < n, (a / 2).testBit i = true := by
      intro i hi
      have h1 := h (i + 1) (by omega)
      have h2 : a.testBit (i + 1) = (a / 2).testBit i := Nat.testBit_succ _ _
      rw [h2] at h1; exact h1
    have ih' := ih (a / 2) hrest
    have hodd : a % 2 = 1 := by
      have htb := Nat.testBit_zero a
      rw [h0] at htb
      exact of_decide_eq_true htb.symm
    have hdiv : a = 2 * (a / 2) + 1 := by omega
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hpow : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
      rw [Nat.pow_succ]; omega
    omega

/-- Increment bits: if `a` has `k` trailing ones and bit `k` clear, then
    `a+1` has `k` trailing zeros and bit `k` set, and agrees above `k`. -/
private theorem increment_bits (k a : Nat)
    (hlow : ∀ i < k, a.testBit i = true) (hk : a.testBit k = false) :
    (∀ i < k, (a + 1).testBit i = false) ∧ (a + 1).testBit k = true ∧
      (∀ i > k, (a + 1).testBit i = a.testBit i) := by
  induction k generalizing a with
  | zero =>
    have h0 : a % 2 = 0 := by
      have htb := Nat.testBit_zero a
      rw [hk] at htb
      have hne : ¬ (a % 2 = 1) := of_decide_eq_false htb.symm
      omega
    refine ⟨fun i hi => by omega, ?_, fun i hi => ?_⟩
    · rw [Nat.testBit_zero]
      have hmod : (a + 1) % 2 = 1 := by omega
      rw [hmod]
      rfl
    · have hdiv : (a + 1) / 2 = a / 2 := by omega
      rcases i with _ | j
      · omega
      · have h1 : (a + 1).testBit (j + 1) = ((a + 1) / 2).testBit j :=
          Nat.testBit_succ _ _
        have h2 : a.testBit (j + 1) = (a / 2).testBit j := Nat.testBit_succ _ _
        rw [h1, h2, hdiv]
  | succ k ih =>
    have h0 : a.testBit 0 = true := hlow 0 (by omega)
    have hodd : a % 2 = 1 := by
      have htb := Nat.testBit_zero a
      rw [h0] at htb
      exact of_decide_eq_true htb.symm
    have hdiv : (a + 1) / 2 = a / 2 + 1 := by omega
    have hlow' : ∀ i < k, (a / 2).testBit i = true := by
      intro i hi
      have h1 := hlow (i + 1) (by omega)
      have h2 : a.testBit (i + 1) = (a / 2).testBit i := Nat.testBit_succ _ _
      rw [h2] at h1; exact h1
    have hk' : (a / 2).testBit k = false := by
      have h1 := hk
      have h2 : a.testBit (k + 1) = (a / 2).testBit k := Nat.testBit_succ _ _
      rw [h2] at h1; exact h1
    obtain ⟨ih1, ih2, ih3⟩ := ih (a / 2) hlow' hk'
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rcases i with _ | j
      · rw [Nat.testBit_zero]
        have hmod : (a + 1) % 2 = 0 := by omega
        rw [hmod]
        rfl
      · have h1 : (a + 1).testBit (j + 1) = ((a + 1) / 2).testBit j :=
          Nat.testBit_succ _ _
        rw [h1, hdiv]
        exact ih1 j (by omega)
    · have h1 : (a + 1).testBit (k + 1) = ((a + 1) / 2).testBit k :=
        Nat.testBit_succ _ _
      rw [h1, hdiv]
      exact ih2
    · intro i hi
      rcases i with _ | j
      · omega
      · have h1 : (a + 1).testBit (j + 1) = ((a + 1) / 2).testBit j :=
          Nat.testBit_succ _ _
        have h2 : a.testBit (j + 1) = (a / 2).testBit j := Nat.testBit_succ _ _
        rw [h1, h2, hdiv]
        exact ih3 j (by omega)

private theorem factors_le' : ∀ p ∈ FACTORS, p.2 ≤ Q64 := by decide

/-- Consecutive-step antitonicity of the ratio: the key lemma. -/
private theorem ratio_consecutive (a : Nat) (ha : a < 443636) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  have hk19 : lzb 19 a < 19 := by
    by_cases hcon : lzb 19 a < 19
    · exact hcon
    · exfalso
      have hge : 19 ≤ lzb 19 a := Nat.not_lt.mp hcon
      have hkeq : lzb 19 a = 19 := by have hle := lzb_le 19 a; omega
      have hall : ∀ i < 19, a.testBit i = true := by
        intro i hi
        exact lzb_lt 19 a i (by rw [hkeq]; exact hi)
      have hlb := all_bits_true_lower 19 a hall
      have h524 : 2 ^ 19 - 1 = 524287 := by decide
      omega
  have hlow : ∀ i < lzb 19 a, a.testBit i = true := lzb_lt 19 a
  have hbit : a.testBit (lzb 19 a) = false := lzb_testBit 19 a hk19
  obtain ⟨hinc1, hinc2, hinc3⟩ := increment_bits (lzb 19 a) a hlow hbit
  have hkcases : lzb 19 a = 0 ∨ lzb 19 a = 1 ∨ lzb 19 a = 2 ∨ lzb 19 a = 3 ∨
      lzb 19 a = 4 ∨ lzb 19 a = 5 ∨ lzb 19 a = 6 ∨ lzb 19 a = 7 ∨
      lzb 19 a = 8 ∨ lzb 19 a = 9 ∨ lzb 19 a = 10 ∨ lzb 19 a = 11 ∨
      lzb 19 a = 12 ∨ lzb 19 a = 13 ∨ lzb 19 a = 14 ∨ lzb 19 a = 15 ∨
      lzb 19 a = 16 ∨ lzb 19 a = 17 ∨ lzb 19 a = 18 := by omega
  rcases hkcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 |
      h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
  · -- k = 0
    rw [h0] at hlow hbit hinc1 hinc2 hinc3
    have hlow_a : applyBits a (List.take 0 FACTORS) Q64 = 18446744073709551616 := by rfl
    have hlow_a1 : applyBits (a + 1) (List.take 0 FACTORS) BIT0_FACTOR = 18445821805675395072 := by rfl
    have nb0a : ¬ (a.testBit 0 = true) := by simp [hbit]
    have hR_a : ratioAtAbsTick a =
        applyBits a (List.drop 0 FACTORS) 18446744073709551616 := by
      have step1 : ratioAtAbsTick a =
          applyBits a (List.drop 0 FACTORS) (applyBits a (List.take 0 FACTORS)
            (if a.testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_right nb0a, hlow_a]
    have hR_a1 : ratioAtAbsTick (a + 1) =
        applyBits (a + 1) (List.drop 0 FACTORS) 18445821805675395072 := by
      have step1 : ratioAtAbsTick (a + 1) =
          applyBits (a + 1) (List.drop 0 FACTORS) (applyBits (a + 1) (List.take 0 FACTORS)
            (if (a + 1).testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_left hinc2, hlow_a1]
    have hle_factors : ∀ p ∈ List.drop 0 FACTORS, p.2 ≤ Q64 := by
      intro p hp
      exact factors_le' p (List.mem_of_mem_drop hp)
    have hp1_all : ∀ p ∈ List.drop 0 FACTORS, 0 < p.1 := by decide
    have hbits_high : ∀ p ∈ List.drop 0 FACTORS, a.testBit p.1 = (a + 1).testBit p.1 := by
      intro p hp
      exact (hinc3 p.1 (hp1_all p hp)).symm
    have hgap := applyBits_gap (List.drop 0 FACTORS) hle_factors a (a + 1) hbits_high
      18446744073709551616 18445821805675395072 (by omega)
    have hge := applyBits_ge' a (List.drop 0 FACTORS) hle_factors
      (18446744073709551616 - 18445821805675395072) (18446744073709551616 - 18445821805675395072) (Nat.le_refl _)
    have happly : applyAll (List.drop 0 FACTORS) (18446744073709551616 - 18445821805675395072) = 3808 := by decide
    have hlen : (List.drop 0 FACTORS).length = 18 := by decide
    rw [hR_a, hR_a1]
    omega
  · -- k = 1
    rw [h1] at hlow hbit hinc1 hinc2 hinc3
    have htake : List.take 1 FACTORS = [(1, 0xfff97272373d4000)] := rfl
    have nb0 : ¬ ((a + 1).testBit 0 = true) := by simp [hinc1 0 (by omega)]
    have hlow_a : applyBits a (List.take 1 FACTORS) BIT0_FACTOR = 18445821805675395072 := by
      rw [htake]
      simp only [applyBits, hbit, Bool.false_eq_true, ite_false]
      decide
    have hlow_a1 : applyBits (a + 1) (List.take 1 FACTORS) Q64 = 18444899583751176192 := by
      rw [htake]
      simp only [applyBits, hinc2, ite_true]
      decide
    have hR_a : ratioAtAbsTick a =
        applyBits a (List.drop 1 FACTORS) 18445821805675395072 := by
      have step1 : ratioAtAbsTick a =
          applyBits a (List.drop 1 FACTORS) (applyBits a (List.take 1 FACTORS)
            (if a.testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_left (hlow 0 (by omega)), hlow_a]
    have hR_a1 : ratioAtAbsTick (a + 1) =
        applyBits (a + 1) (List.drop 1 FACTORS) 18444899583751176192 := by
      have step1 : ratioAtAbsTick (a + 1) =
          applyBits (a + 1) (List.drop 1 FACTORS) (applyBits (a + 1) (List.take 1 FACTORS)
            (if (a + 1).testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_right nb0, hlow_a1]
    have hle_factors : ∀ p ∈ List.drop 1 FACTORS, p.2 ≤ Q64 := by
      intro p hp
      exact factors_le' p (List.mem_of_mem_drop hp)
    have hp1_all : ∀ p ∈ List.drop 1 FACTORS, 1 < p.1 := by decide
    have hbits_high : ∀ p ∈ List.drop 1 FACTORS, a.testBit p.1 = (a + 1).testBit p.1 := by
      intro p hp
      exact (hinc3 p.1 (hp1_all p hp)).symm
    have hgap := applyBits_gap (List.drop 1 FACTORS) hle_factors a (a + 1) hbits_high
      18445821805675395072 18444899583751176192 (by omega)
    have hge := applyBits_ge' a (List.drop 1 FACTORS) hle_factors
      (18445821805675395072 - 18444899583751176192) (18445821805675395072 - 18444899583751176192) (Nat.le_refl _)
    have happly : applyAll (List.drop 1 FACTORS) (18445821805675395072 - 18444899583751176192) = 3808 := by decide
    have hlen : (List.drop 1 FACTORS).length = 17 := by decide
    rw [hR_a, hR_a1]
    omega
  · -- k = 2
    rw [h2] at hlow hbit hinc1 hinc2 hinc3
    have htake : List.take 2 FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000)] := rfl
    have nb0 : ¬ ((a + 1).testBit 0 = true) := by simp [hinc1 0 (by omega)]
    have hlow_a : applyBits a (List.take 2 FACTORS) BIT0_FACTOR = 18443977407934601305 := by
      rw [htake]
      simp only [applyBits, hlow 1 (by omega), hbit, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hlow_a1 : applyBits (a + 1) (List.take 2 FACTORS) Q64 = 18443055278223355904 := by
      rw [htake]
      simp only [applyBits, hinc1 1 (by omega), hinc2, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hR_a : ratioAtAbsTick a =
        applyBits a (List.drop 2 FACTORS) 18443977407934601305 := by
      have step1 : ratioAtAbsTick a =
          applyBits a (List.drop 2 FACTORS) (applyBits a (List.take 2 FACTORS)
            (if a.testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_left (hlow 0 (by omega)), hlow_a]
    have hR_a1 : ratioAtAbsTick (a + 1) =
        applyBits (a + 1) (List.drop 2 FACTORS) 18443055278223355904 := by
      have step1 : ratioAtAbsTick (a + 1) =
          applyBits (a + 1) (List.drop 2 FACTORS) (applyBits (a + 1) (List.take 2 FACTORS)
            (if (a + 1).testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_right nb0, hlow_a1]
    have hle_factors : ∀ p ∈ List.drop 2 FACTORS, p.2 ≤ Q64 := by
      intro p hp
      exact factors_le' p (List.mem_of_mem_drop hp)
    have hp1_all : ∀ p ∈ List.drop 2 FACTORS, 2 < p.1 := by decide
    have hbits_high : ∀ p ∈ List.drop 2 FACTORS, a.testBit p.1 = (a + 1).testBit p.1 := by
      intro p hp
      exact (hinc3 p.1 (hp1_all p hp)).symm
    have hgap := applyBits_gap (List.drop 2 FACTORS) hle_factors a (a + 1) hbits_high
      18443977407934601305 18443055278223355904 (by omega)
    have hge := applyBits_ge' a (List.drop 2 FACTORS) hle_factors
      (18443977407934601305 - 18443055278223355904) (18443977407934601305 - 18443055278223355904) (Nat.le_refl _)
    have happly : applyAll (List.drop 2 FACTORS) (18443977407934601305 - 18443055278223355904) = 3808 := by decide
    have hlen : (List.drop 2 FACTORS).length = 16 := by decide
    rw [hR_a, hR_a1]
    omega
  · -- k = 3
    rw [h3] at hlow hbit hinc1 hinc2 hinc3
    have htake : List.take 3 FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000)] := rfl
    have nb0 : ¬ ((a + 1).testBit 0 = true) := by simp [hinc1 0 (by omega)]
    have hlow_a : applyBits a (List.take 3 FACTORS) BIT0_FACTOR = 18440289165698571674 := by
      rw [htake]
      simp only [applyBits, hlow 1 (by omega), hlow 2 (by omega), hbit, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hlow_a1 : applyBits (a + 1) (List.take 3 FACTORS) Q64 = 18439367220385607680 := by
      rw [htake]
      simp only [applyBits, hinc1 1 (by omega), hinc1 2 (by omega), hinc2, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hR_a : ratioAtAbsTick a =
        applyBits a (List.drop 3 FACTORS) 18440289165698571674 := by
      have step1 : ratioAtAbsTick a =
          applyBits a (List.drop 3 FACTORS) (applyBits a (List.take 3 FACTORS)
            (if a.testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_left (hlow 0 (by omega)), hlow_a]
    have hR_a1 : ratioAtAbsTick (a + 1) =
        applyBits (a + 1) (List.drop 3 FACTORS) 18439367220385607680 := by
      have step1 : ratioAtAbsTick (a + 1) =
          applyBits (a + 1) (List.drop 3 FACTORS) (applyBits (a + 1) (List.take 3 FACTORS)
            (if (a + 1).testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_right nb0, hlow_a1]
    have hle_factors : ∀ p ∈ List.drop 3 FACTORS, p.2 ≤ Q64 := by
      intro p hp
      exact factors_le' p (List.mem_of_mem_drop hp)
    have hp1_all : ∀ p ∈ List.drop 3 FACTORS, 3 < p.1 := by decide
    have hbits_high : ∀ p ∈ List.drop 3 FACTORS, a.testBit p.1 = (a + 1).testBit p.1 := by
      intro p hp
      exact (hinc3 p.1 (hp1_all p hp)).symm
    have hgap := applyBits_gap (List.drop 3 FACTORS) hle_factors a (a + 1) hbits_high
      18440289165698571674 18439367220385607680 (by omega)
    have hge := applyBits_ge' a (List.drop 3 FACTORS) hle_factors
      (18440289165698571674 - 18439367220385607680) (18440289165698571674 - 18439367220385607680) (Nat.le_refl _)
    have happly : applyAll (List.drop 3 FACTORS) (18440289165698571674 - 18439367220385607680) = 3809 := by decide
    have hlen : (List.drop 3 FACTORS).length = 15 := by decide
    rw [hR_a, hR_a1]
    omega
  · -- k = 4
    rw [h4] at hlow hbit hinc1 hinc2 hinc3
    have htake : List.take 4 FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000)] := rfl
    have nb0 : ¬ ((a + 1).testBit 0 = true) := by simp [hinc1 0 (by omega)]
    have hlow_a : applyBits a (List.take 4 FACTORS) BIT0_FACTOR = 18432914893692470403 := by
      rw [htake]
      simp only [applyBits, hlow 1 (by omega), hlow 2 (by omega), hlow 3 (by omega), hbit, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hlow_a1 : applyBits (a + 1) (List.take 4 FACTORS) Q64 = 18431993317065453568 := by
      rw [htake]
      simp only [applyBits, hinc1 1 (by omega), hinc1 2 (by omega), hinc1 3 (by omega), hinc2, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hR_a : ratioAtAbsTick a =
        applyBits a (List.drop 4 FACTORS) 18432914893692470403 := by
      have step1 : ratioAtAbsTick a =
          applyBits a (List.drop 4 FACTORS) (applyBits a (List.take 4 FACTORS)
            (if a.testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_left (hlow 0 (by omega)), hlow_a]
    have hR_a1 : ratioAtAbsTick (a + 1) =
        applyBits (a + 1) (List.drop 4 FACTORS) 18431993317065453568 := by
      have step1 : ratioAtAbsTick (a + 1) =
          applyBits (a + 1) (List.drop 4 FACTORS) (applyBits (a + 1) (List.take 4 FACTORS)
            (if (a + 1).testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_right nb0, hlow_a1]
    have hle_factors : ∀ p ∈ List.drop 4 FACTORS, p.2 ≤ Q64 := by
      intro p hp
      exact factors_le' p (List.mem_of_mem_drop hp)
    have hp1_all : ∀ p ∈ List.drop 4 FACTORS, 4 < p.1 := by decide
    have hbits_high : ∀ p ∈ List.drop 4 FACTORS, a.testBit p.1 = (a + 1).testBit p.1 := by
      intro p hp
      exact (hinc3 p.1 (hp1_all p hp)).symm
    have hgap := applyBits_gap (List.drop 4 FACTORS) hle_factors a (a + 1) hbits_high
      18432914893692470403 18431993317065453568 (by omega)
    have hge := applyBits_ge' a (List.drop 4 FACTORS) hle_factors
      (18432914893692470403 - 18431993317065453568) (18432914893692470403 - 18431993317065453568) (Nat.le_refl _)
    have happly : applyAll (List.drop 4 FACTORS) (18432914893692470403 - 18431993317065453568) = 3810 := by decide
    have hlen : (List.drop 4 FACTORS).length = 14 := by decide
    rw [hR_a, hR_a1]
    omega
  · -- k = 5
    rw [h5] at hlow hbit hinc1 hinc2 hinc3
    have htake : List.take 5 FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800)] := rfl
    have nb0 : ¬ ((a + 1).testBit 0 = true) := by simp [hinc1 0 (by omega)]
    have hlow_a : applyBits a (List.take 5 FACTORS) BIT0_FACTOR = 18418175195415540256 := by
      rw [htake]
      simp only [applyBits, hlow 1 (by omega), hlow 2 (by omega), hlow 3 (by omega), hlow 4 (by omega), hbit, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hlow_a1 : applyBits (a + 1) (List.take 5 FACTORS) Q64 = 18417254355718170624 := by
      rw [htake]
      simp only [applyBits, hinc1 1 (by omega), hinc1 2 (by omega), hinc1 3 (by omega), hinc1 4 (by omega), hinc2, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hR_a : ratioAtAbsTick a =
        applyBits a (List.drop 5 FACTORS) 18418175195415540256 := by
      have step1 : ratioAtAbsTick a =
          applyBits a (List.drop 5 FACTORS) (applyBits a (List.take 5 FACTORS)
            (if a.testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_left (hlow 0 (by omega)), hlow_a]
    have hR_a1 : ratioAtAbsTick (a + 1) =
        applyBits (a + 1) (List.drop 5 FACTORS) 18417254355718170624 := by
      have step1 : ratioAtAbsTick (a + 1) =
          applyBits (a + 1) (List.drop 5 FACTORS) (applyBits (a + 1) (List.take 5 FACTORS)
            (if (a + 1).testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_right nb0, hlow_a1]
    have hle_factors : ∀ p ∈ List.drop 5 FACTORS, p.2 ≤ Q64 := by
      intro p hp
      exact factors_le' p (List.mem_of_mem_drop hp)
    have hp1_all : ∀ p ∈ List.drop 5 FACTORS, 5 < p.1 := by decide
    have hbits_high : ∀ p ∈ List.drop 5 FACTORS, a.testBit p.1 = (a + 1).testBit p.1 := by
      intro p hp
      exact (hinc3 p.1 (hp1_all p hp)).symm
    have hgap := applyBits_gap (List.drop 5 FACTORS) hle_factors a (a + 1) hbits_high
      18418175195415540256 18417254355718170624 (by omega)
    have hge := applyBits_ge' a (List.drop 5 FACTORS) hle_factors
      (18418175195415540256 - 18417254355718170624) (18418175195415540256 - 18417254355718170624) (Nat.le_refl _)
    have happly : applyAll (List.drop 5 FACTORS) (18418175195415540256 - 18417254355718170624) = 3813 := by decide
    have hlen : (List.drop 5 FACTORS).length = 13 := by decide
    rw [hR_a, hR_a1]
    omega
  · -- k = 6
    rw [h6] at hlow hbit hinc1 hinc2 hinc3
    have htake : List.take 6 FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000)] := rfl
    have nb0 : ¬ ((a + 1).testBit 0 = true) := by simp [hinc1 0 (by omega)]
    have hlow_a : applyBits a (List.take 6 FACTORS) BIT0_FACTOR = 18388731148799056322 := by
      rw [htake]
      simp only [applyBits, hlow 1 (by omega), hlow 2 (by omega), hlow 3 (by omega), hlow 4 (by omega), hlow 5 (by omega), hbit, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hlow_a1 : applyBits (a + 1) (List.take 6 FACTORS) Q64 = 18387811781193609216 := by
      rw [htake]
      simp only [applyBits, hinc1 1 (by omega), hinc1 2 (by omega), hinc1 3 (by omega), hinc1 4 (by omega), hinc1 5 (by omega), hinc2, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hR_a : ratioAtAbsTick a =
        applyBits a (List.drop 6 FACTORS) 18388731148799056322 := by
      have step1 : ratioAtAbsTick a =
          applyBits a (List.drop 6 FACTORS) (applyBits a (List.take 6 FACTORS)
            (if a.testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_left (hlow 0 (by omega)), hlow_a]
    have hR_a1 : ratioAtAbsTick (a + 1) =
        applyBits (a + 1) (List.drop 6 FACTORS) 18387811781193609216 := by
      have step1 : ratioAtAbsTick (a + 1) =
          applyBits (a + 1) (List.drop 6 FACTORS) (applyBits (a + 1) (List.take 6 FACTORS)
            (if (a + 1).testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_right nb0, hlow_a1]
    have hle_factors : ∀ p ∈ List.drop 6 FACTORS, p.2 ≤ Q64 := by
      intro p hp
      exact factors_le' p (List.mem_of_mem_drop hp)
    have hp1_all : ∀ p ∈ List.drop 6 FACTORS, 6 < p.1 := by decide
    have hbits_high : ∀ p ∈ List.drop 6 FACTORS, a.testBit p.1 = (a + 1).testBit p.1 := by
      intro p hp
      exact (hinc3 p.1 (hp1_all p hp)).symm
    have hgap := applyBits_gap (List.drop 6 FACTORS) hle_factors a (a + 1) hbits_high
      18388731148799056322 18387811781193609216 (by omega)
    have hge := applyBits_ge' a (List.drop 6 FACTORS) hle_factors
      (18388731148799056322 - 18387811781193609216) (18388731148799056322 - 18387811781193609216) (Nat.le_refl _)
    have happly : applyAll (List.drop 6 FACTORS) (18388731148799056322 - 18387811781193609216) = 3820 := by decide
    have hlen : (List.drop 6 FACTORS).length = 12 := by decide
    rw [hR_a, hR_a1]
    omega
  · -- k = 7
    rw [h7] at hlow hbit hinc1 hinc2 hinc3
    have htake : List.take 7 FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800)] := rfl
    have nb0 : ¬ ((a + 1).testBit 0 = true) := by simp [hinc1 0 (by omega)]
    have hlow_a : applyBits a (List.take 7 FACTORS) BIT0_FACTOR = 18329984191681429728 := by
      rw [htake]
      simp only [applyBits, hlow 1 (by omega), hlow 2 (by omega), hlow 3 (by omega), hlow 4 (by omega), hlow 5 (by omega), hlow 6 (by omega), hbit, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hlow_a1 : applyBits (a + 1) (List.take 7 FACTORS) Q64 = 18329067761203558400 := by
      rw [htake]
      simp only [applyBits, hinc1 1 (by omega), hinc1 2 (by omega), hinc1 3 (by omega), hinc1 4 (by omega), hinc1 5 (by omega), hinc1 6 (by omega), hinc2, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hR_a : ratioAtAbsTick a =
        applyBits a (List.drop 7 FACTORS) 18329984191681429728 := by
      have step1 : ratioAtAbsTick a =
          applyBits a (List.drop 7 FACTORS) (applyBits a (List.take 7 FACTORS)
            (if a.testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_left (hlow 0 (by omega)), hlow_a]
    have hR_a1 : ratioAtAbsTick (a + 1) =
        applyBits (a + 1) (List.drop 7 FACTORS) 18329067761203558400 := by
      have step1 : ratioAtAbsTick (a + 1) =
          applyBits (a + 1) (List.drop 7 FACTORS) (applyBits (a + 1) (List.take 7 FACTORS)
            (if (a + 1).testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_right nb0, hlow_a1]
    have hle_factors : ∀ p ∈ List.drop 7 FACTORS, p.2 ≤ Q64 := by
      intro p hp
      exact factors_le' p (List.mem_of_mem_drop hp)
    have hp1_all : ∀ p ∈ List.drop 7 FACTORS, 7 < p.1 := by decide
    have hbits_high : ∀ p ∈ List.drop 7 FACTORS, a.testBit p.1 = (a + 1).testBit p.1 := by
      intro p hp
      exact (hinc3 p.1 (hp1_all p hp)).symm
    have hgap := applyBits_gap (List.drop 7 FACTORS) hle_factors a (a + 1) hbits_high
      18329984191681429728 18329067761203558400 (by omega)
    have hge := applyBits_ge' a (List.drop 7 FACTORS) hle_factors
      (18329984191681429728 - 18329067761203558400) (18329984191681429728 - 18329067761203558400) (Nat.le_refl _)
    have happly : applyAll (List.drop 7 FACTORS) (18329984191681429728 - 18329067761203558400) = 3832 := by decide
    have hlen : (List.drop 7 FACTORS).length = 11 := by decide
    rw [hR_a, hR_a1]
    omega
  · -- k = 8
    rw [h8] at hlow hbit hinc1 hinc2 hinc3
    have htake : List.take 8 FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000)] := rfl
    have nb0 : ¬ ((a + 1).testBit 0 = true) := by simp [hinc1 0 (by omega)]
    have hlow_a : applyBits a (List.take 8 FACTORS) BIT0_FACTOR = 18213052719148865012 := by
      rw [htake]
      simp only [applyBits, hlow 1 (by omega), hlow 2 (by omega), hlow 3 (by omega), hlow 4 (by omega), hlow 5 (by omega), hlow 6 (by omega), hlow 7 (by omega), hbit, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hlow_a1 : applyBits (a + 1) (List.take 8 FACTORS) Q64 = 18212142134806163456 := by
      rw [htake]
      simp only [applyBits, hinc1 1 (by omega), hinc1 2 (by omega), hinc1 3 (by omega), hinc1 4 (by omega), hinc1 5 (by omega), hinc1 6 (by omega), hinc1 7 (by omega), hinc2, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hR_a : ratioAtAbsTick a =
        applyBits a (List.drop 8 FACTORS) 18213052719148865012 := by
      have step1 : ratioAtAbsTick a =
          applyBits a (List.drop 8 FACTORS) (applyBits a (List.take 8 FACTORS)
            (if a.testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_left (hlow 0 (by omega)), hlow_a]
    have hR_a1 : ratioAtAbsTick (a + 1) =
        applyBits (a + 1) (List.drop 8 FACTORS) 18212142134806163456 := by
      have step1 : ratioAtAbsTick (a + 1) =
          applyBits (a + 1) (List.drop 8 FACTORS) (applyBits (a + 1) (List.take 8 FACTORS)
            (if (a + 1).testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_right nb0, hlow_a1]
    have hle_factors : ∀ p ∈ List.drop 8 FACTORS, p.2 ≤ Q64 := by
      intro p hp
      exact factors_le' p (List.mem_of_mem_drop hp)
    have hp1_all : ∀ p ∈ List.drop 8 FACTORS, 8 < p.1 := by decide
    have hbits_high : ∀ p ∈ List.drop 8 FACTORS, a.testBit p.1 = (a + 1).testBit p.1 := by
      intro p hp
      exact (hinc3 p.1 (hp1_all p hp)).symm
    have hgap := applyBits_gap (List.drop 8 FACTORS) hle_factors a (a + 1) hbits_high
      18213052719148865012 18212142134806163456 (by omega)
    have hge := applyBits_ge' a (List.drop 8 FACTORS) hle_factors
      (18213052719148865012 - 18212142134806163456) (18213052719148865012 - 18212142134806163456) (Nat.le_refl _)
    have happly : applyAll (List.drop 8 FACTORS) (18213052719148865012 - 18212142134806163456) = 3856 := by decide
    have hlen : (List.drop 8 FACTORS).length = 10 := by decide
    rw [hR_a, hR_a1]
    omega
  · -- k = 9
    rw [h9] at hlow hbit hinc1 hinc2 hinc3
    have htake : List.take 9 FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800)] := rfl
    have nb0 : ¬ ((a + 1).testBit 0 = true) := by simp [hinc1 0 (by omega)]
    have hlow_a : applyBits a (List.take 9 FACTORS) BIT0_FACTOR = 17981422819357952666 := by
      rw [htake]
      simp only [applyBits, hlow 1 (by omega), hlow 2 (by omega), hlow 3 (by omega), hlow 4 (by omega), hlow 5 (by omega), hlow 6 (by omega), hlow 7 (by omega), hlow 8 (by omega), hbit, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hlow_a1 : applyBits (a + 1) (List.take 9 FACTORS) Q64 = 17980523815641700352 := by
      rw [htake]
      simp only [applyBits, hinc1 1 (by omega), hinc1 2 (by omega), hinc1 3 (by omega), hinc1 4 (by omega), hinc1 5 (by omega), hinc1 6 (by omega), hinc1 7 (by omega), hinc1 8 (by omega), hinc2, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hR_a : ratioAtAbsTick a =
        applyBits a (List.drop 9 FACTORS) 17981422819357952666 := by
      have step1 : ratioAtAbsTick a =
          applyBits a (List.drop 9 FACTORS) (applyBits a (List.take 9 FACTORS)
            (if a.testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_left (hlow 0 (by omega)), hlow_a]
    have hR_a1 : ratioAtAbsTick (a + 1) =
        applyBits (a + 1) (List.drop 9 FACTORS) 17980523815641700352 := by
      have step1 : ratioAtAbsTick (a + 1) =
          applyBits (a + 1) (List.drop 9 FACTORS) (applyBits (a + 1) (List.take 9 FACTORS)
            (if (a + 1).testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_right nb0, hlow_a1]
    have hle_factors : ∀ p ∈ List.drop 9 FACTORS, p.2 ≤ Q64 := by
      intro p hp
      exact factors_le' p (List.mem_of_mem_drop hp)
    have hp1_all : ∀ p ∈ List.drop 9 FACTORS, 9 < p.1 := by decide
    have hbits_high : ∀ p ∈ List.drop 9 FACTORS, a.testBit p.1 = (a + 1).testBit p.1 := by
      intro p hp
      exact (hinc3 p.1 (hp1_all p hp)).symm
    have hgap := applyBits_gap (List.drop 9 FACTORS) hle_factors a (a + 1) hbits_high
      17981422819357952666 17980523815641700352 (by omega)
    have hge := applyBits_ge' a (List.drop 9 FACTORS) hle_factors
      (17981422819357952666 - 17980523815641700352) (17981422819357952666 - 17980523815641700352) (Nat.le_refl _)
    have happly : applyAll (List.drop 9 FACTORS) (17981422819357952666 - 17980523815641700352) = 3906 := by decide
    have hlen : (List.drop 9 FACTORS).length = 9 := by decide
    rw [hR_a, hR_a1]
    omega
  · -- k = 10
    rw [h10] at hlow hbit hinc1 hinc2 hinc3
    have htake : List.take 10 FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000)] := rfl
    have nb0 : ¬ ((a + 1).testBit 0 = true) := by simp [hinc1 0 (by omega)]
    have hlow_a : applyBits a (List.take 10 FACTORS) BIT0_FACTOR = 17526963021261866635 := by
      rw [htake]
      simp only [applyBits, hlow 1 (by omega), hlow 2 (by omega), hlow 3 (by omega), hlow 4 (by omega), hlow 5 (by omega), hlow 6 (by omega), hlow 7 (by omega), hlow 8 (by omega), hlow 9 (by omega), hbit, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hlow_a1 : applyBits (a + 1) (List.take 10 FACTORS) Q64 = 17526086738831433728 := by
      rw [htake]
      simp only [applyBits, hinc1 1 (by omega), hinc1 2 (by omega), hinc1 3 (by omega), hinc1 4 (by omega), hinc1 5 (by omega), hinc1 6 (by omega), hinc1 7 (by omega), hinc1 8 (by omega), hinc1 9 (by omega), hinc2, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hR_a : ratioAtAbsTick a =
        applyBits a (List.drop 10 FACTORS) 17526963021261866635 := by
      have step1 : ratioAtAbsTick a =
          applyBits a (List.drop 10 FACTORS) (applyBits a (List.take 10 FACTORS)
            (if a.testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_left (hlow 0 (by omega)), hlow_a]
    have hR_a1 : ratioAtAbsTick (a + 1) =
        applyBits (a + 1) (List.drop 10 FACTORS) 17526086738831433728 := by
      have step1 : ratioAtAbsTick (a + 1) =
          applyBits (a + 1) (List.drop 10 FACTORS) (applyBits (a + 1) (List.take 10 FACTORS)
            (if (a + 1).testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_right nb0, hlow_a1]
    have hle_factors : ∀ p ∈ List.drop 10 FACTORS, p.2 ≤ Q64 := by
      intro p hp
      exact factors_le' p (List.mem_of_mem_drop hp)
    have hp1_all : ∀ p ∈ List.drop 10 FACTORS, 10 < p.1 := by decide
    have hbits_high : ∀ p ∈ List.drop 10 FACTORS, a.testBit p.1 = (a + 1).testBit p.1 := by
      intro p hp
      exact (hinc3 p.1 (hp1_all p hp)).symm
    have hgap := applyBits_gap (List.drop 10 FACTORS) hle_factors a (a + 1) hbits_high
      17526963021261866635 17526086738831433728 (by omega)
    have hge := applyBits_ge' a (List.drop 10 FACTORS) hle_factors
      (17526963021261866635 - 17526086738831433728) (17526963021261866635 - 17526086738831433728) (Nat.le_refl _)
    have happly : applyAll (List.drop 10 FACTORS) (17526963021261866635 - 17526086738831433728) = 4007 := by decide
    have hlen : (List.drop 10 FACTORS).length = 8 := by decide
    rw [hR_a, hR_a1]
    omega
  · -- k = 11
    rw [h11] at hlow hbit hinc1 hinc2 hinc3
    have htake : List.take 11 FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000)] := rfl
    have nb0 : ¬ ((a + 1).testBit 0 = true) := by simp [hinc1 0 (by omega)]
    have hlow_a : applyBits a (List.take 11 FACTORS) BIT0_FACTOR = 16652210978343902665 := by
      rw [htake]
      simp only [applyBits, hlow 1 (by omega), hlow 2 (by omega), hlow 3 (by omega), hlow 4 (by omega), hlow 5 (by omega), hlow 6 (by omega), hlow 7 (by omega), hlow 8 (by omega), hlow 9 (by omega), hlow 10 (by omega), hbit, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hlow_a1 : applyBits (a + 1) (List.take 11 FACTORS) Q64 = 16651378430235570176 := by
      rw [htake]
      simp only [applyBits, hinc1 1 (by omega), hinc1 2 (by omega), hinc1 3 (by omega), hinc1 4 (by omega), hinc1 5 (by omega), hinc1 6 (by omega), hinc1 7 (by omega), hinc1 8 (by omega), hinc1 9 (by omega), hinc1 10 (by omega), hinc2, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hR_a : ratioAtAbsTick a =
        applyBits a (List.drop 11 FACTORS) 16652210978343902665 := by
      have step1 : ratioAtAbsTick a =
          applyBits a (List.drop 11 FACTORS) (applyBits a (List.take 11 FACTORS)
            (if a.testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_left (hlow 0 (by omega)), hlow_a]
    have hR_a1 : ratioAtAbsTick (a + 1) =
        applyBits (a + 1) (List.drop 11 FACTORS) 16651378430235570176 := by
      have step1 : ratioAtAbsTick (a + 1) =
          applyBits (a + 1) (List.drop 11 FACTORS) (applyBits (a + 1) (List.take 11 FACTORS)
            (if (a + 1).testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_right nb0, hlow_a1]
    have hle_factors : ∀ p ∈ List.drop 11 FACTORS, p.2 ≤ Q64 := by
      intro p hp
      exact factors_le' p (List.mem_of_mem_drop hp)
    have hp1_all : ∀ p ∈ List.drop 11 FACTORS, 11 < p.1 := by decide
    have hbits_high : ∀ p ∈ List.drop 11 FACTORS, a.testBit p.1 = (a + 1).testBit p.1 := by
      intro p hp
      exact (hinc3 p.1 (hp1_all p hp)).symm
    have hgap := applyBits_gap (List.drop 11 FACTORS) hle_factors a (a + 1) hbits_high
      16652210978343902665 16651378430235570176 (by omega)
    have hge := applyBits_ge' a (List.drop 11 FACTORS) hle_factors
      (16652210978343902665 - 16651378430235570176) (16652210978343902665 - 16651378430235570176) (Nat.le_refl _)
    have happly : applyAll (List.drop 11 FACTORS) (16652210978343902665 - 16651378430235570176) = 4218 := by decide
    have hlen : (List.drop 11 FACTORS).length = 7 := by decide
    rw [hR_a, hR_a1]
    omega
  · -- k = 12
    rw [h12] at hlow hbit hinc1 hinc2 hinc3
    have htake : List.take 12 FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000)] := rfl
    have nb0 : ¬ ((a + 1).testBit 0 = true) := by simp [hinc1 0 (by omega)]
    have hlow_a : applyBits a (List.take 12 FACTORS) BIT0_FACTOR = 15031501797420854576 := by
      rw [htake]
      simp only [applyBits, hlow 1 (by omega), hlow 2 (by omega), hlow 3 (by omega), hlow 4 (by omega), hlow 5 (by omega), hlow 6 (by omega), hlow 7 (by omega), hlow 8 (by omega), hlow 9 (by omega), hlow 10 (by omega), hlow 11 (by omega), hbit, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hlow_a1 : applyBits (a + 1) (List.take 12 FACTORS) Q64 = 15030750278694412288 := by
      rw [htake]
      simp only [applyBits, hinc1 1 (by omega), hinc1 2 (by omega), hinc1 3 (by omega), hinc1 4 (by omega), hinc1 5 (by omega), hinc1 6 (by omega), hinc1 7 (by omega), hinc1 8 (by omega), hinc1 9 (by omega), hinc1 10 (by omega), hinc1 11 (by omega), hinc2, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hR_a : ratioAtAbsTick a =
        applyBits a (List.drop 12 FACTORS) 15031501797420854576 := by
      have step1 : ratioAtAbsTick a =
          applyBits a (List.drop 12 FACTORS) (applyBits a (List.take 12 FACTORS)
            (if a.testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_left (hlow 0 (by omega)), hlow_a]
    have hR_a1 : ratioAtAbsTick (a + 1) =
        applyBits (a + 1) (List.drop 12 FACTORS) 15030750278694412288 := by
      have step1 : ratioAtAbsTick (a + 1) =
          applyBits (a + 1) (List.drop 12 FACTORS) (applyBits (a + 1) (List.take 12 FACTORS)
            (if (a + 1).testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_right nb0, hlow_a1]
    have hle_factors : ∀ p ∈ List.drop 12 FACTORS, p.2 ≤ Q64 := by
      intro p hp
      exact factors_le' p (List.mem_of_mem_drop hp)
    have hp1_all : ∀ p ∈ List.drop 12 FACTORS, 12 < p.1 := by decide
    have hbits_high : ∀ p ∈ List.drop 12 FACTORS, a.testBit p.1 = (a + 1).testBit p.1 := by
      intro p hp
      exact (hinc3 p.1 (hp1_all p hp)).symm
    have hgap := applyBits_gap (List.drop 12 FACTORS) hle_factors a (a + 1) hbits_high
      15031501797420854576 15030750278694412288 (by omega)
    have hge := applyBits_ge' a (List.drop 12 FACTORS) hle_factors
      (15031501797420854576 - 15030750278694412288) (15031501797420854576 - 15030750278694412288) (Nat.le_refl _)
    have happly : applyAll (List.drop 12 FACTORS) (15031501797420854576 - 15030750278694412288) = 4673 := by decide
    have hlen : (List.drop 12 FACTORS).length = 6 := by decide
    rw [hR_a, hR_a1]
    omega
  · -- k = 13
    rw [h13] at hlow hbit hinc1 hinc2 hinc3
    have htake : List.take 13 FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000)] := rfl
    have nb0 : ¬ ((a + 1).testBit 0 = true) := by simp [hinc1 0 (by omega)]
    have hlow_a : applyBits a (List.take 13 FACTORS) BIT0_FACTOR = 12247947330324981103 := by
      rw [htake]
      simp only [applyBits, hlow 1 (by omega), hlow 2 (by omega), hlow 3 (by omega), hlow 4 (by omega), hlow 5 (by omega), hlow 6 (by omega), hlow 7 (by omega), hlow 8 (by omega), hlow 9 (by omega), hlow 10 (by omega), hlow 11 (by omega), hlow 12 (by omega), hbit, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hlow_a1 : applyBits (a + 1) (List.take 13 FACTORS) Q64 = 12247334978884435968 := by
      rw [htake]
      simp only [applyBits, hinc1 1 (by omega), hinc1 2 (by omega), hinc1 3 (by omega), hinc1 4 (by omega), hinc1 5 (by omega), hinc1 6 (by omega), hinc1 7 (by omega), hinc1 8 (by omega), hinc1 9 (by omega), hinc1 10 (by omega), hinc1 11 (by omega), hinc1 12 (by omega), hinc2, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hR_a : ratioAtAbsTick a =
        applyBits a (List.drop 13 FACTORS) 12247947330324981103 := by
      have step1 : ratioAtAbsTick a =
          applyBits a (List.drop 13 FACTORS) (applyBits a (List.take 13 FACTORS)
            (if a.testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_left (hlow 0 (by omega)), hlow_a]
    have hR_a1 : ratioAtAbsTick (a + 1) =
        applyBits (a + 1) (List.drop 13 FACTORS) 12247334978884435968 := by
      have step1 : ratioAtAbsTick (a + 1) =
          applyBits (a + 1) (List.drop 13 FACTORS) (applyBits (a + 1) (List.take 13 FACTORS)
            (if (a + 1).testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_right nb0, hlow_a1]
    have hle_factors : ∀ p ∈ List.drop 13 FACTORS, p.2 ≤ Q64 := by
      intro p hp
      exact factors_le' p (List.mem_of_mem_drop hp)
    have hp1_all : ∀ p ∈ List.drop 13 FACTORS, 13 < p.1 := by decide
    have hbits_high : ∀ p ∈ List.drop 13 FACTORS, a.testBit p.1 = (a + 1).testBit p.1 := by
      intro p hp
      exact (hinc3 p.1 (hp1_all p hp)).symm
    have hgap := applyBits_gap (List.drop 13 FACTORS) hle_factors a (a + 1) hbits_high
      12247947330324981103 12247334978884435968 (by omega)
    have hge := applyBits_ge' a (List.drop 13 FACTORS) hle_factors
      (12247947330324981103 - 12247334978884435968) (12247947330324981103 - 12247334978884435968) (Nat.le_refl _)
    have happly : applyAll (List.drop 13 FACTORS) (12247947330324981103 - 12247334978884435968) = 5735 := by decide
    have hlen : (List.drop 13 FACTORS).length = 5 := by decide
    rw [hR_a, hR_a1]
    omega
  · -- k = 14
    rw [h14] at hlow hbit hinc1 hinc2 hinc3
    have htake : List.take 14 FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00)] := rfl
    have nb0 : ¬ ((a + 1).testBit 0 = true) := by simp [hinc1 0 (by omega)]
    have hlow_a : applyBits a (List.take 14 FACTORS) BIT0_FACTOR = 8131771826986601598 := by
      rw [htake]
      simp only [applyBits, hlow 1 (by omega), hlow 2 (by omega), hlow 3 (by omega), hlow 4 (by omega), hlow 5 (by omega), hlow 6 (by omega), hlow 7 (by omega), hlow 8 (by omega), hlow 9 (by omega), hlow 10 (by omega), hlow 11 (by omega), hlow 12 (by omega), hlow 13 (by omega), hbit, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hlow_a1 : applyBits (a + 1) (List.take 14 FACTORS) Q64 = 8131365268886854656 := by
      rw [htake]
      simp only [applyBits, hinc1 1 (by omega), hinc1 2 (by omega), hinc1 3 (by omega), hinc1 4 (by omega), hinc1 5 (by omega), hinc1 6 (by omega), hinc1 7 (by omega), hinc1 8 (by omega), hinc1 9 (by omega), hinc1 10 (by omega), hinc1 11 (by omega), hinc1 12 (by omega), hinc1 13 (by omega), hinc2, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hR_a : ratioAtAbsTick a =
        applyBits a (List.drop 14 FACTORS) 8131771826986601598 := by
      have step1 : ratioAtAbsTick a =
          applyBits a (List.drop 14 FACTORS) (applyBits a (List.take 14 FACTORS)
            (if a.testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_left (hlow 0 (by omega)), hlow_a]
    have hR_a1 : ratioAtAbsTick (a + 1) =
        applyBits (a + 1) (List.drop 14 FACTORS) 8131365268886854656 := by
      have step1 : ratioAtAbsTick (a + 1) =
          applyBits (a + 1) (List.drop 14 FACTORS) (applyBits (a + 1) (List.take 14 FACTORS)
            (if (a + 1).testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_right nb0, hlow_a1]
    have hle_factors : ∀ p ∈ List.drop 14 FACTORS, p.2 ≤ Q64 := by
      intro p hp
      exact factors_le' p (List.mem_of_mem_drop hp)
    have hp1_all : ∀ p ∈ List.drop 14 FACTORS, 14 < p.1 := by decide
    have hbits_high : ∀ p ∈ List.drop 14 FACTORS, a.testBit p.1 = (a + 1).testBit p.1 := by
      intro p hp
      exact (hinc3 p.1 (hp1_all p hp)).symm
    have hgap := applyBits_gap (List.drop 14 FACTORS) hle_factors a (a + 1) hbits_high
      8131771826986601598 8131365268886854656 (by omega)
    have hge := applyBits_ge' a (List.drop 14 FACTORS) hle_factors
      (8131771826986601598 - 8131365268886854656) (8131771826986601598 - 8131365268886854656) (Nat.le_refl _)
    have happly : applyAll (List.drop 14 FACTORS) (8131771826986601598 - 8131365268886854656) = 8638 := by decide
    have hlen : (List.drop 14 FACTORS).length = 4 := by decide
    rw [hR_a, hR_a1]
    omega
  · -- k = 15
    rw [h15] at hlow hbit hinc1 hinc2 hinc3
    have htake : List.take 15 FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200)] := rfl
    have nb0 : ¬ ((a + 1).testBit 0 = true) := by simp [hinc1 0 (by omega)]
    have hlow_a : applyBits a (List.take 15 FACTORS) BIT0_FACTOR = 3584502866427774895 := by
      rw [htake]
      simp only [applyBits, hlow 1 (by omega), hlow 2 (by omega), hlow 3 (by omega), hlow 4 (by omega), hlow 5 (by omega), hlow 6 (by omega), hlow 7 (by omega), hlow 8 (by omega), hlow 9 (by omega), hlow 10 (by omega), hlow 11 (by omega), hlow 12 (by omega), hlow 13 (by omega), hlow 14 (by omega), hbit, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hlow_a1 : applyBits (a + 1) (List.take 15 FACTORS) Q64 = 3584323654725218816 := by
      rw [htake]
      simp only [applyBits, hinc1 1 (by omega), hinc1 2 (by omega), hinc1 3 (by omega), hinc1 4 (by omega), hinc1 5 (by omega), hinc1 6 (by omega), hinc1 7 (by omega), hinc1 8 (by omega), hinc1 9 (by omega), hinc1 10 (by omega), hinc1 11 (by omega), hinc1 12 (by omega), hinc1 13 (by omega), hinc1 14 (by omega), hinc2, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hR_a : ratioAtAbsTick a =
        applyBits a (List.drop 15 FACTORS) 3584502866427774895 := by
      have step1 : ratioAtAbsTick a =
          applyBits a (List.drop 15 FACTORS) (applyBits a (List.take 15 FACTORS)
            (if a.testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_left (hlow 0 (by omega)), hlow_a]
    have hR_a1 : ratioAtAbsTick (a + 1) =
        applyBits (a + 1) (List.drop 15 FACTORS) 3584323654725218816 := by
      have step1 : ratioAtAbsTick (a + 1) =
          applyBits (a + 1) (List.drop 15 FACTORS) (applyBits (a + 1) (List.take 15 FACTORS)
            (if (a + 1).testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_right nb0, hlow_a1]
    have hle_factors : ∀ p ∈ List.drop 15 FACTORS, p.2 ≤ Q64 := by
      intro p hp
      exact factors_le' p (List.mem_of_mem_drop hp)
    have hp1_all : ∀ p ∈ List.drop 15 FACTORS, 15 < p.1 := by decide
    have hbits_high : ∀ p ∈ List.drop 15 FACTORS, a.testBit p.1 = (a + 1).testBit p.1 := by
      intro p hp
      exact (hinc3 p.1 (hp1_all p hp)).symm
    have hgap := applyBits_gap (List.drop 15 FACTORS) hle_factors a (a + 1) hbits_high
      3584502866427774895 3584323654725218816 (by omega)
    have hge := applyBits_ge' a (List.drop 15 FACTORS) hle_factors
      (3584502866427774895 - 3584323654725218816) (3584502866427774895 - 3584323654725218816) (Nat.le_refl _)
    have happly : applyAll (List.drop 15 FACTORS) (3584502866427774895 - 3584323654725218816) = 19597 := by decide
    have hlen : (List.drop 15 FACTORS).length = 3 := by decide
    rw [hR_a, hR_a1]
    omega
  · -- k = 16
    rw [h16] at hlow hbit hinc1 hinc2 hinc3
    have htake : List.take 16 FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500)] := rfl
    have nb0 : ¬ ((a + 1).testBit 0 = true) := by simp [hinc1 0 (by omega)]
    have hlow_a : applyBits a (List.take 16 FACTORS) BIT0_FACTOR = 696492473860388424 := by
      rw [htake]
      simp only [applyBits, hlow 1 (by omega), hlow 2 (by omega), hlow 3 (by omega), hlow 4 (by omega), hlow 5 (by omega), hlow 6 (by omega), hlow 7 (by omega), hlow 8 (by omega), hlow 9 (by omega), hlow 10 (by omega), hlow 11 (by omega), hlow 12 (by omega), hlow 13 (by omega), hlow 14 (by omega), hlow 15 (by omega), hbit, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hlow_a1 : applyBits (a + 1) (List.take 16 FACTORS) Q64 = 696457651848324352 := by
      rw [htake]
      simp only [applyBits, hinc1 1 (by omega), hinc1 2 (by omega), hinc1 3 (by omega), hinc1 4 (by omega), hinc1 5 (by omega), hinc1 6 (by omega), hinc1 7 (by omega), hinc1 8 (by omega), hinc1 9 (by omega), hinc1 10 (by omega), hinc1 11 (by omega), hinc1 12 (by omega), hinc1 13 (by omega), hinc1 14 (by omega), hinc1 15 (by omega), hinc2, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hR_a : ratioAtAbsTick a =
        applyBits a (List.drop 16 FACTORS) 696492473860388424 := by
      have step1 : ratioAtAbsTick a =
          applyBits a (List.drop 16 FACTORS) (applyBits a (List.take 16 FACTORS)
            (if a.testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_left (hlow 0 (by omega)), hlow_a]
    have hR_a1 : ratioAtAbsTick (a + 1) =
        applyBits (a + 1) (List.drop 16 FACTORS) 696457651848324352 := by
      have step1 : ratioAtAbsTick (a + 1) =
          applyBits (a + 1) (List.drop 16 FACTORS) (applyBits (a + 1) (List.take 16 FACTORS)
            (if (a + 1).testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_right nb0, hlow_a1]
    have hle_factors : ∀ p ∈ List.drop 16 FACTORS, p.2 ≤ Q64 := by
      intro p hp
      exact factors_le' p (List.mem_of_mem_drop hp)
    have hp1_all : ∀ p ∈ List.drop 16 FACTORS, 16 < p.1 := by decide
    have hbits_high : ∀ p ∈ List.drop 16 FACTORS, a.testBit p.1 = (a + 1).testBit p.1 := by
      intro p hp
      exact (hinc3 p.1 (hp1_all p hp)).symm
    have hgap := applyBits_gap (List.drop 16 FACTORS) hle_factors a (a + 1) hbits_high
      696492473860388424 696457651848324352 (by omega)
    have hge := applyBits_ge' a (List.drop 16 FACTORS) hle_factors
      (696492473860388424 - 696457651848324352) (696492473860388424 - 696457651848324352) (Nat.le_refl _)
    have happly : applyAll (List.drop 16 FACTORS) (696492473860388424 - 696457651848324352) = 100856 := by decide
    have hlen : (List.drop 16 FACTORS).length = 2 := by decide
    rw [hR_a, hR_a1]
    omega
  · -- k = 17
    rw [h17] at hlow hbit hinc1 hinc2 hinc3
    have htake : List.take 17 FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c)] := rfl
    have nb0 : ¬ ((a + 1).testBit 0 = true) := by simp [hinc1 0 (by omega)]
    have hlow_a : applyBits a (List.take 17 FACTORS) BIT0_FACTOR = 26296104664138151 := by
      rw [htake]
      simp only [applyBits, hlow 1 (by omega), hlow 2 (by omega), hlow 3 (by omega), hlow 4 (by omega), hlow 5 (by omega), hlow 6 (by omega), hlow 7 (by omega), hlow 8 (by omega), hlow 9 (by omega), hlow 10 (by omega), hlow 11 (by omega), hlow 12 (by omega), hlow 13 (by omega), hlow 14 (by omega), hlow 15 (by omega), hlow 16 (by omega), hbit, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hlow_a1 : applyBits (a + 1) (List.take 17 FACTORS) Q64 = 26294789957507116 := by
      rw [htake]
      simp only [applyBits, hinc1 1 (by omega), hinc1 2 (by omega), hinc1 3 (by omega), hinc1 4 (by omega), hinc1 5 (by omega), hinc1 6 (by omega), hinc1 7 (by omega), hinc1 8 (by omega), hinc1 9 (by omega), hinc1 10 (by omega), hinc1 11 (by omega), hinc1 12 (by omega), hinc1 13 (by omega), hinc1 14 (by omega), hinc1 15 (by omega), hinc1 16 (by omega), hinc2, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hR_a : ratioAtAbsTick a =
        applyBits a (List.drop 17 FACTORS) 26296104664138151 := by
      have step1 : ratioAtAbsTick a =
          applyBits a (List.drop 17 FACTORS) (applyBits a (List.take 17 FACTORS)
            (if a.testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_left (hlow 0 (by omega)), hlow_a]
    have hR_a1 : ratioAtAbsTick (a + 1) =
        applyBits (a + 1) (List.drop 17 FACTORS) 26294789957507116 := by
      have step1 : ratioAtAbsTick (a + 1) =
          applyBits (a + 1) (List.drop 17 FACTORS) (applyBits (a + 1) (List.take 17 FACTORS)
            (if (a + 1).testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_right nb0, hlow_a1]
    have hle_factors : ∀ p ∈ List.drop 17 FACTORS, p.2 ≤ Q64 := by
      intro p hp
      exact factors_le' p (List.mem_of_mem_drop hp)
    have hp1_all : ∀ p ∈ List.drop 17 FACTORS, 17 < p.1 := by decide
    have hbits_high : ∀ p ∈ List.drop 17 FACTORS, a.testBit p.1 = (a + 1).testBit p.1 := by
      intro p hp
      exact (hinc3 p.1 (hp1_all p hp)).symm
    have hgap := applyBits_gap (List.drop 17 FACTORS) hle_factors a (a + 1) hbits_high
      26296104664138151 26294789957507116 (by omega)
    have hge := applyBits_ge' a (List.drop 17 FACTORS) hle_factors
      (26296104664138151 - 26294789957507116) (26296104664138151 - 26294789957507116) (Nat.le_refl _)
    have happly : applyAll (List.drop 17 FACTORS) (26296104664138151 - 26294789957507116) = 2671337 := by decide
    have hlen : (List.drop 17 FACTORS).length = 1 := by decide
    rw [hR_a, hR_a1]
    omega
  · -- k = 18
    rw [h18] at hlow hbit hinc1 hinc2 hinc3
    have htake : List.take 18 FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] := rfl
    have nb0 : ¬ ((a + 1).testBit 0 = true) := by simp [hinc1 0 (by omega)]
    have hlow_a : applyBits a (List.take 18 FACTORS) BIT0_FACTOR = 37483609361155 := by
      rw [htake]
      simp only [applyBits, hlow 1 (by omega), hlow 2 (by omega), hlow 3 (by omega), hlow 4 (by omega), hlow 5 (by omega), hlow 6 (by omega), hlow 7 (by omega), hlow 8 (by omega), hlow 9 (by omega), hlow 10 (by omega), hlow 11 (by omega), hlow 12 (by omega), hlow 13 (by omega), hlow 14 (by omega), hlow 15 (by omega), hlow 16 (by omega), hlow 17 (by omega), hbit, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hlow_a1 : applyBits (a + 1) (List.take 18 FACTORS) Q64 = 37481735321082 := by
      rw [htake]
      simp only [applyBits, hinc1 1 (by omega), hinc1 2 (by omega), hinc1 3 (by omega), hinc1 4 (by omega), hinc1 5 (by omega), hinc1 6 (by omega), hinc1 7 (by omega), hinc1 8 (by omega), hinc1 9 (by omega), hinc1 10 (by omega), hinc1 11 (by omega), hinc1 12 (by omega), hinc1 13 (by omega), hinc1 14 (by omega), hinc1 15 (by omega), hinc1 16 (by omega), hinc1 17 (by omega), hinc2, Bool.false_eq_true, ite_true, ite_false]
      decide
    have hR_a : ratioAtAbsTick a =
        applyBits a (List.drop 18 FACTORS) 37483609361155 := by
      have step1 : ratioAtAbsTick a =
          applyBits a (List.drop 18 FACTORS) (applyBits a (List.take 18 FACTORS)
            (if a.testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_left (hlow 0 (by omega)), hlow_a]
    have hR_a1 : ratioAtAbsTick (a + 1) =
        applyBits (a + 1) (List.drop 18 FACTORS) 37481735321082 := by
      have step1 : ratioAtAbsTick (a + 1) =
          applyBits (a + 1) (List.drop 18 FACTORS) (applyBits (a + 1) (List.take 18 FACTORS)
            (if (a + 1).testBit 0 then BIT0_FACTOR else Q64)) := by
        unfold ratioAtAbsTick
        rw [← applyBits_append, List.take_append_drop]
      rw [step1, ite_eq_right nb0, hlow_a1]
    have hle_factors : ∀ p ∈ List.drop 18 FACTORS, p.2 ≤ Q64 := by
      intro p hp
      exact factors_le' p (List.mem_of_mem_drop hp)
    have hp1_all : ∀ p ∈ List.drop 18 FACTORS, 18 < p.1 := by decide
    have hbits_high : ∀ p ∈ List.drop 18 FACTORS, a.testBit p.1 = (a + 1).testBit p.1 := by
      intro p hp
      exact (hinc3 p.1 (hp1_all p hp)).symm
    have hgap := applyBits_gap (List.drop 18 FACTORS) hle_factors a (a + 1) hbits_high
      37483609361155 37481735321082 (by omega)
    have hge := applyBits_ge' a (List.drop 18 FACTORS) hle_factors
      (37483609361155 - 37481735321082) (37483609361155 - 37481735321082) (Nat.le_refl _)
    have happly : applyAll (List.drop 18 FACTORS) (37483609361155 - 37481735321082) = 1874040073 := by decide
    have hlen : (List.drop 18 FACTORS).length = 0 := by decide
    rw [hR_a, hR_a1]
    omega

/-- Chaining consecutive steps: the ratio is strictly antitone on its range. -/
private theorem ratio_antitone_aux : ∀ (d a : Nat), a + d ≤ 443636 →
    d = 0 ∨ ratioAtAbsTick (a + d) < ratioAtAbsTick a := by
  intro d
  induction d with
  | zero => intro a _; exact Or.inl rfl
  | succ d ih =>
    intro a ha
    have hstep : ratioAtAbsTick (a + (d + 1)) < ratioAtAbsTick (a + d) := by
      have h1 : a + (d + 1) = (a + d) + 1 := by omega
      have h2 : a + d < 443636 := by omega
      have h3 := ratio_consecutive (a + d) h2
      rwa [h1]
    rcases ih a (by omega) with h0 | hlt
    · right
      have hd : a + d = a := by omega
      rw [hd] at hstep
      exact hstep
    · right
      exact Nat.lt_trans hstep hlt

private theorem ratio_antitone (a a' : Nat) (h : a < a') (h' : a' ≤ 443636) :
    ratioAtAbsTick a' < ratioAtAbsTick a := by
  have hd : a' = a + (a' - a) := by omega
  have hpos : a' - a ≠ 0 := by omega
  rcases ratio_antitone_aux (a' - a) a (by omega) with h0 | hlt
  · exact absurd h0 hpos
  · rwa [← hd] at hlt

private theorem ratio_le_B0 (a : Nat) (ha1 : 1 ≤ a) (ha2 : a ≤ 443636) :
    ratioAtAbsTick a ≤ BIT0_FACTOR := by
  have hR1 : ratioAtAbsTick 1 = BIT0_FACTOR := by rfl
  rcases Nat.eq_or_lt_of_le ha1 with h | h
  · rw [← h]
    omega
  · have hlt := ratio_antitone 1 a h ha2
    rw [hR1] at hlt
    exact Nat.le_of_lt hlt

end AmmMath.TickMath

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  have hwd_t := sqrt_price_at_tick_well_defined t
  have hwd_t' := sqrt_price_at_tick_well_defined t'
  obtain ⟨hpos_t, hle_t, -, hle_t0, -⟩ := hwd_t
  obtain ⟨hpos_t', hle_t', -, hle_t'0, hge_t'⟩ := hwd_t'
  unfold MIN_TICK at hlo
  unfold MAX_TICK at hhi
  have ht_nat : t.natAbs ≤ 443636 := by omega
  have ht'_nat : t'.natAbs ≤ 443636 := by omega
  have hsqrt_nonpos : ∀ s : Int, s ≤ 0 → sqrtPriceAtTick s = ratioAtAbsTick s.natAbs := by
    intro s hs
    unfold sqrtPriceAtTick
    rw [ite_eq_right (by omega : ¬ (0 < s))]
  have hsqrt_pos : ∀ s : Int, 0 < s →
      sqrtPriceAtTick s = U128_MAX / ratioAtAbsTick s.natAbs := by
    intro s hs
    unfold sqrtPriceAtTick
    rw [ite_eq_left hs]
  by_cases ht0 : t ≤ 0
  · by_cases ht'0 : t' ≤ 0
    · -- both non-positive: antitonicity on |t| directly
      have hnat : t'.natAbs < t.natAbs := by omega
      have h := ratio_antitone t'.natAbs t.natAbs hnat ht_nat
      rw [hsqrt_nonpos t ht0, hsqrt_nonpos t' ht'0]
      exact h
    · -- cross zero: price(t) ≤ Q64 < Q64+1 ≤ U128_MAX/B0 ≤ price(t')
      have ht'0' : 0 < t' := by omega
      have hle1 : ratioAtAbsTick t.natAbs ≤ Q64 := by
        have h1 := hle_t0 ht0
        rwa [hsqrt_nonpos t ht0] at h1
      have hR' : ratioAtAbsTick t'.natAbs ≤ BIT0_FACTOR := by
        apply ratio_le_B0
        · omega
        · exact ht'_nat
      have hdiv : U128_MAX / BIT0_FACTOR ≤ U128_MAX / ratioAtAbsTick t'.natAbs :=
        Nat.div_le_div_left hR' hpos_t'
      have hQ : Q64 + 1 ≤ U128_MAX / BIT0_FACTOR := by decide
      rw [hsqrt_nonpos t ht0, hsqrt_pos t' ht'0']
      omega
  · -- both positive: invert the antitone ratio through the division
    have ht0' : 0 < t := by omega
    have ht'0 : 0 < t' := by omega
    have hnat : t.natAbs < t'.natAbs := by omega
    have hR : ratioAtAbsTick t'.natAbs < ratioAtAbsTick t.natAbs :=
      ratio_antitone t.natAbs t'.natAbs hnat ht'_nat
    have hR' : ratioAtAbsTick t'.natAbs ≤ BIT0_FACTOR := by
      apply ratio_le_B0
      · omega
      · exact ht'_nat
    have hU : U128_MAX / Q64 = Q64 - 1 := by decide
    have hB : BIT0_FACTOR < Q64 - 1 := by decide
    have hdiv1 : U128_MAX / Q64 ≤ U128_MAX / ratioAtAbsTick t.natAbs :=
      Nat.div_le_div_left hle_t hpos_t
    have hyU : ratioAtAbsTick t'.natAbs < U128_MAX / ratioAtAbsTick t.natAbs := by omega
    have hmul : (U128_MAX / ratioAtAbsTick t.natAbs) * (ratioAtAbsTick t.natAbs - 1)
        = (U128_MAX / ratioAtAbsTick t.natAbs) * ratioAtAbsTick t.natAbs
          - U128_MAX / ratioAtAbsTick t.natAbs := by
      rw [Nat.mul_sub, Nat.mul_one]
    have hle1 : (U128_MAX / ratioAtAbsTick t.natAbs) * ratioAtAbsTick t'.natAbs
        ≤ (U128_MAX / ratioAtAbsTick t.natAbs) * (ratioAtAbsTick t.natAbs - 1) :=
      Nat.mul_le_mul (Nat.le_refl _) (by omega)
    have hle2 : (U128_MAX / ratioAtAbsTick t.natAbs) * ratioAtAbsTick t.natAbs
        ≤ U128_MAX := Nat.div_mul_le_self _ _
    have hDU : U128_MAX / ratioAtAbsTick t.natAbs ≤ U128_MAX := Nat.div_le_self _ _
    have hgoal : (U128_MAX / ratioAtAbsTick t.natAbs + 1) * ratioAtAbsTick t'.natAbs
        ≤ U128_MAX := by
      have e1 : (U128_MAX / ratioAtAbsTick t.natAbs + 1) * ratioAtAbsTick t'.natAbs
          = (U128_MAX / ratioAtAbsTick t.natAbs) * ratioAtAbsTick t'.natAbs
            + ratioAtAbsTick t'.natAbs := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    have hfin : U128_MAX / ratioAtAbsTick t.natAbs + 1
        ≤ U128_MAX / ratioAtAbsTick t'.natAbs :=
      (Nat.le_div_iff_mul_le hpos_t').mpr hgoal
    rw [hsqrt_pos t ht0', hsqrt_pos t' ht'0]
    omega
