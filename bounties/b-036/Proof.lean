import AmmMath.TickMath
open AmmMath.TickMath

private def DATA : List (Nat × Nat × Nat) :=
  [(18444899583751176192, 1000060, 1000000),
   (18443055278223355904, 1000161, 1000000),
   (18439367220385607680, 1000362, 1000000),
   (18431993317065453568, 1000763, 1000000),
   (18417254355718170624, 1001564, 1000000),
   (18387811781193609216, 1003168, 1000000),
   (18329067761203558400, 1006384, 1000000),
   (18212142134806163456, 1012846, 1000000),
   (17980523815641700352, 1025894, 1000000),
   (17526086738831433728, 1052495, 1000000),
   (16651378430235570176, 1107784, 1000000),
   (15030750278694412288, 1227227, 1000000),
   (12247334978884435968, 1506136, 1000000),
   (8131365268886854656, 2268519, 1000000),
   (3584323654725218816, 5146343, 1000000),
   (696457651848324352, 26485687, 1000000),
   (26294789957507116, 701513852, 1000000),
   (37481735321082, 492137283201, 1000000)]

private def prodD : List (Nat × Nat × Nat) → Nat → Nat
  | [], _ => 1
  | (c, _, _) :: rest, b =>
      (if b.testBit 0 then c else Q64) * prodD rest (b / 2)

private theorem prodD_cons (c n d : Nat) (rest : List (Nat × Nat × Nat)) (b : Nat) :
    prodD ((c, n, d) :: rest) b =
      (if b.testBit 0 then c else Q64) * prodD rest (b / 2) := rfl

private theorem prodD_even (c n d : Nat) (rest : List (Nat × Nat × Nat)) (q : Nat) :
    prodD ((c, n, d) :: rest) (2 * q) = Q64 * prodD rest q := by
  rw [prodD_cons]
  have ht : (2 * q).testBit 0 = false := by rw [Nat.testBit_zero]; simp
  have hd : (2 * q) / 2 = q := Nat.mul_div_right q (by decide : 0 < 2)
  rw [ht, hd]
  simp

private theorem prodD_odd (c n d : Nat) (rest : List (Nat × Nat × Nat)) (q : Nat) :
    prodD ((c, n, d) :: rest) (2 * q + 1) = c * prodD rest q := by
  rw [prodD_cons]
  have ht : (2 * q + 1).testBit 0 = true := by rw [Nat.testBit_zero]; simp
  have hd : (2 * q + 1) / 2 = q := by omega
  rw [ht, hd]
  simp

private theorem prodD_odd_succ (c n d : Nat) (rest : List (Nat × Nat × Nat)) (q : Nat) :
    prodD ((c, n, d) :: rest) (2 * q + 1 + 1) = Q64 * prodD rest (q + 1) := by
  have he : 2 * q + 1 + 1 = 2 * (q + 1) := by omega
  rw [he]
  exact prodD_even c n d rest (q + 1)

private def Good : List (Nat × Nat × Nat) → Prop
  | [] => True
  | (c, n, d) :: rest =>
      0 < c ∧ 0 < n ∧ 0 < d ∧
      Q64 * d ≥ c * n ∧
      (match rest with
       | [] => True
       | (_c', n', d') :: _ => c * n' * d ≥ Q64 * d' * n) ∧
      Good rest

private theorem good_DATA : Good DATA := by
  simp [Good, DATA]
  decide

private theorem prodD_pos : ∀ (D : List (Nat × Nat × Nat)), Good D → ∀ b, 0 < prodD D b := by
  intro D
  induction D with
  | nil => intro _ b; simp [prodD]
  | cons t rest ih =>
      rcases t with ⟨c, n, d⟩
      intro hg b
      have hc : 0 < c := hg.1
      have hrest : Good rest := hg.2.2.2.2.2
      rw [prodD_cons]
      split
      · exact Nat.mul_pos hc (ih hrest (b / 2))
      · exact Nat.mul_pos (by decide : 0 < Q64) (ih hrest (b / 2))

private theorem prodD_adj_aux :
    ∀ (c n d : Nat) (rest : List (Nat × Nat × Nat)),
      Good ((c, n, d) :: rest) →
      ∀ b : Nat, b + 1 < 2 ^ (((c, n, d) :: rest).length) →
        prodD ((c, n, d) :: rest) b * d ≥
          prodD ((c, n, d) :: rest) (b + 1) * n := by
  intro c n d rest
  induction rest generalizing c n d with
  | nil =>
      intro hg b hb
      have hb0 : b = 0 := by simp at hb; omega
      subst hb0
      have hE : Q64 * d ≥ c * n := hg.2.2.2.1
      change prodD ((c, n, d) :: []) (2 * 0) * d ≥
        prodD ((c, n, d) :: []) (2 * 0 + 1) * n
      rw [prodD_even, prodD_odd]
      simpa [prodD, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hE
  | cons u rest' ih =>
      rcases u with ⟨c', n', d'⟩
      intro hg b hb
      have hE : Q64 * d ≥ c * n := hg.2.2.2.1
      have hO : c * n' * d ≥ Q64 * d' * n := hg.2.2.2.2.1
      have hgrest : Good ((c', n', d') :: rest') := hg.2.2.2.2.2
      have hn'pos : 0 < n' := hgrest.2.1
      by_cases hpar : b % 2 = 0
      · have hdec : 2 * (b / 2) + b % 2 = b := Nat.div_add_mod b 2
        obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q := ⟨b / 2, by omega⟩
        change prodD ((c, n, d) :: (c', n', d') :: rest') (2 * q) * d ≥
          prodD ((c, n, d) :: (c', n', d') :: rest') (2 * q + 1) * n
        rw [prodD_even, prodD_odd]
        have hm : Q64 * d * prodD ((c', n', d') :: rest') q ≥
            c * n * prodD ((c', n', d') :: rest') q :=
          Nat.mul_le_mul_right _ hE
        simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hm
      · have hodd : b % 2 = 1 := by omega
        have hdec : 2 * (b / 2) + b % 2 = b := Nat.div_add_mod b 2
        obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q + 1 := ⟨b / 2, by omega⟩
        have hdom : q + 1 < 2 ^ (((c', n', d') :: rest').length) := by
          have hp : 2 ^ (((c, n, d) :: ((c', n', d') :: rest')).length)
              = 2 * 2 ^ (((c', n', d') :: rest').length) := by
            simp only [List.length_cons]
            rw [show rest'.length + 1 + 1 = (rest'.length + 1) + 1 by omega,
              Nat.pow_succ, Nat.mul_comm]
          rw [hp] at hb
          omega
        have hIH := ih c' n' d' hgrest q hdom
        change prodD ((c, n, d) :: (c', n', d') :: rest') (2 * q + 1) * d ≥
          prodD ((c, n, d) :: (c', n', d') :: rest') (2 * q + 1 + 1) * n
        rw [prodD_odd, prodD_odd_succ]
        -- goal: (c * Pq) * d ≥ (Q64 * Pq1) * n
        have hO' : c * d * n' ≥ Q64 * n * d' := by
          calc c * d * n' = c * n' * d := by simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
            _ ≥ Q64 * d' * n := hO
            _ = Q64 * n * d' := by simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
        have hdA : d' * prodD ((c', n', d') :: rest') q ≥
            n' * prodD ((c', n', d') :: rest') (q + 1) := by
          simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hIH
        have h1 : c * d * n' * prodD ((c', n', d') :: rest') q ≥
            Q64 * n * d' * prodD ((c', n', d') :: rest') q :=
          Nat.mul_le_mul_right _ hO'
        have h2 : Q64 * n * d' * prodD ((c', n', d') :: rest') q ≥
            Q64 * n * n' * prodD ((c', n', d') :: rest') (q + 1) := by
          have := Nat.mul_le_mul_left (Q64 * n) hdA
          simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using this
        have h3 : c * d * n' * prodD ((c', n', d') :: rest') q ≥
            Q64 * n * n' * prodD ((c', n', d') :: rest') (q + 1) :=
          Nat.le_trans h2 h1
        have h4 : c * d * prodD ((c', n', d') :: rest') q ≥
            Q64 * n * prodD ((c', n', d') :: rest') (q + 1) :=
          Nat.le_of_mul_le_mul_right
            (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h3) hn'pos
        simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h4

private theorem prodD_adj (b : Nat) (hb : b + 1 < 2 ^ DATA.length) :
    prodD DATA (b + 1) * 1000060 ≤ prodD DATA b * 1000000 := by
  have h := prodD_adj_aux 18444899583751176192 1000060 1000000
    [(18443055278223355904, 1000161, 1000000),
     (18439367220385607680, 1000362, 1000000),
     (18431993317065453568, 1000763, 1000000),
     (18417254355718170624, 1001564, 1000000),
     (18387811781193609216, 1003168, 1000000),
     (18329067761203558400, 1006384, 1000000),
     (18212142134806163456, 1012846, 1000000),
     (17980523815641700352, 1025894, 1000000),
     (17526086738831433728, 1052495, 1000000),
     (16651378430235570176, 1107784, 1000000),
     (15030750278694412288, 1227227, 1000000),
     (12247334978884435968, 1506136, 1000000),
     (8131365268886854656, 2268519, 1000000),
     (3584323654725218816, 5146343, 1000000),
     (696457651848324352, 26485687, 1000000),
     (26294789957507116, 701513852, 1000000),
     (37481735321082, 492137283201, 1000000)]
    good_DATA b hb
  exact h

private def CS : List Nat :=
  [18444899583751176192, 18443055278223355904, 18439367220385607680,
   18431993317065453568, 18417254355718170624, 18387811781193609216,
   18329067761203558400, 18212142134806163456, 17980523815641700352,
   17526086738831433728, 16651378430235570176, 15030750278694412288,
   12247334978884435968, 8131365268886854656, 3584323654725218816,
   696457651848324352, 26294789957507116, 37481735321082]

private def Pprod (a : Nat) : List (Nat × Nat) → Nat
  | [] => 1
  | (i, c) :: rest => (if a.testBit i then c else Q64) * Pprod a rest

private def Poff (a k : Nat) : List Nat → Nat
  | [] => 1
  | c :: rest => (if a.testBit k then c else Q64) * Poff a (k + 1) rest

private theorem testBit_div_pow_two (a k : Nat) :
    (a / 2 ^ k).testBit 0 = a.testBit k := by
  rw [Nat.testBit_zero, Nat.testBit_eq_decide_div_mod_eq]

private theorem prodD_eq_Poff (D : List (Nat × Nat × Nat)) (a k : Nat) :
    prodD D (a / 2 ^ k) = Poff a k (D.map (fun t => t.1)) := by
  induction D generalizing k with
  | nil => simp [prodD, Poff]
  | cons t rest ih =>
      rcases t with ⟨c, n, d⟩
      rw [prodD_cons]
      simp only [List.map_cons, Poff]
      rw [testBit_div_pow_two a k]
      have hdiv : a / 2 ^ k / 2 = a / 2 ^ (k + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
      rw [hdiv, ih (k + 1)]

private theorem DATA_map_CS : DATA.map (fun t => t.1) = CS := rfl

private theorem Pprod_FACTORS_eq (a : Nat) :
    Pprod a FACTORS = Poff a 1 CS := by
  simp [Pprod, Poff, FACTORS, CS]

private def NA (a : Nat) : Nat :=
  (if a.testBit 0 then BIT0_FACTOR else Q64) * prodD DATA (a / 2)

private theorem NA_eq (a : Nat) :
    NA a = (if a.testBit 0 then BIT0_FACTOR else Q64) * Pprod a FACTORS := by
  unfold NA
  rw [prodD_eq_Poff DATA a 1, DATA_map_CS, ← Pprod_FACTORS_eq a]

private def Pall : Nat := CS.prod

private theorem prodD_ge_Pall_aux : ∀ (D : List (Nat × Nat × Nat)) (b : Nat),
    (∀ t ∈ D, t.1 ≤ Q64) →
    (D.map (fun t => t.1)).prod ≤ prodD D b := by
  intro D
  induction D with
  | nil => intro b _; simp [prodD]
  | cons t rest ih =>
      intro b hle
      rcases t with ⟨c, n, d⟩
      rw [prodD_cons]
      simp only [List.map_cons, List.prod_cons]
      have hc : c ≤ (if b.testBit 0 then c else Q64) := by
        split
        · exact Nat.le_refl _
        · exact hle (c, n, d) (List.mem_cons_self ..)
      have hrest : ∀ u ∈ rest, u.1 ≤ Q64 :=
        fun u hu => hle u (List.mem_cons_of_mem _ hu)
      exact Nat.mul_le_mul hc (ih (b / 2) hrest)

private theorem CS_le_Q64 : ∀ t ∈ CS, t ≤ Q64 := by
  simp [CS]
  decide

private theorem Pall_le_prodD (b : Nat) : Pall ≤ prodD DATA b := by
  have h : (DATA.map (fun t => t.1)).prod = Pall := rfl
  rw [← h]
  apply prodD_ge_Pall_aux
  intro t ht
  have ht' : t.1 ∈ DATA.map (fun t => t.1) := List.mem_map.mpr ⟨t, ht, rfl⟩
  exact CS_le_Q64 t.1 (by simpa [DATA_map_CS] using ht')

private theorem Pprod_le_pow (a : Nat) (l : List (Nat × Nat))
    (hl : ∀ p ∈ l, p.2 ≤ Q64) : Pprod a l ≤ Q64 ^ l.length := by
  induction l with
  | nil => simp [Pprod]
  | cons p rest ih =>
      rcases p with ⟨i, c⟩
      simp only [Pprod, List.length_cons]
      have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
      have hrest : ∀ q ∈ rest, q.2 ≤ Q64 :=
        fun q hq => hl q (List.mem_cons_of_mem _ hq)
      have hfac : (if a.testBit i then c else Q64) ≤ Q64 := by
        split
        · exact hc
        · exact Nat.le_refl _
      have h1 := Nat.mul_le_mul hfac (ih hrest)
      rw [Nat.pow_succ]
      simpa [Nat.mul_comm] using h1

private theorem applyBits_upper (a : Nat) (l : List (Nat × Nat)) (r : Nat)
    (hl : ∀ p ∈ l, p.2 ≤ Q64) :
    applyBits a l r * Q64 ^ l.length ≤ r * Pprod a l := by
  induction l generalizing r with
  | nil => simp [applyBits, Pprod]
  | cons p rest ih =>
      rcases p with ⟨i, c⟩
      have hrest : ∀ q ∈ rest, q.2 ≤ Q64 :=
        fun q hq => hl q (List.mem_cons_of_mem _ hq)
      simp only [applyBits, Pprod, List.length_cons]
      have hle1 : (if a.testBit i then mulShift r c else r) * Q64 ≤
          r * (if a.testBit i then c else Q64) := by
        split
        · unfold mulShift
          exact Nat.div_mul_le_self (r * c) Q64
        · exact Nat.le_refl _
      have hIH := ih (if a.testBit i then mulShift r c else r) hrest
      rw [Nat.pow_succ]
      calc
        applyBits a rest (if a.testBit i then mulShift r c else r) *
            (Q64 ^ rest.length * Q64)
            = applyBits a rest (if a.testBit i then mulShift r c else r) *
                Q64 ^ rest.length * Q64 := by
                simp [Nat.mul_assoc]
        _ ≤ (if a.testBit i then mulShift r c else r) * Pprod a rest * Q64 :=
              Nat.mul_le_mul_right Q64 hIH
        _ = (if a.testBit i then mulShift r c else r) * Q64 * Pprod a rest := by
              simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
        _ ≤ r * (if a.testBit i then c else Q64) * Pprod a rest :=
              Nat.mul_le_mul_right _ hle1
        _ = r * ((if a.testBit i then c else Q64) * Pprod a rest) := by
              simp [Nat.mul_assoc]

private theorem applyBits_lower (a : Nat) (l : List (Nat × Nat)) (r : Nat)
    (hl : ∀ p ∈ l, p.2 ≤ Q64) :
    r * Pprod a l ≤ (applyBits a l r + l.length) * Q64 ^ l.length := by
  induction l generalizing r with
  | nil => simp [applyBits, Pprod]
  | cons p rest ih =>
      rcases p with ⟨i, c⟩
      have hrest : ∀ q ∈ rest, q.2 ≤ Q64 :=
        fun q hq => hl q (List.mem_cons_of_mem _ hq)
      simp only [applyBits, Pprod, List.length_cons]
      have hQ : 0 < Q64 := by decide
      have hsum : r * (if a.testBit i then c else Q64) ≤
          ((if a.testBit i then mulShift r c else r) + 1) * Q64 := by
        split
        · have hlt : r * c / Q64 < r * c / Q64 + 1 := Nat.lt_succ_self _
          have := (Nat.div_lt_iff_lt_mul hQ).1 hlt
          exact Nat.le_of_lt this
        · exact Nat.mul_le_mul_right Q64 (Nat.le_succ r)
      have hPle : Pprod a rest ≤ Q64 ^ rest.length := Pprod_le_pow a rest hrest
      have hIH := ih (if a.testBit i then mulShift r c else r) hrest
      have hm1 : r * (if a.testBit i then c else Q64) * Pprod a rest ≤
          ((if a.testBit i then mulShift r c else r) + 1) * Q64 * Pprod a rest :=
        Nat.mul_le_mul_right _ hsum
      have hm2 : ((if a.testBit i then mulShift r c else r) + 1) * Q64 *
            Pprod a rest =
          (if a.testBit i then mulShift r c else r) * Pprod a rest * Q64 +
            Q64 * Pprod a rest := by
        simp [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have hm3 : (if a.testBit i then mulShift r c else r) * Pprod a rest * Q64 ≤
          (applyBits a rest (if a.testBit i then mulShift r c else r) + rest.length) *
            Q64 ^ rest.length * Q64 :=
        Nat.mul_le_mul_right Q64 hIH
      have hm4 : Q64 * Pprod a rest ≤ Q64 * Q64 ^ rest.length :=
        Nat.mul_le_mul_left Q64 hPle
      have hcomb : r * (if a.testBit i then c else Q64) * Pprod a rest ≤
          (applyBits a rest (if a.testBit i then mulShift r c else r) + rest.length) *
              Q64 ^ rest.length * Q64 +
            Q64 * Q64 ^ rest.length := by
        calc r * (if a.testBit i then c else Q64) * Pprod a rest
            ≤ ((if a.testBit i then mulShift r c else r) + 1) * Q64 * Pprod a rest := hm1
          _ = (if a.testBit i then mulShift r c else r) * Pprod a rest * Q64 +
                Q64 * Pprod a rest := hm2
          _ ≤ (applyBits a rest (if a.testBit i then mulShift r c else r) + rest.length) *
                Q64 ^ rest.length * Q64 +
              Q64 * Q64 ^ rest.length := Nat.add_le_add hm3 hm4
      rw [Nat.pow_succ]
      calc
        r * ((if a.testBit i then c else Q64) * Pprod a rest)
            = r * (if a.testBit i then c else Q64) * Pprod a rest := by
                simp [Nat.mul_assoc]
        _ ≤ (applyBits a rest (if a.testBit i then mulShift r c else r) + rest.length) *
              Q64 ^ rest.length * Q64 +
              Q64 * Q64 ^ rest.length := hcomb
        _ = (applyBits a rest (if a.testBit i then mulShift r c else r) +
              (rest.length + 1)) * (Q64 ^ rest.length * Q64) := by
              simp [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm,
                Nat.mul_left_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem FACTORS_le_Q64 : ∀ p ∈ FACTORS, p.2 ≤ Q64 := by
  simp [FACTORS]
  decide

private theorem FACTORS_len : FACTORS.length = 18 := rfl

private theorem ratio_le_NA (a : Nat) :
    ratioAtAbsTick a * Q64 ^ 18 ≤ NA a := by
  unfold ratioAtAbsTick
  have h := applyBits_upper a FACTORS
    (if a.testBit 0 then BIT0_FACTOR else Q64) FACTORS_le_Q64
  rw [FACTORS_len] at h
  rw [NA_eq a]
  exact h

private theorem NA_le_ratio (a : Nat) :
    NA a ≤ (ratioAtAbsTick a + 18) * Q64 ^ 18 := by
  unfold ratioAtAbsTick
  have h := applyBits_lower a FACTORS
    (if a.testBit 0 then BIT0_FACTOR else Q64) FACTORS_le_Q64
  rw [FACTORS_len] at h
  rw [← NA_eq a] at h
  exact h

private def K : Nat := 184481274183979704320

private theorem K_eq : BIT0_FACTOR * 1000060 = Q64 * 1000000 + K := by decide

private theorem margin_even : 19 * Q64 ^ 18 ≤ (Q64 - BIT0_FACTOR) * Pall := by
  unfold Pall CS
  decide

private theorem margin_odd : 19 * Q64 ^ 18 * 1000060 ≤ Pall * K := by
  unfold Pall CS K
  decide

private theorem NA_even (b : Nat) : NA (2 * b) = Q64 * prodD DATA b := by
  unfold NA
  have ht : (2 * b).testBit 0 = false := by rw [Nat.testBit_zero]; simp
  have hd : (2 * b) / 2 = b := Nat.mul_div_right b (by decide : 0 < 2)
  rw [ht, hd]
  simp

private theorem NA_odd (b : Nat) : NA (2 * b + 1) = BIT0_FACTOR * prodD DATA b := by
  unfold NA
  have ht : (2 * b + 1).testBit 0 = true := by rw [Nat.testBit_zero]; simp
  have hd : (2 * b + 1) / 2 = b := by omega
  rw [ht, hd]
  simp

private theorem NA_adj_margin (a : Nat) (ha : a + 1 < 2 ^ 19) :
    NA (a + 1) + 19 * Q64 ^ 18 ≤ NA a := by
  by_cases hpar : a % 2 = 0
  · have hdec : 2 * (a / 2) + a % 2 = a := Nat.div_add_mod a 2
    obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b := ⟨a / 2, by omega⟩
    rw [NA_even b, NA_odd b]
    have hP : Pall ≤ prodD DATA b := Pall_le_prodD b
    have hm : 19 * Q64 ^ 18 ≤ (Q64 - BIT0_FACTOR) * prodD DATA b :=
      Nat.le_trans margin_even (Nat.mul_le_mul_left _ hP)
    have hbit : BIT0_FACTOR ≤ Q64 := by decide
    have hid : BIT0_FACTOR + (Q64 - BIT0_FACTOR) = Q64 := by omega
    calc BIT0_FACTOR * prodD DATA b + 19 * Q64 ^ 18
        ≤ BIT0_FACTOR * prodD DATA b + (Q64 - BIT0_FACTOR) * prodD DATA b :=
            Nat.add_le_add_left hm _
      _ = (BIT0_FACTOR + (Q64 - BIT0_FACTOR)) * prodD DATA b := by
            rw [Nat.add_mul]
      _ = Q64 * prodD DATA b := by rw [hid]
  · have hodd : a % 2 = 1 := by omega
    have hdec : 2 * (a / 2) + a % 2 = a := Nat.div_add_mod a 2
    obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b + 1 := ⟨a / 2, by omega⟩
    have heq : 2 * b + 1 + 1 = 2 * (b + 1) := by omega
    rw [NA_odd b, heq, NA_even (b + 1)]
    have hlen : DATA.length = 18 := rfl
    have hb : b + 1 < 2 ^ DATA.length := by
      rw [hlen]
      have hp : 2 ^ 19 = 2 * 2 ^ 18 := by decide
      omega
    have hadj := prodD_adj b hb
    -- hadj : prodD DATA (b+1) * 1000060 ≤ prodD DATA b * 1000000
    have hQadj : Q64 * prodD DATA (b + 1) * 1000060 ≤
        Q64 * prodD DATA b * 1000000 := by
      have := Nat.mul_le_mul_left Q64 hadj
      simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using this
    have hPK : Pall * K ≤ prodD DATA b * K :=
      Nat.mul_le_mul_right K (Pall_le_prodD b)
    have hKineq : 19 * Q64 ^ 18 * 1000060 ≤ prodD DATA b * K :=
      Nat.le_trans margin_odd hPK
    have hsum : Q64 * prodD DATA (b + 1) * 1000060 + 19 * Q64 ^ 18 * 1000060 ≤
        Q64 * prodD DATA b * 1000000 + prodD DATA b * K :=
      Nat.add_le_add hQadj hKineq
    have hrhs : Q64 * prodD DATA b * 1000000 + prodD DATA b * K =
        BIT0_FACTOR * prodD DATA b * 1000060 := by
      calc Q64 * prodD DATA b * 1000000 + prodD DATA b * K
          = prodD DATA b * (Q64 * 1000000 + K) := by
              simp [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ = prodD DATA b * (BIT0_FACTOR * 1000060) := by rw [← K_eq]
        _ = BIT0_FACTOR * prodD DATA b * 1000060 := by
              simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have hlhs : Q64 * prodD DATA (b + 1) * 1000060 + 19 * Q64 ^ 18 * 1000060 =
        (Q64 * prodD DATA (b + 1) + 19 * Q64 ^ 18) * 1000060 := by
      rw [Nat.add_mul]
    rw [hlhs, hrhs] at hsum
    have hnpos : 0 < 1000060 := by decide
    have := Nat.le_of_mul_le_mul_right hsum hnpos
    exact this

private theorem ratio_adj (a : Nat) (ha : a + 1 < 2 ^ 19) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  have hN := NA_adj_margin a ha
  have hup := ratio_le_NA (a + 1)
  have hlo := NA_le_ratio a
  have hQpos : 0 < Q64 ^ 18 := Nat.pow_pos (by decide : 0 < Q64)
  have h1 : ratioAtAbsTick (a + 1) * Q64 ^ 18 + 19 * Q64 ^ 18 ≤
      (ratioAtAbsTick a + 18) * Q64 ^ 18 := by
    have h2 : ratioAtAbsTick (a + 1) * Q64 ^ 18 + 19 * Q64 ^ 18 ≤
        NA (a + 1) + 19 * Q64 ^ 18 :=
      Nat.add_le_add_right hup _
    exact Nat.le_trans h2 (Nat.le_trans hN hlo)
  rw [← Nat.add_mul] at h1
  have h3 := Nat.le_of_mul_le_mul_right h1 hQpos
  omega

private theorem ratio_strictAnti : ∀ (a b : Nat), a < b → b ≤ 443636 →
    ratioAtAbsTick b < ratioAtAbsTick a := by
  intro a b hab hb
  induction b generalizing a with
  | zero => omega
  | succ n ih =>
      have hpow : 443636 < 2 ^ 19 := by decide
      by_cases heq : a = n
      · rw [heq]
        exact ratio_adj n (by omega)
      · have han : a < n := by omega
        have hnle : n ≤ 443636 := by omega
        have h1 := ih a han hnle
        have h2 := ratio_adj n (by omega)
        exact Nat.lt_trans h2 h1

private theorem ratio_zero : ratioAtAbsTick 0 = Q64 := by decide

private theorem positive_price_gt_Q64 (t : Int) (ht0 : 0 < t) (ht : t ≤ MAX_TICK) :
    Q64 < sqrtPriceAtTick t := by
  have htle : t ≤ 443636 := by simpa [MAX_TICK] using ht
  have hb : t.natAbs ≤ 443636 := by omega
  have h1 : 1 ≤ t.natAbs := by omega
  have hrpos : 0 < ratioAtAbsTick t.natAbs :=
    (sqrt_price_at_tick_well_defined t).1
  have hrle : ratioAtAbsTick t.natAbs ≤ Q64 - 1 := by
    have hlt : ratioAtAbsTick t.natAbs < ratioAtAbsTick 0 :=
      ratio_strictAnti 0 t.natAbs (by omega) hb
    rw [ratio_zero] at hlt
    omega
  unfold sqrtPriceAtTick
  rw [if_pos ht0]
  have hmul : (Q64 + 1) * ratioAtAbsTick t.natAbs ≤ U128_MAX := by
    have h := Nat.mul_le_mul_left (Q64 + 1) hrle
    have hval : (Q64 + 1) * (Q64 - 1) = U128_MAX := by decide
    rw [hval] at h
    exact h
  have hdiv : Q64 + 1 ≤ U128_MAX / ratioAtAbsTick t.natAbs :=
    (Nat.le_div_iff_mul_le hrpos).2 hmul
  omega

private theorem u128_div_strict (x y : Nat) (hx : 0 < x) (hxy : x < y)
    (hy : y ≤ Q64) : U128_MAX / y < U128_MAX / x := by
  have hypos : 0 < y := Nat.lt_trans hx hxy
  have hy1pos : 0 < y - 1 := by omega
  have hxle : x ≤ y - 1 := by omega
  have hQpos : 0 < Q64 := by decide
  have hquot : Q64 - 1 ≤ U128_MAX / y := by
    have h : U128_MAX / Q64 ≤ U128_MAX / y :=
      Nat.div_le_div_left (a := U128_MAX) hy hypos
    have hval : U128_MAX / Q64 = Q64 - 1 := by decide
    rw [hval] at h
    exact h
  have hq : y - 1 ≤ U128_MAX / y := by omega
  have hmul : (U128_MAX / y + 1) * (y - 1) ≤ U128_MAX := by
    rw [Nat.add_mul, Nat.one_mul]
    have h2 : U128_MAX / y * (y - 1) + (y - 1) ≤
        U128_MAX / y * (y - 1) + U128_MAX / y :=
      Nat.add_le_add_left hq _
    have h3 : U128_MAX / y * (y - 1) + U128_MAX / y =
        U128_MAX / y * y := by
      calc U128_MAX / y * (y - 1) + U128_MAX / y
          = U128_MAX / y * (y - 1) + U128_MAX / y * 1 := by rw [Nat.mul_one]
        _ = U128_MAX / y * ((y - 1) + 1) := by rw [← Nat.mul_add]
        _ = U128_MAX / y * y := by
            have hy_eq : (y - 1) + 1 = y := by omega
            rw [hy_eq]
    have h4 : U128_MAX / y * y ≤ U128_MAX := by
      simpa [Nat.mul_comm] using Nat.div_mul_le_self U128_MAX y
    calc U128_MAX / y * (y - 1) + (y - 1)
        ≤ U128_MAX / y * (y - 1) + U128_MAX / y := h2
      _ = U128_MAX / y * y := h3
      _ ≤ U128_MAX := h4
  have hstep : U128_MAX / y + 1 ≤ U128_MAX / (y - 1) :=
    (Nat.le_div_iff_mul_le hy1pos).2 hmul
  have hmono : U128_MAX / (y - 1) ≤ U128_MAX / x :=
    Nat.div_le_div_left hxle hx
  omega

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  have hlo' : (-443636 : Int) ≤ t := by simpa [MIN_TICK] using hlo
  have hhi' : t' ≤ 443636 := by simpa [MAX_TICK] using hhi
  have hthi : t ≤ 443636 := by omega
  have htlo' : -443636 ≤ t' := by omega
  have hbt : t.natAbs ≤ 443636 := by omega
  have hbt' : t'.natAbs ≤ 443636 := by omega
  by_cases ht'le : t' ≤ 0
  · have htle : t ≤ 0 := by omega
    have hltabs : t'.natAbs < t.natAbs := by omega
    have h := ratio_strictAnti t'.natAbs t.natAbs hltabs hbt
    unfold sqrtPriceAtTick
    rw [if_neg (show ¬ 0 < t by omega), if_neg (show ¬ 0 < t' by omega)]
    exact h
  · have ht'pos : 0 < t' := by omega
    by_cases htpos : 0 < t
    · have hltabs : t.natAbs < t'.natAbs := by omega
      have hrat : ratioAtAbsTick t'.natAbs < ratioAtAbsTick t.natAbs :=
        ratio_strictAnti t.natAbs t'.natAbs hltabs hbt'
      have hx : 0 < ratioAtAbsTick t'.natAbs :=
        (sqrt_price_at_tick_well_defined t').1
      have hy : ratioAtAbsTick t.natAbs ≤ Q64 :=
        (sqrt_price_at_tick_well_defined t).2.1
      have h := u128_div_strict (ratioAtAbsTick t'.natAbs)
        (ratioAtAbsTick t.natAbs) hx hrat hy
      unfold sqrtPriceAtTick
      rw [if_pos htpos, if_pos ht'pos]
      exact h
    · have htle : t ≤ 0 := by omega
      have hleft : ratioAtAbsTick t.natAbs ≤ Q64 :=
        (sqrt_price_at_tick_well_defined t).2.1
      have hright : Q64 < U128_MAX / ratioAtAbsTick t'.natAbs := by
        have h := positive_price_gt_Q64 t' ht'pos hhi
        unfold sqrtPriceAtTick at h
        rw [if_pos ht'pos] at h
        exact h
      unfold sqrtPriceAtTick
      rw [if_neg htpos, if_pos ht'pos]
      exact Nat.lt_of_le_of_lt hleft hright
