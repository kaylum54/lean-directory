import OrcaWhirlpoolMath

open Aeneas Aeneas.Std Result ControlFlow
open orca_whirlpool_math

namespace PreProofB032

/-! ## Section 1: Dyadic interval bounds for y = 10001 / 10000 -/

private def y : Rat := 10001 / 10000

private lemma y_pos : (0 : Rat) < y := by norm_num [y]
private lemma y_gt_one : (1 : Rat) < y := by norm_num [y]

private lemma two_zpow_pos (e : Int) : (0 : Rat) < (2 : Rat) ^ e :=
  zpow_pos (by norm_num) e

private lemma interval_sq {x : Rat} {lo hi lo' hi' : Nat} {e : Int} {s : Nat}
    (hx_lo : (lo : Rat) * (2 : Rat) ^ e ≤ x)
    (hx_hi : x ≤ (hi : Rat) * (2 : Rat) ^ e)
    (hlo : lo' * 2 ^ s ≤ lo * lo)
    (hhi : hi * hi ≤ hi' * 2 ^ s) :
    (lo' : Rat) * (2 : Rat) ^ (2 * e + (s : Int)) ≤ x ^ 2 ∧
    x ^ 2 ≤ (hi' : Rat) * (2 : Rat) ^ (2 * e + (s : Int)) := by
  have h2pos : (0 : Rat) < (2 : Rat) ^ e := two_zpow_pos e
  have hlo_nn : (0 : Rat) ≤ (lo : Rat) * (2 : Rat) ^ e := by positivity
  have hx_nn : (0 : Rat) ≤ x := le_trans hlo_nn hx_lo
  have hpow : (2 : Rat) ^ (2 * e + (s : Int)) = ((2 : Rat) ^ s) * ((2 : Rat) ^ e) ^ 2 := by
    rw [zpow_add₀ (by norm_num), zpow_natCast, two_mul, zpow_add₀ (by norm_num), sq]
    ring
  have hlo_q : (lo' : Rat) * (2 : Rat) ^ s ≤ (lo : Rat) * (lo : Rat) := by exact_mod_cast hlo
  have hhi_q : (hi : Rat) * (hi : Rat) ≤ (hi' : Rat) * (2 : Rat) ^ s := by exact_mod_cast hhi
  constructor
  · calc (lo' : Rat) * (2 : Rat) ^ (2 * e + (s : Int))
        = ((lo' : Rat) * (2 : Rat) ^ s) * ((2 : Rat) ^ e) ^ 2 := by rw [hpow]; ring
      _ ≤ ((lo : Rat) * (lo : Rat)) * ((2 : Rat) ^ e) ^ 2 := by gcongr
      _ = ((lo : Rat) * (2 : Rat) ^ e) ^ 2 := by ring
      _ ≤ x ^ 2 := by nlinarith
  · calc x ^ 2
        ≤ ((hi : Rat) * (2 : Rat) ^ e) ^ 2 := by nlinarith
      _ = ((hi : Rat) * (hi : Rat)) * ((2 : Rat) ^ e) ^ 2 := by ring
      _ ≤ ((hi' : Rat) * (2 : Rat) ^ s) * ((2 : Rat) ^ e) ^ 2 := by gcongr
      _ = (hi' : Rat) * (2 : Rat) ^ (2 * e + (s : Int)) := by rw [hpow]; ring

private lemma interval_mul {x z : Rat} {lo1 hi1 lo2 hi2 lo' hi' : Nat} {e1 e2 : Int} {s : Nat}
    (hx_lo : (lo1 : Rat) * (2 : Rat) ^ e1 ≤ x)
    (hx_hi : x ≤ (hi1 : Rat) * (2 : Rat) ^ e1)
    (hz_lo : (lo2 : Rat) * (2 : Rat) ^ e2 ≤ z)
    (hz_hi : z ≤ (hi2 : Rat) * (2 : Rat) ^ e2)
    (hlo : lo' * 2 ^ s ≤ lo1 * lo2)
    (hhi : hi1 * hi2 ≤ hi' * 2 ^ s) :
    (lo' : Rat) * (2 : Rat) ^ (e1 + e2 + (s : Int)) ≤ x * z ∧
    x * z ≤ (hi' : Rat) * (2 : Rat) ^ (e1 + e2 + (s : Int)) := by
  have h2e1 : (0 : Rat) < (2 : Rat) ^ e1 := two_zpow_pos e1
  have h2e2 : (0 : Rat) < (2 : Rat) ^ e2 := two_zpow_pos e2
  have hx_nn : (0 : Rat) ≤ x := le_trans (by positivity) hx_lo
  have hz_nn : (0 : Rat) ≤ z := le_trans (by positivity) hz_lo
  have hpow : (2 : Rat) ^ (e1 + e2 + (s : Int)) = ((2 : Rat) ^ s) * (2 : Rat) ^ e1 * (2 : Rat) ^ e2 := by
    rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast]
    ring
  have hlo_q : (lo' : Rat) * (2 : Rat) ^ s ≤ (lo1 : Rat) * (lo2 : Rat) := by exact_mod_cast hlo
  have hhi_q : (hi1 : Rat) * (hi2 : Rat) ≤ (hi' : Rat) * (2 : Rat) ^ s := by exact_mod_cast hhi
  constructor
  · calc (lo' : Rat) * (2 : Rat) ^ (e1 + e2 + (s : Int))
        = ((lo' : Rat) * (2 : Rat) ^ s) * ((2 : Rat) ^ e1 * (2 : Rat) ^ e2) := by rw [hpow]; ring
      _ ≤ ((lo1 : Rat) * (lo2 : Rat)) * ((2 : Rat) ^ e1 * (2 : Rat) ^ e2) := by gcongr
      _ = ((lo1 : Rat) * (2 : Rat) ^ e1) * ((lo2 : Rat) * (2 : Rat) ^ e2) := by ring
      _ ≤ x * z := mul_le_mul hx_lo hz_lo (by positivity) hx_nn
  · calc x * z
        ≤ ((hi1 : Rat) * (2 : Rat) ^ e1) * ((hi2 : Rat) * (2 : Rat) ^ e2) :=
          mul_le_mul hx_hi hz_hi hz_nn (by positivity)
      _ = ((hi1 : Rat) * (hi2 : Rat)) * ((2 : Rat) ^ e1 * (2 : Rat) ^ e2) := by ring
      _ ≤ ((hi' : Rat) * (2 : Rat) ^ s) * ((2 : Rat) ^ e1 * (2 : Rat) ^ e2) := by gcongr
      _ = (hi' : Rat) * (2 : Rat) ^ (e1 + e2 + (s : Int)) := by rw [hpow]; ring

private lemma y_pow_0 :
    (664680459292247182245548720493186305 : Rat) * (2 : Rat) ^ (-119 : Int) ≤ y ^ (1 : Nat) ∧
    y ^ (1 : Nat) ≤ (664680459292247182245548720493186306 : Rat) * (2 : Rat) ^ (-119 : Int) := by
  rw [pow_one, y]
  norm_num

private lemma y_pow_1 :
    (664746927338176406963773275365235623 : Rat) * (2 : Rat) ^ (-119 : Int) ≤ y ^ (2 : Nat) ∧
    y ^ (2 : Nat) ≤ (664746927338176406963773275365235626 : Rat) * (2 : Rat) ^ (-119 : Int) := by
  have h := interval_sq y_pow_0.1 y_pow_0.2 (lo' := 664746927338176406963773275365235623) (hi' := 664746927338176406963773275365235626) (s := 119) (by decide) (by decide)
  have hp : y ^ (2 : Nat) = (y ^ (1 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_2 :
    (664879883371113315626930099658041422 : Rat) * (2 : Rat) ^ (-119 : Int) ≤ y ^ (4 : Nat) ∧
    y ^ (4 : Nat) ≤ (664879883371113315626930099658041429 : Rat) * (2 : Rat) ^ (-119 : Int) := by
  have h := interval_sq y_pow_1.1 y_pow_1.2 (lo' := 664879883371113315626930099658041422) (hi' := 664879883371113315626930099658041429) (s := 119) (by decide) (by decide)
  have hp : y ^ (4 : Nat) = (y ^ (2 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_3 :
    (665145875219914349241452599687549898 : Rat) * (2 : Rat) ^ (-119 : Int) ≤ y ^ (8 : Nat) ∧
    y ^ (8 : Nat) ≤ (665145875219914349241452599687549913 : Rat) * (2 : Rat) ^ (-119 : Int) := by
  have h := interval_sq y_pow_2.1 y_pow_2.2 (lo' := 665145875219914349241452599687549898) (hi' := 665145875219914349241452599687549913) (s := 119) (by decide) (by decide)
  have hp : y ^ (8 : Nat) = (y ^ (4 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_4 :
    (665678178198188167702805607071775425 : Rat) * (2 : Rat) ^ (-119 : Int) ≤ y ^ (16 : Nat) ∧
    y ^ (16 : Nat) ≤ (665678178198188167702805607071775456 : Rat) * (2 : Rat) ^ (-119 : Int) := by
  have h := interval_sq y_pow_3.1 y_pow_3.2 (lo' := 665678178198188167702805607071775425) (hi' := 665678178198188167702805607071775456) (s := 119) (by decide) (by decide)
  have hp : y ^ (16 : Nat) = (y ^ (8 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_5 :
    (666744062470020068898503119739298302 : Rat) * (2 : Rat) ^ (-119 : Int) ≤ y ^ (32 : Nat) ∧
    y ^ (32 : Nat) ≤ (666744062470020068898503119739298365 : Rat) * (2 : Rat) ^ (-119 : Int) := by
  have h := interval_sq y_pow_4.1 y_pow_4.2 (lo' := 666744062470020068898503119739298302) (hi' := 666744062470020068898503119739298365) (s := 119) (by decide) (by decide)
  have hp : y ^ (32 : Nat) = (y ^ (16 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_6 :
    (668880953829923489185407661886878106 : Rat) * (2 : Rat) ^ (-119 : Int) ≤ y ^ (64 : Nat) ∧
    y ^ (64 : Nat) ≤ (668880953829923489185407661886878233 : Rat) * (2 : Rat) ^ (-119 : Int) := by
  have h := interval_sq y_pow_5.1 y_pow_5.2 (lo' := 668880953829923489185407661886878106) (hi' := 668880953829923489185407661886878233) (s := 119) (by decide) (by decide)
  have hp : y ^ (64 : Nat) = (y ^ (32 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_7 :
    (673175304485270410734831498573022173 : Rat) * (2 : Rat) ^ (-119 : Int) ≤ y ^ (128 : Nat) ∧
    y ^ (128 : Nat) ≤ (673175304485270410734831498573022429 : Rat) * (2 : Rat) ^ (-119 : Int) := by
  have h := interval_sq y_pow_6.1 y_pow_6.2 (lo' := 673175304485270410734831498573022173) (hi' := 673175304485270410734831498573022429) (s := 119) (by decide) (by decide)
  have hp : y ^ (128 : Nat) = (y ^ (64 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_8 :
    (681846894597251246642547115781621532 : Rat) * (2 : Rat) ^ (-119 : Int) ≤ y ^ (256 : Nat) ∧
    y ^ (256 : Nat) ≤ (681846894597251246642547115781622052 : Rat) * (2 : Rat) ^ (-119 : Int) := by
  have h := interval_sq y_pow_7.1 y_pow_7.2 (lo' := 681846894597251246642547115781621532) (hi' := 681846894597251246642547115781622052) (s := 119) (by decide) (by decide)
  have hp : y ^ (256 : Nat) = (y ^ (128 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_9 :
    (699526626201369276857962882925676722 : Rat) * (2 : Rat) ^ (-119 : Int) ≤ y ^ (512 : Nat) ∧
    y ^ (512 : Nat) ≤ (699526626201369276857962882925677790 : Rat) * (2 : Rat) ^ (-119 : Int) := by
  have h := interval_sq y_pow_8.1 y_pow_8.2 (lo' := 699526626201369276857962882925676722) (hi' := 699526626201369276857962882925677790) (s := 119) (by decide) (by decide)
  have hp : y ^ (512 : Nat) = (y ^ (256 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_10 :
    (736273238776789292233455454761092919 : Rat) * (2 : Rat) ^ (-119 : Int) ≤ y ^ (1024 : Nat) ∧
    y ^ (1024 : Nat) ≤ (736273238776789292233455454761095168 : Rat) * (2 : Rat) ^ (-119 : Int) := by
  have h := interval_sq y_pow_9.1 y_pow_9.2 (lo' := 736273238776789292233455454761092919) (hi' := 736273238776789292233455454761095168) (s := 119) (by decide) (by decide)
  have hp : y ^ (1024 : Nat) = (y ^ (512 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_11 :
    (815658839353215991414614724381350476 : Rat) * (2 : Rat) ^ (-119 : Int) ≤ y ^ (2048 : Nat) ∧
    y ^ (2048 : Nat) ≤ (815658839353215991414614724381355460 : Rat) * (2 : Rat) ^ (-119 : Int) := by
  have h := interval_sq y_pow_10.1 y_pow_10.2 (lo' := 815658839353215991414614724381350476) (hi' := 815658839353215991414614724381355460) (s := 119) (by decide) (by decide)
  have hp : y ^ (2048 : Nat) = (y ^ (1024 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_12 :
    (1001031191525834176132439436560706503 : Rat) * (2 : Rat) ^ (-119 : Int) ≤ y ^ (4096 : Nat) ∧
    y ^ (4096 : Nat) ≤ (1001031191525834176132439436560718738 : Rat) * (2 : Rat) ^ (-119 : Int) := by
  have h := interval_sq y_pow_11.1 y_pow_11.2 (lo' := 1001031191525834176132439436560706503) (hi' := 1001031191525834176132439436560718738) (s := 119) (by decide) (by decide)
  have hp : y ^ (4096 : Nat) = (y ^ (2048 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_13 :
    (753868749067316895663295671732151644 : Rat) * (2 : Rat) ^ (-118 : Int) ≤ y ^ (8192 : Nat) ∧
    y ^ (8192 : Nat) ≤ (753868749067316895663295671732170074 : Rat) * (2 : Rat) ^ (-118 : Int) := by
  have h := interval_sq y_pow_12.1 y_pow_12.2 (lo' := 753868749067316895663295671732151644) (hi' := 753868749067316895663295671732170074) (s := 120) (by decide) (by decide)
  have hp : y ^ (8192 : Nat) = (y ^ (4096 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_14 :
    (855110022693626000405378420554382435 : Rat) * (2 : Rat) ^ (-117 : Int) ≤ y ^ (16384 : Nat) ∧
    y ^ (16384 : Nat) ≤ (855110022693626000405378420554424246 : Rat) * (2 : Rat) ^ (-117 : Int) := by
  have h := interval_sq y_pow_13.1 y_pow_13.2 (lo' := 855110022693626000405378420554382435) (hi' := 855110022693626000405378420554424246) (s := 119) (by decide) (by decide)
  have hp : y ^ (16384 : Nat) = (y ^ (8192 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_15 :
    (1100207268022982768033351814357674314 : Rat) * (2 : Rat) ^ (-115 : Int) ≤ y ^ (32768 : Nat) ∧
    y ^ (32768 : Nat) ≤ (1100207268022982768033351814357781905 : Rat) * (2 : Rat) ^ (-115 : Int) := by
  have h := interval_sq y_pow_14.1 y_pow_14.2 (lo' := 1100207268022982768033351814357674314) (hi' := 1100207268022982768033351814357781905) (s := 119) (by decide) (by decide)
  have hp : y ^ (32768 : Nat) = (y ^ (16384 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_16 :
    (910645906081608681872749371122149554 : Rat) * (2 : Rat) ^ (-110 : Int) ≤ y ^ (65536 : Nat) ∧
    y ^ (65536 : Nat) ≤ (910645906081608681872749371122327662 : Rat) * (2 : Rat) ^ (-110 : Int) := by
  have h := interval_sq y_pow_15.1 y_pow_15.2 (lo' := 910645906081608681872749371122149554) (hi' := 910645906081608681872749371122327662) (s := 120) (by decide) (by decide)
  have hp : y ^ (65536 : Nat) = (y ^ (32768 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_17 :
    (1247755793427300477831457759999602640 : Rat) * (2 : Rat) ^ (-101 : Int) ≤ y ^ (131072 : Nat) ∧
    y ^ (131072 : Nat) ≤ (1247755793427300477831457760000090724 : Rat) * (2 : Rat) ^ (-101 : Int) := by
  have h := interval_sq y_pow_16.1 y_pow_16.2 (lo' := 1247755793427300477831457759999602640) (hi' := 1247755793427300477831457760000090724) (s := 119) (by decide) (by decide)
  have hp : y ^ (131072 : Nat) = (y ^ (65536 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_18 :
    (1171277256398770048621875337032069068 : Rat) * (2 : Rat) ^ (-82 : Int) ≤ y ^ (262144 : Nat) ∧
    y ^ (262144 : Nat) ≤ (1171277256398770048621875337032985405 : Rat) * (2 : Rat) ^ (-82 : Int) := by
  have h := interval_sq y_pow_17.1 y_pow_17.2 (lo' := 1171277256398770048621875337032069068) (hi' := 1171277256398770048621875337032985405) (s := 120) (by decide) (by decide)
  have hp : y ^ (262144 : Nat) = (y ^ (131072 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_19 :
    (1032095634238369969886341780262291489 : Rat) * (2 : Rat) ^ (-44 : Int) ≤ y ^ (524288 : Nat) ∧
    y ^ (524288 : Nat) ≤ (1032095634238369969886341780263906389 : Rat) * (2 : Rat) ^ (-44 : Int) := by
  have h := interval_sq y_pow_18.1 y_pow_18.2 (lo' := 1032095634238369969886341780262291489) (hi' := 1032095634238369969886341780263906389) (s := 120) (by decide) (by decide)
  have hp : y ^ (524288 : Nat) = (y ^ (262144 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_20 :
    (801383511024295368051797171612132277 : Rat) * (2 : Rat) ^ (32 : Int) ≤ y ^ (1048576 : Nat) ∧
    y ^ (1048576 : Nat) ≤ (801383511024295368051797171614640096 : Rat) * (2 : Rat) ^ (32 : Int) := by
  have h := interval_sq y_pow_19.1 y_pow_19.2 (lo' := 801383511024295368051797171612132277) (hi' := 801383511024295368051797171614640096) (s := 120) (by decide) (by decide)
  have hp : y ^ (1048576 : Nat) = (y ^ (524288 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_21 :
    (966298533852945832831238544161725334 : Rat) * (2 : Rat) ^ (183 : Int) ≤ y ^ (2097152 : Nat) ∧
    y ^ (2097152 : Nat) ≤ (966298533852945832831238544167773130 : Rat) * (2 : Rat) ^ (183 : Int) := by
  have h := interval_sq y_pow_20.1 y_pow_20.2 (lo' := 966298533852945832831238544161725334) (hi' := 966298533852945832831238544167773130) (s := 119) (by decide) (by decide)
  have hp : y ^ (2097152 : Nat) = (y ^ (1048576 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_22 :
    (702462526735286459535825079831515185 : Rat) * (2 : Rat) ^ (486 : Int) ≤ y ^ (4194304 : Nat) ∧
    y ^ (4194304 : Nat) ≤ (702462526735286459535825079840308224 : Rat) * (2 : Rat) ^ (486 : Int) := by
  have h := interval_sq y_pow_21.1 y_pow_21.2 (lo' := 702462526735286459535825079831515185) (hi' := 702462526735286459535825079840308224) (s := 120) (by decide) (by decide)
  have hp : y ^ (4194304 : Nat) = (y ^ (2097152 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_23 :
    (742466458774720870430406287381442659 : Rat) * (2 : Rat) ^ (1091 : Int) ≤ y ^ (8388608 : Nat) ∧
    y ^ (8388608 : Nat) ≤ (742466458774720870430406287400030233 : Rat) * (2 : Rat) ^ (1091 : Int) := by
  have h := interval_sq y_pow_22.1 y_pow_22.2 (lo' := 742466458774720870430406287381442659) (hi' := 742466458774720870430406287400030233) (s := 119) (by decide) (by decide)
  have hp : y ^ (8388608 : Nat) = (y ^ (4194304 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_24 :
    (829438507394594199452810116094299257 : Rat) * (2 : Rat) ^ (2301 : Int) ≤ y ^ (16777216 : Nat) ∧
    y ^ (16777216 : Nat) ≤ (829438507394594199452810116135829079 : Rat) * (2 : Rat) ^ (2301 : Int) := by
  have h := interval_sq y_pow_23.1 y_pow_23.2 (lo' := 829438507394594199452810116094299257) (hi' := 829438507394594199452810116135829079) (s := 119) (by decide) (by decide)
  have hp : y ^ (16777216 : Nat) = (y ^ (8388608 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_25 :
    (1035139554283497562164808349015609109 : Rat) * (2 : Rat) ^ (4721 : Int) ≤ y ^ (33554432 : Nat) ∧
    y ^ (33554432 : Nat) ≤ (1035139554283497562164808349119267575 : Rat) * (2 : Rat) ^ (4721 : Int) := by
  have h := interval_sq y_pow_24.1 y_pow_24.2 (lo' := 1035139554283497562164808349015609109) (hi' := 1035139554283497562164808349119267575) (s := 119) (by decide) (by decide)
  have hp : y ^ (33554432 : Nat) = (y ^ (16777216 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_26 :
    (806117460842000702640411479809753451 : Rat) * (2 : Rat) ^ (9562 : Int) ≤ y ^ (67108864 : Nat) ∧
    y ^ (67108864 : Nat) ≤ (806117460842000702640411479971202020 : Rat) * (2 : Rat) ^ (9562 : Int) := by
  have h := interval_sq y_pow_25.1 y_pow_25.2 (lo' := 806117460842000702640411479809753451) (hi' := 806117460842000702640411479971202020) (s := 120) (by decide) (by decide)
  have hp : y ^ (67108864 : Nat) = (y ^ (33554432 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_pow_27 :
    (977748531832011806219448618886984225 : Rat) * (2 : Rat) ^ (19243 : Int) ≤ y ^ (134217728 : Nat) ∧
    y ^ (134217728 : Nat) ≤ (977748531832011806219448619278629635 : Rat) * (2 : Rat) ^ (19243 : Int) := by
  have h := interval_sq y_pow_26.1 y_pow_26.2 (lo' := 977748531832011806219448618886984225) (hi' := 977748531832011806219448619278629635) (s := 119) (by decide) (by decide)
  have hp : y ^ (134217728 : Nat) = (y ^ (67108864 : Nat)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  simpa using h

private lemma y_bridge_step0 :
    (668880953829923489185407661886878106 : Rat) * (2 : Rat) ^ (-119 : Int) ≤ y ^ (64 : Nat) ∧
    y ^ (64 : Nat) ≤ (668880953829923489185407661886878233 : Rat) * (2 : Rat) ^ (-119 : Int) := y_pow_6

private lemma y_bridge_step1 :
    (677497225738113770560197621765553215 : Rat) * (2 : Rat) ^ (-119 : Int) ≤ y ^ (192 : Nat) ∧
    y ^ (192 : Nat) ≤ (677497225738113770560197621765553602 : Rat) * (2 : Rat) ^ (-119 : Int) := by
  have h := interval_mul y_bridge_step0.1 y_bridge_step0.2 y_pow_7.1 y_pow_7.2 (lo' := 677497225738113770560197621765553215) (hi' := 677497225738113770560197621765553602) (s := 119) (by decide) (by decide)
  have hp : y ^ (192 : Nat) = y ^ (64 : Nat) * y ^ (128 : Nat) := by rw [← pow_add]
  rw [hp]
  simpa using h

private lemma y_bridge_step2 :
    (831469999974318401265987146585554979 : Rat) * (2 : Rat) ^ (-119 : Int) ≤ y ^ (2240 : Nat) ∧
    y ^ (2240 : Nat) ≤ (831469999974318401265987146585560536 : Rat) * (2 : Rat) ^ (-119 : Int) := by
  have h := interval_mul y_bridge_step1.1 y_bridge_step1.2 y_pow_11.1 y_pow_11.2 (lo' := 831469999974318401265987146585554979) (hi' := 831469999974318401265987146585560536) (s := 119) (by decide) (by decide)
  have hp : y ^ (2240 : Nat) = y ^ (192 : Nat) * y ^ (2048 : Nat) := by rw [← pow_add]
  rw [hp]
  simpa using h

private lemma y_bridge_step3 :
    (943132781968681722075721876847602458 : Rat) * (2 : Rat) ^ (-118 : Int) ≤ y ^ (10432 : Nat) ∧
    y ^ (10432 : Nat) ≤ (943132781968681722075721876847631819 : Rat) * (2 : Rat) ^ (-118 : Int) := by
  have h := interval_mul y_bridge_step2.1 y_bridge_step2.2 y_pow_13.1 y_pow_13.2 (lo' := 943132781968681722075721876847602458) (hi' := 943132781968681722075721876847631819) (s := 119) (by decide) (by decide)
  have hp : y ^ (10432 : Nat) = y ^ (2240 : Nat) * y ^ (8192 : Nat) := by rw [← pow_add]
  rw [hp]
  simpa using h

private lemma y_bridge_step4 :
    (1213459688104312255208428811861305805 : Rat) * (2 : Rat) ^ (-116 : Int) ≤ y ^ (26816 : Nat) ∧
    y ^ (26816 : Nat) ≤ (1213459688104312255208428811861402915 : Rat) * (2 : Rat) ^ (-116 : Int) := by
  have h := interval_mul y_bridge_step3.1 y_bridge_step3.2 y_pow_14.1 y_pow_14.2 (lo' := 1213459688104312255208428811861305805) (hi' := 1213459688104312255208428811861402915) (s := 119) (by decide) (by decide)
  have hp : y ^ (26816 : Nat) = y ^ (10432 : Nat) * y ^ (16384 : Nat) := by rw [← pow_add]
  rw [hp]
  simpa using h

private lemma y_bridge_step5 :
    (1004385381995289768938888859251374347 : Rat) * (2 : Rat) ^ (-111 : Int) ≤ y ^ (59584 : Nat) ∧
    y ^ (59584 : Nat) ≤ (1004385381995289768938888859251552946 : Rat) * (2 : Rat) ^ (-111 : Int) := by
  have h := interval_mul y_bridge_step4.1 y_bridge_step4.2 y_pow_15.1 y_pow_15.2 (lo' := 1004385381995289768938888859251374347) (hi' := 1004385381995289768938888859251552946) (s := 120) (by decide) (by decide)
  have hp : y ^ (59584 : Nat) = y ^ (26816 : Nat) * y ^ (32768 : Nat) := by rw [← pow_add]
  rw [hp]
  simpa using h

private lemma y_bridge_step6 :
    (688098233818889798994383008071773292 : Rat) * (2 : Rat) ^ (-101 : Int) ≤ y ^ (125120 : Nat) ∧
    y ^ (125120 : Nat) ≤ (688098233818889798994383008072030231 : Rat) * (2 : Rat) ^ (-101 : Int) := by
  have h := interval_mul y_bridge_step5.1 y_bridge_step5.2 y_pow_16.1 y_pow_16.2 (lo' := 688098233818889798994383008071773292) (hi' := 688098233818889798994383008072030231) (s := 120) (by decide) (by decide)
  have hp : y ^ (125120 : Nat) = y ^ (59584 : Nat) * y ^ (65536 : Nat) := by rw [← pow_add]
  rw [hp]
  simpa using h

private lemma y_bridge_step7 :
    (1068564889249481225594689319209560628 : Rat) * (2 : Rat) ^ (-26 : Int) ≤ y ^ (649408 : Nat) ∧
    y ^ (649408 : Nat) ≤ (1068564889249481225594689319211631599 : Rat) * (2 : Rat) ^ (-26 : Int) := by
  have h := interval_mul y_bridge_step6.1 y_bridge_step6.2 y_pow_19.1 y_pow_19.2 (lo' := 1068564889249481225594689319209560628) (hi' := 1068564889249481225594689319211631599) (s := 119) (by decide) (by decide)
  have hp : y ^ (649408 : Nat) = y ^ (125120 : Nat) * y ^ (524288 : Nat) := by rw [← pow_add]
  rw [hp]
  simpa using h

private lemma y_bridge_step8 :
    (1193735900549661530138389560871693256 : Rat) * (2 : Rat) ^ (1184 : Int) ≤ y ^ (9038016 : Nat) ∧
    y ^ (9038016 : Nat) ≤ (1193735900549661530138389560903891880 : Rat) * (2 : Rat) ^ (1184 : Int) := by
  have h := interval_mul y_bridge_step7.1 y_bridge_step7.2 y_pow_23.1 y_pow_23.2 (lo' := 1193735900549661530138389560871693256) (hi' := 1193735900549661530138389560903891880) (s := 119) (by decide) (by decide)
  have hp : y ^ (9038016 : Nat) = y ^ (649408 : Nat) * y ^ (8388608 : Nat) := by rw [← pow_add]
  rw [hp]
  simpa using h

private lemma y_bridge_step9 :
    (744891415705231144467409644269413915 : Rat) * (2 : Rat) ^ (3605 : Int) ≤ y ^ (25815232 : Nat) ∧
    y ^ (25815232 : Nat) ≤ (744891415705231144467409644326802429 : Rat) * (2 : Rat) ^ (3605 : Int) := by
  have h := interval_mul y_bridge_step8.1 y_bridge_step8.2 y_pow_24.1 y_pow_24.2 (lo' := 744891415705231144467409644269413915) (hi' := 744891415705231144467409644326802429) (s := 120) (by decide) (by decide)
  have hp : y ^ (25815232 : Nat) = y ^ (9038016 : Nat) * y ^ (16777216 : Nat) := by rw [← pow_add]
  rw [hp]
  simpa using h

private lemma y_bridge_step10 :
    (903486803671665924738620436958850262 : Rat) * (2 : Rat) ^ (13286 : Int) ≤ y ^ (92924096 : Nat) ∧
    y ^ (92924096 : Nat) ≤ (903486803671665924738620437209407033 : Rat) * (2 : Rat) ^ (13286 : Int) := by
  have h := interval_mul y_bridge_step9.1 y_bridge_step9.2 y_pow_26.1 y_pow_26.2 (lo' := 903486803671665924738620436958850262) (hi' := 903486803671665924738620437209407033) (s := 119) (by decide) (by decide)
  have hp : y ^ (92924096 : Nat) = y ^ (25815232 : Nat) * y ^ (67108864 : Nat) := by rw [← pow_add]
  rw [hp]
  simpa using h

private lemma y_bridge_step11 :
    (1329166852670638149559665105722795782 : Rat) * (2 : Rat) ^ (32648 : Int) ≤ y ^ (227141824 : Nat) ∧
    y ^ (227141824 : Nat) ≤ (1329166852670638149559665106623811977 : Rat) * (2 : Rat) ^ (32648 : Int) := by
  have h := interval_mul y_bridge_step10.1 y_bridge_step10.2 y_pow_27.1 y_pow_27.2 (lo' := 1329166852670638149559665105722795782) (hi' := 1329166852670638149559665106623811977) (s := 119) (by decide) (by decide)
  have hp : y ^ (227141824 : Nat) = y ^ (92924096 : Nat) * y ^ (134217728 : Nat) := by rw [← pow_add]
  rw [hp]
  simpa using h

private lemma y_bridge :
    y ^ (227141824 : Int) < (2 : Rat) ^ (32768 : Int) ∧
    (2 : Rat) ^ (32768 : Int) < y ^ (227141825 : Int) := by
  have hb := y_bridge_step11
  have h2e : (0 : Rat) < (2 : Rat) ^ (32648 : Int) := two_zpow_pos 32648
  have h2pow : (2 : Rat) ^ (32768 : Int) = ((2 : Rat) ^ (120 : Nat)) * (2 : Rat) ^ (32648 : Int) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    rfl
  constructor
  · change y ^ (227141824 : Nat) < (2 : Rat) ^ (32768 : Int)
    calc y ^ (227141824 : Nat)
        ≤ (1329166852670638149559665106623811977 : Rat) * (2 : Rat) ^ (32648 : Int) := hb.2
      _ < ((2 : Rat) ^ (120 : Nat)) * (2 : Rat) ^ (32648 : Int) := by
          apply mul_lt_mul_of_pos_right _ h2e
          exact_mod_cast (by decide : 1329166852670638149559665106623811977 < 2 ^ 120)
      _ = (2 : Rat) ^ (32768 : Int) := h2pow.symm
  · have hstep : y ^ (227141825 : Int) = y ^ (227141824 : Nat) * y := by
      rw [show (227141825 : Int) = ((227141824 : Nat) : Int) + 1 by norm_num,
          zpow_add_one₀ (ne_of_gt y_pos), zpow_natCast]
    rw [hstep, h2pow, y]
    have hlt_q : (2 : Rat) ^ (120 : Nat) < (1329166852670638149559665105722795782 : Rat) * (10001 / 10000 : Rat) := by
      have hlt : 10000 * 2 ^ 120 < 1329166852670638149559665105722795782 * 10001 := by decide
      have hlt' : (10000 : Rat) * (2 : Rat) ^ (120 : Nat) < (1329166852670638149559665105722795782 : Rat) * 10001 := by
        exact_mod_cast hlt
      linarith
    calc ((2 : Rat) ^ (120 : Nat)) * (2 : Rat) ^ (32648 : Int)
        < ((1329166852670638149559665105722795782 : Rat) * (10001 / 10000 : Rat)) * (2 : Rat) ^ (32648 : Int) :=
          mul_lt_mul_of_pos_right hlt_q h2e
      _ = ((1329166852670638149559665105722795782 : Rat) * (2 : Rat) ^ (32648 : Int)) * (10001 / 10000 : Rat) := by ring
      _ ≤ y ^ (227141824 : Nat) * (10001 / 10000 : Rat) :=
          mul_le_mul_of_nonneg_right hb.1 (by norm_num)

private lemma pos_const_of_interval {c lo hi : Nat} {k : Nat} {e : Int}
    (hb : (lo : Rat) * (2 : Rat) ^ e ≤ y ^ (2 ^ k) ∧ y ^ (2 ^ k) ≤ (hi : Rat) * (2 : Rat) ^ e)
    (sh : Nat) (hsh : (sh : Int) = 192 + e)
    (hlo : (10 ^ 10 - 1) * (hi * 2 ^ sh) ≤ 10 ^ 10 * (c * c))
    (hhi : 10 ^ 10 * (c * c) ≤ (10 ^ 10 + 1) * (lo * 2 ^ sh)) :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (2 ^ k) ≤ ((c : Rat) / (2 : Rat) ^ 96) ^ 2 ∧
    ((c : Rat) / (2 : Rat) ^ 96) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (2 ^ k) := by
  have h2sh : (2 : Rat) ^ sh = (2 : Rat) ^ (192 : Int) * (2 : Rat) ^ e := by
    rw [← zpow_natCast, hsh, zpow_add₀ (by norm_num)]
  have h192 : ((2 : Rat) ^ 96) ^ 2 = (2 : Rat) ^ (192 : Int) := by norm_num
  have hlo_q : ((10 ^ 10 - 1 : Nat) : Rat) * ((hi : Rat) * (2 : Rat) ^ sh) ≤ (10 ^ 10 : Rat) * ((c : Rat) * (c : Rat)) := by
    exact_mod_cast hlo
  have hhi_q : (10 ^ 10 : Rat) * ((c : Rat) * (c : Rat)) ≤ ((10 ^ 10 + 1 : Nat) : Rat) * ((lo : Rat) * (2 : Rat) ^ sh) := by
    exact_mod_cast hhi
  have hlo_q' : (10 ^ 10 - 1 : Rat) * ((hi : Rat) * (2 : Rat) ^ e) * (2 : Rat) ^ (192 : Int) ≤ (10 ^ 10 : Rat) * (c : Rat) ^ 2 := by
    have : ((10 ^ 10 - 1 : Nat) : Rat) = (10 ^ 10 - 1 : Rat) := by norm_num
    rw [this, h2sh] at hlo_q
    linarith [show (c : Rat) ^ 2 = (c : Rat) * (c : Rat) by ring]
  have hhi_q' : (10 ^ 10 : Rat) * (c : Rat) ^ 2 ≤ (10 ^ 10 + 1 : Rat) * ((lo : Rat) * (2 : Rat) ^ e) * (2 : Rat) ^ (192 : Int) := by
    have : ((10 ^ 10 + 1 : Nat) : Rat) = (10 ^ 10 + 1 : Rat) := by norm_num
    rw [this, h2sh] at hhi_q
    linarith [show (c : Rat) ^ 2 = (c : Rat) * (c : Rat) by ring]
  have hpos192 : (0 : Rat) < (2 : Rat) ^ (192 : Int) := by positivity
  have hpos10 : (0 : Rat) < (10 ^ 10 : Rat) := by positivity
  rw [div_pow, h192]
  constructor
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos10 hpos192]
    calc (10 ^ 10 - 1 : Rat) * y ^ (2 ^ k) * (2 : Rat) ^ (192 : Int)
        ≤ (10 ^ 10 - 1 : Rat) * ((hi : Rat) * (2 : Rat) ^ e) * (2 : Rat) ^ (192 : Int) := by
          gcongr; exact hb.2
      _ ≤ (10 ^ 10 : Rat) * (c : Rat) ^ 2 := hlo_q'
      _ = (c : Rat) ^ 2 * (10 ^ 10 : Rat) := by ring
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos192 hpos10]
    calc (c : Rat) ^ 2 * (10 ^ 10 : Rat)
        = (10 ^ 10 : Rat) * (c : Rat) ^ 2 := by ring
      _ ≤ (10 ^ 10 + 1 : Rat) * ((lo : Rat) * (2 : Rat) ^ e) * (2 : Rat) ^ (192 : Int) := hhi_q'
      _ ≤ (10 ^ 10 + 1 : Rat) * y ^ (2 ^ k) * (2 : Rat) ^ (192 : Int) := by
          gcongr; exact hb.1

private lemma neg_const_of_interval {c lo hi : Nat} {k : Nat} {e : Int}
    (hb : (lo : Rat) * (2 : Rat) ^ e ≤ y ^ (2 ^ k) ∧ y ^ (2 ^ k) ≤ (hi : Rat) * (2 : Rat) ^ e)
    (sh : Nat) (hsh : (sh : Int) = 128 - e)
    (hlo : (10 ^ 10 - 1) * 2 ^ sh ≤ 10 ^ 10 * (c * c * lo))
    (hhi : 10 ^ 10 * (c * c * hi) ≤ (10 ^ 10 + 1) * 2 ^ sh) :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (-(2 ^ k : Int)) ≤ ((c : Rat) / (2 : Rat) ^ 64) ^ 2 ∧
    ((c : Rat) / (2 : Rat) ^ 64) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (-(2 ^ k : Int)) := by
  have hy_pos : (0 : Rat) < y ^ (2 ^ k) := pow_pos y_pos _
  have hinv : y ^ (-(2 ^ k : Int)) = (y ^ (2 ^ k))⁻¹ := by
    rw [zpow_neg, show (2 : Int) ^ k = ((2 ^ k : Nat) : Int) by norm_cast, zpow_natCast]
  have h2sh : (2 : Rat) ^ sh * (2 : Rat) ^ e = (2 : Rat) ^ (128 : Int) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num), hsh]
    congr 1; omega
  have h128 : ((2 : Rat) ^ 64) ^ 2 = (2 : Rat) ^ (128 : Int) := by norm_num
  have hlo_q : ((10 ^ 10 - 1 : Nat) : Rat) * (2 : Rat) ^ sh ≤ (10 ^ 10 : Rat) * ((c : Rat) * (c : Rat) * (lo : Rat)) := by
    exact_mod_cast hlo
  have hhi_q : (10 ^ 10 : Rat) * ((c : Rat) * (c : Rat) * (hi : Rat)) ≤ ((10 ^ 10 + 1 : Nat) : Rat) * (2 : Rat) ^ sh := by
    exact_mod_cast hhi
  have h2epos : (0 : Rat) < (2 : Rat) ^ e := two_zpow_pos e
  have hpos128 : (0 : Rat) < (2 : Rat) ^ (128 : Int) := by positivity
  have hpos10 : (0 : Rat) < (10 ^ 10 : Rat) := by positivity
  have hlo_q' : (10 ^ 10 - 1 : Rat) * (2 : Rat) ^ (128 : Int) ≤ (10 ^ 10 : Rat) * (c : Rat) ^ 2 * ((lo : Rat) * (2 : Rat) ^ e) := by
    have hmul := mul_le_mul_of_nonneg_right hlo_q (le_of_lt h2epos)
    have hcast : ((10 ^ 10 - 1 : Nat) : Rat) = (10 ^ 10 - 1 : Rat) := by norm_num
    rw [hcast] at hmul
    calc (10 ^ 10 - 1 : Rat) * (2 : Rat) ^ (128 : Int)
        = (10 ^ 10 - 1 : Rat) * ((2 : Rat) ^ sh * (2 : Rat) ^ e) := by rw [h2sh]
      _ = ((10 ^ 10 - 1 : Rat) * (2 : Rat) ^ sh) * (2 : Rat) ^ e := by ring
      _ ≤ (10 ^ 10 : Rat) * ((c : Rat) * (c : Rat) * (lo : Rat)) * (2 : Rat) ^ e := hmul
      _ = (10 ^ 10 : Rat) * (c : Rat) ^ 2 * ((lo : Rat) * (2 : Rat) ^ e) := by ring
  have hhi_q' : (10 ^ 10 : Rat) * (c : Rat) ^ 2 * ((hi : Rat) * (2 : Rat) ^ e) ≤ (10 ^ 10 + 1 : Rat) * (2 : Rat) ^ (128 : Int) := by
    have hmul := mul_le_mul_of_nonneg_right hhi_q (le_of_lt h2epos)
    have hcast : ((10 ^ 10 + 1 : Nat) : Rat) = (10 ^ 10 + 1 : Rat) := by norm_num
    rw [hcast] at hmul
    calc (10 ^ 10 : Rat) * (c : Rat) ^ 2 * ((hi : Rat) * (2 : Rat) ^ e)
        = (10 ^ 10 : Rat) * ((c : Rat) * (c : Rat) * (hi : Rat)) * (2 : Rat) ^ e := by ring
      _ ≤ ((10 ^ 10 + 1 : Rat) * (2 : Rat) ^ sh) * (2 : Rat) ^ e := hmul
      _ = (10 ^ 10 + 1 : Rat) * ((2 : Rat) ^ sh * (2 : Rat) ^ e) := by ring
      _ = (10 ^ 10 + 1 : Rat) * (2 : Rat) ^ (128 : Int) := by rw [h2sh]
  rw [hinv, div_pow, h128]
  constructor
  · rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (mul_pos hpos10 hy_pos) hpos128]
    calc (10 ^ 10 - 1 : Rat) * (2 : Rat) ^ (128 : Int)
        ≤ (10 ^ 10 : Rat) * (c : Rat) ^ 2 * ((lo : Rat) * (2 : Rat) ^ e) := hlo_q'
      _ ≤ (10 ^ 10 : Rat) * (c : Rat) ^ 2 * y ^ (2 ^ k) := by gcongr; exact hb.1
      _ = (c : Rat) ^ 2 * ((10 ^ 10 : Rat) * y ^ (2 ^ k)) := by ring
  · rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ hpos128 (mul_pos hpos10 hy_pos)]
    calc (c : Rat) ^ 2 * ((10 ^ 10 : Rat) * y ^ (2 ^ k))
        = (10 ^ 10 : Rat) * (c : Rat) ^ 2 * y ^ (2 ^ k) := by ring
      _ ≤ (10 ^ 10 : Rat) * (c : Rat) ^ 2 * ((hi : Rat) * (2 : Rat) ^ e) := by gcongr; exact hb.2
      _ ≤ (10 ^ 10 + 1 : Rat) * (2 : Rat) ^ (128 : Int) := hhi_q'

private lemma pos_c_bound_0 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (1 : Nat) ≤ ((79232123823359799118286999567 : Rat) / (2 : Rat) ^ 96) ^ 2 ∧
    ((79232123823359799118286999567 : Rat) / (2 : Rat) ^ 96) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (1 : Nat) :=
  pos_const_of_interval (k := 0) y_pow_0 73 (by decide) (by decide) (by decide)

private lemma neg_c_bound_0 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (-(1 : Int)) ≤ ((18445821805675392311 : Rat) / (2 : Rat) ^ 64) ^ 2 ∧
    ((18445821805675392311 : Rat) / (2 : Rat) ^ 64) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (-(1 : Int)) :=
  neg_const_of_interval (k := 0) y_pow_0 247 (by decide) (by decide) (by decide)

private lemma pos_c_bound_1 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (2 : Nat) ≤ ((79236085330515764027303304731 : Rat) / (2 : Rat) ^ 96) ^ 2 ∧
    ((79236085330515764027303304731 : Rat) / (2 : Rat) ^ 96) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (2 : Nat) :=
  pos_const_of_interval (k := 1) y_pow_1 73 (by decide) (by decide) (by decide)

private lemma neg_c_bound_1 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (-(2 : Int)) ≤ ((18444899583751176498 : Rat) / (2 : Rat) ^ 64) ^ 2 ∧
    ((18444899583751176498 : Rat) / (2 : Rat) ^ 64) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (-(2 : Int)) :=
  neg_const_of_interval (k := 1) y_pow_1 247 (by decide) (by decide) (by decide)

private lemma pos_c_bound_2 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (4 : Nat) ≤ ((79244008939048815603706035061 : Rat) / (2 : Rat) ^ 96) ^ 2 ∧
    ((79244008939048815603706035061 : Rat) / (2 : Rat) ^ 96) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (4 : Nat) :=
  pos_const_of_interval (k := 2) y_pow_2 73 (by decide) (by decide) (by decide)

private lemma neg_c_bound_2 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (-(4 : Int)) ≤ ((18443055278223354162 : Rat) / (2 : Rat) ^ 64) ^ 2 ∧
    ((18443055278223354162 : Rat) / (2 : Rat) ^ 64) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (-(4 : Int)) :=
  neg_const_of_interval (k := 2) y_pow_2 247 (by decide) (by decide) (by decide)

private lemma pos_c_bound_3 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (8 : Nat) ≤ ((79259858533276714757314932305 : Rat) / (2 : Rat) ^ 96) ^ 2 ∧
    ((79259858533276714757314932305 : Rat) / (2 : Rat) ^ 96) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (8 : Nat) :=
  pos_const_of_interval (k := 3) y_pow_3 73 (by decide) (by decide) (by decide)

private lemma neg_c_bound_3 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (-(8 : Int)) ≤ ((18439367220385604838 : Rat) / (2 : Rat) ^ 64) ^ 2 ∧
    ((18439367220385604838 : Rat) / (2 : Rat) ^ 64) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (-(8 : Int)) :=
  neg_const_of_interval (k := 3) y_pow_3 247 (by decide) (by decide) (by decide)

private lemma pos_c_bound_4 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (16 : Nat) ≤ ((79291567232598584799939703904 : Rat) / (2 : Rat) ^ 96) ^ 2 ∧
    ((79291567232598584799939703904 : Rat) / (2 : Rat) ^ 96) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (16 : Nat) :=
  pos_const_of_interval (k := 4) y_pow_4 73 (by decide) (by decide) (by decide)

private lemma neg_c_bound_4 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (-(16 : Int)) ≤ ((18431993317065449817 : Rat) / (2 : Rat) ^ 64) ^ 2 ∧
    ((18431993317065449817 : Rat) / (2 : Rat) ^ 64) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (-(16 : Int)) :=
  neg_const_of_interval (k := 4) y_pow_4 247 (by decide) (by decide) (by decide)

private lemma pos_c_bound_5 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (32 : Nat) ≤ ((79355022692464371645785046466 : Rat) / (2 : Rat) ^ 96) ^ 2 ∧
    ((79355022692464371645785046466 : Rat) / (2 : Rat) ^ 96) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (32 : Nat) :=
  pos_const_of_interval (k := 5) y_pow_5 73 (by decide) (by decide) (by decide)

private lemma neg_c_bound_5 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (-(32 : Int)) ≤ ((18417254355718160513 : Rat) / (2 : Rat) ^ 64) ^ 2 ∧
    ((18417254355718160513 : Rat) / (2 : Rat) ^ 64) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (-(32 : Int)) :=
  neg_const_of_interval (k := 5) y_pow_5 247 (by decide) (by decide) (by decide)

private lemma pos_c_bound_6 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (64 : Nat) ≤ ((79482085999252804386437311141 : Rat) / (2 : Rat) ^ 96) ^ 2 ∧
    ((79482085999252804386437311141 : Rat) / (2 : Rat) ^ 96) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (64 : Nat) :=
  pos_const_of_interval (k := 6) y_pow_6 73 (by decide) (by decide) (by decide)

private lemma neg_c_bound_6 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (-(64 : Int)) ≤ ((18387811781193591352 : Rat) / (2 : Rat) ^ 64) ^ 2 ∧
    ((18387811781193591352 : Rat) / (2 : Rat) ^ 64) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (-(64 : Int)) :=
  neg_const_of_interval (k := 6) y_pow_6 247 (by decide) (by decide) (by decide)

private lemma pos_c_bound_7 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (128 : Nat) ≤ ((79736823300114093921829183326 : Rat) / (2 : Rat) ^ 96) ^ 2 ∧
    ((79736823300114093921829183326 : Rat) / (2 : Rat) ^ 96) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (128 : Nat) :=
  pos_const_of_interval (k := 7) y_pow_7 73 (by decide) (by decide) (by decide)

private lemma neg_c_bound_7 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (-(128 : Int)) ≤ ((18329067761203520168 : Rat) / (2 : Rat) ^ 64) ^ 2 ∧
    ((18329067761203520168 : Rat) / (2 : Rat) ^ 64) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (-(128 : Int)) :=
  neg_const_of_interval (k := 7) y_pow_7 247 (by decide) (by decide) (by decide)

private lemma pos_c_bound_8 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (256 : Nat) ≤ ((80248749790819932309965073892 : Rat) / (2 : Rat) ^ 96) ^ 2 ∧
    ((80248749790819932309965073892 : Rat) / (2 : Rat) ^ 96) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (256 : Nat) :=
  pos_const_of_interval (k := 8) y_pow_8 73 (by decide) (by decide) (by decide)

private lemma neg_c_bound_8 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (-(256 : Int)) ≤ ((18212142134806087854 : Rat) / (2 : Rat) ^ 64) ^ 2 ∧
    ((18212142134806087854 : Rat) / (2 : Rat) ^ 64) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (-(256 : Int)) :=
  neg_const_of_interval (k := 8) y_pow_8 247 (by decide) (by decide) (by decide)

private lemma pos_c_bound_9 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (512 : Nat) ≤ ((81282483887344747381513967011 : Rat) / (2 : Rat) ^ 96) ^ 2 ∧
    ((81282483887344747381513967011 : Rat) / (2 : Rat) ^ 96) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (512 : Nat) :=
  pos_const_of_interval (k := 9) y_pow_9 73 (by decide) (by decide) (by decide)

private lemma neg_c_bound_9 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (-(512 : Int)) ≤ ((17980523815641551639 : Rat) / (2 : Rat) ^ 64) ^ 2 ∧
    ((17980523815641551639 : Rat) / (2 : Rat) ^ 64) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (-(512 : Int)) :=
  neg_const_of_interval (k := 9) y_pow_9 247 (by decide) (by decide) (by decide)

private lemma pos_c_bound_10 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (1024 : Nat) ≤ ((83390072131320151908154831281 : Rat) / (2 : Rat) ^ 96) ^ 2 ∧
    ((83390072131320151908154831281 : Rat) / (2 : Rat) ^ 96) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (1024 : Nat) :=
  pos_const_of_interval (k := 10) y_pow_10 73 (by decide) (by decide) (by decide)

private lemma neg_c_bound_10 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (-(1024 : Int)) ≤ ((17526086738831147013 : Rat) / (2 : Rat) ^ 64) ^ 2 ∧
    ((17526086738831147013 : Rat) / (2 : Rat) ^ 64) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (-(1024 : Int)) :=
  neg_const_of_interval (k := 10) y_pow_10 247 (by decide) (by decide) (by decide)

private lemma pos_c_bound_11 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (2048 : Nat) ≤ ((87770609709833776024991924138 : Rat) / (2 : Rat) ^ 96) ^ 2 ∧
    ((87770609709833776024991924138 : Rat) / (2 : Rat) ^ 96) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (2048 : Nat) :=
  pos_const_of_interval (k := 11) y_pow_11 73 (by decide) (by decide) (by decide)

private lemma neg_c_bound_11 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (-(2048 : Int)) ≤ ((16651378430235024244 : Rat) / (2 : Rat) ^ 64) ^ 2 ∧
    ((16651378430235024244 : Rat) / (2 : Rat) ^ 64) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (-(2048 : Int)) :=
  neg_const_of_interval (k := 11) y_pow_11 247 (by decide) (by decide) (by decide)

private lemma pos_c_bound_12 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (4096 : Nat) ≤ ((97234110755111693312479820773 : Rat) / (2 : Rat) ^ 96) ^ 2 ∧
    ((97234110755111693312479820773 : Rat) / (2 : Rat) ^ 96) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (4096 : Nat) :=
  pos_const_of_interval (k := 12) y_pow_12 73 (by decide) (by decide) (by decide)

private lemma neg_c_bound_12 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (-(4096 : Int)) ≤ ((15030750278693429944 : Rat) / (2 : Rat) ^ 64) ^ 2 ∧
    ((15030750278693429944 : Rat) / (2 : Rat) ^ 64) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (-(4096 : Int)) :=
  neg_const_of_interval (k := 12) y_pow_12 247 (by decide) (by decide) (by decide)

private lemma pos_c_bound_13 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (8192 : Nat) ≤ ((119332217159966728226237229890 : Rat) / (2 : Rat) ^ 96) ^ 2 ∧
    ((119332217159966728226237229890 : Rat) / (2 : Rat) ^ 96) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (8192 : Nat) :=
  pos_const_of_interval (k := 13) y_pow_13 74 (by decide) (by decide) (by decide)

private lemma neg_c_bound_13 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (-(8192 : Int)) ≤ ((12247334978882834399 : Rat) / (2 : Rat) ^ 64) ^ 2 ∧
    ((12247334978882834399 : Rat) / (2 : Rat) ^ 64) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (-(8192 : Int)) :=
  neg_const_of_interval (k := 13) y_pow_13 246 (by decide) (by decide) (by decide)

private lemma pos_c_bound_14 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (16384 : Nat) ≤ ((179736315981702064433883588727 : Rat) / (2 : Rat) ^ 96) ^ 2 ∧
    ((179736315981702064433883588727 : Rat) / (2 : Rat) ^ 96) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (16384 : Nat) :=
  pos_const_of_interval (k := 14) y_pow_14 75 (by decide) (by decide) (by decide)

private lemma neg_c_bound_14 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (-(16384 : Int)) ≤ ((8131365268884726200 : Rat) / (2 : Rat) ^ 64) ^ 2 ∧
    ((8131365268884726200 : Rat) / (2 : Rat) ^ 64) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (-(16384 : Int)) :=
  neg_const_of_interval (k := 14) y_pow_14 245 (by decide) (by decide) (by decide)

private lemma pos_c_bound_15 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (32768 : Nat) ≤ ((407748233172238350107850275304 : Rat) / (2 : Rat) ^ 96) ^ 2 ∧
    ((407748233172238350107850275304 : Rat) / (2 : Rat) ^ 96) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (32768 : Nat) :=
  pos_const_of_interval (k := 15) y_pow_15 77 (by decide) (by decide) (by decide)

private lemma neg_c_bound_15 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (-(32768 : Int)) ≤ ((3584323654723342297 : Rat) / (2 : Rat) ^ 64) ^ 2 ∧
    ((3584323654723342297 : Rat) / (2 : Rat) ^ 64) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (-(32768 : Int)) :=
  neg_const_of_interval (k := 15) y_pow_15 243 (by decide) (by decide) (by decide)

private lemma pos_c_bound_16 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (65536 : Nat) ≤ ((2098478828474011932436660412517 : Rat) / (2 : Rat) ^ 96) ^ 2 ∧
    ((2098478828474011932436660412517 : Rat) / (2 : Rat) ^ 96) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (65536 : Nat) :=
  pos_const_of_interval (k := 16) y_pow_16 82 (by decide) (by decide) (by decide)

private lemma neg_c_bound_16 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (-(65536 : Int)) ≤ ((696457651847595233 : Rat) / (2 : Rat) ^ 64) ^ 2 ∧
    ((696457651847595233 : Rat) / (2 : Rat) ^ 64) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (-(65536 : Int)) :=
  neg_const_of_interval (k := 16) y_pow_16 238 (by decide) (by decide) (by decide)

private lemma pos_c_bound_17 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (131072 : Nat) ≤ ((55581415166113811149459800483533 : Rat) / (2 : Rat) ^ 96) ^ 2 ∧
    ((55581415166113811149459800483533 : Rat) / (2 : Rat) ^ 96) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (131072 : Nat) :=
  pos_const_of_interval (k := 17) y_pow_17 91 (by decide) (by decide) (by decide)

private lemma neg_c_bound_17 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (-(131072 : Int)) ≤ ((26294789957452057 : Rat) / (2 : Rat) ^ 64) ^ 2 ∧
    ((26294789957452057 : Rat) / (2 : Rat) ^ 64) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (-(131072 : Int)) :=
  neg_const_of_interval (k := 17) y_pow_17 229 (by decide) (by decide) (by decide)

private lemma pos_c_bound_18 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (262144 : Nat) ≤ ((38992368544603139932233054999993551 : Rat) / (2 : Rat) ^ 96) ^ 2 ∧
    ((38992368544603139932233054999993551 : Rat) / (2 : Rat) ^ 96) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (262144 : Nat) :=
  pos_const_of_interval (k := 18) y_pow_18 110 (by decide) (by decide) (by decide)

private lemma neg_c_bound_18 :
    ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (-(262144 : Int)) ≤ ((37481735321082 : Rat) / (2 : Rat) ^ 64) ^ 2 ∧
    ((37481735321082 : Rat) / (2 : Rat) ^ 64) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (-(262144 : Int)) :=
  neg_const_of_interval (k := 18) y_pow_18 210 (by decide) (by decide) (by decide)

/-! ## Section 2: `mul_shift_96` and `sqrt_price_from_tick_index` bounds -/

private def u256Val (u : math.u256_math.U256Muldiv) : Nat :=
  (u.items.val.getD 0 0#u64).val +
  (u.items.val.getD 1 0#u64).val * 2 ^ 64 +
  (u.items.val.getD 2 0#u64).val * 2 ^ 128 +
  (u.items.val.getD 3 0#u64).val * 2 ^ 192

private lemma u128_lt (x : Std.U128) : x.val < 2 ^ 128 := by
  have := x.hBounds; simpa [UScalarTy.numBits] using this

private lemma u64_lt (x : Std.U64) : x.val < 2 ^ 64 := by
  have := x.hBounds; simpa [UScalarTy.numBits] using this

private lemma nat_or_mul_two_pow {a b k : Nat} (ha : a < 2 ^ k) :
    (b * 2 ^ k) ||| a = b * 2 ^ k + a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, show b * 2 ^ k = 2 ^ k * b by ring, Nat.testBit_two_pow_mul_add b ha]
  rw [show 2 ^ k * b = b <<< k by rw [Nat.shiftLeft_eq]; ring, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · simp [show ¬(k ≤ i) by omega, hi]
  · simp [show k ≤ i by omega, hi,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : k ≤ i)))]

private lemma u128_shr_u32 (x : Std.U128) (s : Std.U32) (hs : s.val < 128) :
    ∃ r : Std.U128, (x >>> s) = .ok r ∧ r.val = x.val / 2 ^ s.val := by
  refine ⟨⟨x.bv.ushiftRight s.val⟩, ?_, ?_⟩
  · change UScalar.shiftRight x s.val = .ok _
    unfold UScalar.shiftRight
    simp [UScalarTy.numBits, hs]
  · change (x.bv >>> s.val).toNat = x.val / 2 ^ s.val
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl

private lemma u128_shr_i32 (x : Std.U128) (s : Std.I32) (hs0 : 0 ≤ s.val) (hs : s.val < 128) :
    ∃ r : Std.U128, (x >>> s) = .ok r ∧ r.val = x.val / 2 ^ s.val.toNat := by
  refine ⟨⟨x.bv.ushiftRight s.toNat⟩, ?_, ?_⟩
  · change UScalar.shiftRight_IScalar x s = .ok _
    unfold UScalar.shiftRight_IScalar UScalar.shiftRight
    have hlt : s.toNat < 128 := by change s.val.toNat < 128; omega
    simp [UScalarTy.numBits, hs0, hlt]
  · change (x.bv >>> s.toNat).toNat = x.val / 2 ^ s.val.toNat
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl

private lemma u128_shl_u32 (x : Std.U128) (s : Std.U32) (hs : s.val < 128) :
    ∃ r : Std.U128, (x <<< s) = .ok r ∧ r.val = (x.val * 2 ^ s.val) % 2 ^ 128 := by
  refine ⟨⟨x.bv.shiftLeft s.val⟩, ?_, ?_⟩
  · change UScalar.shiftLeft x s.val = .ok _
    unfold UScalar.shiftLeft
    simp [UScalarTy.numBits, hs]
  · change (x.bv <<< s.val).toNat = (x.val * 2 ^ s.val) % 2 ^ 128
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rfl

private lemma u128_shr64 (x : Std.U128) :
    ∃ r : Std.U128, (x >>> math.u256_math.U64_RESOLUTION) = .ok r ∧ r.val = x.val / 2 ^ 64 := by
  have hres : math.u256_math.U64_RESOLUTION = 64#u32 := by
    unfold math.u256_math.U64_RESOLUTION; rfl
  rw [hres]
  exact u128_shr_u32 x 64#u32 (by decide)

private lemma lo_u128_spec (x : Std.U128) :
    ∃ r : Std.U128, U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 x = .ok r ∧
      r.val = x.val % 2 ^ 64 := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 math.u256_math.U64_MAX
  simp only [bind_ok]
  refine ⟨x &&& UScalar.cast .U128 core.num.U64.MAX, rfl, ?_⟩
  have hmask : (UScalar.cast .U128 core.num.U64.MAX).val = 2 ^ 64 - 1 := by decide
  have hval : (x &&& UScalar.cast .U128 core.num.U64.MAX).val =
      x.val &&& (UScalar.cast .U128 core.num.U64.MAX).val := by
    simp [UScalar.val_and]
  rw [hval, hmask, Nat.and_two_pow_sub_one_eq_mod]

private lemma hi_u128_spec (x : Std.U128) :
    ∃ r : Std.U128, U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 x = .ok r ∧
      r.val = x.val / 2 ^ 64 := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128
  exact u128_shr64 x

private lemma uscalar_cast_val {ty1 ty2 : UScalarTy} (x : UScalar ty1) :
    (UScalar.cast ty2 x).val = x.val % 2 ^ ty2.numBits := by
  change (x.bv.setWidth ty2.numBits).toNat = x.bv.toNat % 2 ^ ty2.numBits
  exact BitVec.toNat_setWidth _ _

private lemma lo_spec (x : Std.U128) :
    ∃ r : Std.U64, U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo x = .ok r ∧
      r.val = x.val % 2 ^ 64 := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo math.u256_math.U64_MAX
  simp only [lift, bind_ok]
  refine ⟨UScalar.cast .U64 (x &&& UScalar.cast .U128 core.num.U64.MAX), rfl, ?_⟩
  have hmask : (UScalar.cast .U128 core.num.U64.MAX).val = 2 ^ 64 - 1 := by decide
  have hand : (x &&& UScalar.cast .U128 core.num.U64.MAX).val = x.val % 2 ^ 64 := by
    rw [UScalar.val_and, hmask, Nat.and_two_pow_sub_one_eq_mod]
  rw [uscalar_cast_val, UScalarTy.numBits, hand, Nat.mod_mod]

private lemma hi_spec (x : Std.U128) :
    ∃ r : Std.U64, U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi x = .ok r ∧
      r.val = x.val / 2 ^ 64 := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi
  obtain ⟨r, hr, hrval⟩ := u128_shr64 x
  rw [hr]
  simp only [bind_ok]
  refine ⟨UScalar.cast .U64 r, rfl, ?_⟩
  have hx := u128_lt x
  have hlt : x.val / 2 ^ 64 < 2 ^ 64 := by omega
  rw [uscalar_cast_val, UScalarTy.numBits, hrval, Nat.mod_eq_of_lt hlt]

private lemma hi_lo_spec (hi lo : Std.U64) :
    ∃ r : Std.U128, math.u256_math.hi_lo hi lo = .ok r ∧
      r.val = hi.val * 2 ^ 64 + lo.val := by
  unfold math.u256_math.hi_lo
  have hres : math.u256_math.U64_RESOLUTION = 64#u32 := by
    unfold math.u256_math.U64_RESOLUTION; rfl
  rw [hres]
  simp only [lift, bind_ok]
  obtain ⟨shl_r, hshl, hshl_val⟩ := u128_shl_u32 (UScalar.cast .U128 hi) 64#u32 (by decide)
  rw [hshl]
  simp only [bind_ok]
  refine ⟨shl_r ||| UScalar.cast .U128 lo, rfl, ?_⟩
  have hhi_lt := u64_lt hi
  have hlo_lt := u64_lt lo
  have hc1 : (UScalar.cast .U128 hi).val = hi.val := by
    rw [uscalar_cast_val, UScalarTy.numBits, Nat.mod_eq_of_lt (by omega)]
  have hc2 : (UScalar.cast .U128 lo).val = lo.val := by
    rw [uscalar_cast_val, UScalarTy.numBits, Nat.mod_eq_of_lt (by omega)]
  have hshl_eq : shl_r.val = hi.val * 2 ^ 64 := by
    rw [hshl_val, hc1, show (64#u32).val = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [UScalar.val_or, hshl_eq, hc2]
  exact nat_or_mul_two_pow hlo_lt

private lemma u128_add_ok (a b : Std.U128) (h : a.val + b.val < 2 ^ 128) :
    ∃ r : Std.U128, (a + b) = Result.ok r ∧ r.val = a.val + b.val := by
  have hcb : UScalar.check_bounds .U128 (a.val + b.val) = true := by
    simp [UScalar.check_bounds, UScalarTy.numBits]; omega
  refine ⟨⟨BitVec.ofNat 128 (a.val + b.val)⟩, ?_, ?_⟩
  · change UScalar.add a b = Result.ok _
    unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
    simp only [hcb, _root_.dite_true, ofOption]
    congr 1
    apply UScalar.eq_of_val_eq
    change a.val + b.val = (BitVec.ofNat 128 (a.val + b.val)).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  · change (BitVec.ofNat 128 (a.val + b.val)).toNat = a.val + b.val
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private lemma u128_mul_ok (a b : Std.U128) (h : a.val * b.val < 2 ^ 128) :
    ∃ r : Std.U128, (a * b) = Result.ok r ∧ r.val = a.val * b.val := by
  have hcb : UScalar.check_bounds .U128 (a.val * b.val) = true := by
    simp [UScalar.check_bounds, UScalarTy.numBits]; omega
  refine ⟨⟨BitVec.ofNat 128 (a.val * b.val)⟩, ?_, ?_⟩
  · change UScalar.mul a b = Result.ok _
    unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt
    simp only [hcb, _root_.dite_true, ofOption]
    congr 1
    apply UScalar.eq_of_val_eq
    change a.val * b.val = (BitVec.ofNat 128 (a.val * b.val)).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  · change (BitVec.ofNat 128 (a.val * b.val)).toNat = a.val * b.val
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private lemma u64_shr_32 (x : Std.U64) :
    ∃ r : Std.U64, (x >>> 32#u32) = .ok r ∧ r.val = x.val / 2 ^ 32 := by
  refine ⟨⟨x.bv.ushiftRight 32⟩, ?_, ?_⟩
  · change UScalar.shiftRight x 32 = .ok _
    unfold UScalar.shiftRight
    simp [UScalarTy.numBits]
  · change (x.bv >>> 32).toNat = x.val / 2 ^ 32
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl

private lemma u64_shl_32 (x : Std.U64) :
    ∃ r : Std.U64, (x <<< 32#u32) = .ok r ∧ r.val = (x.val % 2 ^ 32) * 2 ^ 32 := by
  refine ⟨⟨x.bv.shiftLeft 32⟩, ?_, ?_⟩
  · change UScalar.shiftLeft x 32 = .ok _
    unfold UScalar.shiftLeft
    simp [UScalarTy.numBits]
  · change (x.bv <<< 32).toNat = (x.val % 2 ^ 32) * 2 ^ 32
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hmod : (x.val * 2 ^ 32) % 2 ^ 64 = (x.val % 2 ^ 32) * 2 ^ 32 := by
      rw [show (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 by norm_num, Nat.mul_mod_mul_right]
    exact hmod

private lemma u256_new_spec (h l : Std.U128) :
    ∃ w0 w1 w2 w3 : Std.U64,
      math.u256_math.U256Muldiv.new h l = .ok { items := Array.make 4#usize [w0, w1, w2, w3] } ∧
      w0.val = l.val % 2 ^ 64 ∧ w1.val = l.val / 2 ^ 64 ∧
      w2.val = h.val % 2 ^ 64 ∧ w3.val = h.val / 2 ^ 64 := by
  unfold math.u256_math.U256Muldiv.new
  obtain ⟨w0, hw0, hw0v⟩ := lo_spec l
  obtain ⟨w1, hw1, hw1v⟩ := hi_spec l
  obtain ⟨w2, hw2, hw2v⟩ := lo_spec h
  obtain ⟨w3, hw3, hw3v⟩ := hi_spec h
  rw [hw0, bind_ok, hw1, bind_ok, hw2, bind_ok, hw3, bind_ok]
  exact ⟨w0, w1, w2, w3, rfl, hw0v, hw1v, hw2v, hw3v⟩

private lemma mul_u256_spec (v n : Std.U128) :
    ∃ w0 w1 w2 w3 : Std.U64,
      math.u256_math.mul_u256 v n = .ok { items := Array.make 4#usize [w0, w1, w2, w3] } ∧
      w0.val + w1.val * 2 ^ 64 + w2.val * 2 ^ 128 + w3.val * 2 ^ 192 = v.val * n.val := by
  unfold math.u256_math.mul_u256
  obtain ⟨vlo, hvlo, hvlo_v⟩ := lo_u128_spec v
  obtain ⟨nlo, hnlo, hnlo_v⟩ := lo_u128_spec n
  obtain ⟨nhi, hnhi, hnhi_v⟩ := hi_u128_spec n
  obtain ⟨vhi, hvhi, hvhi_v⟩ := hi_u128_spec v
  have hvlt := u128_lt v
  have hnlt := u128_lt n
  have hvlo_lt : vlo.val < 2 ^ 64 := by rw [hvlo_v]; exact Nat.mod_lt _ (by norm_num)
  have hnlo_lt : nlo.val < 2 ^ 64 := by rw [hnlo_v]; exact Nat.mod_lt _ (by norm_num)
  have hvhi_lt : vhi.val < 2 ^ 64 := by rw [hvhi_v]; omega
  have hnhi_lt : nhi.val < 2 ^ 64 := by rw [hnhi_v]; omega
  have hmul_lt : ∀ a b : Nat, a < 2 ^ 64 → b < 2 ^ 64 → a * b < 2 ^ 128 := by
    intro a b ha hb
    calc a * b < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt ha hb
      _ = 2 ^ 128 := by norm_num
  obtain ⟨c0, hc0, hc0_v⟩ := u128_mul_ok vlo nlo (hmul_lt _ _ hvlo_lt hnlo_lt)
  obtain ⟨a1, ha1, ha1_v⟩ := u128_mul_ok vlo nhi (hmul_lt _ _ hvlo_lt hnhi_lt)
  obtain ⟨b0, hb0, hb0_v⟩ := u128_mul_ok vhi nlo (hmul_lt _ _ hvhi_lt hnlo_lt)
  obtain ⟨c0hi, hc0hi, hc0hi_v⟩ := hi_u128_spec c0
  obtain ⟨a1lo, ha1lo, ha1lo_v⟩ := lo_u128_spec a1
  obtain ⟨b0lo, hb0lo, hb0lo_v⟩ := lo_u128_spec b0
  have hc0hi_lt : c0hi.val < 2 ^ 64 := by rw [hc0hi_v]; have := u128_lt c0; omega
  have ha1lo_lt : a1lo.val < 2 ^ 64 := by rw [ha1lo_v]; exact Nat.mod_lt _ (by norm_num)
  have hb0lo_lt : b0lo.val < 2 ^ 64 := by rw [hb0lo_v]; exact Nat.mod_lt _ (by norm_num)
  obtain ⟨i6, hi6, hi6_v⟩ := u128_add_ok c0hi a1lo (by omega)
  obtain ⟨c1, hc1, hc1_v⟩ := u128_add_ok i6 b0lo (by omega)
  obtain ⟨c1lo, hc1lo, hc1lo_v⟩ := lo_spec c1
  obtain ⟨c0lo, hc0lo, hc0lo_v⟩ := lo_spec c0
  obtain ⟨c01, hc01, hc01_v⟩ := hi_lo_spec c1lo c0lo
  obtain ⟨i10, hi10, hi10_v⟩ := u128_mul_ok vhi nhi (hmul_lt _ _ hvhi_lt hnhi_lt)
  obtain ⟨c1hi, hc1hi, hc1hi_v⟩ := hi_u128_spec c1
  obtain ⟨a1hi, ha1hi, ha1hi_v⟩ := hi_u128_spec a1
  obtain ⟨b0hi, hb0hi, hb0hi_v⟩ := hi_u128_spec b0
  have hc1hi_le : c1hi.val ≤ 2 := by rw [hc1hi_v, hc1_v, hi6_v]; omega
  have ha1_le : a1.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := by
    rw [ha1_v]; exact Nat.mul_le_mul (by omega) (by omega)
  have hb0_le : b0.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := by
    rw [hb0_v]; exact Nat.mul_le_mul (by omega) (by omega)
  have ha1hi_le : a1hi.val ≤ 2 ^ 64 - 2 := by rw [ha1hi_v]; omega
  have hb0hi_le : b0hi.val ≤ 2 ^ 64 - 2 := by rw [hb0hi_v]; omega
  have hi10_le : i10.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := by
    rw [hi10_v]; exact Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨i12, hi12, hi12_v⟩ := u128_add_ok i10 c1hi (by omega)
  obtain ⟨i14, hi14, hi14_v⟩ := u128_add_ok i12 a1hi (by omega)
  obtain ⟨c11, hc11, hc11_v⟩ := u128_add_ok i14 b0hi (by omega)
  obtain ⟨w0, w1, w2, w3, hnew, hw0, hw1, hw2, hw3⟩ := u256_new_spec c11 c01
  rw [hvlo, bind_ok, hnlo, bind_ok, hc0, bind_ok, hnhi, bind_ok, ha1, bind_ok,
      hvhi, bind_ok, hb0, bind_ok, hc0hi, bind_ok, ha1lo, bind_ok, hi6, bind_ok,
      hb0lo, bind_ok, hc1, bind_ok, hc1lo, bind_ok, hc0lo, bind_ok, hc01, bind_ok,
      hi10, bind_ok, hc1hi, bind_ok, hi12, bind_ok, ha1hi, bind_ok, hi14, bind_ok,
      hb0hi, bind_ok, hc11, bind_ok, hnew]
  refine ⟨w0, w1, w2, w3, rfl, ?_⟩
  have h01 : w0.val + w1.val * 2 ^ 64 = c01.val := by rw [hw0, hw1]; omega
  have h23 : w2.val + w3.val * 2 ^ 64 = c11.val := by rw [hw2, hw3]; omega
  have hv_eq : v.val = vhi.val * 2 ^ 64 + vlo.val := by rw [hvhi_v, hvlo_v]; omega
  have hn_eq : n.val = nhi.val * 2 ^ 64 + nlo.val := by rw [hnhi_v, hnlo_v]; omega
  have hc0_eq : c0.val = c0hi.val * 2 ^ 64 + c0lo.val := by rw [hc0hi_v, hc0lo_v]; omega
  have ha1_eq : a1.val = a1hi.val * 2 ^ 64 + a1lo.val := by rw [ha1hi_v, ha1lo_v]; omega
  have hb0_eq : b0.val = b0hi.val * 2 ^ 64 + b0lo.val := by rw [hb0hi_v, hb0lo_v]; omega
  have hc1_eq : c1.val = c1hi.val * 2 ^ 64 + c1lo.val := by rw [hc1hi_v, hc1lo_v]; omega
  have h192 : (2 ^ 64 : Nat) * 2 ^ 128 = 2 ^ 192 := by rw [← pow_add]
  have h128 : (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 := by rw [← pow_add]
  calc w0.val + w1.val * 2 ^ 64 + w2.val * 2 ^ 128 + w3.val * 2 ^ 192
      = (w0.val + w1.val * 2 ^ 64) + (w2.val + w3.val * 2 ^ 64) * 2 ^ 128 := by
        rw [Nat.add_mul, Nat.mul_assoc, h192]; ring
    _ = c01.val + c11.val * 2 ^ 128 := by rw [h01, h23]
    _ = (c1lo.val * 2 ^ 64 + c0lo.val) + (i10.val + c1hi.val + a1hi.val + b0hi.val) * 2 ^ 128 := by
        rw [hc01_v, hc11_v, hi14_v, hi12_v]
    _ = c0lo.val + (c1hi.val * 2 ^ 64 + c1lo.val) * 2 ^ 64 + (i10.val + a1hi.val + b0hi.val) * 2 ^ 128 := by
        rw [← h128]; ring
    _ = c0lo.val + c1.val * 2 ^ 64 + (i10.val + a1hi.val + b0hi.val) * 2 ^ 128 := by rw [← hc1_eq]
    _ = c0lo.val + (c0hi.val + a1lo.val + b0lo.val) * 2 ^ 64 + (i10.val + a1hi.val + b0hi.val) * 2 ^ 128 := by
        rw [hc1_v, hi6_v]
    _ = (c0hi.val * 2 ^ 64 + c0lo.val) + ((a1hi.val * 2 ^ 64 + a1lo.val) + (b0hi.val * 2 ^ 64 + b0lo.val)) * 2 ^ 64 + i10.val * 2 ^ 128 := by
        rw [← h128]; ring
    _ = c0.val + (a1.val + b0.val) * 2 ^ 64 + i10.val * 2 ^ 128 := by rw [← hc0_eq, ← ha1_eq, ← hb0_eq]
    _ = vlo.val * nlo.val + (vlo.val * nhi.val + vhi.val * nlo.val) * 2 ^ 64 + (vhi.val * nhi.val) * 2 ^ 128 := by
        rw [hc0_v, ha1_v, hb0_v, hi10_v]
    _ = (vhi.val * 2 ^ 64 + vlo.val) * (nhi.val * 2 ^ 64 + nlo.val) := by
        rw [← h128]; ring
    _ = v.val * n.val := by rw [hv_eq, hn_eq]

private lemma loop_cont {α β : Type _} (body : α → Result (ControlFlow α β)) (x x' : α)
    (h : body x = Result.ok (ControlFlow.cont x')) :
    loop body x = loop body x' := by
  rw [loop, h, bind_ok]

private lemma loop_done {α β : Type _} (body : α → Result (ControlFlow α β)) (x : α) (r : β)
    (h : body x = Result.ok (ControlFlow.done r)) :
    loop body x = Result.ok r := by
  rw [loop, h, bind_ok]

private lemma usize_max_ge : 2 ^ 32 - 1 ≤ UScalar.max .Usize := by
  have h := System.Platform.numBits_eq
  cases h with
  | inl h32 => simp [UScalar.max, UScalarTy.numBits, h32]
  | inr h64 => simp [UScalar.max, UScalarTy.numBits, h64]

private lemma usize_add_ok (a b : Std.Usize) (h : a.val + b.val < 2 ^ 32) :
    ∃ r : Std.Usize, (a + b) = Result.ok r ∧ r.val = a.val + b.val := by
  have hmax := Usize.cMax_bound_concrete
  have hcb : UScalar.check_bounds .Usize (a.val + b.val) = true := by
    simp [UScalar.check_bounds, UScalarTy.numBits]; omega
  refine ⟨UScalar.ofNatCore (a.val + b.val) (by simp [UScalarTy.numBits]; omega), ?_, ?_⟩
  · change UScalar.add a b = Result.ok _
    unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
    simp only [hcb, _root_.dite_true, ofOption]
  · rfl

private lemma range_next_usize_lt (a b c : Std.Usize)
    (hlt : a.val < b.val) (hc : c.val = a.val + 1) (hb : b.val < 2 ^ 32) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      (core.ops.range.Range.mk a b) =
    Result.ok (some a, core.ops.range.Range.mk c b) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize
  unfold core.iter.range.UScalarStep
  simp only [core.cmp.impls.PartialOrdUsize.lt, core.clone.impls.CloneUsize.clone,
    bind_ok, hlt, decide_true, ite_true]
  unfold core.iter.range.UScalarStep.forward_checked
  have hmax := usize_max_ge
  have h1 : (1#usize).val = 1 := by simp
  have hle : a.val + (1#usize).val ≤ UScalar.max .Usize := by omega
  simp only [hle, _root_.dite_true, bind_ok]
  congr 3
  apply UScalar.eq_of_val_eq
  change a.val + (1#usize).val = c.val
  omega

private lemma range_next_usize_ge (a b : Std.Usize) (hge : ¬(a.val < b.val)) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      (core.ops.range.Range.mk a b) =
    Result.ok (none, core.ops.range.Range.mk a b) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize
  unfold core.iter.range.UScalarStep
  simp [core.cmp.impls.PartialOrdUsize.lt, hge]

private lemma rev_range_next_usize_lt (a b c : Std.Usize)
    (hlt : a.val < b.val) (hc : c.val + 1 = b.val) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize)
      ⟨core.ops.range.Range.mk a b⟩ =
    Result.ok (some c, ⟨core.ops.range.Range.mk a c⟩) := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  unfold core.ops.range.Range.Insts.DoubleEndedIterator
  unfold core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back
  unfold core.iter.range.StepUsize core.iter.range.UScalarStep
  simp only [core.cmp.impls.PartialOrdUsize.lt, bind_ok, hlt, decide_true, ite_true]
  unfold core.iter.range.UScalarStep.backward_checked
  have h1 : (1#usize).val = 1 := by simp
  have hge : (1#usize).val ≤ b.val := by omega
  simp only [hge, _root_.dite_true, bind_ok]
  have heq : UScalar.ofNatCore (b.val - (1#usize).val) (by
      have := b.hBounds; simp [UScalarTy.numBits] at this ⊢; omega) = c := by
    apply UScalar.eq_of_val_eq
    change b.val - (1#usize).val = c.val
    omega
  rw [heq]
  rfl

private lemma rev_range_next_usize_ge (a b : Std.Usize) (hge : ¬(a.val < b.val)) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize)
      ⟨core.ops.range.Range.mk a b⟩ =
    Result.ok (none, ⟨core.ops.range.Range.mk a b⟩) := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  unfold core.ops.range.Range.Insts.DoubleEndedIterator
  unfold core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back
  unfold core.iter.range.StepUsize core.iter.range.UScalarStep
  simp [core.cmp.impls.PartialOrdUsize.lt, hge]

private lemma array4_index (w0 w1 w2 w3 : Std.U64) :
    Array.index_usize (Array.make 4#usize [w0, w1, w2, w3]) 0#usize = Result.ok w0 ∧
    Array.index_usize (Array.make 4#usize [w0, w1, w2, w3]) 1#usize = Result.ok w1 ∧
    Array.index_usize (Array.make 4#usize [w0, w1, w2, w3]) 2#usize = Result.ok w2 ∧
    Array.index_usize (Array.make 4#usize [w0, w1, w2, w3]) 3#usize = Result.ok w3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp [Array.index_usize, Array.make]

private lemma array4_update (w0 w1 w2 w3 v : Std.U64) :
    Array.update (Array.make 4#usize [w0, w1, w2, w3]) 0#usize v =
      Result.ok (Array.make 4#usize [v, w1, w2, w3]) ∧
    Array.update (Array.make 4#usize [w0, w1, w2, w3]) 1#usize v =
      Result.ok (Array.make 4#usize [w0, v, w2, w3]) ∧
    Array.update (Array.make 4#usize [w0, w1, w2, w3]) 2#usize v =
      Result.ok (Array.make 4#usize [w0, w1, v, w3]) ∧
    Array.update (Array.make 4#usize [w0, w1, w2, w3]) 3#usize v =
      Result.ok (Array.make 4#usize [w0, w1, w2, v]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp [Array.update, Array.make]

private lemma shift_word_right_spec (w0 w1 w2 w3 : Std.U64) :
    math.u256_math.U256Muldiv.shift_word_right
      { items := Array.make 4#usize [w0, w1, w2, w3] } =
    Result.ok { items := Array.make 4#usize [w1, w2, w3, 0#u64] } := by
  unfold math.u256_math.U256Muldiv.shift_word_right
  have hnew0 : math.u256_math.U256Muldiv.new 0#u128 0#u128 =
      Result.ok { items := Array.make 4#usize [0#u64, 0#u64, 0#u64, 0#u64] } := by
    obtain ⟨a0, a1, a2, a3, h, h0, h1, h2, h3⟩ := u256_new_spec 0#u128 0#u128
    have ha0 : a0 = 0#u64 := UScalar.eq_of_val_eq (by simpa using h0)
    have ha1 : a1 = 0#u64 := UScalar.eq_of_val_eq (by simpa using h1)
    have ha2 : a2 = 0#u64 := UScalar.eq_of_val_eq (by simpa using h2)
    have ha3 : a3 = 0#u64 := UScalar.eq_of_val_eq (by simpa using h3)
    subst ha0; subst ha1; subst ha2; subst ha3; exact h
  have hnum : math.u256_math.NUM_WORDS = 4#usize := by
    unfold math.u256_math.NUM_WORDS; rfl
  rw [hnew0, bind_ok, hnum]
  have hsub : (4#usize - 1#usize) = Result.ok 3#usize := by
    change UScalar.sub 4#usize 1#usize = Result.ok 3#usize
    simp [UScalar.sub]
    apply UScalar.eq_of_val_eq
    have := System.Platform.numBits_eq; cases this <;> simp [UScalar.val, *]
  rw [hsub, bind_ok]
  have hnext0 := range_next_usize_lt 0#usize 3#usize 1#usize (by simp) (by simp) (by simp)
  have hnext1 := range_next_usize_lt 1#usize 3#usize 2#usize (by simp) (by simp) (by simp)
  have hnext2 := range_next_usize_lt 2#usize 3#usize 3#usize (by simp) (by simp) (by simp)
  have hnext3 := range_next_usize_ge 3#usize 3#usize (by simp)
  have hadd0 : (0#usize + 1#usize) = Result.ok 1#usize := by
    obtain ⟨r, hr, hrv⟩ := usize_add_ok 0#usize 1#usize (by simp)
    rw [hr]; congr 1; exact UScalar.eq_of_val_eq (by simpa using hrv)
  have hadd1 : (1#usize + 1#usize) = Result.ok 2#usize := by
    obtain ⟨r, hr, hrv⟩ := usize_add_ok 1#usize 1#usize (by simp)
    rw [hr]; congr 1; exact UScalar.eq_of_val_eq (by simpa using hrv)
  have hadd2 : (2#usize + 1#usize) = Result.ok 3#usize := by
    obtain ⟨r, hr, hrv⟩ := usize_add_ok 2#usize 1#usize (by simp)
    rw [hr]; congr 1; exact UScalar.eq_of_val_eq (by simpa using hrv)
  unfold math.u256_math.U256Muldiv.shift_word_right_loop
  have hs0 : math.u256_math.U256Muldiv.shift_word_right_loop.body
      { items := Array.make 4#usize [w0, w1, w2, w3] }
      (core.ops.range.Range.mk 0#usize 3#usize)
      { items := Array.make 4#usize [0#u64, 0#u64, 0#u64, 0#u64] } =
      Result.ok (ControlFlow.cont (core.ops.range.Range.mk 1#usize 3#usize,
        { items := Array.make 4#usize [w1, 0#u64, 0#u64, 0#u64] })) := by
    simp [math.u256_math.U256Muldiv.shift_word_right_loop.body, hnext0, hadd0,
      (array4_index w0 w1 w2 w3).2.1, (array4_update 0#u64 0#u64 0#u64 0#u64 w1).1]
  have hs1 : math.u256_math.U256Muldiv.shift_word_right_loop.body
      { items := Array.make 4#usize [w0, w1, w2, w3] }
      (core.ops.range.Range.mk 1#usize 3#usize)
      { items := Array.make 4#usize [w1, 0#u64, 0#u64, 0#u64] } =
      Result.ok (ControlFlow.cont (core.ops.range.Range.mk 2#usize 3#usize,
        { items := Array.make 4#usize [w1, w2, 0#u64, 0#u64] })) := by
    simp [math.u256_math.U256Muldiv.shift_word_right_loop.body, hnext1, hadd1,
      (array4_index w0 w1 w2 w3).2.2.1, (array4_update w1 0#u64 0#u64 0#u64 w2).2.1]
  have hs2 : math.u256_math.U256Muldiv.shift_word_right_loop.body
      { items := Array.make 4#usize [w0, w1, w2, w3] }
      (core.ops.range.Range.mk 2#usize 3#usize)
      { items := Array.make 4#usize [w1, w2, 0#u64, 0#u64] } =
      Result.ok (ControlFlow.cont (core.ops.range.Range.mk 3#usize 3#usize,
        { items := Array.make 4#usize [w1, w2, w3, 0#u64] })) := by
    simp [math.u256_math.U256Muldiv.shift_word_right_loop.body, hnext2, hadd2,
      (array4_index w0 w1 w2 w3).2.2.2, (array4_update w1 w2 0#u64 0#u64 w3).2.2.1]
  have hs3 : math.u256_math.U256Muldiv.shift_word_right_loop.body
      { items := Array.make 4#usize [w0, w1, w2, w3] }
      (core.ops.range.Range.mk 3#usize 3#usize)
      { items := Array.make 4#usize [w1, w2, w3, 0#u64] } =
      Result.ok (ControlFlow.done { items := Array.make 4#usize [w1, w2, w3, 0#u64] }) := by
    unfold math.u256_math.U256Muldiv.shift_word_right_loop.body
    rw [hnext3, bind_ok]; rfl
  rw [loop_cont _ _ _ hs0, loop_cont _ _ _ hs1, loop_cont _ _ _ hs2, loop_done _ _ _ hs3]

private lemma u256_copy_spec (w0 w1 w2 w3 : Std.U64) :
    math.u256_math.U256Muldiv.copy
      { items := Array.make 4#usize [w0, w1, w2, w3] } =
    Result.ok { items := Array.make 4#usize [w0, w1, w2, w3] } := by
  unfold math.u256_math.U256Muldiv.copy
  simp [Array.repeat, Array.to_slice_mut, Array.to_slice,
    core.slice.Slice.copy_from_slice, Array.make, Array.from_slice, Slice.len, lift]

private lemma shift_right_96_spec (w0 w1 w2 w3 : Std.U64) :
    ∃ r0 r1 r2 r3 : Std.U64,
      math.u256_math.U256Muldiv.shift_right
        { items := Array.make 4#usize [w0, w1, w2, w3] } 96#u32 =
      Result.ok { items := Array.make 4#usize [r0, r1, r2, r3] } ∧
      r0.val + r1.val * 2 ^ 64 + r2.val * 2 ^ 128 + r3.val * 2 ^ 192 =
        (w0.val + w1.val * 2 ^ 64 + w2.val * 2 ^ 128 + w3.val * 2 ^ 192) / 2 ^ 96 := by
  unfold math.u256_math.U256Muldiv.shift_right
  have hnum : math.u256_math.NUM_WORDS = 4#usize := by
    unfold math.u256_math.NUM_WORDS; rfl
  have hres : math.u256_math.U64_RESOLUTION = 64#u32 := by
    unfold math.u256_math.U64_RESOLUTION; rfl
  rw [hnum, hres]
  simp only [lift, bind_ok]
  have hcast4 : UScalar.cast .U32 4#usize = 4#u32 := by
    apply UScalar.eq_of_val_eq
    rw [uscalar_cast_val, UScalarTy.numBits]
    simp
  rw [hcast4]
  have hmul : (64#u32 * 4#u32) = Result.ok 256#u32 := by
    change UScalar.mul 64#u32 4#u32 = Result.ok 256#u32
    simp [UScalar.mul]; rfl
  rw [hmul, bind_ok]
  have hlt256 : ¬(96#u32 ≥ 256#u32) := by decide
  simp only [hlt256, ite_false]
  rw [u256_copy_spec, bind_ok]
  -- loop0: 96 -> 32 -> done
  have hloop0 : math.u256_math.U256Muldiv.shift_right_loop0 96#u32
      { items := Array.make 4#usize [w0, w1, w2, w3] } =
      Result.ok (32#u32, { items := Array.make 4#usize [w1, w2, w3, 0#u64] }) := by
    unfold math.u256_math.U256Muldiv.shift_right_loop0
    have hl0a : math.u256_math.U256Muldiv.shift_right_loop0.body 96#u32
        { items := Array.make 4#usize [w0, w1, w2, w3] } =
        Result.ok (ControlFlow.cont (32#u32, { items := Array.make 4#usize [w1, w2, w3, 0#u64] })) := by
      unfold math.u256_math.U256Muldiv.shift_right_loop0.body
      rw [hres]
      have hge64 : (96#u32 ≥ 64#u32) := by decide
      simp only [hge64, ite_true]
      rw [shift_word_right_spec, bind_ok]
      have hsub32 : (96#u32 - 64#u32) = Result.ok 32#u32 := by
        change UScalar.sub 96#u32 64#u32 = Result.ok 32#u32
        simp [UScalar.sub]; rfl
      rw [hsub32, bind_ok]
    have hl0b : math.u256_math.U256Muldiv.shift_right_loop0.body 32#u32
        { items := Array.make 4#usize [w1, w2, w3, 0#u64] } =
        Result.ok (ControlFlow.done (32#u32, { items := Array.make 4#usize [w1, w2, w3, 0#u64] })) := by
      unfold math.u256_math.U256Muldiv.shift_right_loop0.body
      rw [hres]
      have hlt64 : ¬(32#u32 ≥ 64#u32) := by decide
      simp only [hlt64, ite_false]
    rw [loop_cont _ _ _ hl0a, loop_done _ _ _ hl0b]
  rw [hloop0, bind_ok]
  change ∃ r0 r1 r2 r3, (if 32#u32 = 0#u32 then _ else _) = _ ∧ _
  have hne0 : ¬(32#u32 = 0#u32) := by decide
  simp only [hne0, ite_false]
  have hsub4 : (4#usize - 1#usize) = Result.ok 3#usize := by
    change UScalar.sub 4#usize 1#usize = Result.ok 3#usize
    simp [UScalar.sub]
    apply UScalar.eq_of_val_eq
    have := System.Platform.numBits_eq; cases this <;> simp [UScalar.val, *]
  rw [hsub4, bind_ok]
  -- loop1: 3 iterations (i = 0, 1, 2)
  have hsub64_32 : (64#u32 - 32#u32) = Result.ok 32#u32 := by
    change UScalar.sub 64#u32 32#u32 = Result.ok 32#u32
    simp [UScalar.sub]; rfl
  obtain ⟨w1_r, hw1_r, hw1_rv⟩ := u64_shr_32 w1
  obtain ⟨w2_l, hw2_l, hw2_lv⟩ := u64_shl_32 w2
  obtain ⟨w2_r, hw2_r, hw2_rv⟩ := u64_shr_32 w2
  obtain ⟨w3_l, hw3_l, hw3_lv⟩ := u64_shl_32 w3
  obtain ⟨w3_r, hw3_r, hw3_rv⟩ := u64_shr_32 w3
  obtain ⟨z_l, hz_l, hz_lv⟩ := u64_shl_32 0#u64
  obtain ⟨z_r, hz_r, hz_rv⟩ := u64_shr_32 0#u64
  have hnext0 := range_next_usize_lt 0#usize 3#usize 1#usize (by simp) (by simp) (by simp)
  have hnext1 := range_next_usize_lt 1#usize 3#usize 2#usize (by simp) (by simp) (by simp)
  have hnext2 := range_next_usize_lt 2#usize 3#usize 3#usize (by simp) (by simp) (by simp)
  have hnext3 := range_next_usize_ge 3#usize 3#usize (by simp)
  have hadd0 : (0#usize + 1#usize) = Result.ok 1#usize := by
    obtain ⟨r, hr, hrv⟩ := usize_add_ok 0#usize 1#usize (by simp)
    rw [hr]; congr 1; exact UScalar.eq_of_val_eq (by simpa using hrv)
  have hadd1 : (1#usize + 1#usize) = Result.ok 2#usize := by
    obtain ⟨r, hr, hrv⟩ := usize_add_ok 1#usize 1#usize (by simp)
    rw [hr]; congr 1; exact UScalar.eq_of_val_eq (by simpa using hrv)
  have hadd2 : (2#usize + 1#usize) = Result.ok 3#usize := by
    obtain ⟨r, hr, hrv⟩ := usize_add_ok 2#usize 1#usize (by simp)
    rw [hr]; congr 1; exact UScalar.eq_of_val_eq (by simpa using hrv)
  have hloop1 : math.u256_math.U256Muldiv.shift_right_loop1
      (core.ops.range.Range.mk 0#usize 3#usize) 32#u32
      { items := Array.make 4#usize [w1, w2, w3, 0#u64] } =
      Result.ok { items := Array.make 4#usize [w1_r ||| w2_l, w2_r ||| w3_l, w3_r ||| z_l, 0#u64] } := by
    unfold math.u256_math.U256Muldiv.shift_right_loop1
    have hb0 : math.u256_math.U256Muldiv.shift_right_loop1.body 32#u32
        (core.ops.range.Range.mk 0#usize 3#usize)
        { items := Array.make 4#usize [w1, w2, w3, 0#u64] } =
        Result.ok (ControlFlow.cont (core.ops.range.Range.mk 1#usize 3#usize,
          { items := Array.make 4#usize [w1_r ||| w2_l, w2, w3, 0#u64] })) := by
      simp [math.u256_math.U256Muldiv.shift_right_loop1.body, hnext0,
        (array4_index w1 w2 w3 0#u64).1, hw1_r, hadd0,
        (array4_index w1 w2 w3 0#u64).2.1, hres, hsub64_32, hw2_l, lift,
        (array4_update w1 w2 w3 0#u64 (w1_r ||| w2_l)).1]
    have hb1 : math.u256_math.U256Muldiv.shift_right_loop1.body 32#u32
        (core.ops.range.Range.mk 1#usize 3#usize)
        { items := Array.make 4#usize [w1_r ||| w2_l, w2, w3, 0#u64] } =
        Result.ok (ControlFlow.cont (core.ops.range.Range.mk 2#usize 3#usize,
          { items := Array.make 4#usize [w1_r ||| w2_l, w2_r ||| w3_l, w3, 0#u64] })) := by
      simp [math.u256_math.U256Muldiv.shift_right_loop1.body, hnext1,
        (array4_index (w1_r ||| w2_l) w2 w3 0#u64).2.1, hw2_r, hadd1,
        (array4_index (w1_r ||| w2_l) w2 w3 0#u64).2.2.1, hres, hsub64_32, hw3_l, lift,
        (array4_update (w1_r ||| w2_l) w2 w3 0#u64 (w2_r ||| w3_l)).2.1]
    have hb2 : math.u256_math.U256Muldiv.shift_right_loop1.body 32#u32
        (core.ops.range.Range.mk 2#usize 3#usize)
        { items := Array.make 4#usize [w1_r ||| w2_l, w2_r ||| w3_l, w3, 0#u64] } =
        Result.ok (ControlFlow.cont (core.ops.range.Range.mk 3#usize 3#usize,
          { items := Array.make 4#usize [w1_r ||| w2_l, w2_r ||| w3_l, w3_r ||| z_l, 0#u64] })) := by
      simp [math.u256_math.U256Muldiv.shift_right_loop1.body, hnext2,
        (array4_index (w1_r ||| w2_l) (w2_r ||| w3_l) w3 0#u64).2.2.1, hw3_r, hadd2,
        (array4_index (w1_r ||| w2_l) (w2_r ||| w3_l) w3 0#u64).2.2.2, hres, hsub64_32, hz_l, lift,
        (array4_update (w1_r ||| w2_l) (w2_r ||| w3_l) w3 0#u64 (w3_r ||| z_l)).2.2.1]
    have hb3 : math.u256_math.U256Muldiv.shift_right_loop1.body 32#u32
        (core.ops.range.Range.mk 3#usize 3#usize)
        { items := Array.make 4#usize [w1_r ||| w2_l, w2_r ||| w3_l, w3_r ||| z_l, 0#u64] } =
        Result.ok (ControlFlow.done { items := Array.make 4#usize [w1_r ||| w2_l, w2_r ||| w3_l, w3_r ||| z_l, 0#u64] }) := by
      unfold math.u256_math.U256Muldiv.shift_right_loop1.body
      rw [hnext3, bind_ok]; rfl
    rw [loop_cont _ _ _ hb0, loop_cont _ _ _ hb1, loop_cont _ _ _ hb2, loop_done _ _ _ hb3]
  rw [hloop1, bind_ok, (array4_index (w1_r ||| w2_l) (w2_r ||| w3_l) (w3_r ||| z_l) 0#u64).2.2.2, bind_ok,
      hz_r, bind_ok, (array4_update (w1_r ||| w2_l) (w2_r ||| w3_l) (w3_r ||| z_l) 0#u64 z_r).2.2.2, bind_ok]
  refine ⟨w1_r ||| w2_l, w2_r ||| w3_l, w3_r ||| z_l, z_r, rfl, ?_⟩
  have hw0_lt := u64_lt w0
  have hw1_lt := u64_lt w1
  have hw2_lt := u64_lt w2
  have hw3_lt := u64_lt w3
  have hr0 : (w1_r ||| w2_l).val = (w2.val % 2 ^ 32) * 2 ^ 32 + w1.val / 2 ^ 32 := by
    rw [UScalar.val_or, Nat.or_comm, hw2_lv, hw1_rv]
    exact nat_or_mul_two_pow (by omega)
  have hr1 : (w2_r ||| w3_l).val = (w3.val % 2 ^ 32) * 2 ^ 32 + w2.val / 2 ^ 32 := by
    rw [UScalar.val_or, Nat.or_comm, hw3_lv, hw2_rv]
    exact nat_or_mul_two_pow (by omega)
  have hr2 : (w3_r ||| z_l).val = w3.val / 2 ^ 32 := by
    rw [UScalar.val_or, hw3_rv, show z_l.val = 0 by simpa using hz_lv]; simp
  have hr3 : z_r.val = 0 := by simpa using hz_rv
  rw [hr0, hr1, hr2, hr3]
  have hrem : w0.val + (w1.val % 2 ^ 32) * 2 ^ 64 < 2 ^ 96 := by omega
  have hw1d : w1.val = (w1.val / 2 ^ 32) * 2 ^ 32 + w1.val % 2 ^ 32 := by omega
  have hw2d : w2.val = (w2.val / 2 ^ 32) * 2 ^ 32 + w2.val % 2 ^ 32 := by omega
  have hw3d : w3.val = (w3.val / 2 ^ 32) * 2 ^ 32 + w3.val % 2 ^ 32 := by omega
  have heq : w0.val + w1.val * 2 ^ 64 + w2.val * 2 ^ 128 + w3.val * 2 ^ 192 =
      (w0.val + (w1.val % 2 ^ 32) * 2 ^ 64) +
      2 ^ 96 * (((w2.val % 2 ^ 32) * 2 ^ 32 + w1.val / 2 ^ 32) +
        ((w3.val % 2 ^ 32) * 2 ^ 32 + w2.val / 2 ^ 32) * 2 ^ 64 +
        (w3.val / 2 ^ 32) * 2 ^ 128 + 0 * 2 ^ 192) := by
    have hpoly : ∀ (B a b1 b2 c1 c2 d1 d2 : Nat),
        a + (b1 * B + b2) * B ^ 2 + (c1 * B + c2) * B ^ 4 + (d1 * B + d2) * B ^ 6 =
        (a + b2 * B ^ 2) + B ^ 3 * ((c2 * B + b1) + (d2 * B + c1) * B ^ 2 + d1 * B ^ 4 + 0 * B ^ 6) := by
      intro B a b1 b2 c1 c2 d1 d2; ring
    have hinst := hpoly (2 ^ 32) w0.val (w1.val / 2 ^ 32) (w1.val % 2 ^ 32)
      (w2.val / 2 ^ 32) (w2.val % 2 ^ 32) (w3.val / 2 ^ 32) (w3.val % 2 ^ 32)
    have hp2 : (2 ^ 32 : Nat) ^ 2 = 2 ^ 64 := by rw [← pow_mul]
    have hp3 : (2 ^ 32 : Nat) ^ 3 = 2 ^ 96 := by rw [← pow_mul]
    have hp4 : (2 ^ 32 : Nat) ^ 4 = 2 ^ 128 := by rw [← pow_mul]
    have hp6 : (2 ^ 32 : Nat) ^ 6 = 2 ^ 192 := by rw [← pow_mul]
    rw [← hw1d, ← hw2d, ← hw3d, hp2, hp3, hp4, hp6] at hinst
    exact hinst
  rw [heq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hrem, Nat.zero_add]

private lemma try_into_u128_spec (w0 w1 : Std.U64) :
    ∃ r : Std.U128,
      math.u256_math.U256Muldiv.try_into_u128
        { items := Array.make 4#usize [w0, w1, 0#u64, 0#u64] } =
      Result.ok (core.result.Result.Ok r) ∧
      r.val = w0.val + w1.val * 2 ^ 64 := by
  have hnw : ∃ k : Std.Usize,
      math.u256_math.U256Muldiv.num_words
        { items := Array.make 4#usize [w0, w1, 0#u64, 0#u64] } = Result.ok k ∧
      k.val ≤ 2 := by
    unfold math.u256_math.U256Muldiv.num_words
    simp only [lift, bind_ok]
    have hlen4' : (Array.to_slice (Array.make 4#usize [w0, w1, 0#u64, 0#u64])).len = 4#usize := by
      apply UScalar.eq_of_val_eq
      simp [Array.to_slice, Slice.len, Array.make]
    have hrev : core.iter.traits.iterator.Iterator.rev.trait_default
        (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
        (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize)
        (core.ops.range.Range.mk 0#usize 4#usize) =
        Result.ok ⟨core.ops.range.Range.mk 0#usize 4#usize⟩ := rfl
    have hr3 := rev_range_next_usize_lt 0#usize 4#usize 3#usize (by simp) (by simp)
    have hr2 := rev_range_next_usize_lt 0#usize 3#usize 2#usize (by simp) (by simp)
    have hr1 := rev_range_next_usize_lt 0#usize 2#usize 1#usize (by simp) (by simp)
    have hr0 := rev_range_next_usize_lt 0#usize 1#usize 0#usize (by simp) (by simp)
    have hre := rev_range_next_usize_ge 0#usize 0#usize (by simp)
    rw [hlen4', hrev, bind_ok]
    unfold math.u256_math.U256Muldiv.num_words_loop
    have hn3 : math.u256_math.U256Muldiv.num_words_loop.body (Array.make 4#usize [w0, w1, 0#u64, 0#u64])
        ⟨core.ops.range.Range.mk 0#usize 4#usize⟩ =
        Result.ok (ControlFlow.cont ⟨core.ops.range.Range.mk 0#usize 3#usize⟩) := by
      simp [math.u256_math.U256Muldiv.num_words_loop.body, hr3, (array4_index w0 w1 0#u64 0#u64).2.2.2]
    have hn2 : math.u256_math.U256Muldiv.num_words_loop.body (Array.make 4#usize [w0, w1, 0#u64, 0#u64])
        ⟨core.ops.range.Range.mk 0#usize 3#usize⟩ =
        Result.ok (ControlFlow.cont ⟨core.ops.range.Range.mk 0#usize 2#usize⟩) := by
      simp [math.u256_math.U256Muldiv.num_words_loop.body, hr2, (array4_index w0 w1 0#u64 0#u64).2.2.1]
    rw [loop_cont _ _ _ hn3, loop_cont _ _ _ hn2]
    by_cases hw1 : w1 = 0#u64
    · subst hw1
      have hn1 : math.u256_math.U256Muldiv.num_words_loop.body (Array.make 4#usize [w0, 0#u64, 0#u64, 0#u64])
          ⟨core.ops.range.Range.mk 0#usize 2#usize⟩ =
          Result.ok (ControlFlow.cont ⟨core.ops.range.Range.mk 0#usize 1#usize⟩) := by
        simp [math.u256_math.U256Muldiv.num_words_loop.body, hr1, (array4_index w0 0#u64 0#u64 0#u64).2.1]
      rw [loop_cont _ _ _ hn1]
      by_cases hw0 : w0 = 0#u64
      · subst hw0
        have hn0 : math.u256_math.U256Muldiv.num_words_loop.body (Array.make 4#usize [0#u64, 0#u64, 0#u64, 0#u64])
            ⟨core.ops.range.Range.mk 0#usize 1#usize⟩ =
            Result.ok (ControlFlow.cont ⟨core.ops.range.Range.mk 0#usize 0#usize⟩) := by
          simp [math.u256_math.U256Muldiv.num_words_loop.body, hr0, (array4_index 0#u64 0#u64 0#u64 0#u64).1]
        have hne : math.u256_math.U256Muldiv.num_words_loop.body (Array.make 4#usize [0#u64, 0#u64, 0#u64, 0#u64])
            ⟨core.ops.range.Range.mk 0#usize 0#usize⟩ = Result.ok (ControlFlow.done 0#usize) := by
          simp [math.u256_math.U256Muldiv.num_words_loop.body, hre]
        rw [loop_cont _ _ _ hn0, loop_done _ _ _ hne]
        exact ⟨0#usize, rfl, by simp⟩
      · obtain ⟨r, hr, hrv⟩ := usize_add_ok 0#usize 1#usize (by simp)
        have hw0_ne : w0.val ≠ 0 := fun h => hw0 (UScalar.eq_of_val_eq h)
        have hn0 : math.u256_math.U256Muldiv.num_words_loop.body (Array.make 4#usize [w0, 0#u64, 0#u64, 0#u64])
            ⟨core.ops.range.Range.mk 0#usize 1#usize⟩ = Result.ok (ControlFlow.done r) := by
          simp [math.u256_math.U256Muldiv.num_words_loop.body, hr0, (array4_index w0 0#u64 0#u64 0#u64).1, hw0_ne, hr]
        rw [loop_done _ _ _ hn0]
        exact ⟨r, rfl, by simp [hrv]⟩
    · obtain ⟨r, hr, hrv⟩ := usize_add_ok 1#usize 1#usize (by simp)
      have hw1_ne : w1.val ≠ 0 := fun h => hw1 (UScalar.eq_of_val_eq h)
      have hn1 : math.u256_math.U256Muldiv.num_words_loop.body (Array.make 4#usize [w0, w1, 0#u64, 0#u64])
          ⟨core.ops.range.Range.mk 0#usize 2#usize⟩ = Result.ok (ControlFlow.done r) := by
        simp [math.u256_math.U256Muldiv.num_words_loop.body, hr1, (array4_index w0 w1 0#u64 0#u64).2.1, hw1_ne, hr]
      rw [loop_done _ _ _ hn1]
      exact ⟨r, rfl, by simpa using hrv.le⟩
  unfold math.u256_math.U256Muldiv.try_into_u128
  obtain ⟨k, hkw, hkle⟩ := hnw
  rw [hkw, bind_ok]
  have hngt : ¬(k > 2#usize) := by
    intro hgt
    have : (2#usize).val < k.val := hgt
    have : (2#usize).val = 2 := by simp
    omega
  simp only [hngt, ite_false]
  rw [(array4_index w0 w1 0#u64 0#u64).2.1, bind_ok, lift, bind_ok]
  have hres : math.u256_math.U64_RESOLUTION = 64#u32 := by
    unfold math.u256_math.U64_RESOLUTION; rfl
  rw [hres]
  obtain ⟨shl_r, hshl, hshl_v⟩ := u128_shl_u32 (UScalar.cast .U128 w1) 64#u32 (by decide)
  rw [hshl, bind_ok, (array4_index w0 w1 0#u64 0#u64).1, bind_ok, lift, bind_ok, lift, bind_ok]
  refine ⟨shl_r ||| UScalar.cast .U128 w0, rfl, ?_⟩
  have hw0_lt := u64_lt w0
  have hw1_lt := u64_lt w1
  have hc1 : (UScalar.cast .U128 w1).val = w1.val := by
    rw [uscalar_cast_val, UScalarTy.numBits, Nat.mod_eq_of_lt (by omega)]
  have hc0 : (UScalar.cast .U128 w0).val = w0.val := by
    rw [uscalar_cast_val, UScalarTy.numBits, Nat.mod_eq_of_lt (by omega)]
  have hshl_eq : shl_r.val = w1.val * 2 ^ 64 := by
    rw [hshl_v, hc1, show (64#u32).val = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [UScalar.val_or, hshl_eq, hc0, nat_or_mul_two_pow hw0_lt, Nat.add_comm]

private lemma result_unwrap_ok {T E : Type _} (inst : core.fmt.Debug E) (x : T) :
    core.result.Result.unwrap inst (core.result.Result.Ok x) = Result.ok x := rfl

private lemma r2_r3_zero_of_lt {r0 r1 r2 r3 : Std.U64} {m : Nat}
    (hsum : r0.val + r1.val * 2 ^ 64 + r2.val * 2 ^ 128 + r3.val * 2 ^ 192 = m)
    (hfit : m < 2 ^ 128) : r2 = 0#u64 ∧ r3 = 0#u64 := by
  have hpow : (2 ^ 128 : Nat) ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) (by decide)
  constructor
  · apply UScalar.eq_of_val_eq
    change r2.val = 0
    rcases Nat.eq_zero_or_pos r2.val with h | h
    · exact h
    · exfalso
      have h1 : 2 ^ 128 ≤ r2.val * 2 ^ 128 := Nat.le_mul_of_pos_left _ h
      have h2 : r2.val * 2 ^ 128 ≤ m := by
        rw [← hsum]; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
      exact Nat.not_lt.mpr (Nat.le_trans h1 h2) hfit
  · apply UScalar.eq_of_val_eq
    change r3.val = 0
    rcases Nat.eq_zero_or_pos r3.val with h | h
    · exact h
    · exfalso
      have h1 : 2 ^ 192 ≤ r3.val * 2 ^ 192 := Nat.le_mul_of_pos_left _ h
      have h2 : r3.val * 2 ^ 192 ≤ m := by
        rw [← hsum]; exact Nat.le_add_left _ _
      exact Nat.not_lt.mpr (Nat.le_trans hpow (Nat.le_trans h1 h2)) hfit

private lemma mul_shift_96_bind {n0 n1 r : Std.U128} {u1 u2 : math.u256_math.U256Muldiv}
    (h1 : math.u256_math.mul_u256 n0 n1 = Result.ok u1)
    (h2 : math.u256_math.U256Muldiv.shift_right u1 96#u32 = Result.ok u2)
    (h3 : math.u256_math.U256Muldiv.try_into_u128 u2 = Result.ok (core.result.Result.Ok r)) :
    math.tick_math.mul_shift_96 n0 n1 = Result.ok r := by
  unfold math.tick_math.mul_shift_96
  rw [h1, bind_ok, h2, bind_ok, h3, bind_ok, result_unwrap_ok]

private lemma mul_shift_96_val_helper {r0 r1 : Std.U64} {rv m : Nat}
    (hrv : rv = r0.val + r1.val * 2 ^ 64)
    (hshrv : r0.val + r1.val * 2 ^ 64 + (0#u64).val * 2 ^ 128 + (0#u64).val * 2 ^ 192 = m) :
    rv = m := by
  have hz : (0#u64).val = 0 := by simp
  rw [hz, Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero] at hshrv
  exact hrv.trans hshrv

private lemma mul_shift_96_spec (n0 n1 : Std.U128)
    (hfit : (n0.val * n1.val) / 2 ^ 96 < 2 ^ 128) :
    ∃ r : Std.U128,
      math.tick_math.mul_shift_96 n0 n1 = Result.ok r ∧
      r.val = (n0.val * n1.val) / 2 ^ 96 := by
  obtain ⟨w0, w1, w2, w3, hmul, hmulv⟩ := mul_u256_spec n0 n1
  obtain ⟨r0, r1, r2, r3, hshr, hshrv⟩ := shift_right_96_spec w0 w1 w2 w3
  rw [hmulv] at hshrv
  obtain ⟨hr2, hr3⟩ := r2_r3_zero_of_lt hshrv hfit
  subst hr2; subst hr3
  obtain ⟨r, htry, hrv⟩ := try_into_u128_spec r0 r1
  exact ⟨r, mul_shift_96_bind hmul hshr htry, mul_shift_96_val_helper hrv hshrv⟩


/-! ## Section 2b: Bounds on sqrt_price_from_tick_index and strict monotonicity -/

private lemma bernoulli_rat {x : Rat} (hx : -1 ≤ x) : ∀ n : Nat, 1 + (n : Rat) * x ≤ (1 + x) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := bernoulli_rat hx n
    have h1 : 0 ≤ 1 + x := by linarith
    have hmul := mul_le_mul_of_nonneg_right ih h1
    have hsq : 0 ≤ (n : Rat) * x ^ 2 := by positivity
    push_cast
    rw [pow_succ]
    nlinarith

private lemma y_pow_443636_lt :
    (1 + 1 / 10 ^ 6 : Rat) * y ^ (443636 : Nat) < (2 : Rat) ^ (64 : Nat) := by
  have hbr := y_bridge.1
  have hpos_l : (0 : Rat) ≤ y ^ (227141824 : Int) := zpow_nonneg (le_of_lt y_pos) _
  have hpow64 : (y ^ (227141824 : Int)) ^ (64 : Nat) < ((2 : Rat) ^ (32768 : Int)) ^ (64 : Nat) :=
    pow_lt_pow_left₀ hbr hpos_l (by norm_num)
  have hlhs : (y ^ (227141824 : Int)) ^ (64 : Nat) = (y ^ (443636 : Nat)) ^ (32768 : Nat) * y ^ (12288 : Nat) := by
    change (y ^ (227141824 : Nat)) ^ (64 : Nat) = _
    rw [← pow_mul, ← pow_mul, ← pow_add]
  have hrhs : ((2 : Rat) ^ (32768 : Int)) ^ (64 : Nat) = ((2 : Rat) ^ (64 : Nat)) ^ (32768 : Nat) := by
    change ((2 : Rat) ^ (32768 : Nat)) ^ (64 : Nat) = _
    rw [← pow_mul, ← pow_mul]
  rw [hlhs, hrhs] at hpow64
  have hy12288 : (2 : Rat) ≤ y ^ (12288 : Nat) := by
    have hb := bernoulli_rat (x := 1 / 10000) (by norm_num) 12288
    have hy1 : y = 1 + 1 / 10000 := by norm_num [y]
    rw [hy1]
    exact le_trans (by norm_num) hb
  have h1p : ((1 + 1 / 10 ^ 6 : Rat)) ^ (32768 : Nat) ≤ (2 : Rat) := by
    have hinv : (1 / 2 : Rat) ≤ (1 - 1 / 10 ^ 6 : Rat) ^ (32768 : Nat) := by
      have hb := bernoulli_rat (x := -(1 / 10 ^ 6 : Rat)) (by norm_num) 32768
      have heq : (1 - 1 / 10 ^ 6 : Rat) = 1 + -(1 / 10 ^ 6 : Rat) := by ring
      rw [heq]
      exact le_trans (by norm_num) hb
    have hprod : ((1 + 1 / 10 ^ 6 : Rat) * (1 - 1 / 10 ^ 6 : Rat)) ^ (32768 : Nat) ≤ 1 := by
      have hle1 : (1 + 1 / 10 ^ 6 : Rat) * (1 - 1 / 10 ^ 6 : Rat) ≤ 1 := by norm_num
      have hnn : (0 : Rat) ≤ (1 + 1 / 10 ^ 6 : Rat) * (1 - 1 / 10 ^ 6 : Rat) := by norm_num
      exact pow_le_one₀ hnn hle1
    rw [mul_pow] at hprod
    have hpos_a : (0 : Rat) ≤ ((1 + 1 / 10 ^ 6 : Rat)) ^ (32768 : Nat) :=
      pow_nonneg (by norm_num) _
    have hhalf : ((1 + 1 / 10 ^ 6 : Rat)) ^ (32768 : Nat) * (1 / 2 : Rat) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hinv hpos_a) hprod
    have hmul2 := mul_le_mul_of_nonneg_right hhalf (by norm_num : (0 : Rat) ≤ 2)
    have hl : ((1 + 1 / 10 ^ 6 : Rat)) ^ (32768 : Nat) * (1 / 2 : Rat) * 2 =
        ((1 + 1 / 10 ^ 6 : Rat)) ^ (32768 : Nat) := by
      rw [mul_assoc]; norm_num
    rw [hl] at hmul2
    exact le_trans hmul2 (by norm_num)
  have hy_nn : (0 : Rat) ≤ (y ^ (443636 : Nat)) ^ (32768 : Nat) :=
    pow_nonneg (pow_nonneg (le_of_lt y_pos) _) _
  have hlt_pow : ((1 + 1 / 10 ^ 6 : Rat) * y ^ (443636 : Nat)) ^ (32768 : Nat) <
      ((2 : Rat) ^ (64 : Nat)) ^ (32768 : Nat) := by
    rw [mul_pow]
    calc ((1 + 1 / 10 ^ 6 : Rat)) ^ (32768 : Nat) * (y ^ (443636 : Nat)) ^ (32768 : Nat)
        ≤ (2 : Rat) * (y ^ (443636 : Nat)) ^ (32768 : Nat) :=
          mul_le_mul_of_nonneg_right h1p hy_nn
      _ ≤ y ^ (12288 : Nat) * (y ^ (443636 : Nat)) ^ (32768 : Nat) :=
          mul_le_mul_of_nonneg_right hy12288 hy_nn
      _ = (y ^ (443636 : Nat)) ^ (32768 : Nat) * y ^ (12288 : Nat) := by ring
      _ < ((2 : Rat) ^ (64 : Nat)) ^ (32768 : Nat) := hpow64
  by_contra hge
  have hge' : (2 : Rat) ^ (64 : Nat) ≤ (1 + 1 / 10 ^ 6 : Rat) * y ^ (443636 : Nat) :=
    le_of_not_gt hge
  have hge_pow : ((2 : Rat) ^ (64 : Nat)) ^ (32768 : Nat) ≤
      ((1 + 1 / 10 ^ 6 : Rat) * y ^ (443636 : Nat)) ^ (32768 : Nat) :=
    pow_le_pow_left₀ (by norm_num) hge' _
  exact not_lt.mpr hge_pow hlt_pow

private lemma y_pow_le_443636 {t : Nat} (ht : t ≤ 443636) :
    y ^ t ≤ y ^ (443636 : Nat) :=
  pow_le_pow_right₀ (le_of_lt y_gt_one) ht

private lemma i32_and_bit_ne_zero (t m : Std.I32) (k : Nat)
    (ht0 : 0 ≤ t.val) (hk : k < 31) (hm : m.val = (2 ^ k : Nat)) :
    ((t &&& m) != 0#i32) = true ↔ t.val.toNat.testBit k = true := by
  have hlt : (2 ^ k : Nat) < 2 ^ 31 := Nat.pow_lt_pow_right (by omega) hk
  have ht_lt : t.val < 2 ^ 31 := by
    have := t.hBounds; simp [IScalarTy.numBits] at this; omega
  have ht_bv : t.bv.toNat = t.val.toNat := by
    have h1 : t.bv.toInt = t.val := rfl
    rw [BitVec.toInt_eq_toNat_cond] at h1
    have h2 : 2 * t.bv.toNat < 2 ^ 32 := by
      by_contra hge
      have hneg : t.val < 0 := by
        simp only [hge, ite_false] at h1
        have := t.bv.isLt; omega
      omega
    simp only [h2, ite_true] at h1
    omega
  have hm_bv : m.bv.toNat = 2 ^ k := by
    have h1 : m.bv.toInt = m.val := rfl
    rw [BitVec.toInt_eq_toNat_cond] at h1
    have h2 : 2 * m.bv.toNat < 2 ^ 32 := by
      by_contra hge
      have hneg : m.val < 0 := by
        simp only [hge, ite_false] at h1
        have := m.bv.isLt; omega
      have hnn : (0 : Int) ≤ m.val := by rw [hm]; exact Int.natCast_nonneg _
      omega
    simp only [h2, ite_true] at h1
    omega
  have hand_bv : (t &&& m).bv.toNat = t.val.toNat &&& 2 ^ k := by
    change (t.bv &&& m.bv).toNat = t.val.toNat &&& 2 ^ k
    rw [BitVec.toNat_and, ht_bv, hm_bv]
  have hne : ((t &&& m) != 0#i32) = true ↔ (t &&& m).bv.toNat ≠ 0 := by
    rw [bne_iff_ne]
    constructor
    · intro h heq
      apply h
      cases htm : t &&& m with
      | mk bv =>
        rw [htm] at heq
        change bv.toNat = 0 at heq
        have hbv : bv = (0#i32).bv := BitVec.eq_of_toNat_eq heq
        subst hbv; rfl
    · intro h heq
      apply h
      rw [heq]; rfl
  rw [hne, hand_bv]
  constructor
  · intro h
    by_contra htb
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hik : k = i
    · subst hik; simp [Bool.eq_false_iff.mpr htb]
    · simp [hik]
  · intro htb h0
    have := congrArg (fun x => x.testBit k) h0
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit] at this
    simp [htb] at this

private lemma pos_tick_step {ratio : Std.U128} {c : Std.U128} {k t_acc : Nat} {a_lo a_hi : Rat}
    (ht : t_acc + 2 ^ k ≤ 443636)
    (halo : (1 - 1 / 10 ^ 7 : Rat) ≤ a_lo) (hahi0 : 0 < a_hi) (hahi : a_hi ≤ (1 + 1 / 10 ^ 7 : Rat))
    (hlo : a_lo * (2 : Rat) ^ 192 * y ^ t_acc ≤ (ratio.val : Rat) ^ 2)
    (hhi : (ratio.val : Rat) ^ 2 ≤ a_hi * (2 : Rat) ^ 192 * y ^ t_acc)
    (hc : ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (2 ^ k) ≤ ((c.val : Rat) / (2 : Rat) ^ 96) ^ 2 ∧
          ((c.val : Rat) / (2 : Rat) ^ 96) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (2 ^ k)) :
    ∃ r : Std.U128,
      math.tick_math.mul_shift_96 ratio c = Result.ok r ∧
      a_lo * ((10 ^ 10 - 2 : Rat) / 10 ^ 10) * (2 : Rat) ^ 192 * y ^ (t_acc + 2 ^ k) ≤ (r.val : Rat) ^ 2 ∧
      (r.val : Rat) ^ 2 ≤ a_hi * ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * (2 : Rat) ^ 192 * y ^ (t_acc + 2 ^ k) := by
  have hy_nn : (0 : Rat) ≤ y ^ t_acc := pow_nonneg (le_of_lt y_pos) _
  have hyk_nn : (0 : Rat) ≤ y ^ (2 ^ k) := pow_nonneg (le_of_lt y_pos) _
  have halo_pos : (0 : Rat) < a_lo := by linarith
  have hahi_pos : (0 : Rat) < a_hi := hahi0
  have hprod_hi : (((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 96) ^ 2 ≤
      a_hi * ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * (2 : Rat) ^ 192 * y ^ (t_acc + 2 ^ k) := by
    have hmul : (ratio.val : Rat) ^ 2 * ((c.val : Rat) / (2 : Rat) ^ 96) ^ 2 ≤
        (a_hi * (2 : Rat) ^ 192 * y ^ t_acc) * (((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (2 ^ k)) :=
      mul_le_mul hhi hc.2 (by positivity) (by positivity)
    calc (((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 96) ^ 2
        = (ratio.val : Rat) ^ 2 * ((c.val : Rat) / (2 : Rat) ^ 96) ^ 2 := by ring
      _ ≤ (a_hi * (2 : Rat) ^ 192 * y ^ t_acc) * (((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (2 ^ k)) := hmul
      _ = a_hi * ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * (2 : Rat) ^ 192 * y ^ (t_acc + 2 ^ k) := by
          rw [pow_add]; ring
  have hprod_lo : a_lo * ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * (2 : Rat) ^ 192 * y ^ (t_acc + 2 ^ k) ≤
      (((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 96) ^ 2 := by
    have hmul : (a_lo * (2 : Rat) ^ 192 * y ^ t_acc) * (((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (2 ^ k)) ≤
        (ratio.val : Rat) ^ 2 * ((c.val : Rat) / (2 : Rat) ^ 96) ^ 2 :=
      mul_le_mul hlo hc.1 (by positivity) (by positivity)
    calc a_lo * ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * (2 : Rat) ^ 192 * y ^ (t_acc + 2 ^ k)
        = (a_lo * (2 : Rat) ^ 192 * y ^ t_acc) * (((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (2 ^ k)) := by
          rw [pow_add]; ring
      _ ≤ (ratio.val : Rat) ^ 2 * ((c.val : Rat) / (2 : Rat) ^ 96) ^ 2 := hmul
      _ = (((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 96) ^ 2 := by ring
  have hfit : (ratio.val * c.val) / 2 ^ 96 < 2 ^ 128 := by
    have hq_lt : (((ratio.val * c.val) / 2 ^ 96 : Nat) : Rat) ^ 2 < ((2 ^ 128 : Nat) : Rat) ^ 2 := by
      have hdiv_le : (((ratio.val * c.val) / 2 ^ 96 : Nat) : Rat) ≤
          ((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 96 := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self (ratio.val * c.val) (2 ^ 96)
      have hsq_le : (((ratio.val * c.val) / 2 ^ 96 : Nat) : Rat) ^ 2 ≤
          (((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 96) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdiv_le 2
      have hcoeff : a_hi * ((10 ^ 10 + 1 : Rat) / 10 ^ 10) ≤ 1 + 1 / 10 ^ 6 := by nlinarith
      have hy_le : y ^ (t_acc + 2 ^ k) ≤ y ^ (443636 : Nat) := y_pow_le_443636 ht
      have hlt64 := y_pow_443636_lt
      have h2_192_pos : (0 : Rat) < (2 : Rat) ^ 192 := by positivity
      have hy44_nn : (0 : Rat) ≤ y ^ (443636 : Nat) := pow_nonneg (le_of_lt y_pos) _
      have hyt_nn : (0 : Rat) ≤ y ^ (t_acc + 2 ^ k) := pow_nonneg (le_of_lt y_pos) _
      calc (((ratio.val * c.val) / 2 ^ 96 : Nat) : Rat) ^ 2
          ≤ (((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 96) ^ 2 := hsq_le
        _ ≤ a_hi * ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * (2 : Rat) ^ 192 * y ^ (t_acc + 2 ^ k) := hprod_hi
        _ ≤ (1 + 1 / 10 ^ 6 : Rat) * (2 : Rat) ^ 192 * y ^ (t_acc + 2 ^ k) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (le_of_lt h2_192_pos)) hyt_nn
        _ ≤ (1 + 1 / 10 ^ 6 : Rat) * (2 : Rat) ^ 192 * y ^ (443636 : Nat) :=
            mul_le_mul_of_nonneg_left hy_le (by positivity)
        _ = (2 : Rat) ^ 192 * ((1 + 1 / 10 ^ 6 : Rat) * y ^ (443636 : Nat)) := by ring
        _ < (2 : Rat) ^ 192 * (2 : Rat) ^ (64 : Nat) := mul_lt_mul_of_pos_left hlt64 h2_192_pos
        _ = ((2 ^ 128 : Nat) : Rat) ^ 2 := by push_cast; norm_num
    by_contra hge
    have hge' : 2 ^ 128 ≤ (ratio.val * c.val) / 2 ^ 96 := le_of_not_gt hge
    have hge_q : ((2 ^ 128 : Nat) : Rat) ≤ (((ratio.val * c.val) / 2 ^ 96 : Nat) : Rat) := by
      exact_mod_cast hge'
    have hge_sq := pow_le_pow_left₀ (by positivity) hge_q 2
    exact not_lt.mpr hge_sq hq_lt
  obtain ⟨r, hr, hrv⟩ := mul_shift_96_spec ratio c hfit
  refine ⟨r, hr, ?_, ?_⟩
  · have hq_gt : ((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 96 - 1 ≤ (r.val : Rat) := by
      rw [hrv]
      have hrem : ratio.val * c.val < ((ratio.val * c.val) / 2 ^ 96 + 1) * 2 ^ 96 := by
        have := Nat.div_add_mod (ratio.val * c.val) (2 ^ 96)
        have := Nat.mod_lt (ratio.val * c.val) (by positivity : 0 < 2 ^ 96)
        omega
      have hrem_q : (ratio.val : Rat) * (c.val : Rat) <
          ((((ratio.val * c.val) / 2 ^ 96 : Nat) : Rat) + 1) * (2 : Rat) ^ 96 := by
        exact_mod_cast hrem
      have hlt : ((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 96 <
          (((ratio.val * c.val) / 2 ^ 96 : Nat) : Rat) + 1 := by
        rw [div_lt_iff₀ (by positivity)]; exact hrem_q
      linarith
    have hy_ge1 : (1 : Rat) ≤ y ^ (t_acc + 2 ^ k) := one_le_pow₀ (le_of_lt y_gt_one)
    have hbig_sq : ((2 : Rat) ^ 95) ^ 2 ≤ (((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 96) ^ 2 := by
      have hc1 : (1 / 4 : Rat) ≤ a_lo * ((10 ^ 10 - 1 : Rat) / 10 ^ 10) := by nlinarith
      calc ((2 : Rat) ^ 95) ^ 2 = (1 / 4 : Rat) * (2 : Rat) ^ 192 * 1 := by norm_num
        _ ≤ a_lo * ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * (2 : Rat) ^ 192 * y ^ (t_acc + 2 ^ k) := by
            gcongr
        _ ≤ (((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 96) ^ 2 := hprod_lo
    have hbig : (2 : Rat) ^ 95 ≤ ((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 96 := by
      nlinarith [show (0 : Rat) ≤ ((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 96 from div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)]
    have hlin : (1 - 1 / (2 : Rat) ^ 95) * (((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 96) ≤ (r.val : Rat) := by
      nlinarith
    have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (by positivity)) hlin 2
    rw [mul_pow] at hsq
    have hfac : ((10 ^ 10 - 2 : Rat) / 10 ^ 10) ≤ (1 - 1 / (2 : Rat) ^ 95) ^ 2 * ((10 ^ 10 - 1 : Rat) / 10 ^ 10) := by
      norm_num
    have hyt_nn : (0 : Rat) ≤ y ^ (t_acc + 2 ^ k) := pow_nonneg (le_of_lt y_pos) _
    calc a_lo * ((10 ^ 10 - 2 : Rat) / 10 ^ 10) * (2 : Rat) ^ 192 * y ^ (t_acc + 2 ^ k)
        ≤ a_lo * ((1 - 1 / (2 : Rat) ^ 95) ^ 2 * ((10 ^ 10 - 1 : Rat) / 10 ^ 10)) * (2 : Rat) ^ 192 * y ^ (t_acc + 2 ^ k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (le_of_lt halo_pos)) (by positivity)) hyt_nn
      _ = (1 - 1 / (2 : Rat) ^ 95) ^ 2 * (a_lo * ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * (2 : Rat) ^ 192 * y ^ (t_acc + 2 ^ k)) := by ring
      _ ≤ (1 - 1 / (2 : Rat) ^ 95) ^ 2 * (((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 96) ^ 2 :=
          mul_le_mul_of_nonneg_left hprod_lo (by norm_num)
      _ ≤ (r.val : Rat) ^ 2 := hsq
  · have hdiv_le : (r.val : Rat) ≤ ((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 96 := by
      rw [hrv, le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (ratio.val * c.val) (2 ^ 96)
    exact le_trans (pow_le_pow_left₀ (by positivity) hdiv_le 2) hprod_hi

private lemma neg_tick_step {ratio : Std.U128} {c : Std.U128} {k t_acc : Nat} {a_lo a_hi : Rat}
    (ht : t_acc + 2 ^ k ≤ 443636)
    (hr_le : ratio.val ≤ 2 ^ 64) (hc_lt : c.val < 2 ^ 64)
    (halo : (1 - 1 / 10 ^ 7 : Rat) ≤ a_lo) (hahi0 : 0 < a_hi)
    (hlo : a_lo * (2 : Rat) ^ 128 * y ^ (-(t_acc : Int)) ≤ (ratio.val : Rat) ^ 2)
    (hhi : (ratio.val : Rat) ^ 2 ≤ a_hi * (2 : Rat) ^ 128 * y ^ (-(t_acc : Int)))
    (hc : ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (-(2 ^ k : Int)) ≤ ((c.val : Rat) / (2 : Rat) ^ 64) ^ 2 ∧
          ((c.val : Rat) / (2 : Rat) ^ 64) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (-(2 ^ k : Int))) :
    ∃ r : Std.U128,
      (do let i ← ratio * c; i >>> 64#i32) = Result.ok r ∧
      r.val ≤ 2 ^ 64 ∧
      a_lo * ((10 ^ 9 - 1 : Rat) / 10 ^ 9) * (2 : Rat) ^ 128 * y ^ (-((t_acc + 2 ^ k : Nat) : Int)) ≤ (r.val : Rat) ^ 2 ∧
      (r.val : Rat) ^ 2 ≤ a_hi * ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * (2 : Rat) ^ 128 * y ^ (-((t_acc + 2 ^ k : Nat) : Int)) := by
  have hmul_lt : ratio.val * c.val < 2 ^ 128 := by
    calc ratio.val * c.val ≤ 2 ^ 64 * c.val := Nat.mul_le_mul_right _ hr_le
      _ < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_pos_left hc_lt (by positivity)
      _ = 2 ^ 128 := by norm_num
  obtain ⟨prod, hprod, hprod_v⟩ := u128_mul_ok ratio c hmul_lt
  obtain ⟨r, hr, hrv⟩ := u128_shr_i32 prod 64#i32 (by decide) (by decide)
  have hrv' : r.val = (ratio.val * c.val) / 2 ^ 64 := by
    rw [hrv, hprod_v]; rfl
  have hr_le' : r.val ≤ 2 ^ 64 := by
    rw [hrv']
    have : ratio.val * c.val ≤ 2 ^ 64 * 2 ^ 64 := by
      exact Nat.mul_le_mul hr_le (le_of_lt hc_lt)
    exact Nat.div_le_of_le_mul this
  have hdo : (do let i ← ratio * c; i >>> 64#i32) = Result.ok r := by
    rw [hprod, bind_ok, hr]
  have hexp : y ^ (-(t_acc : Int)) * y ^ (-(2 ^ k : Int)) = y ^ (-((t_acc + 2 ^ k : Nat) : Int)) := by
    rw [← zpow_add₀ (ne_of_gt y_pos)]
    congr 1; push_cast; ring
  have hy_pos1 : (0 : Rat) < y ^ (-(t_acc : Int)) := zpow_pos y_pos _
  have hy_pos2 : (0 : Rat) < y ^ (-(2 ^ k : Int)) := zpow_pos y_pos _
  have halo_pos : (0 : Rat) < a_lo := by linarith
  have hahi_pos : (0 : Rat) < a_hi := hahi0
  have hprod_hi : (((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 64) ^ 2 ≤
      a_hi * ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * (2 : Rat) ^ 128 * y ^ (-((t_acc + 2 ^ k : Nat) : Int)) := by
    have hmul := mul_le_mul hhi hc.2 (by positivity) (by positivity)
    calc (((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 64) ^ 2
        = (ratio.val : Rat) ^ 2 * ((c.val : Rat) / (2 : Rat) ^ 64) ^ 2 := by ring
      _ ≤ (a_hi * (2 : Rat) ^ 128 * y ^ (-(t_acc : Int))) * (((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (-(2 ^ k : Int))) := hmul
      _ = a_hi * ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * (2 : Rat) ^ 128 * (y ^ (-(t_acc : Int)) * y ^ (-(2 ^ k : Int))) := by ring
      _ = a_hi * ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * (2 : Rat) ^ 128 * y ^ (-((t_acc + 2 ^ k : Nat) : Int)) := by rw [hexp]
  have hprod_lo : a_lo * ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * (2 : Rat) ^ 128 * y ^ (-((t_acc + 2 ^ k : Nat) : Int)) ≤
      (((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 64) ^ 2 := by
    have hmul := mul_le_mul hlo hc.1 (by positivity) (by positivity)
    calc a_lo * ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * (2 : Rat) ^ 128 * y ^ (-((t_acc + 2 ^ k : Nat) : Int))
        = (a_lo * (2 : Rat) ^ 128 * y ^ (-(t_acc : Int))) * (((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (-(2 ^ k : Int))) := by
          rw [← hexp]; ring
      _ ≤ (ratio.val : Rat) ^ 2 * ((c.val : Rat) / (2 : Rat) ^ 64) ^ 2 := hmul
      _ = (((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 64) ^ 2 := by ring
  refine ⟨r, hdo, hr_le', ?_, ?_⟩
  · have hq_gt : ((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 64 - 1 ≤ (r.val : Rat) := by
      rw [hrv']
      have hrem : ratio.val * c.val < ((ratio.val * c.val) / 2 ^ 64 + 1) * 2 ^ 64 := by
        have := Nat.div_add_mod (ratio.val * c.val) (2 ^ 64)
        have := Nat.mod_lt (ratio.val * c.val) (by positivity : 0 < 2 ^ 64)
        omega
      have hrem_q : (ratio.val : Rat) * (c.val : Rat) <
          ((((ratio.val * c.val) / 2 ^ 64 : Nat) : Rat) + 1) * (2 : Rat) ^ 64 := by
        exact_mod_cast hrem
      have hlt : ((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 64 <
          (((ratio.val * c.val) / 2 ^ 64 : Nat) : Rat) + 1 := by
        rw [div_lt_iff₀ (by positivity)]; exact hrem_q
      linarith
    have hy_ge : ((2 : Rat) ^ 64)⁻¹ * (1 + 1 / 10 ^ 6) ≤ y ^ (-((t_acc + 2 ^ k : Nat) : Int)) := by
      have hle44 := y_pow_le_443636 ht
      have hlt64 := y_pow_443636_lt
      have hy_t_pos : (0 : Rat) < y ^ (t_acc + 2 ^ k) := pow_pos y_pos _
      rw [zpow_neg, zpow_natCast]
      have hmul : (1 + 1 / 10 ^ 6 : Rat) * y ^ (t_acc + 2 ^ k) < (2 : Rat) ^ (64 : Nat) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle44 (by norm_num)) hlt64
      have hle1 : ((2 : Rat) ^ 64)⁻¹ * (1 + 1 / 10 ^ 6) ≤ (y ^ (t_acc + 2 ^ k))⁻¹ := by
        rw [le_inv_comm₀ (by positivity) hy_t_pos]
        rw [inv_mul_eq_div, inv_div, le_div_iff₀ (by norm_num)]
        linarith
      exact hle1
    have hbig_sq : ((2 : Rat) ^ 32) ^ 2 ≤ (((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 64) ^ 2 := by
      have hfac1 : (1 : Rat) ≤ a_lo * ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * (1 + 1 / 10 ^ 6) := by nlinarith
      have h2_128_inv : (2 : Rat) ^ 128 * ((2 : Rat) ^ 64)⁻¹ = (2 : Rat) ^ 64 := by norm_num
      have hnn_c : (0 : Rat) ≤ a_lo * ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * (2 : Rat) ^ 128 := by positivity
      calc ((2 : Rat) ^ 32) ^ 2 = 1 * (2 : Rat) ^ 64 := by norm_num
        _ ≤ a_lo * ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * (1 + 1 / 10 ^ 6) * (2 : Rat) ^ 64 :=
            mul_le_mul_of_nonneg_right hfac1 (by positivity)
        _ = a_lo * ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * (2 : Rat) ^ 128 * (((2 : Rat) ^ 64)⁻¹ * (1 + 1 / 10 ^ 6)) := by
            rw [show a_lo * ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * (2 : Rat) ^ 128 * (((2 : Rat) ^ 64)⁻¹ * (1 + 1 / 10 ^ 6)) =
              a_lo * ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * (1 + 1 / 10 ^ 6) * ((2 : Rat) ^ 128 * ((2 : Rat) ^ 64)⁻¹) by ring,
              h2_128_inv]
        _ ≤ a_lo * ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * (2 : Rat) ^ 128 * y ^ (-((t_acc + 2 ^ k : Nat) : Int)) :=
            mul_le_mul_of_nonneg_left hy_ge hnn_c
        _ ≤ (((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 64) ^ 2 := hprod_lo
    have hbig : (2 : Rat) ^ 32 ≤ ((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 64 := by
      nlinarith [show (0 : Rat) ≤ ((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 64 from div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)]
    have hlin : (1 - 1 / (2 : Rat) ^ 32) * (((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 64) ≤ (r.val : Rat) := by
      nlinarith
    have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (by positivity)) hlin 2
    rw [mul_pow] at hsq
    have hfac : ((10 ^ 9 - 1 : Rat) / 10 ^ 9) ≤ (1 - 1 / (2 : Rat) ^ 32) ^ 2 * ((10 ^ 10 - 1 : Rat) / 10 ^ 10) := by
      norm_num
    have hyn_nn : (0 : Rat) ≤ y ^ (-((t_acc + 2 ^ k : Nat) : Int)) := le_of_lt (zpow_pos y_pos _)
    calc a_lo * ((10 ^ 9 - 1 : Rat) / 10 ^ 9) * (2 : Rat) ^ 128 * y ^ (-((t_acc + 2 ^ k : Nat) : Int))
        ≤ a_lo * ((1 - 1 / (2 : Rat) ^ 32) ^ 2 * ((10 ^ 10 - 1 : Rat) / 10 ^ 10)) * (2 : Rat) ^ 128 * y ^ (-((t_acc + 2 ^ k : Nat) : Int)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (le_of_lt halo_pos)) (by positivity)) hyn_nn
      _ = (1 - 1 / (2 : Rat) ^ 32) ^ 2 * (a_lo * ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * (2 : Rat) ^ 128 * y ^ (-((t_acc + 2 ^ k : Nat) : Int))) := by ring
      _ ≤ (1 - 1 / (2 : Rat) ^ 32) ^ 2 * (((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 64) ^ 2 :=
          mul_le_mul_of_nonneg_left hprod_lo (by norm_num)
      _ ≤ (r.val : Rat) ^ 2 := hsq
  · have hdiv_le : (r.val : Rat) ≤ ((ratio.val : Rat) * (c.val : Rat)) / (2 : Rat) ^ 64 := by
      rw [hrv', le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (ratio.val * c.val) (2 ^ 64)
    exact le_trans (pow_le_pow_left₀ (by positivity) hdiv_le 2) hprod_hi


private def lowBits (n k : Nat) : Nat := n % 2 ^ k

private lemma lowBits_succ (n k : Nat) :
    lowBits n (k + 1) = lowBits n k + if n.testBit k then 2 ^ k else 0 := by
  unfold lowBits
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ]
  have hlt : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  have h1 : n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := (Nat.div_add_mod n (2 ^ k)).symm
  have h2 : n / 2 ^ k = 2 * ((n / 2 ^ k) / 2) + (n / 2 ^ k) % 2 := (Nat.div_add_mod (n / 2 ^ k) 2).symm
  have h3 : n = (2 ^ k * 2) * ((n / 2 ^ k) / 2) + ((n / 2 ^ k) % 2 * 2 ^ k + n % 2 ^ k) := by
    calc n = 2 ^ k * (2 * ((n / 2 ^ k) / 2) + (n / 2 ^ k) % 2) + n % 2 ^ k := by
            conv_lhs => rw [h1, h2]
      _ = (2 ^ k * 2) * ((n / 2 ^ k) / 2) + ((n / 2 ^ k) % 2 * 2 ^ k + n % 2 ^ k) := by ring
  have hrem_lt : (n / 2 ^ k) % 2 * 2 ^ k + n % 2 ^ k < 2 ^ k * 2 := by
    have hm := Nat.mod_lt n (by positivity : 0 < 2 ^ k)
    have hmul : (n / 2 ^ k) % 2 * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
    omega
  have hmod : n % (2 ^ k * 2) = (n / 2 ^ k) % 2 * 2 ^ k + n % 2 ^ k := by
    conv_lhs => rw [h3]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  rw [hmod]
  by_cases h0 : (n / 2 ^ k) % 2 = 0
  · simp [h0]
  · have h1' : (n / 2 ^ k) % 2 = 1 := by omega
    simp [h1', Nat.add_comm]

private lemma lowBits_eq_of_lt {n k : Nat} (h : n < 2 ^ k) : lowBits n k = n :=
  Nat.mod_eq_of_lt h

private lemma lowBits_le (n k : Nat) : lowBits n k ≤ n :=
  Nat.mod_le n (2 ^ k)

private def cPosLo : Rat := (10 ^ 10 - 2 : Rat) / 10 ^ 10
private def cNegLo : Rat := (10 ^ 9 - 1 : Rat) / 10 ^ 9
private def cHi : Rat := (10 ^ 10 + 1 : Rat) / 10 ^ 10

private lemma cPosLo_pow_ge (n : Nat) (hn : n ≤ 19) : (1 - 4 / 10 ^ 9 : Rat) ≤ cPosLo ^ n := by
  have hb := bernoulli_rat (x := -(2 / 10 ^ 10 : Rat)) (by norm_num) n
  have heq : (1 + -(2 / 10 ^ 10 : Rat)) = cPosLo := by norm_num [cPosLo]
  rw [heq] at hb
  have hn_q : (n : Rat) ≤ 19 := by exact_mod_cast hn
  linarith

private lemma cNegLo_pow_ge (n : Nat) (hn : n ≤ 19) : (1 - 1 / 10 ^ 7 : Rat) ≤ cNegLo ^ n := by
  have hb := bernoulli_rat (x := -(1 / 10 ^ 9 : Rat)) (by norm_num) n
  have heq : (1 + -(1 / 10 ^ 9 : Rat)) = cNegLo := by norm_num [cNegLo]
  rw [heq] at hb
  have hn_q : (n : Rat) ≤ 19 := by exact_mod_cast hn
  linarith

private lemma cHi_pow_le (n : Nat) (hn : n ≤ 19) : cHi ^ n ≤ (1 + 1 / 10 ^ 7 : Rat) := by
  have hle19 : cHi ^ n ≤ cHi ^ 19 := pow_le_pow_right₀ (by norm_num [cHi]) hn
  have hinv : (1 - 19 / 10 ^ 10 : Rat) ≤ (1 - 1 / 10 ^ 10 : Rat) ^ 19 := by
    have hb := bernoulli_rat (x := -(1 / 10 ^ 10 : Rat)) (by norm_num) 19
    have heq : (1 - 1 / 10 ^ 10 : Rat) = 1 + -(1 / 10 ^ 10 : Rat) := by ring
    rw [heq]; linarith
  have hprod : (cHi * (1 - 1 / 10 ^ 10 : Rat)) ^ 19 ≤ 1 := by
    apply pow_le_one₀ <;> norm_num [cHi]
  rw [mul_pow] at hprod
  have hpos_a : (0 : Rat) ≤ cHi ^ 19 := pow_nonneg (by norm_num [cHi]) _
  have hstep := le_trans (mul_le_mul_of_nonneg_left hinv hpos_a) hprod
  have h19 : cHi ^ 19 ≤ (1 + 1 / 10 ^ 7 : Rat) := by linarith
  exact le_trans hle19 h19

private lemma pos_tick_branch {tick : Std.I32} {ratio c : Std.U128} {m : Std.I32} {k : Nat}
    (ht0 : 0 ≤ tick.val) (hthi : tick.val ≤ 443636)
    (hk : k < 19) (hm : m.val = (2 ^ k : Nat))
    (hlo : cPosLo ^ k * (2 : Rat) ^ 192 * y ^ (lowBits tick.val.toNat k) ≤ (ratio.val : Rat) ^ 2)
    (hhi : (ratio.val : Rat) ^ 2 ≤ cHi ^ k * (2 : Rat) ^ 192 * y ^ (lowBits tick.val.toNat k))
    (hc : ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (2 ^ k) ≤ ((c.val : Rat) / (2 : Rat) ^ 96) ^ 2 ∧
          ((c.val : Rat) / (2 : Rat) ^ 96) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (2 ^ k)) :
    ∃ r : Std.U128,
      (if (tick &&& m) != 0#i32 then math.tick_math.mul_shift_96 ratio c else Result.ok ratio) = Result.ok r ∧
      cPosLo ^ (k + 1) * (2 : Rat) ^ 192 * y ^ (lowBits tick.val.toNat (k + 1)) ≤ (r.val : Rat) ^ 2 ∧
      (r.val : Rat) ^ 2 ≤ cHi ^ (k + 1) * (2 : Rat) ^ 192 * y ^ (lowBits tick.val.toNat (k + 1)) := by
  have hiff := i32_and_bit_ne_zero tick m k ht0 (by omega) hm
  have halo : (1 - 1 / 10 ^ 7 : Rat) ≤ cPosLo ^ k := le_trans (by norm_num) (cPosLo_pow_ge k (by omega))
  have hahi0 : (0 : Rat) < cHi ^ k := pow_pos (by norm_num [cHi]) _
  have hahi : cHi ^ k ≤ (1 + 1 / 10 ^ 7 : Rat) := cHi_pow_le k (by omega)
  rw [lowBits_succ, pow_succ cPosLo k, pow_succ cHi k]
  by_cases hb : tick.val.toNat.testBit k = true
  · have hcond : ((tick &&& m) != 0#i32) = true := hiff.mpr hb
    simp only [hcond, ite_true, hb]
    have hle : lowBits tick.val.toNat k + 2 ^ k ≤ 443636 := by
      have h1 := lowBits_le tick.val.toNat (k + 1)
      rw [lowBits_succ] at h1
      simp only [hb, ite_true] at h1
      omega
    exact pos_tick_step hle halo hahi0 hahi hlo hhi hc
  · have hcond : ¬(((tick &&& m) != 0#i32) = true) := fun h => hb (hiff.mp h)
    simp only [hcond, hb]
    refine ⟨ratio, rfl, ?_, ?_⟩
    · have hle1 : cPosLo ^ k * cPosLo ≤ cPosLo ^ k := by
        have h1 : cPosLo ≤ 1 := by norm_num [cPosLo]
        have hnn : (0 : Rat) ≤ cPosLo ^ k := pow_nonneg (by norm_num [cPosLo]) _
        simpa using mul_le_mul_of_nonneg_left h1 hnn
      have hnn : (0 : Rat) ≤ (2 : Rat) ^ 192 * y ^ (lowBits tick.val.toNat k) :=
        mul_nonneg (by positivity) (pow_nonneg (le_of_lt y_pos) _)
      exact le_trans (by
        calc cPosLo ^ k * cPosLo * (2 : Rat) ^ 192 * y ^ (lowBits tick.val.toNat k)
            = (cPosLo ^ k * cPosLo) * ((2 : Rat) ^ 192 * y ^ (lowBits tick.val.toNat k)) := by ring
          _ ≤ cPosLo ^ k * ((2 : Rat) ^ 192 * y ^ (lowBits tick.val.toNat k)) := mul_le_mul_of_nonneg_right hle1 hnn
          _ = cPosLo ^ k * (2 : Rat) ^ 192 * y ^ (lowBits tick.val.toNat k) := by ring) hlo
    · have hle2 : cHi ^ k ≤ cHi ^ k * cHi := by
        have h1 : (1 : Rat) ≤ cHi := by norm_num [cHi]
        have hnn : (0 : Rat) ≤ cHi ^ k := pow_nonneg (by norm_num [cHi]) _
        simpa using mul_le_mul_of_nonneg_left h1 hnn
      have hnn : (0 : Rat) ≤ (2 : Rat) ^ 192 * y ^ (lowBits tick.val.toNat k) :=
        mul_nonneg (by positivity) (pow_nonneg (le_of_lt y_pos) _)
      exact le_trans hhi (by
        calc cHi ^ k * (2 : Rat) ^ 192 * y ^ (lowBits tick.val.toNat k)
            = cHi ^ k * ((2 : Rat) ^ 192 * y ^ (lowBits tick.val.toNat k)) := by ring
          _ ≤ (cHi ^ k * cHi) * ((2 : Rat) ^ 192 * y ^ (lowBits tick.val.toNat k)) :=
              mul_le_mul_of_nonneg_right hle2 hnn
          _ = cHi ^ k * cHi * (2 : Rat) ^ 192 * y ^ (lowBits tick.val.toNat k) := by ring)

private lemma neg_tick_branch {abs_tick : Std.I32} {ratio c : Std.U128} {m : Std.I32} {k : Nat}
    (ht0 : 0 ≤ abs_tick.val) (hthi : abs_tick.val ≤ 443636)
    (hr_le : ratio.val ≤ 2 ^ 64) (hc_lt : c.val < 2 ^ 64)
    (hk : k < 19) (hm : m.val = (2 ^ k : Nat))
    (hlo : cNegLo ^ k * (2 : Rat) ^ 128 * y ^ (-(lowBits abs_tick.val.toNat k : Int)) ≤ (ratio.val : Rat) ^ 2)
    (hhi : (ratio.val : Rat) ^ 2 ≤ cHi ^ k * (2 : Rat) ^ 128 * y ^ (-(lowBits abs_tick.val.toNat k : Int)))
    (hc : ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * y ^ (-(2 ^ k : Int)) ≤ ((c.val : Rat) / (2 : Rat) ^ 64) ^ 2 ∧
          ((c.val : Rat) / (2 : Rat) ^ 64) ^ 2 ≤ ((10 ^ 10 + 1 : Rat) / 10 ^ 10) * y ^ (-(2 ^ k : Int))) :
    ∃ r : Std.U128,
      (if (abs_tick &&& m) != 0#i32 then (do let i ← ratio * c; i >>> 64#i32) else Result.ok ratio) = Result.ok r ∧
      r.val ≤ 2 ^ 64 ∧
      cNegLo ^ (k + 1) * (2 : Rat) ^ 128 * y ^ (-(lowBits abs_tick.val.toNat (k + 1) : Int)) ≤ (r.val : Rat) ^ 2 ∧
      (r.val : Rat) ^ 2 ≤ cHi ^ (k + 1) * (2 : Rat) ^ 128 * y ^ (-(lowBits abs_tick.val.toNat (k + 1) : Int)) := by
  have hiff := i32_and_bit_ne_zero abs_tick m k ht0 (by omega) hm
  have halo : (1 - 1 / 10 ^ 7 : Rat) ≤ cNegLo ^ k := cNegLo_pow_ge k (by omega)
  have hahi0 : (0 : Rat) < cHi ^ k := pow_pos (by norm_num [cHi]) _
  rw [lowBits_succ, pow_succ cNegLo k, pow_succ cHi k]
  by_cases hb : abs_tick.val.toNat.testBit k = true
  · have hcond : ((abs_tick &&& m) != 0#i32) = true := hiff.mpr hb
    simp only [hcond, ite_true, hb]
    have hle : lowBits abs_tick.val.toNat k + 2 ^ k ≤ 443636 := by
      have h1 := lowBits_le abs_tick.val.toNat (k + 1)
      rw [lowBits_succ] at h1
      simp only [hb, ite_true] at h1
      omega
    exact neg_tick_step hle hr_le hc_lt halo hahi0 hlo hhi hc
  · have hcond : ¬(((abs_tick &&& m) != 0#i32) = true) := fun h => hb (hiff.mp h)
    simp only [hcond, hb]
    refine ⟨ratio, rfl, hr_le, ?_, ?_⟩
    · have hle1 : cNegLo ^ k * cNegLo ≤ cNegLo ^ k := by
        have h1 : cNegLo ≤ 1 := by norm_num [cNegLo]
        have hnn : (0 : Rat) ≤ cNegLo ^ k := pow_nonneg (by norm_num [cNegLo]) _
        simpa using mul_le_mul_of_nonneg_left h1 hnn
      have hnn : (0 : Rat) ≤ (2 : Rat) ^ 128 * y ^ (-(lowBits abs_tick.val.toNat k : Int)) :=
        mul_nonneg (by positivity) (le_of_lt (zpow_pos y_pos _))
      exact le_trans (by
        calc cNegLo ^ k * cNegLo * (2 : Rat) ^ 128 * y ^ (-(lowBits abs_tick.val.toNat k : Int))
            = (cNegLo ^ k * cNegLo) * ((2 : Rat) ^ 128 * y ^ (-(lowBits abs_tick.val.toNat k : Int))) := by ring
          _ ≤ cNegLo ^ k * ((2 : Rat) ^ 128 * y ^ (-(lowBits abs_tick.val.toNat k : Int))) := mul_le_mul_of_nonneg_right hle1 hnn
          _ = cNegLo ^ k * (2 : Rat) ^ 128 * y ^ (-(lowBits abs_tick.val.toNat k : Int)) := by ring) hlo
    · have hle2 : cHi ^ k ≤ cHi ^ k * cHi := by
        have h1 : (1 : Rat) ≤ cHi := by norm_num [cHi]
        have hnn : (0 : Rat) ≤ cHi ^ k := pow_nonneg (by norm_num [cHi]) _
        simpa using mul_le_mul_of_nonneg_left h1 hnn
      have hnn : (0 : Rat) ≤ (2 : Rat) ^ 128 * y ^ (-(lowBits abs_tick.val.toNat k : Int)) :=
        mul_nonneg (by positivity) (le_of_lt (zpow_pos y_pos _))
      exact le_trans hhi (by
        calc cHi ^ k * (2 : Rat) ^ 128 * y ^ (-(lowBits abs_tick.val.toNat k : Int))
            = cHi ^ k * ((2 : Rat) ^ 128 * y ^ (-(lowBits abs_tick.val.toNat k : Int))) := by ring
          _ ≤ (cHi ^ k * cHi) * ((2 : Rat) ^ 128 * y ^ (-(lowBits abs_tick.val.toNat k : Int))) :=
              mul_le_mul_of_nonneg_right hle2 hnn
          _ = cHi ^ k * cHi * (2 : Rat) ^ 128 * y ^ (-(lowBits abs_tick.val.toNat k : Int)) := by ring)

private lemma get_sqrt_price_positive_tick_bounds (tick : Std.I32)
    (ht0 : 0 ≤ tick.val) (hthi : tick.val ≤ 443636) :
    ∃ s : Std.U128,
      math.tick_math.get_sqrt_price_positive_tick tick = Result.ok s ∧
      (1 - 1 / 10 ^ 7 : Rat) * (2 : Rat) ^ 128 * y ^ tick.val ≤ (s.val : Rat) ^ 2 ∧
      (s.val : Rat) ^ 2 ≤ (1 + 1 / 10 ^ 7 : Rat) * (2 : Rat) ^ 128 * y ^ tick.val := by
  unfold math.tick_math.get_sqrt_price_positive_tick
  simp only [lift, bind_ok]
  have h0 : ∃ r0 : Std.U128,
      (if (tick &&& 1#i32) != 0#i32 then Result.ok 79232123823359799118286999567#u128
       else Result.ok 79228162514264337593543950336#u128) = Result.ok r0 ∧
      cPosLo ^ 1 * (2 : Rat) ^ 192 * y ^ (lowBits tick.val.toNat 1) ≤ (r0.val : Rat) ^ 2 ∧
      (r0.val : Rat) ^ 2 ≤ cHi ^ 1 * (2 : Rat) ^ 192 * y ^ (lowBits tick.val.toNat 1) := by
    have hiff := i32_and_bit_ne_zero tick 1#i32 0 ht0 (by decide) (by decide)
    rw [lowBits_succ]
    have hlb0 : lowBits tick.val.toNat 0 = 0 := by simp [lowBits, Nat.mod_one]
    rw [hlb0, Nat.zero_add, pow_one, pow_one]
    by_cases hb : tick.val.toNat.testBit 0 = true
    · have hc : ((tick &&& 1#i32) != 0#i32) = true := hiff.mpr hb
      simp only [hc, ite_true, hb]
      refine ⟨79232123823359799118286999567#u128, rfl, ?_, ?_⟩
      · have h := pos_c_bound_0.1
        rw [div_pow, show ((2 : Rat) ^ 96) ^ 2 = (2 : Rat) ^ 192 by norm_num, le_div_iff₀ (by positivity)] at h
        have hv : ((79232123823359799118286999567#u128).val : Rat) = 79232123823359799118286999567 := by norm_num
        have hle : cPosLo ≤ (10 ^ 10 - 1 : Rat) / 10 ^ 10 := by norm_num [cPosLo]
        have hy1 : (0 : Rat) ≤ y ^ 1 := pow_nonneg (le_of_lt y_pos) 1
        rw [hv]
        calc cPosLo * (2 : Rat) ^ 192 * y ^ 1
            ≤ ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * (2 : Rat) ^ 192 * y ^ 1 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) hy1
          _ ≤ 79232123823359799118286999567 ^ 2 := by linarith
      · have h := pos_c_bound_0.2
        rw [div_pow, show ((2 : Rat) ^ 96) ^ 2 = (2 : Rat) ^ 192 by norm_num, div_le_iff₀ (by positivity)] at h
        have hv : ((79232123823359799118286999567#u128).val : Rat) = 79232123823359799118286999567 := by norm_num
        rw [hv, cHi]; linarith
    · have hc : ¬(((tick &&& 1#i32) != 0#i32) = true) := fun h => hb (hiff.mp h)
      simp only [hc, hb, pow_zero]
      refine ⟨79228162514264337593543950336#u128, rfl, ?_, ?_⟩
      · have hv : ((79228162514264337593543950336#u128).val : Rat) = 2 ^ 96 := by norm_num
        rw [hv, cPosLo]; norm_num
      · have hv : ((79228162514264337593543950336#u128).val : Rat) = 2 ^ 96 := by norm_num
        rw [hv, cHi]; norm_num
  obtain ⟨r0, hr0, hr0_lo, hr0_hi⟩ := h0
  rw [hr0, bind_ok]
  obtain ⟨r1, hr1, hr1_lo, hr1_hi⟩ := pos_tick_branch (c := 79236085330515764027303304731#u128) (m := 2#i32) (k := 1)
    ht0 hthi (by decide) (by decide) hr0_lo hr0_hi (by
      simpa [show (79236085330515764027303304731#u128).val = 79236085330515764027303304731 from rfl] using pos_c_bound_1)
  rw [hr1, bind_ok]
  obtain ⟨r2, hr2, hr2_lo, hr2_hi⟩ := pos_tick_branch (c := 79244008939048815603706035061#u128) (m := 4#i32) (k := 2)
    ht0 hthi (by decide) (by decide) hr1_lo hr1_hi (by
      simpa [show (79244008939048815603706035061#u128).val = 79244008939048815603706035061 from rfl] using pos_c_bound_2)
  rw [hr2, bind_ok]
  obtain ⟨r3, hr3, hr3_lo, hr3_hi⟩ := pos_tick_branch (c := 79259858533276714757314932305#u128) (m := 8#i32) (k := 3)
    ht0 hthi (by decide) (by decide) hr2_lo hr2_hi (by
      simpa [show (79259858533276714757314932305#u128).val = 79259858533276714757314932305 from rfl] using pos_c_bound_3)
  rw [hr3, bind_ok]
  obtain ⟨r4, hr4, hr4_lo, hr4_hi⟩ := pos_tick_branch (c := 79291567232598584799939703904#u128) (m := 16#i32) (k := 4)
    ht0 hthi (by decide) (by decide) hr3_lo hr3_hi (by
      simpa [show (79291567232598584799939703904#u128).val = 79291567232598584799939703904 from rfl] using pos_c_bound_4)
  rw [hr4, bind_ok]
  obtain ⟨r5, hr5, hr5_lo, hr5_hi⟩ := pos_tick_branch (c := 79355022692464371645785046466#u128) (m := 32#i32) (k := 5)
    ht0 hthi (by decide) (by decide) hr4_lo hr4_hi (by
      simpa [show (79355022692464371645785046466#u128).val = 79355022692464371645785046466 from rfl] using pos_c_bound_5)
  rw [hr5, bind_ok]
  obtain ⟨r6, hr6, hr6_lo, hr6_hi⟩ := pos_tick_branch (c := 79482085999252804386437311141#u128) (m := 64#i32) (k := 6)
    ht0 hthi (by decide) (by decide) hr5_lo hr5_hi (by
      simpa [show (79482085999252804386437311141#u128).val = 79482085999252804386437311141 from rfl] using pos_c_bound_6)
  rw [hr6, bind_ok]
  obtain ⟨r7, hr7, hr7_lo, hr7_hi⟩ := pos_tick_branch (c := 79736823300114093921829183326#u128) (m := 128#i32) (k := 7)
    ht0 hthi (by decide) (by decide) hr6_lo hr6_hi (by
      simpa [show (79736823300114093921829183326#u128).val = 79736823300114093921829183326 from rfl] using pos_c_bound_7)
  rw [hr7, bind_ok]
  obtain ⟨r8, hr8, hr8_lo, hr8_hi⟩ := pos_tick_branch (c := 80248749790819932309965073892#u128) (m := 256#i32) (k := 8)
    ht0 hthi (by decide) (by decide) hr7_lo hr7_hi (by
      simpa [show (80248749790819932309965073892#u128).val = 80248749790819932309965073892 from rfl] using pos_c_bound_8)
  rw [hr8, bind_ok]
  obtain ⟨r9, hr9, hr9_lo, hr9_hi⟩ := pos_tick_branch (c := 81282483887344747381513967011#u128) (m := 512#i32) (k := 9)
    ht0 hthi (by decide) (by decide) hr8_lo hr8_hi (by
      simpa [show (81282483887344747381513967011#u128).val = 81282483887344747381513967011 from rfl] using pos_c_bound_9)
  rw [hr9, bind_ok]
  obtain ⟨r10, hr10, hr10_lo, hr10_hi⟩ := pos_tick_branch (c := 83390072131320151908154831281#u128) (m := 1024#i32) (k := 10)
    ht0 hthi (by decide) (by decide) hr9_lo hr9_hi (by
      simpa [show (83390072131320151908154831281#u128).val = 83390072131320151908154831281 from rfl] using pos_c_bound_10)
  rw [hr10, bind_ok]
  obtain ⟨r11, hr11, hr11_lo, hr11_hi⟩ := pos_tick_branch (c := 87770609709833776024991924138#u128) (m := 2048#i32) (k := 11)
    ht0 hthi (by decide) (by decide) hr10_lo hr10_hi (by
      simpa [show (87770609709833776024991924138#u128).val = 87770609709833776024991924138 from rfl] using pos_c_bound_11)
  rw [hr11, bind_ok]
  obtain ⟨r12, hr12, hr12_lo, hr12_hi⟩ := pos_tick_branch (c := 97234110755111693312479820773#u128) (m := 4096#i32) (k := 12)
    ht0 hthi (by decide) (by decide) hr11_lo hr11_hi (by
      simpa [show (97234110755111693312479820773#u128).val = 97234110755111693312479820773 from rfl] using pos_c_bound_12)
  rw [hr12, bind_ok]
  obtain ⟨r13, hr13, hr13_lo, hr13_hi⟩ := pos_tick_branch (c := 119332217159966728226237229890#u128) (m := 8192#i32) (k := 13)
    ht0 hthi (by decide) (by decide) hr12_lo hr12_hi (by
      simpa [show (119332217159966728226237229890#u128).val = 119332217159966728226237229890 from rfl] using pos_c_bound_13)
  rw [hr13, bind_ok]
  obtain ⟨r14, hr14, hr14_lo, hr14_hi⟩ := pos_tick_branch (c := 179736315981702064433883588727#u128) (m := 16384#i32) (k := 14)
    ht0 hthi (by decide) (by decide) hr13_lo hr13_hi (by
      simpa [show (179736315981702064433883588727#u128).val = 179736315981702064433883588727 from rfl] using pos_c_bound_14)
  rw [hr14, bind_ok]
  obtain ⟨r15, hr15, hr15_lo, hr15_hi⟩ := pos_tick_branch (c := 407748233172238350107850275304#u128) (m := 32768#i32) (k := 15)
    ht0 hthi (by decide) (by decide) hr14_lo hr14_hi (by
      simpa [show (407748233172238350107850275304#u128).val = 407748233172238350107850275304 from rfl] using pos_c_bound_15)
  rw [hr15, bind_ok]
  obtain ⟨r16, hr16, hr16_lo, hr16_hi⟩ := pos_tick_branch (c := 2098478828474011932436660412517#u128) (m := 65536#i32) (k := 16)
    ht0 hthi (by decide) (by decide) hr15_lo hr15_hi (by
      simpa [show (2098478828474011932436660412517#u128).val = 2098478828474011932436660412517 from rfl] using pos_c_bound_16)
  rw [hr16, bind_ok]
  obtain ⟨r17, hr17, hr17_lo, hr17_hi⟩ := pos_tick_branch (c := 55581415166113811149459800483533#u128) (m := 131072#i32) (k := 17)
    ht0 hthi (by decide) (by decide) hr16_lo hr16_hi (by
      simpa [show (55581415166113811149459800483533#u128).val = 55581415166113811149459800483533 from rfl] using pos_c_bound_17)
  rw [hr17, bind_ok]
  obtain ⟨r18, hr18, hr18_lo, hr18_hi⟩ := pos_tick_branch (c := 38992368544603139932233054999993551#u128) (m := 262144#i32) (k := 18)
    ht0 hthi (by decide) (by decide) hr17_lo hr17_hi (by
      simpa [show (38992368544603139932233054999993551#u128).val = 38992368544603139932233054999993551 from rfl] using pos_c_bound_18)
  rw [hr18, bind_ok]
  obtain ⟨s, hs, hsv⟩ := u128_shr_i32 r18 32#i32 (by decide) (by decide)
  rw [hs]
  have hlb19 : lowBits tick.val.toNat 19 = tick.val.toNat := lowBits_eq_of_lt (by omega)
  have hyt : y ^ (lowBits tick.val.toNat (18 + 1)) = y ^ tick.val := by
    change y ^ (lowBits tick.val.toNat 19) = _
    rw [hlb19, ← zpow_natCast, Int.toNat_of_nonneg ht0]
  rw [hyt] at hr18_lo hr18_hi
  have hsv' : s.val = r18.val / 2 ^ 32 := by rw [hsv]; rfl
  have h192 : (2 : Rat) ^ 192 = (2 : Rat) ^ 128 * ((2 : Rat) ^ 32) ^ 2 := by norm_num
  have hy_nn : (0 : Rat) ≤ y ^ tick.val := le_of_lt (zpow_pos y_pos _)
  have hplo_ge : (1 - 4 / 10 ^ 9 : Rat) ≤ cPosLo ^ (18 + 1) := cPosLo_pow_ge 19 (le_refl _)
  have hphi_le : cHi ^ (18 + 1) ≤ (1 + 1 / 10 ^ 7 : Rat) := cHi_pow_le 19 (le_refl _)
  have hr18_lo' : (1 - 4 / 10 ^ 9 : Rat) * (2 : Rat) ^ 192 * y ^ tick.val ≤ (r18.val : Rat) ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hplo_ge (by positivity)) hy_nn) hr18_lo
  have hr18_hi' : (r18.val : Rat) ^ 2 ≤ (1 + 1 / 10 ^ 7 : Rat) * (2 : Rat) ^ 192 * y ^ tick.val :=
    le_trans hr18_hi (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hphi_le (by positivity)) hy_nn)
  refine ⟨s, rfl, ?_, ?_⟩
  · have hq_gt : (r18.val : Rat) / (2 : Rat) ^ 32 - 1 ≤ (s.val : Rat) := by
      rw [hsv']
      have hrem : r18.val < (r18.val / 2 ^ 32 + 1) * 2 ^ 32 := by
        have := Nat.div_add_mod r18.val (2 ^ 32)
        have := Nat.mod_lt r18.val (by positivity : 0 < 2 ^ 32)
        omega
      have hrem_q : (r18.val : Rat) < (((r18.val / 2 ^ 32 : Nat) : Rat) + 1) * (2 : Rat) ^ 32 := by
        exact_mod_cast hrem
      have hlt : (r18.val : Rat) / (2 : Rat) ^ 32 < ((r18.val / 2 ^ 32 : Nat) : Rat) + 1 := by
        rw [div_lt_iff₀ (by positivity)]; exact hrem_q
      linarith
    have hy_ge1 : (1 : Rat) ≤ y ^ tick.val := by
      rw [← Int.toNat_of_nonneg ht0, zpow_natCast]; exact one_le_pow₀ (le_of_lt y_gt_one)
    have hr18_div_lo : (1 - 4 / 10 ^ 9 : Rat) * (2 : Rat) ^ 128 * y ^ tick.val ≤
        ((r18.val : Rat) / (2 : Rat) ^ 32) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      calc (1 - 4 / 10 ^ 9 : Rat) * (2 : Rat) ^ 128 * y ^ tick.val * ((2 : Rat) ^ 32) ^ 2
          = (1 - 4 / 10 ^ 9 : Rat) * (2 : Rat) ^ 192 * y ^ tick.val := by rw [h192]; ring
        _ ≤ (r18.val : Rat) ^ 2 := hr18_lo'
    have hbig_sq : ((2 : Rat) ^ 63) ^ 2 ≤ ((r18.val : Rat) / (2 : Rat) ^ 32) ^ 2 := by
      calc ((2 : Rat) ^ 63) ^ 2 = (1 / 4 : Rat) * (2 : Rat) ^ 128 * 1 := by norm_num
        _ ≤ (1 - 4 / 10 ^ 9 : Rat) * (2 : Rat) ^ 128 * y ^ tick.val := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hy_ge1 (by norm_num) (by positivity)
        _ ≤ ((r18.val : Rat) / (2 : Rat) ^ 32) ^ 2 := hr18_div_lo
    have hbig : (2 : Rat) ^ 63 ≤ (r18.val : Rat) / (2 : Rat) ^ 32 := by
      by_contra hlt
      have hlt' : (r18.val : Rat) / (2 : Rat) ^ 32 < (2 : Rat) ^ 63 := not_le.mp hlt
      have hsq_lt : ((r18.val : Rat) / (2 : Rat) ^ 32) ^ 2 < ((2 : Rat) ^ 63) ^ 2 :=
        pow_lt_pow_left₀ hlt' (div_nonneg (Nat.cast_nonneg r18.val) (by positivity)) (by decide)
      exact not_lt.mpr hbig_sq hsq_lt
    have hlin : (1 - 1 / (2 : Rat) ^ 63) * ((r18.val : Rat) / (2 : Rat) ^ 32) ≤ (s.val : Rat) := by
      have h1 : (1 : Rat) ≤ (1 / (2 : Rat) ^ 63) * ((r18.val : Rat) / (2 : Rat) ^ 32) := by
        have := mul_le_mul_of_nonneg_left hbig (by positivity : (0 : Rat) ≤ 1 / (2 : Rat) ^ 63)
        have hmul : (1 / (2 : Rat) ^ 63) * (2 : Rat) ^ 63 = 1 := by norm_num
        rw [hmul] at this; exact this
      linarith [hq_gt, h1]
    have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg r18.val) (by norm_num))) hlin 2
    rw [mul_pow] at hsq
    have hfac : (1 - 1 / 10 ^ 7 : Rat) ≤ (1 - 1 / (2 : Rat) ^ 63) ^ 2 * (1 - 4 / 10 ^ 9 : Rat) := by norm_num
    calc (1 - 1 / 10 ^ 7 : Rat) * (2 : Rat) ^ 128 * y ^ tick.val
        ≤ ((1 - 1 / (2 : Rat) ^ 63) ^ 2 * (1 - 4 / 10 ^ 9 : Rat)) * (2 : Rat) ^ 128 * y ^ tick.val :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (by positivity)) hy_nn
      _ = (1 - 1 / (2 : Rat) ^ 63) ^ 2 * ((1 - 4 / 10 ^ 9 : Rat) * (2 : Rat) ^ 128 * y ^ tick.val) := by ring
      _ ≤ (1 - 1 / (2 : Rat) ^ 63) ^ 2 * ((r18.val : Rat) / (2 : Rat) ^ 32) ^ 2 :=
          mul_le_mul_of_nonneg_left hr18_div_lo (by norm_num)
      _ ≤ (s.val : Rat) ^ 2 := hsq
  · have hdiv_le : (s.val : Rat) ≤ (r18.val : Rat) / (2 : Rat) ^ 32 := by
      rw [hsv', le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self r18.val (2 ^ 32)
    have hsq := pow_le_pow_left₀ (by positivity) hdiv_le 2
    have hr18_div_hi : ((r18.val : Rat) / (2 : Rat) ^ 32) ^ 2 ≤
        (1 + 1 / 10 ^ 7 : Rat) * (2 : Rat) ^ 128 * y ^ tick.val := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc (r18.val : Rat) ^ 2
          ≤ (1 + 1 / 10 ^ 7 : Rat) * (2 : Rat) ^ 192 * y ^ tick.val := hr18_hi'
        _ = (1 + 1 / 10 ^ 7 : Rat) * (2 : Rat) ^ 128 * y ^ tick.val * ((2 : Rat) ^ 32) ^ 2 := by
            rw [h192]; ring
    exact le_trans hsq hr18_div_hi

private lemma neg_tick_tail (abs_tick : Std.I32) (r9 : Std.U128)
    (hat0 : 0 ≤ abs_tick.val) (hathi : abs_tick.val ≤ 443636)
    (hr9_le : r9.val ≤ 2 ^ 64)
    (hr9_lo : cNegLo ^ 10 * (2 : Rat) ^ 128 * y ^ (-(lowBits abs_tick.val.toNat 10 : Int)) ≤ (r9.val : Rat) ^ 2)
    (hr9_hi : (r9.val : Rat) ^ 2 ≤ cHi ^ 10 * (2 : Rat) ^ 128 * y ^ (-(lowBits abs_tick.val.toNat 10 : Int))) :
    ∃ r18 : Std.U128,
      (do
        let ratio10 ← if (abs_tick &&& 1024#i32 != 0#i32) = true then do let i11 ← r9 * 17526086738831147013#u128; i11 >>> 64#i32 else ok r9
        let ratio11 ← if (abs_tick &&& 2048#i32 != 0#i32) = true then do let i12 ← ratio10 * 16651378430235024244#u128; i12 >>> 64#i32 else ok ratio10
        let ratio12 ← if (abs_tick &&& 4096#i32 != 0#i32) = true then do let i13 ← ratio11 * 15030750278693429944#u128; i13 >>> 64#i32 else ok ratio11
        let ratio13 ← if (abs_tick &&& 8192#i32 != 0#i32) = true then do let i14 ← ratio12 * 12247334978882834399#u128; i14 >>> 64#i32 else ok ratio12
        let ratio14 ← if (abs_tick &&& 16384#i32 != 0#i32) = true then do let i15 ← ratio13 * 8131365268884726200#u128; i15 >>> 64#i32 else ok ratio13
        let ratio15 ← if (abs_tick &&& 32768#i32 != 0#i32) = true then do let i16 ← ratio14 * 3584323654723342297#u128; i16 >>> 64#i32 else ok ratio14
        let ratio16 ← if (abs_tick &&& 65536#i32 != 0#i32) = true then do let i17 ← ratio15 * 696457651847595233#u128; i17 >>> 64#i32 else ok ratio15
        let ratio17 ← if (abs_tick &&& 131072#i32 != 0#i32) = true then do let i18 ← ratio16 * 26294789957452057#u128; i18 >>> 64#i32 else ok ratio16
        if (abs_tick &&& 262144#i32 != 0#i32) = true then do let i19 ← ratio17 * 37481735321082#u128; i19 >>> 64#i32 else ok ratio17) =
      Result.ok r18 ∧
      cNegLo ^ 19 * (2 : Rat) ^ 128 * y ^ (-(lowBits abs_tick.val.toNat 19 : Int)) ≤ (r18.val : Rat) ^ 2 ∧
      (r18.val : Rat) ^ 2 ≤ cHi ^ 19 * (2 : Rat) ^ 128 * y ^ (-(lowBits abs_tick.val.toNat 19 : Int)) := by
  obtain ⟨r10, hr10, hr10_le, hr10_lo, hr10_hi⟩ := neg_tick_branch (c := 17526086738831147013#u128) (m := 1024#i32) (k := 10)
    hat0 hathi hr9_le (by decide) (by decide) (by decide) hr9_lo hr9_hi (by
      simpa [show (17526086738831147013#u128).val = 17526086738831147013 from rfl] using neg_c_bound_10)
  rw [hr10, bind_ok]
  obtain ⟨r11, hr11, hr11_le, hr11_lo, hr11_hi⟩ := neg_tick_branch (c := 16651378430235024244#u128) (m := 2048#i32) (k := 11)
    hat0 hathi hr10_le (by decide) (by decide) (by decide) hr10_lo hr10_hi (by
      simpa [show (16651378430235024244#u128).val = 16651378430235024244 from rfl] using neg_c_bound_11)
  rw [hr11, bind_ok]
  obtain ⟨r12, hr12, hr12_le, hr12_lo, hr12_hi⟩ := neg_tick_branch (c := 15030750278693429944#u128) (m := 4096#i32) (k := 12)
    hat0 hathi hr11_le (by decide) (by decide) (by decide) hr11_lo hr11_hi (by
      simpa [show (15030750278693429944#u128).val = 15030750278693429944 from rfl] using neg_c_bound_12)
  rw [hr12, bind_ok]
  obtain ⟨r13, hr13, hr13_le, hr13_lo, hr13_hi⟩ := neg_tick_branch (c := 12247334978882834399#u128) (m := 8192#i32) (k := 13)
    hat0 hathi hr12_le (by decide) (by decide) (by decide) hr12_lo hr12_hi (by
      simpa [show (12247334978882834399#u128).val = 12247334978882834399 from rfl] using neg_c_bound_13)
  rw [hr13, bind_ok]
  obtain ⟨r14, hr14, hr14_le, hr14_lo, hr14_hi⟩ := neg_tick_branch (c := 8131365268884726200#u128) (m := 16384#i32) (k := 14)
    hat0 hathi hr13_le (by decide) (by decide) (by decide) hr13_lo hr13_hi (by
      simpa [show (8131365268884726200#u128).val = 8131365268884726200 from rfl] using neg_c_bound_14)
  rw [hr14, bind_ok]
  obtain ⟨r15, hr15, hr15_le, hr15_lo, hr15_hi⟩ := neg_tick_branch (c := 3584323654723342297#u128) (m := 32768#i32) (k := 15)
    hat0 hathi hr14_le (by decide) (by decide) (by decide) hr14_lo hr14_hi (by
      simpa [show (3584323654723342297#u128).val = 3584323654723342297 from rfl] using neg_c_bound_15)
  rw [hr15, bind_ok]
  obtain ⟨r16, hr16, hr16_le, hr16_lo, hr16_hi⟩ := neg_tick_branch (c := 696457651847595233#u128) (m := 65536#i32) (k := 16)
    hat0 hathi hr15_le (by decide) (by decide) (by decide) hr15_lo hr15_hi (by
      simpa [show (696457651847595233#u128).val = 696457651847595233 from rfl] using neg_c_bound_16)
  rw [hr16, bind_ok]
  obtain ⟨r17, hr17, hr17_le, hr17_lo, hr17_hi⟩ := neg_tick_branch (c := 26294789957452057#u128) (m := 131072#i32) (k := 17)
    hat0 hathi hr16_le (by decide) (by decide) (by decide) hr16_lo hr16_hi (by
      simpa [show (26294789957452057#u128).val = 26294789957452057 from rfl] using neg_c_bound_17)
  rw [hr17, bind_ok]
  obtain ⟨r18, hr18, _, hr18_lo, hr18_hi⟩ := neg_tick_branch (c := 37481735321082#u128) (m := 262144#i32) (k := 18)
    hat0 hathi hr17_le (by decide) (by decide) (by decide) hr17_lo hr17_hi (by
      simpa [show (37481735321082#u128).val = 37481735321082 from rfl] using neg_c_bound_18)
  rw [hr18]
  exact ⟨r18, rfl, hr18_lo, hr18_hi⟩

private lemma iscalar_tryMk_ok (ty : IScalarTy) (x : Int) (h : IScalar.inBounds ty x) :
    ∃ y : IScalar ty, IScalar.tryMk ty x = Result.ok y ∧ y.val = x := by
  have heq := IScalar.tryMkOpt_eq ty x
  cases hopt : IScalar.tryMkOpt ty x with
  | none => rw [hopt] at heq; exact absurd h heq
  | some y =>
    rw [hopt] at heq
    exact ⟨y, by simp only [IScalar.tryMk, hopt, Result.ofOption], heq.1⟩

private lemma i32_abs_ok (tick : Std.I32)
    (htlo : (-443636 : Int) ≤ tick.val) (htneg : tick.val < 0) :
    ∃ abs_tick : Std.I32,
      core.num.I32.abs tick = Result.ok abs_tick ∧ abs_tick.val = -tick.val := by
  unfold core.num.I32.abs
  have hnat : (tick.val.natAbs : Int) = -tick.val := by omega
  have hb : IScalar.inBounds .I32 (tick.val.natAbs : Int) := by
    simp only [IScalar.inBounds, IScalarTy.numBits]; omega
  obtain ⟨y, hy, hyv⟩ := iscalar_tryMk_ok .I32 (tick.val.natAbs : Int) hb
  exact ⟨y, hy, by omega⟩

private lemma get_sqrt_price_negative_tick_bounds (tick : Std.I32)
    (htlo : (-443636 : Int) ≤ tick.val) (htneg : tick.val < 0) :
    ∃ s : Std.U128,
      math.tick_math.get_sqrt_price_negative_tick tick = Result.ok s ∧
      (1 - 1 / 10 ^ 7 : Rat) * (2 : Rat) ^ 128 * y ^ tick.val ≤ (s.val : Rat) ^ 2 ∧
      (s.val : Rat) ^ 2 ≤ (1 + 1 / 10 ^ 7 : Rat) * (2 : Rat) ^ 128 * y ^ tick.val := by
  unfold math.tick_math.get_sqrt_price_negative_tick
  obtain ⟨abs_tick, habs_ok, habs_v⟩ := i32_abs_ok tick htlo htneg
  rw [habs_ok, bind_ok]
  simp only [lift, bind_ok]
  have hat0 : 0 ≤ abs_tick.val := by omega
  have hathi : abs_tick.val ≤ 443636 := by omega
  have h0 : ∃ r0 : Std.U128,
      (if (abs_tick &&& 1#i32) != 0#i32 then Result.ok 18445821805675392311#u128
       else Result.ok 18446744073709551616#u128) = Result.ok r0 ∧
      r0.val ≤ 2 ^ 64 ∧
      cNegLo ^ 1 * (2 : Rat) ^ 128 * y ^ (-(lowBits abs_tick.val.toNat 1 : Int)) ≤ (r0.val : Rat) ^ 2 ∧
      (r0.val : Rat) ^ 2 ≤ cHi ^ 1 * (2 : Rat) ^ 128 * y ^ (-(lowBits abs_tick.val.toNat 1 : Int)) := by
    have hiff := i32_and_bit_ne_zero abs_tick 1#i32 0 hat0 (by decide) (by decide)
    rw [lowBits_succ]
    have hlb0 : lowBits abs_tick.val.toNat 0 = 0 := by simp [lowBits, Nat.mod_one]
    rw [hlb0, Nat.zero_add, pow_one, pow_one]
    by_cases hb : abs_tick.val.toNat.testBit 0 = true
    · have hc : ((abs_tick &&& 1#i32) != 0#i32) = true := hiff.mpr hb
      simp only [hc, ite_true, hb]
      refine ⟨18445821805675392311#u128, rfl, by decide, ?_, ?_⟩
      · have h := neg_c_bound_0.1
        rw [div_pow, show ((2 : Rat) ^ 64) ^ 2 = (2 : Rat) ^ 128 by norm_num, le_div_iff₀ (by positivity)] at h
        have hv : ((18445821805675392311#u128).val : Rat) = 18445821805675392311 := by norm_num
        have hle : cNegLo ≤ (10 ^ 10 - 1 : Rat) / 10 ^ 10 := by norm_num [cNegLo]
        have hy1 : (0 : Rat) ≤ y ^ (-(1 : Int)) := le_of_lt (zpow_pos y_pos _)
        rw [hv]
        calc cNegLo * (2 : Rat) ^ 128 * y ^ (-(1 : Int))
            ≤ ((10 ^ 10 - 1 : Rat) / 10 ^ 10) * (2 : Rat) ^ 128 * y ^ (-(1 : Int)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) hy1
          _ ≤ 18445821805675392311 ^ 2 := by linarith
      · have h := neg_c_bound_0.2
        rw [div_pow, show ((2 : Rat) ^ 64) ^ 2 = (2 : Rat) ^ 128 by norm_num, div_le_iff₀ (by positivity)] at h
        have hv : ((18445821805675392311#u128).val : Rat) = 18445821805675392311 := by norm_num
        rw [hv, cHi]; linarith
    · have hc : ¬(((abs_tick &&& 1#i32) != 0#i32) = true) := fun h => hb (hiff.mp h)
      simp only [hc, hb]
      refine ⟨18446744073709551616#u128, rfl, by decide, ?_, ?_⟩
      · have hv : ((18446744073709551616#u128).val : Rat) = 2 ^ 64 := by norm_num
        rw [hv, cNegLo]; norm_num
      · have hv : ((18446744073709551616#u128).val : Rat) = 2 ^ 64 := by norm_num
        rw [hv, cHi]; norm_num
  obtain ⟨r0, hr0, hr0_le, hr0_lo, hr0_hi⟩ := h0
  rw [hr0, bind_ok]
  obtain ⟨r1, hr1, hr1_le, hr1_lo, hr1_hi⟩ := neg_tick_branch (c := 18444899583751176498#u128) (m := 2#i32) (k := 1)
    hat0 hathi hr0_le (by decide) (by decide) (by decide) hr0_lo hr0_hi (by
      simpa [show (18444899583751176498#u128).val = 18444899583751176498 from rfl] using neg_c_bound_1)
  rw [hr1, bind_ok]
  obtain ⟨r2, hr2, hr2_le, hr2_lo, hr2_hi⟩ := neg_tick_branch (c := 18443055278223354162#u128) (m := 4#i32) (k := 2)
    hat0 hathi hr1_le (by decide) (by decide) (by decide) hr1_lo hr1_hi (by
      simpa [show (18443055278223354162#u128).val = 18443055278223354162 from rfl] using neg_c_bound_2)
  rw [hr2, bind_ok]
  obtain ⟨r3, hr3, hr3_le, hr3_lo, hr3_hi⟩ := neg_tick_branch (c := 18439367220385604838#u128) (m := 8#i32) (k := 3)
    hat0 hathi hr2_le (by decide) (by decide) (by decide) hr2_lo hr2_hi (by
      simpa [show (18439367220385604838#u128).val = 18439367220385604838 from rfl] using neg_c_bound_3)
  rw [hr3, bind_ok]
  obtain ⟨r4, hr4, hr4_le, hr4_lo, hr4_hi⟩ := neg_tick_branch (c := 18431993317065449817#u128) (m := 16#i32) (k := 4)
    hat0 hathi hr3_le (by decide) (by decide) (by decide) hr3_lo hr3_hi (by
      simpa [show (18431993317065449817#u128).val = 18431993317065449817 from rfl] using neg_c_bound_4)
  rw [hr4, bind_ok]
  obtain ⟨r5, hr5, hr5_le, hr5_lo, hr5_hi⟩ := neg_tick_branch (c := 18417254355718160513#u128) (m := 32#i32) (k := 5)
    hat0 hathi hr4_le (by decide) (by decide) (by decide) hr4_lo hr4_hi (by
      simpa [show (18417254355718160513#u128).val = 18417254355718160513 from rfl] using neg_c_bound_5)
  rw [hr5, bind_ok]
  obtain ⟨r6, hr6, hr6_le, hr6_lo, hr6_hi⟩ := neg_tick_branch (c := 18387811781193591352#u128) (m := 64#i32) (k := 6)
    hat0 hathi hr5_le (by decide) (by decide) (by decide) hr5_lo hr5_hi (by
      simpa [show (18387811781193591352#u128).val = 18387811781193591352 from rfl] using neg_c_bound_6)
  rw [hr6, bind_ok]
  obtain ⟨r7, hr7, hr7_le, hr7_lo, hr7_hi⟩ := neg_tick_branch (c := 18329067761203520168#u128) (m := 128#i32) (k := 7)
    hat0 hathi hr6_le (by decide) (by decide) (by decide) hr6_lo hr6_hi (by
      simpa [show (18329067761203520168#u128).val = 18329067761203520168 from rfl] using neg_c_bound_7)
  rw [hr7, bind_ok]
  obtain ⟨r8, hr8, hr8_le, hr8_lo, hr8_hi⟩ := neg_tick_branch (c := 18212142134806087854#u128) (m := 256#i32) (k := 8)
    hat0 hathi hr7_le (by decide) (by decide) (by decide) hr7_lo hr7_hi (by
      simpa [show (18212142134806087854#u128).val = 18212142134806087854 from rfl] using neg_c_bound_8)
  rw [hr8, bind_ok]
  obtain ⟨r9, hr9, hr9_le, hr9_lo, hr9_hi⟩ := neg_tick_branch (c := 17980523815641551639#u128) (m := 512#i32) (k := 9)
    hat0 hathi hr8_le (by decide) (by decide) (by decide) hr8_lo hr8_hi (by
      simpa [show (17980523815641551639#u128).val = 17980523815641551639 from rfl] using neg_c_bound_9)
  rw [hr9, bind_ok]
  obtain ⟨r18, hr18, hr18_lo, hr18_hi⟩ := neg_tick_tail abs_tick r9 hat0 hathi hr9_le hr9_lo hr9_hi
  rw [hr18]
  have hlb19 : lowBits abs_tick.val.toNat 19 = abs_tick.val.toNat := lowBits_eq_of_lt (by omega)
  have hyt : -(lowBits abs_tick.val.toNat 19 : Int) = tick.val := by
    rw [hlb19, Int.toNat_of_nonneg hat0, habs_v]; omega
  rw [hyt] at hr18_lo hr18_hi
  have hy_nn : (0 : Rat) ≤ y ^ tick.val := le_of_lt (zpow_pos y_pos _)
  refine ⟨r18, rfl, ?_, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cNegLo_pow_ge 19 (le_refl _)) (by positivity)) hy_nn) hr18_lo
  · exact le_trans hr18_hi (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cHi_pow_le 19 (le_refl _)) (by positivity)) hy_nn)

private lemma sqrt_price_from_tick_index_bounds (tick : Std.I32)
    (hlo : (-443636 : Int) ≤ tick.val) (hhi : tick.val ≤ 443636) :
    ∃ s : Std.U128,
      math.tick_math.sqrt_price_from_tick_index tick = Result.ok s ∧
      (1 - 1 / 10 ^ 7 : Rat) * (2 : Rat) ^ 128 * y ^ tick.val ≤ (s.val : Rat) ^ 2 ∧
      (s.val : Rat) ^ 2 ≤ (1 + 1 / 10 ^ 7 : Rat) * (2 : Rat) ^ 128 * y ^ tick.val := by
  unfold math.tick_math.sqrt_price_from_tick_index
  by_cases hge : (tick ≥ 0#i32)
  · simp only [hge, ite_true]
    exact get_sqrt_price_positive_tick_bounds tick hge hhi
  · simp only [hge, ite_false]
    have hlt : tick.val < 0 := by
      have : ¬((0#i32).val ≤ tick.val) := hge
      have h0 : (0#i32).val = 0 := rfl
      omega
    exact get_sqrt_price_negative_tick_bounds tick hlo hlt

private lemma result_ok_inj {α : Type _} {a b : α} (h : Result.ok a = Result.ok b) : a = b :=
  Result.ok_injective h

private lemma sqrt_price_strict_mono (t1 t2 : Std.I32)
    (h1lo : (-443636 : Int) ≤ t1.val) (h1hi : t1.val ≤ 443636)
    (h2lo : (-443636 : Int) ≤ t2.val) (h2hi : t2.val ≤ 443636)
    (hlt : t1.val < t2.val)
    {s1 s2 : Std.U128}
    (hs1 : math.tick_math.sqrt_price_from_tick_index t1 = Result.ok s1)
    (hs2 : math.tick_math.sqrt_price_from_tick_index t2 = Result.ok s2) :
    s1.val < s2.val := by
  obtain ⟨s1', hs1', _, h1_hi⟩ := sqrt_price_from_tick_index_bounds t1 h1lo h1hi
  obtain ⟨s2', hs2', h2_lo, _⟩ := sqrt_price_from_tick_index_bounds t2 h2lo h2hi
  rw [hs1] at hs1'; have he1 : s1 = s1' := result_ok_inj hs1'; subst he1
  rw [hs2] at hs2'; have he2 : s2 = s2' := result_ok_inj hs2'; subst he2
  have hstep : y ^ (t1.val + 1) ≤ y ^ t2.val :=
    zpow_le_zpow_right₀ (le_of_lt y_gt_one) (by omega)
  have hyt1_pos : (0 : Rat) < y ^ t1.val := zpow_pos y_pos _
  have h1_lt : (1 + 1 / 10 ^ 7 : Rat) < (1 - 1 / 10 ^ 7 : Rat) * y := by norm_num [y]
  have hsq_lt : (s1.val : Rat) ^ 2 < (s2.val : Rat) ^ 2 := by
    calc (s1.val : Rat) ^ 2
        ≤ (1 + 1 / 10 ^ 7 : Rat) * (2 : Rat) ^ 128 * y ^ t1.val := h1_hi
      _ < ((1 - 1 / 10 ^ 7 : Rat) * y) * (2 : Rat) ^ 128 * y ^ t1.val :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h1_lt (by positivity)) hyt1_pos
      _ = (1 - 1 / 10 ^ 7 : Rat) * (2 : Rat) ^ 128 * y ^ (t1.val + 1) := by
          rw [zpow_add_one₀ (ne_of_gt y_pos)]; ring
      _ ≤ (1 - 1 / 10 ^ 7 : Rat) * (2 : Rat) ^ 128 * y ^ t2.val :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ ≤ (s2.val : Rat) ^ 2 := h2_lo
  by_contra hge
  have hge' : s2.val ≤ s1.val := le_of_not_gt hge
  have hge_q : (s2.val : Rat) ≤ (s1.val : Rat) := by exact_mod_cast hge'
  have hsq_ge := pow_le_pow_left₀ (by positivity) hge_q 2
  exact not_lt.mpr hsq_ge hsq_lt

private lemma neg_min_skip {r c : Std.U128} {m : Std.I32}
    (h : ((443636#i32 &&& m) != 0#i32) = false) :
    (if (443636#i32 &&& m != 0#i32) = true then (do let i ← r * c; i >>> 64#i32) else Result.ok r) =
    Result.ok r := by
  simp only [h, Bool.false_eq_true, ite_false]

private lemma neg_min_mul {r c r' : Std.U128} {m : Std.I32}
    (h : ((443636#i32 &&& m) != 0#i32) = true)
    (hm : r.val * c.val < 2 ^ 128)
    (hr : r'.val = (r.val * c.val) / 2 ^ 64) :
    (if (443636#i32 &&& m != 0#i32) = true then (do let i ← r * c; i >>> 64#i32) else Result.ok r) =
    Result.ok r' := by
  simp only [h, ite_true]
  obtain ⟨p, hp, hpv⟩ := u128_mul_ok r c hm
  rw [hp, bind_ok]
  obtain ⟨q, hq, hqv⟩ := u128_shr_i32 p 64#i32 (by decide) (by decide)
  rw [hq]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hqv, hpv, hr]
  rfl

private lemma sqrt_price_from_tick_index_min :
    math.tick_math.sqrt_price_from_tick_index (-443636)#i32 =
    Result.ok math.tick_math.MIN_SQRT_PRICE_X64 := by
  have hmin : math.tick_math.MIN_SQRT_PRICE_X64 = 4295048016#u128 := by
    unfold math.tick_math.MIN_SQRT_PRICE_X64; rfl
  rw [hmin]
  unfold math.tick_math.sqrt_price_from_tick_index math.tick_math.get_sqrt_price_negative_tick
  have hlt : ¬((-443636)#i32 ≥ 0#i32) := by decide
  simp only [hlt, ite_false]
  have habs : core.num.I32.abs (-443636)#i32 = Result.ok 443636#i32 := by
    unfold core.num.I32.abs IScalar.tryMk IScalar.tryMkOpt
    have hcb : IScalar.check_bounds .I32 (((-443636)#i32).val.natAbs : Int) = true := by decide
    simp only [hcb, _root_.dite_true, ofOption]
    rfl
  rw [habs, bind_ok]
  simp only [lift, bind_ok]
  have h0 : ((443636#i32 &&& 1#i32) != 0#i32) = false := by decide
  simp only [h0, Bool.false_eq_true, ite_false, bind_ok]
  rw [neg_min_skip (m := 2#i32) (by decide), bind_ok]
  rw [neg_min_mul (m := 4#i32) (r' := 18443055278223354162#u128) (by decide) (by decide) (by decide), bind_ok]
  rw [neg_min_skip (m := 8#i32) (by decide), bind_ok]
  rw [neg_min_mul (m := 16#i32) (r' := 18428307471288117479#u128) (by decide) (by decide) (by decide), bind_ok]
  rw [neg_min_mul (m := 32#i32) (r' := 18398847226801858501#u128) (by decide) (by decide) (by decide), bind_ok]
  rw [neg_min_mul (m := 64#i32) (r' := 18340067951587015306#u128) (by decide) (by decide) (by decide), bind_ok]
  rw [neg_min_mul (m := 128#i32) (r' := 18223072152272561885#u128) (by decide) (by decide) (by decide), bind_ok]
  rw [neg_min_skip (m := 256#i32) (by decide), bind_ok]
  rw [neg_min_skip (m := 512#i32) (by decide), bind_ok]
  rw [neg_min_mul (m := 1024#i32) (r' := 17313578044587773368#u128) (by decide) (by decide) (by decide), bind_ok]
  rw [neg_min_skip (m := 2048#i32) (by decide), bind_ok]
  rw [neg_min_skip (m := 4096#i32) (by decide), bind_ok]
  rw [neg_min_skip (m := 8192#i32) (by decide), bind_ok]
  rw [neg_min_mul (m := 16384#i32) (r' := 7631863196526440527#u128) (by decide) (by decide) (by decide), bind_ok]
  rw [neg_min_mul (m := 32768#i32) (r' := 1482921196045045371#u128) (by decide) (by decide) (by decide), bind_ok]
  rw [neg_min_skip (m := 65536#i32) (by decide), bind_ok]
  rw [neg_min_mul (m := 131072#i32) (r' := 2113820261052536#u128) (by decide) (by decide) (by decide), bind_ok]
  rw [neg_min_mul (m := 262144#i32) (r' := 4295048016#u128) (by decide) (by decide) (by decide)]

/-! ## Section 3a: Aeneas Arithmetic & Bitwise Specs for U32, U128, I128, I32 -/

private lemma u32_sub_ok (a b : Std.U32) (h : b.val ≤ a.val) :
    ∃ r : Std.U32, a - b = Result.ok r ∧ r.val = a.val - b.val := by
  refine ⟨⟨BitVec.ofNat 32 (a.val - b.val)⟩, ?_, ?_⟩
  · change UScalar.sub a b = _
    unfold UScalar.sub
    have hnot : ¬(a.val < b.val) := Nat.not_lt.mpr h
    simp only [hnot, ite_false]
    rfl
  · change (BitVec.ofNat 32 (a.val - b.val)).toNat = a.val - b.val
    rw [BitVec.toNat_ofNat]
    have ha : a.val < 2 ^ 32 := a.bv.isLt
    exact Nat.mod_eq_of_lt (by omega)

private lemma u32_add_ok (a b : Std.U32) (h : a.val + b.val < 2 ^ 32) :
    ∃ r : Std.U32, a + b = Result.ok r ∧ r.val = a.val + b.val := by
  have hb : UScalar.inBounds .U32 (a.val + b.val) := by
    simp only [UScalar.inBounds, UScalarTy.numBits]; omega
  have heq := UScalar.tryMkOpt_eq .U32 (a.val + b.val)
  cases hopt : UScalar.tryMkOpt .U32 (a.val + b.val) with
  | none => rw [hopt] at heq; exact absurd hb heq
  | some r =>
    rw [hopt] at heq
    refine ⟨r, ?_, heq.1⟩
    change UScalar.tryMk .U32 (a.val + b.val) = _
    simp only [UScalar.tryMk, hopt, Result.ofOption]

private lemma u128_shr_u128 (x s : Std.U128) (hs : s.val < 128) :
    ∃ r : Std.U128, x >>> s = Result.ok r ∧ r.val = x.val / 2 ^ s.val := by
  refine ⟨⟨x.bv >>> s.val⟩, ?_, ?_⟩
  · change UScalar.shiftRight x s.val = _
    unfold UScalar.shiftRight
    have hlt : s.val < UScalarTy.U128.numBits := hs
    simp only [hlt, ite_true]
    rfl
  · change (x.bv >>> s.val).toNat = x.bv.toNat / 2 ^ s.val
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private lemma u32_hcast_i128_val (x : Std.U32) :
    (UScalar.hcast .I128 x).val = (x.val : Int) := by
  have hlt : x.bv.toNat < 2 ^ 32 := x.bv.isLt
  change (x.bv.setWidth 128).toInt = (x.bv.toNat : Int)
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
  have hmod : x.bv.toNat % 2 ^ 128 = x.bv.toNat := Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  have hcond : 2 * x.bv.toNat < 2 ^ 128 := by omega
  simp only [hcond, ite_true]

private lemma u128_hcast_i128_val (x : Std.U128) (hx : x.val < 2 ^ 127) :
    (UScalar.hcast .I128 x).val = (x.val : Int) := by
  have hlt : x.bv.toNat < 2 ^ 127 := hx
  change (x.bv.setWidth 128).toInt = (x.bv.toNat : Int)
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
  have hmod : x.bv.toNat % 2 ^ 128 = x.bv.toNat := Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  have hcond : 2 * x.bv.toNat < 2 ^ 128 := by omega
  simp only [hcond, ite_true]

private lemma i128_sub_ok (a b : Std.I128)
    (hlo : -(2 ^ 127 : Int) ≤ a.val - b.val) (hhi : a.val - b.val < 2 ^ 127) :
    ∃ r : Std.I128, a - b = Result.ok r ∧ r.val = a.val - b.val := by
  have hb : IScalar.inBounds .I128 (a.val - b.val) := by
    simp only [IScalar.inBounds, IScalarTy.numBits]; omega
  exact iscalar_tryMk_ok .I128 (a.val - b.val) hb

private lemma i128_add_ok (a b : Std.I128)
    (hlo : -(2 ^ 127 : Int) ≤ a.val + b.val) (hhi : a.val + b.val < 2 ^ 127) :
    ∃ r : Std.I128, a + b = Result.ok r ∧ r.val = a.val + b.val := by
  have hb : IScalar.inBounds .I128 (a.val + b.val) := by
    simp only [IScalar.inBounds, IScalarTy.numBits]; omega
  exact iscalar_tryMk_ok .I128 (a.val + b.val) hb

private lemma i128_mul_ok (a b : Std.I128)
    (hlo : -(2 ^ 127 : Int) ≤ a.val * b.val) (hhi : a.val * b.val < 2 ^ 127) :
    ∃ r : Std.I128, a * b = Result.ok r ∧ r.val = a.val * b.val := by
  have hb : IScalar.inBounds .I128 (a.val * b.val) := by
    simp only [IScalar.inBounds, IScalarTy.numBits]; omega
  exact iscalar_tryMk_ok .I128 (a.val * b.val) hb

private lemma i128_shl_32_ok (x : Std.I128)
    (hlo : (-32 : Int) ≤ x.val) (hhi : x.val ≤ 31) :
    ∃ r : Std.I128, x <<< 32#i32 = Result.ok r ∧ r.val = x.val * 2 ^ 32 := by
  refine ⟨⟨x.bv.shiftLeft 32⟩, ?_, ?_⟩
  · change IScalar.shiftLeft_IScalar x 32#i32 = _
    unfold IScalar.shiftLeft_IScalar IScalar.shiftLeft
    have hge : (32#i32).val ≥ 0 := by decide
    have hlt : (32#i32).toNat < IScalarTy.I128.numBits := by decide
    simp only [hge, ite_true, hlt]
    rfl
  · change (x.bv <<< 32).toInt = x.bv.toInt * 2 ^ 32
    have hx_lt : x.bv.toNat < 2 ^ 128 := x.bv.isLt
    have htoInt : x.bv.toInt = if 2 * x.bv.toNat < 2 ^ 128 then (x.bv.toNat : Int) else (x.bv.toNat : Int) - 2 ^ 128 :=
      BitVec.toInt_eq_toNat_cond x.bv
    change (-32 : Int) ≤ x.bv.toInt at hlo
    change x.bv.toInt ≤ 31 at hhi
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [htoInt] at hlo hhi ⊢
    by_cases hx_pos : 2 * x.bv.toNat < 2 ^ 128
    · simp only [hx_pos, ite_true] at hlo hhi ⊢
      have hx_le : x.bv.toNat ≤ 31 := by omega
      have hmod : x.bv.toNat * 2 ^ 32 % 2 ^ 128 = x.bv.toNat * 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hc : 2 * (x.bv.toNat * 2 ^ 32) < 2 ^ 128 := by omega
      simp only [hc, ite_true, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    · simp only [hx_pos, ite_false] at hlo hhi ⊢
      set d : Nat := 2 ^ 128 - x.bv.toNat
      have hd_pos : 0 < d := by omega
      have hd_le : d ≤ 32 := by omega
      have hx_eq : x.bv.toNat = 2 ^ 128 - d := by omega
      have hmul_eq : x.bv.toNat * 2 ^ 32 = 2 ^ 128 * (2 ^ 32 - 1) + (2 ^ 128 - d * 2 ^ 32) := by
        rw [hx_eq]; omega
      have hrem_lt : 2 ^ 128 - d * 2 ^ 32 < 2 ^ 128 := by omega
      have hmod : x.bv.toNat * 2 ^ 32 % 2 ^ 128 = 2 ^ 128 - d * 2 ^ 32 := by
        rw [hmul_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
      rw [hmod]
      have hc : ¬(2 * (2 ^ 128 - d * 2 ^ 32) < 2 ^ 128) := by omega
      simp only [hc, ite_false]
      have hsub1 : d * 2 ^ 32 ≤ 2 ^ 128 := by omega
      have hcast1 : ((2 ^ 128 - d * 2 ^ 32 : Nat) : Int) = (2 ^ 128 : Int) - (d : Int) * 2 ^ 32 := by
        rw [Nat.cast_sub hsub1]; push_cast; ring
      have hcast2 : (x.bv.toNat : Int) - (2 ^ 128 : Int) = -(d : Int) := by omega
      rw [hcast1, hcast2]; ring

private lemma i128_shr_i32_ok (x : Std.I128) (s : Std.I32)
    (hs0 : 0 ≤ s.val) (hs : s.val.toNat < 128) :
    ∃ r : Std.I128, x >>> s = Result.ok r ∧ r.val = x.val / (2 ^ s.val.toNat : Int) := by
  refine ⟨⟨x.bv.sshiftRight s.val.toNat⟩, ?_, ?_⟩
  · change IScalar.shiftRight_IScalar x s = _
    unfold IScalar.shiftRight_IScalar IScalar.shiftRight
    have hge : s.val ≥ 0 := hs0
    have hlt : s.toNat < IScalarTy.I128.numBits := hs
    simp only [hge, ite_true, hlt]
  · change (x.bv.sshiftRight s.val.toNat).toInt = x.bv.toInt / (2 ^ s.val.toNat : Int)
    rw [BitVec.toInt_sshiftRight]
    exact Int.shiftRight_eq_div_pow x.bv.toInt s.val.toNat

private lemma i32_try_from_i128_ok (x : Std.I128)
    (hlo : -(2 ^ 31 : Int) ≤ x.val) (hhi : x.val < 2 ^ 31) :
    ∃ y : Std.I32,
      I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from x = Result.ok (.Ok y) ∧
      y.val = x.val := by
  unfold I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from
  have hb : IScalar.inBounds .I32 x.val := by
    simp only [IScalar.inBounds, IScalarTy.numBits]; omega
  have heq := IScalar.tryMkOpt_eq .I32 x.val
  cases hopt : IScalar.tryMkOpt .I32 x.val with
  | none => rw [hopt] at heq; exact absurd hb heq
  | some y =>
    rw [hopt] at heq
    exact ⟨y, rfl, heq.1⟩

/-! ## Section 3b: Leading Zeros, Normalization, and 14-Step Binary Log Loop -/

private lemma leading_zeros_msb (p : Std.U128)
    (hlo : 2 ^ 32 ≤ p.val) (hhi : p.val < 2 ^ 96) :
    let lz := core.num.U128.leading_zeros p
    lz.val = 128 - Nat.log 2 p.val - 1 ∧
    32 ≤ Nat.log 2 p.val ∧ Nat.log 2 p.val ≤ 95 ∧
    2 ^ (Nat.log 2 p.val) ≤ p.val ∧ p.val < 2 ^ (Nat.log 2 p.val + 1) := by
  have hlog_lo : 32 ≤ Nat.log 2 p.val := Nat.le_log_of_pow_le (by decide) hlo
  have hlog_hi : Nat.log 2 p.val < 96 := Nat.log_lt_of_lt_pow (by omega) hhi
  have hp_lo : 2 ^ (Nat.log 2 p.val) ≤ p.val := Nat.pow_log_le_self 2 (by omega)
  have hp_hi : p.val < 2 ^ (Nat.log 2 p.val + 1) := Nat.lt_pow_succ_log_self (by decide) p.val
  have hne : p.bv ≠ 0 := by
    intro h0
    have : p.val = 0 := by change p.bv.toNat = 0; rw [h0]; rfl
    omega
  have hlz : (core.num.U128.leading_zeros p).val = 128 - Nat.log 2 p.val - 1 := by
    change (BitVec.ofNat 32 (BitVec.leadingZeros p.bv)).toNat = _
    rw [BitVec.toNat_ofNat]
    unfold BitVec.leadingZeros
    simp only [hne, ite_false]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨hlz, hlog_lo, by omega, hp_lo, hp_hi⟩

private lemma tick_index_from_sqrt_price_loop_spec :
    ∀ (rem : Nat) (k : Nat) (bit : Std.I128) (precision : Std.U32)
      (log2p_fraction_x64 : Std.I128) (r : Std.U128) (f : Nat) (x0 : Rat),
      k + rem = 14 →
      bit.val = (2 ^ (63 - k) : Int) →
      precision.val = k →
      f < 2 ^ k →
      log2p_fraction_x64.val = (f : Int) * (2 ^ (64 - k) : Int) →
      2 ^ 63 ≤ r.val → r.val < 2 ^ 64 →
      0 ≤ x0 →
      ((r.val : Rat) / (2 : Rat) ^ 63) * (2 : Rat) ^ f ≤ x0 ^ (2 ^ k) →
      x0 ^ (2 ^ k) * (1 - 1 / (2 : Rat) ^ 63) ^ (2 ^ k - 1) ≤ ((r.val : Rat) / (2 : Rat) ^ 63) * (2 : Rat) ^ f →
      ∃ (res : Std.I128) (F : Nat),
        math.tick_math.tick_index_from_sqrt_price_loop bit precision log2p_fraction_x64 r = Result.ok res ∧
        F < 2 ^ 14 ∧
        res.val = (F : Int) * (2 ^ 50 : Int) ∧
        (2 : Rat) ^ F ≤ x0 ^ (2 ^ 14) ∧
        x0 ^ (2 ^ 14) * (1 - 1 / (2 : Rat) ^ 63) ^ (2 ^ 14 - 1) ≤ (2 : Rat) ^ (F + 1) := by
  intro rem
  induction rem with
  | zero =>
    intro k bit precision log2p_fraction_x64 r f x0 hk hbit hprec hf hlog hr_lo hr_hi _ h_up h_lo
    have hk14 : k = 14 := by omega
    subst hk14
    unfold math.tick_math.tick_index_from_sqrt_price_loop
    have hbody : math.tick_math.tick_index_from_sqrt_price_loop.body bit precision log2p_fraction_x64 r =
        Result.ok (done log2p_fraction_x64) := by
      unfold math.tick_math.tick_index_from_sqrt_price_loop.body
      have hbp : math.tick_math.BIT_PRECISION = 14#u32 := by unfold math.tick_math.BIT_PRECISION; rfl
      rw [hbp]
      have hgt : bit > 0#i128 := by
        change (0#i128).val < bit.val
        have h0 : (0#i128).val = 0 := rfl
        rw [h0, hbit]; positivity
      have hnotlt : ¬(precision < 14#u32) := by
        change ¬(precision.val < (14#u32).val)
        have h14 : (14#u32).val = 14 := rfl
        omega
      simp only [hgt, ite_true, hnotlt, ite_false]
    rw [loop_done _ _ _ hbody]
    refine ⟨log2p_fraction_x64, f, rfl, hf, hlog, ?_, ?_⟩
    · have hr1 : (1 : Rat) ≤ (r.val : Rat) / (2 : Rat) ^ 63 := by
        rw [le_div_iff₀ (by positivity)]
        have hcast : ((2 ^ 63 : Nat) : Rat) ≤ (r.val : Rat) := by exact_mod_cast hr_lo
        have h63 : ((2 ^ 63 : Nat) : Rat) = (2 : Rat) ^ 63 := by norm_num
        linarith
      calc (2 : Rat) ^ f = 1 * (2 : Rat) ^ f := (one_mul _).symm
        _ ≤ ((r.val : Rat) / (2 : Rat) ^ 63) * (2 : Rat) ^ f :=
            mul_le_mul_of_nonneg_right hr1 (by positivity)
        _ ≤ x0 ^ (2 ^ 14) := h_up
    · have hr2 : (r.val : Rat) / (2 : Rat) ^ 63 ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : (r.val : Rat) ≤ ((2 ^ 64 : Nat) : Rat) := by exact_mod_cast le_of_lt hr_hi
        have h64 : ((2 ^ 64 : Nat) : Rat) = 2 * (2 : Rat) ^ 63 := by norm_num
        linarith
      calc x0 ^ (2 ^ 14) * (1 - 1 / (2 : Rat) ^ 63) ^ (2 ^ 14 - 1)
          ≤ ((r.val : Rat) / (2 : Rat) ^ 63) * (2 : Rat) ^ f := h_lo
        _ ≤ 2 * (2 : Rat) ^ f := mul_le_mul_of_nonneg_right hr2 (by positivity)
        _ = (2 : Rat) ^ (f + 1) := by rw [pow_succ]; ring
  | succ rem ih =>
    intro k bit precision log2p_fraction_x64 r f x0 hk hbit hprec hf hlog hr_lo hr_hi hx0 h_up h_lo
    have hk_lt : k < 14 := by omega
    have hmul_lt : r.val * r.val < 2 ^ 128 := by
      have : r.val * r.val < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt hr_hi hr_hi
      omega
    obtain ⟨r1, hr1, hr1v⟩ := u128_mul_ok r r hmul_lt
    obtain ⟨is2, his2, his2v⟩ := u128_shr_u32 r1 127#u32 (by decide)
    have his2v' : is2.val = r1.val / 2 ^ 127 := by rw [his2v]; rfl
    have hr1_lo : 2 ^ 126 ≤ r1.val := by
      rw [hr1v]
      have : 2 ^ 63 * 2 ^ 63 ≤ r.val * r.val := Nat.mul_le_mul hr_lo hr_lo
      omega
    have his2_le : is2.val ≤ 1 := by
      rw [his2v']
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    obtain ⟨sh, hsh, hshv⟩ := u128_add_ok 63#u128 is2 (by
      have h63 : (63#u128).val = 63 := rfl; omega)
    have hshv' : sh.val = 63 + is2.val := by rw [hshv]; rfl
    obtain ⟨r2, hr2, hr2v⟩ := u128_shr_u128 r1 sh (by omega)
    have hr2v' : r2.val = r1.val / 2 ^ (63 + is2.val) := by rw [hr2v, hshv']
    have hr2_bounds : 2 ^ 63 ≤ r2.val ∧ r2.val < 2 ^ 64 := by
      rw [hr2v']
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp his2_le with hb0 | hb1
      · rw [hb0, Nat.add_zero]
        have hr1_lt127 : r1.val < 2 ^ 127 := by
          by_contra hge
          have hge' : 2 ^ 127 ≤ r1.val := Nat.le_of_not_lt hge
          have : 1 ≤ r1.val / 2 ^ 127 := Nat.div_pos hge' (by positivity)
          omega
        exact ⟨Nat.le_div_iff_mul_le (by positivity) |>.mpr (by omega),
               Nat.div_lt_of_lt_mul (by omega)⟩
      · rw [hb1]
        have hr1_ge127 : 2 ^ 127 ≤ r1.val := by
          have : 1 ≤ r1.val / 2 ^ 127 := by omega
          have := Nat.div_mul_le_self r1.val (2 ^ 127)
          omega
        exact ⟨Nat.le_div_iff_mul_le (by positivity) |>.mpr (by omega),
               Nat.div_lt_of_lt_mul (by omega)⟩
    have hi1v : (UScalar.hcast .I128 is2).val = (is2.val : Int) :=
      u128_hcast_i128_val is2 (by omega)
    have hbit_bound : bit.val ≤ 2 ^ 63 ∧ 0 < bit.val := by
      rw [hbit]
      constructor
      · have : (2 ^ (63 - k) : Nat) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast this
      · positivity
    obtain ⟨i2, hi2, hi2v⟩ := i128_mul_ok bit (UScalar.hcast .I128 is2)
      (by rw [hi1v]; nlinarith) (by rw [hi1v]; nlinarith)
    have hlog_bound : 0 ≤ log2p_fraction_x64.val ∧ log2p_fraction_x64.val < 2 ^ 64 := by
      rw [hlog]
      constructor
      · positivity
      · have h1 : f * 2 ^ (64 - k) < 2 ^ k * 2 ^ (64 - k) :=
          Nat.mul_lt_mul_of_pos_right hf (Nat.two_pow_pos _)
        have h2 : 2 ^ k * 2 ^ (64 - k) = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
        have h3 : f * 2 ^ (64 - k) < 2 ^ 64 := by omega
        exact_mod_cast h3
    obtain ⟨log1, hlog1, hlog1v⟩ := i128_add_ok log2p_fraction_x64 i2
      (by rw [hi2v, hi1v]; nlinarith) (by rw [hi2v, hi1v]; nlinarith)
    obtain ⟨bit1, hbit1, hbit1v⟩ := i128_shr_i32_ok bit 1#i32 (by decide) (by decide)
    obtain ⟨prec1, hprec1, hprec1v⟩ := u32_add_ok precision 1#u32 (by
      have h1 : (1#u32).val = 1 := rfl; omega)
    have hbody : math.tick_math.tick_index_from_sqrt_price_loop.body bit precision log2p_fraction_x64 r =
        Result.ok (cont (bit1, prec1, log1, r2)) := by
      unfold math.tick_math.tick_index_from_sqrt_price_loop.body
      have hbp : math.tick_math.BIT_PRECISION = 14#u32 := by unfold math.tick_math.BIT_PRECISION; rfl
      rw [hbp]
      have hgt : bit > 0#i128 := by
        change (0#i128).val < bit.val
        have h0 : (0#i128).val = 0 := rfl
        omega
      have hltp : precision < 14#u32 := by
        change precision.val < (14#u32).val
        have h14 : (14#u32).val = 14 := rfl
        omega
      simp only [hgt, ite_true, hltp, hr1, bind_ok, his2, hsh, hr2, lift, hi2, hlog1, hbit1, hprec1]
    unfold math.tick_math.tick_index_from_sqrt_price_loop
    rw [loop_cont _ _ _ hbody]
    have hbit1v' : bit1.val = (2 ^ (63 - (k + 1)) : Int) := by
      rw [hbit1v, hbit]
      have h1 : (1#i32).val.toNat = 1 := rfl
      rw [h1, pow_one]
      have hpow : (2 ^ (63 - k) : Int) = (2 ^ (63 - (k + 1)) : Int) * 2 := by
        rw [← pow_succ]; congr 1; omega
      rw [hpow, Int.mul_ediv_cancel _ (by decide)]
    have hprec1v' : prec1.val = k + 1 := by
      rw [hprec1v, hprec]; rfl
    have hf1 : 2 * f + is2.val < 2 ^ (k + 1) := by
      rw [pow_succ]; omega
    have hlog1v' : log1.val = ((2 * f + is2.val : Nat) : Int) * (2 ^ (64 - (k + 1)) : Int) := by
      rw [hlog1v, hlog, hi2v, hi1v, hbit]
      have heq1 : 64 - (k + 1) = 63 - k := by omega
      have heq2 : (2 ^ (64 - k) : Int) = 2 * (2 ^ (63 - k) : Int) := by
        rw [← pow_succ']; congr 1; omega
      rw [heq1, heq2]; push_cast; ring
    have hstep_up : ((r2.val : Rat) / (2 : Rat) ^ 63) * (2 : Rat) ^ (2 * f + is2.val) ≤ x0 ^ (2 ^ (k + 1)) := by
      have hdiv_le : ((r2.val : Rat) / (2 : Rat) ^ 63) * (2 : Rat) ^ is2.val ≤ ((r.val : Rat) / (2 : Rat) ^ 63) ^ 2 := by
        have hnat : r2.val * 2 ^ (63 + is2.val) ≤ r.val * r.val := by
          rw [hr2v', ← hr1v]; exact Nat.div_mul_le_self r1.val _
        have hq : (r2.val : Rat) * ((2 : Rat) ^ 63 * (2 : Rat) ^ is2.val) ≤ (r.val : Rat) ^ 2 := by
          have : ((r2.val * 2 ^ (63 + is2.val) : Nat) : Rat) ≤ ((r.val * r.val : Nat) : Rat) := by exact_mod_cast hnat
          push_cast [pow_add] at this
          linarith [show (r.val : Rat) * (r.val : Rat) = (r.val : Rat) ^ 2 by ring]
        rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h126 : ((2 : Rat) ^ 63) ^ 2 = (2 : Rat) ^ 63 * (2 : Rat) ^ 63 := by ring
        have hq' := mul_le_mul_of_nonneg_right hq (by positivity : (0 : Rat) ≤ (2 : Rat) ^ 63)
        rw [h126]; linarith
      have hr_nn : (0 : Rat) ≤ ((r.val : Rat) / (2 : Rat) ^ 63) * (2 : Rat) ^ f :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) (pow_nonneg (by norm_num) _)
      have hsq_up := pow_le_pow_left₀ hr_nn h_up 2
      rw [mul_pow, ← pow_mul x0, show 2 ^ k * 2 = 2 ^ (k + 1) by rw [pow_succ]] at hsq_up
      calc ((r2.val : Rat) / (2 : Rat) ^ 63) * (2 : Rat) ^ (2 * f + is2.val)
          = (((r2.val : Rat) / (2 : Rat) ^ 63) * (2 : Rat) ^ is2.val) * (2 : Rat) ^ (2 * f) := by
            rw [pow_add]; ring
        _ ≤ ((r.val : Rat) / (2 : Rat) ^ 63) ^ 2 * (2 : Rat) ^ (2 * f) :=
            mul_le_mul_of_nonneg_right hdiv_le (by positivity)
        _ = ((r.val : Rat) / (2 : Rat) ^ 63) ^ 2 * ((2 : Rat) ^ f) ^ 2 := by
            rw [← pow_mul, mul_comm f 2]
        _ ≤ x0 ^ (2 ^ (k + 1)) := hsq_up
    have hstep_lo : x0 ^ (2 ^ (k + 1)) * (1 - 1 / (2 : Rat) ^ 63) ^ (2 ^ (k + 1) - 1) ≤
        ((r2.val : Rat) / (2 : Rat) ^ 63) * (2 : Rat) ^ (2 * f + is2.val) := by
      have hdiv_ge : ((r.val : Rat) / (2 : Rat) ^ 63) ^ 2 * (1 - 1 / (2 : Rat) ^ 63) ≤
          ((r2.val : Rat) / (2 : Rat) ^ 63) * (2 : Rat) ^ is2.val := by
        have hnat : r.val * r.val < (r2.val + 1) * 2 ^ (63 + is2.val) := by
          rw [hr2v', ← hr1v]
          have h1 := Nat.div_add_mod r1.val (2 ^ (63 + is2.val))
          have h2 := Nat.mod_lt r1.val (Nat.two_pow_pos (63 + is2.val))
          have h3 : 2 ^ (63 + is2.val) * (r1.val / 2 ^ (63 + is2.val)) + 2 ^ (63 + is2.val) =
              (r1.val / 2 ^ (63 + is2.val) + 1) * 2 ^ (63 + is2.val) := by ring
          omega
        have hq : (r.val : Rat) ^ 2 ≤ ((r2.val : Rat) + 1) * ((2 : Rat) ^ 63 * (2 : Rat) ^ is2.val) := by
          have : ((r.val * r.val : Nat) : Rat) < (((r2.val + 1) * 2 ^ (63 + is2.val) : Nat) : Rat) := by exact_mod_cast hnat
          push_cast [pow_add] at this
          linarith [show (r.val : Rat) * (r.val : Rat) = (r.val : Rat) ^ 2 by ring]
        have hr_ge : (2 : Rat) ^ is2.val ≤ ((r.val : Rat) / (2 : Rat) ^ 63) ^ 2 := by
          rw [div_pow, le_div_iff₀ (by positivity)]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp his2_le with hb0 | hb1
          · rw [hb0, pow_zero, one_mul]
            have : (2 ^ 126 : Rat) ≤ (r.val : Rat) ^ 2 := by
              have : ((2 ^ 126 : Nat) : Rat) ≤ ((r.val * r.val : Nat) : Rat) := by exact_mod_cast (by rw [← hr1v]; exact hr1_lo)
              push_cast at this; linarith [show (r.val : Rat) * (r.val : Rat) = (r.val : Rat) ^ 2 by ring]
            have h126 : ((2 : Rat) ^ 63) ^ 2 = (2 : Rat) ^ 126 := by norm_num
            linarith
          · rw [hb1, pow_one]
            have hr1_ge127 : 2 ^ 127 ≤ r.val * r.val := by
              have : 1 ≤ r1.val / 2 ^ 127 := by omega
              have := Nat.div_mul_le_self r1.val (2 ^ 127)
              omega
            have : (2 ^ 127 : Rat) ≤ (r.val : Rat) ^ 2 := by
              have : ((2 ^ 127 : Nat) : Rat) ≤ ((r.val * r.val : Nat) : Rat) := by exact_mod_cast hr1_ge127
              push_cast at this; linarith [show (r.val : Rat) * (r.val : Rat) = (r.val : Rat) ^ 2 by ring]
            have h127 : 2 * ((2 : Rat) ^ 63) ^ 2 = (2 : Rat) ^ 127 := by norm_num
            linarith
        have hsub : ((r.val : Rat) / (2 : Rat) ^ 63) ^ 2 - (2 : Rat) ^ is2.val / (2 : Rat) ^ 63 ≤
            ((r2.val : Rat) / (2 : Rat) ^ 63) * (2 : Rat) ^ is2.val := by
          have hq' : ((r.val : Rat) / (2 : Rat) ^ 63) ^ 2 ≤ ((r2.val : Rat) + 1) / (2 : Rat) ^ 63 * (2 : Rat) ^ is2.val := by
            rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
            have h126 : ((2 : Rat) ^ 63) ^ 2 = (2 : Rat) ^ 63 * (2 : Rat) ^ 63 := by ring
            have hq2 := mul_le_mul_of_nonneg_right hq (by positivity : (0 : Rat) ≤ (2 : Rat) ^ 63)
            rw [h126]; linarith
          linarith [show ((r2.val : Rat) + 1) / (2 : Rat) ^ 63 * (2 : Rat) ^ is2.val =
            ((r2.val : Rat) / (2 : Rat) ^ 63) * (2 : Rat) ^ is2.val + (2 : Rat) ^ is2.val / (2 : Rat) ^ 63 by ring]
        have hmul_sub : ((r.val : Rat) / (2 : Rat) ^ 63) ^ 2 * (1 - 1 / (2 : Rat) ^ 63) ≤
            ((r.val : Rat) / (2 : Rat) ^ 63) ^ 2 - (2 : Rat) ^ is2.val / (2 : Rat) ^ 63 := by
          have := mul_le_mul_of_nonneg_right hr_ge (by positivity : (0 : Rat) ≤ 1 / (2 : Rat) ^ 63)
          linarith [show (2 : Rat) ^ is2.val * (1 / (2 : Rat) ^ 63) = (2 : Rat) ^ is2.val / (2 : Rat) ^ 63 by ring]
        exact le_trans hmul_sub hsub
      have hsq_lo := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hx0 _) (pow_nonneg (by norm_num) _)) h_lo 2
      have hsq_lo' := mul_le_mul_of_nonneg_right hsq_lo (by norm_num : (0 : Rat) ≤ 1 - 1 / (2 : Rat) ^ 63)
      have hexp1 : 2 ^ k * 2 = 2 ^ (k + 1) := by rw [pow_succ]
      have hexp2 : (2 ^ k - 1) * 2 + 1 = 2 ^ (k + 1) - 1 := by
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        rw [pow_succ]; omega
      calc x0 ^ (2 ^ (k + 1)) * (1 - 1 / (2 : Rat) ^ 63) ^ (2 ^ (k + 1) - 1)
          = (x0 ^ (2 ^ k) * (1 - 1 / (2 : Rat) ^ 63) ^ (2 ^ k - 1)) ^ 2 * (1 - 1 / (2 : Rat) ^ 63) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, hexp1, mul_assoc, ← pow_succ, hexp2]
        _ ≤ (((r.val : Rat) / (2 : Rat) ^ 63) * (2 : Rat) ^ f) ^ 2 * (1 - 1 / (2 : Rat) ^ 63) := hsq_lo'
        _ = (((r.val : Rat) / (2 : Rat) ^ 63) ^ 2 * (1 - 1 / (2 : Rat) ^ 63)) * (2 : Rat) ^ (2 * f) := by
            rw [mul_pow, ← pow_mul, mul_comm f 2]; ring
        _ ≤ (((r2.val : Rat) / (2 : Rat) ^ 63) * (2 : Rat) ^ is2.val) * (2 : Rat) ^ (2 * f) :=
            mul_le_mul_of_nonneg_right hdiv_ge (by positivity)
        _ = ((r2.val : Rat) / (2 : Rat) ^ 63) * (2 : Rat) ^ (2 * f + is2.val) := by
            rw [pow_add]; ring
    exact ih (k + 1) bit1 prec1 log1 r2 (2 * f + is2.val) x0 (by omega) hbit1v' hprec1v' hf1 hlog1v'
      hr2_bounds.1 hr2_bounds.2 hx0 hstep_up hstep_lo

/-! ## Section 3c: Power Bounds, Bridge Comparisons, and Final Theorem -/

private lemma p_pow_32768_bounds (p r0 : Std.U128) (msb F : Nat)
    (hr0_lo : 2 ^ 63 ≤ r0.val)
    (hx_lo : (r0.val : Rat) / (2 : Rat) ^ 63 ≤ (p.val : Rat) / (2 : Rat) ^ msb)
    (hx_hi : (p.val : Rat) / (2 : Rat) ^ msb < ((r0.val : Rat) + 1) / (2 : Rat) ^ 63)
    (hloop_up : (2 : Rat) ^ F ≤ ((r0.val : Rat) / (2 : Rat) ^ 63) ^ (2 ^ 14))
    (hloop_lo : ((r0.val : Rat) / (2 : Rat) ^ 63) ^ (2 ^ 14) * (1 - 1 / (2 : Rat) ^ 63) ^ (2 ^ 14 - 1) ≤ (2 : Rat) ^ (F + 1)) :
    let N : Int := ((msb : Int) - 64) * 16384 + (F : Int)
    let q : Rat := (p.val : Rat) / (2 : Rat) ^ 64
    (2 : Rat) ^ (2 * N) ≤ q ^ (32768 : Nat) ∧
    q ^ (32768 : Nat) ≤ (2 : Rat) ^ (2 * (N + 1)) * (1 + 1 / 10 ^ 9 : Rat) := by
  intro N q
  have h2_ne : (2 : Rat) ≠ 0 := by norm_num
  have hq_eq : q = ((p.val : Rat) / (2 : Rat) ^ msb) * (2 : Rat) ^ ((msb : Int) - 64) := by
    change (p.val : Rat) / (2 : Rat) ^ 64 = _
    rw [zpow_sub₀ h2_ne, zpow_natCast, show (2 : Rat) ^ (64 : Int) = (2 : Rat) ^ (64 : Nat) by rfl]
    rw [div_mul_div_comm, mul_comm ((2 : Rat) ^ msb) ((2 : Rat) ^ 64), ← div_mul_div_comm,
        div_self (pow_ne_zero msb h2_ne), mul_one]
  have hx0_nn : (0 : Rat) ≤ (r0.val : Rat) / (2 : Rat) ^ 63 := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hpm_nn : (0 : Rat) ≤ (p.val : Rat) / (2 : Rat) ^ msb := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have h2m_pos : (0 : Rat) < (2 : Rat) ^ ((msb : Int) - 64) := two_zpow_pos _
  have h2m_pow : ((2 : Rat) ^ ((msb : Int) - 64)) ^ (16384 : Nat) = (2 : Rat) ^ (((msb : Int) - 64) * 16384) := by
    rw [← zpow_natCast, ← zpow_mul]; rfl
  constructor
  · have hq16_lo : (2 : Rat) ^ N ≤ q ^ (16384 : Nat) := by
      have h1 : (2 : Rat) ^ F ≤ ((p.val : Rat) / (2 : Rat) ^ msb) ^ (16384 : Nat) :=
        le_trans hloop_up (pow_le_pow_left₀ hx0_nn hx_lo 16384)
      have hN : (2 : Rat) ^ N = (2 : Rat) ^ (((msb : Int) - 64) * 16384) * (2 : Rat) ^ (F : Int) := by
        dsimp only [N]; rw [zpow_add₀ h2_ne]
      rw [hq_eq, mul_pow, h2m_pow, hN, zpow_natCast, mul_comm ((2 : Rat) ^ (((msb : Int) - 64) * 16384)) ((2 : Rat) ^ F)]
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt (two_zpow_pos _))
    have hsq := pow_le_pow_left₀ (le_of_lt (two_zpow_pos N)) hq16_lo 2
    have hl : ((2 : Rat) ^ N) ^ 2 = (2 : Rat) ^ (2 * N) := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
    have hr : (q ^ (16384 : Nat)) ^ 2 = q ^ (32768 : Nat) := by rw [← pow_mul]
    rw [hl, hr] at hsq
    exact hsq
  · have hpm_le : (p.val : Rat) / (2 : Rat) ^ msb ≤ ((r0.val : Rat) / (2 : Rat) ^ 63) * (1 + 1 / (2 : Rat) ^ 63) := by
      have hr0_q : (2 : Rat) ^ 63 ≤ (r0.val : Rat) := by
        have hcast : ((2 ^ 63 : Nat) : Rat) ≤ (r0.val : Rat) := by exact_mod_cast hr0_lo
        have h63 : ((2 ^ 63 : Nat) : Rat) = (2 : Rat) ^ 63 := by norm_num
        linarith
      have h1 : (1 : Rat) ≤ (r0.val : Rat) / (2 : Rat) ^ 63 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have h2 : ((r0.val : Rat) + 1) / (2 : Rat) ^ 63 ≤ ((r0.val : Rat) / (2 : Rat) ^ 63) * (1 + 1 / (2 : Rat) ^ 63) := by
        have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : Rat) ≤ 1 / (2 : Rat) ^ 63)
        linarith [show ((r0.val : Rat) + 1) / (2 : Rat) ^ 63 = (r0.val : Rat) / (2 : Rat) ^ 63 + 1 / (2 : Rat) ^ 63 by ring,
                  show ((r0.val : Rat) / (2 : Rat) ^ 63) * (1 + 1 / (2 : Rat) ^ 63) =
                       (r0.val : Rat) / (2 : Rat) ^ 63 + ((r0.val : Rat) / (2 : Rat) ^ 63) * (1 / (2 : Rat) ^ 63) by ring]
      exact le_trans (le_of_lt hx_hi) h2
    have hb1 : (1 - 1 / 10 ^ 14 : Rat) ≤ (1 - 1 / (2 : Rat) ^ 63) ^ (16383 : Nat) := by
      have hb := bernoulli_rat (x := -(1 / (2 : Rat) ^ 63)) (by norm_num) 16383
      have heq : (1 + -(1 / (2 : Rat) ^ 63)) = (1 - 1 / (2 : Rat) ^ 63) := by ring
      rw [heq] at hb
      exact le_trans (by norm_num) hb
    have hb2 : (1 - 1 / 10 ^ 14 : Rat) ≤ (1 - 1 / (2 : Rat) ^ 63) ^ (16384 : Nat) := by
      have hb := bernoulli_rat (x := -(1 / (2 : Rat) ^ 63)) (by norm_num) 16384
      have heq : (1 + -(1 / (2 : Rat) ^ 63)) = (1 - 1 / (2 : Rat) ^ 63) := by ring
      rw [heq] at hb
      exact le_trans (by norm_num) hb
    have hup_fac : (1 + 1 / (2 : Rat) ^ 63) ^ (16384 : Nat) ≤ (1 + 1 / 10 ^ 12 : Rat) := by
      have hprod : ((1 + 1 / (2 : Rat) ^ 63) * (1 - 1 / (2 : Rat) ^ 63)) ^ (16384 : Nat) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      rw [mul_pow] at hprod
      have h1 : (1 + 1 / (2 : Rat) ^ 63) ^ (16384 : Nat) * (1 - 1 / 10 ^ 14 : Rat) ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_left hb2 (pow_nonneg (by norm_num) _)) hprod
      have h2 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : Rat) ≤ 1 / (1 - 1 / 10 ^ 14 : Rat))
      have h3 : (1 + 1 / (2 : Rat) ^ 63) ^ (16384 : Nat) * (1 - 1 / 10 ^ 14 : Rat) * (1 / (1 - 1 / 10 ^ 14 : Rat)) =
          (1 + 1 / (2 : Rat) ^ 63) ^ (16384 : Nat) := by rw [mul_assoc]; norm_num
      rw [h3] at h2
      exact le_trans h2 (by norm_num)
    have hloop_up2 : ((r0.val : Rat) / (2 : Rat) ^ 63) ^ (16384 : Nat) ≤ (2 : Rat) ^ (F + 1) * (1 + 1 / 10 ^ 12 : Rat) := by
      have h1 : ((r0.val : Rat) / (2 : Rat) ^ 63) ^ (16384 : Nat) * (1 - 1 / 10 ^ 14 : Rat) ≤ (2 : Rat) ^ (F + 1) :=
        le_trans (mul_le_mul_of_nonneg_left hb1 (pow_nonneg hx0_nn _)) hloop_lo
      have h2 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : Rat) ≤ 1 / (1 - 1 / 10 ^ 14 : Rat))
      have h3 : ((r0.val : Rat) / (2 : Rat) ^ 63) ^ (16384 : Nat) * (1 - 1 / 10 ^ 14 : Rat) * (1 / (1 - 1 / 10 ^ 14 : Rat)) =
          ((r0.val : Rat) / (2 : Rat) ^ 63) ^ (16384 : Nat) := by rw [mul_assoc]; norm_num
      rw [h3] at h2
      have h4 : (1 / (1 - 1 / 10 ^ 14 : Rat)) ≤ (1 + 1 / 10 ^ 12 : Rat) := by norm_num
      exact le_trans h2 (mul_le_mul_of_nonneg_left h4 (by positivity))
    have hpm16 : ((p.val : Rat) / (2 : Rat) ^ msb) ^ (16384 : Nat) ≤
        (2 : Rat) ^ (F + 1) * ((1 + 1 / 10 ^ 12 : Rat) ^ 2) := by
      have h1 := pow_le_pow_left₀ hpm_nn hpm_le 16384
      rw [mul_pow] at h1
      calc ((p.val : Rat) / (2 : Rat) ^ msb) ^ (16384 : Nat)
          ≤ ((r0.val : Rat) / (2 : Rat) ^ 63) ^ (16384 : Nat) * (1 + 1 / (2 : Rat) ^ 63) ^ (16384 : Nat) := h1
        _ ≤ ((2 : Rat) ^ (F + 1) * (1 + 1 / 10 ^ 12 : Rat)) * (1 + 1 / 10 ^ 12 : Rat) :=
            mul_le_mul hloop_up2 hup_fac (pow_nonneg (by norm_num) _) (by positivity)
        _ = (2 : Rat) ^ (F + 1) * ((1 + 1 / 10 ^ 12 : Rat) ^ 2) := by ring
    have hq16_hi : q ^ (16384 : Nat) ≤ (2 : Rat) ^ (N + 1) * ((1 + 1 / 10 ^ 12 : Rat) ^ 2) := by
      have hN1 : (2 : Rat) ^ (N + 1) = (2 : Rat) ^ (((msb : Int) - 64) * 16384) * (2 : Rat) ^ ((F + 1 : Nat) : Int) := by
        dsimp only [N]
        have heq : ((msb : Int) - 64) * 16384 + (F : Int) + 1 = ((msb : Int) - 64) * 16384 + ((F + 1 : Nat) : Int) := by push_cast; ring
        rw [heq, zpow_add₀ h2_ne]
      rw [hq_eq, mul_pow, h2m_pow, hN1]
      calc ((p.val : Rat) / (2 : Rat) ^ msb) ^ (16384 : Nat) * (2 : Rat) ^ (((msb : Int) - 64) * 16384)
          ≤ ((2 : Rat) ^ (F + 1) * (1 + 1 / 10 ^ 12 : Rat) ^ 2) * (2 : Rat) ^ (((msb : Int) - 64) * 16384) :=
            mul_le_mul_of_nonneg_right hpm16 (le_of_lt (two_zpow_pos _))
        _ = (2 : Rat) ^ (((msb : Int) - 64) * 16384) * (2 : Rat) ^ ((F + 1 : Nat) : Int) * (1 + 1 / 10 ^ 12 : Rat) ^ 2 := by
            rw [zpow_natCast]; ring
    have hsq := pow_le_pow_left₀ (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) _) hq16_hi 2
    rw [← pow_mul, mul_pow] at hsq
    have h2N : ((2 : Rat) ^ (N + 1)) ^ 2 = (2 : Rat) ^ (2 * (N + 1)) := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
    rw [h2N] at hsq
    have hfac : ((1 + 1 / 10 ^ 12 : Rat) ^ 2) ^ 2 ≤ (1 + 1 / 10 ^ 9 : Rat) := by norm_num
    exact le_trans hsq (mul_le_mul_of_nonneg_left hfac (le_of_lt (two_zpow_pos _)))

private lemma y_pow_bridge_bounds (M : Int) :
    y ^ (if 0 ≤ M then 227141824 * M else 227141825 * M) ≤ ((2 : Rat) ^ (32768 : Int)) ^ M ∧
    ((2 : Rat) ^ (32768 : Int)) ^ M ≤ y ^ (if 0 ≤ M then 227141825 * M else 227141824 * M) := by
  by_cases hM : 0 ≤ M
  · simp only [hM, ite_true]
    have hMeq : M = (M.toNat : Int) := (Int.toNat_of_nonneg hM).symm
    rw [hMeq, zpow_natCast]
    have h1 := pow_le_pow_left₀ (le_of_lt (zpow_pos y_pos _)) (le_of_lt y_bridge.1) M.toNat
    have h2 := pow_le_pow_left₀ (le_of_lt (two_zpow_pos _)) (le_of_lt y_bridge.2) M.toNat
    rw [← zpow_natCast, ← zpow_mul] at h1
    rw [← zpow_natCast (y ^ _), ← zpow_mul] at h2
    exact ⟨h1, h2⟩
  · simp only [hM, ite_false]
    have hneg : 0 ≤ -M := by omega
    set k : Nat := (-M).toNat
    have hMeq : M = -(k : Int) := by dsimp [k]; omega
    rw [hMeq, zpow_neg, zpow_natCast]
    have h1 := pow_le_pow_left₀ (le_of_lt (zpow_pos y_pos _)) (le_of_lt y_bridge.1) k
    have h2 := pow_le_pow_left₀ (le_of_lt (two_zpow_pos _)) (le_of_lt y_bridge.2) k
    rw [← zpow_natCast, ← zpow_mul] at h1
    rw [← zpow_natCast (y ^ _), ← zpow_mul] at h2
    have hinv1 := inv_anti₀ (zpow_pos y_pos _) h1
    have hinv2 := inv_anti₀ (pow_pos (two_zpow_pos _) k) h2
    rw [← zpow_neg] at hinv1 hinv2
    constructor
    · convert hinv2 using 2; ring
    · convert hinv1 using 2; ring

private lemma tick_low_le_p (p : Std.U128) (t_lo : Std.I32) (N : Int)
    (hN_lo : -524288 ≤ N) (hN_hi : N ≤ 524287)
    (htl_eq : t_lo.val = (N * 15609067321753075712 - 184467440737095516) / (2 ^ 64 : Int))
    (htl_lo : (-443636 : Int) ≤ t_lo.val)
    (hp_lo : (2 : Rat) ^ (2 * N) ≤ ((p.val : Rat) / (2 : Rat) ^ 64) ^ (32768 : Nat))
    {s : Std.U128} (hs : math.tick_math.sqrt_price_from_tick_index t_lo = Result.ok s) :
    s.val ≤ p.val := by
  have htl_hi : t_lo.val ≤ 443636 := by omega
  obtain ⟨s', hs', _, hs_hi⟩ := sqrt_price_from_tick_index_bounds t_lo htl_lo htl_hi
  rw [hs] at hs'; have heq : s = s' := result_ok_inj hs'; subst heq
  have hs_div : ((s.val : Rat) / (2 : Rat) ^ 64) ^ 2 ≤ (1 + 1 / 10 ^ 7 : Rat) * y ^ t_lo.val := by
    rw [div_pow, show ((2 : Rat) ^ 64) ^ 2 = (2 : Rat) ^ 128 by norm_num, div_le_iff₀ (by positivity)]
    linarith [show (1 + 1 / 10 ^ 7 : Rat) * (2 : Rat) ^ 128 * y ^ t_lo.val =
      (1 + 1 / 10 ^ 7 : Rat) * y ^ t_lo.val * (2 : Rat) ^ 128 by ring]
  have hs32 : ((s.val : Rat) / (2 : Rat) ^ 64) ^ (32768 : Nat) ≤
      (1 + 1 / 10 ^ 7 : Rat) ^ (16384 : Nat) * y ^ (16384 * t_lo.val) := by
    have h1 := pow_le_pow_left₀ (by positivity) hs_div 16384
    rw [← pow_mul, mul_pow, ← zpow_natCast (y ^ _), ← zpow_mul] at h1
    have hexp : t_lo.val * ((16384 : Nat) : Int) = 16384 * t_lo.val := by push_cast; ring
    rw [hexp] at h1
    exact h1
  have hfac_y : (1 + 1 / 10 ^ 7 : Rat) ^ (16384 : Nat) ≤ y ^ (21 : Int) := by
    have hb := bernoulli_rat (x := -(1 / 10 ^ 7 : Rat)) (by norm_num) 16384
    have heq1 : (1 + -(1 / 10 ^ 7 : Rat)) = (1 - 1 / 10 ^ 7 : Rat) := by ring
    rw [heq1] at hb
    have hge : (998 / 1000 : Rat) ≤ (1 - 1 / 10 ^ 7 : Rat) ^ (16384 : Nat) := le_trans (by norm_num) hb
    have hprod : ((1 + 1 / 10 ^ 7 : Rat) * (1 - 1 / 10 ^ 7 : Rat)) ^ (16384 : Nat) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    rw [mul_pow] at hprod
    have h1 : (1 + 1 / 10 ^ 7 : Rat) ^ (16384 : Nat) * (998 / 1000 : Rat) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hge (pow_nonneg (by norm_num) _)) hprod
    have h2 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : Rat) ≤ 1000 / 998)
    have h3 : (1 + 1 / 10 ^ 7 : Rat) ^ (16384 : Nat) * (998 / 1000 : Rat) * (1000 / 998 : Rat) =
        (1 + 1 / 10 ^ 7 : Rat) ^ (16384 : Nat) := by rw [mul_assoc]; norm_num
    rw [h3] at h2
    have hy21 : (10021 / 10000 : Rat) ≤ y ^ (21 : Nat) := by
      have hb2 := bernoulli_rat (x := (1 / 10000 : Rat)) (by norm_num) 21
      have heq2 : (1 + 1 / 10000 : Rat) = y := by norm_num [y]
      rw [heq2] at hb2
      exact le_trans (by norm_num) hb2
    have h1000 : (1 : Rat) * (1000 / 998 : Rat) ≤ (10021 / 10000 : Rat) := by norm_num
    exact le_trans h2 (le_trans h1000 (by simpa [zpow_natCast] using hy21))
  have hs32' : ((s.val : Rat) / (2 : Rat) ^ 64) ^ (32768 : Nat) ≤ y ^ (16384 * t_lo.val + 21) := by
    calc ((s.val : Rat) / (2 : Rat) ^ 64) ^ (32768 : Nat)
        ≤ (1 + 1 / 10 ^ 7 : Rat) ^ (16384 : Nat) * y ^ (16384 * t_lo.val) := hs32
      _ ≤ y ^ (21 : Int) * y ^ (16384 * t_lo.val) :=
          mul_le_mul_of_nonneg_right hfac_y (le_of_lt (zpow_pos y_pos _))
      _ = y ^ (16384 * t_lo.val + 21) := by rw [← zpow_add₀ (ne_of_gt y_pos), add_comm]
  have hs_big := pow_le_pow_left₀ (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) _) hs32' 16384
  rw [← zpow_natCast (y ^ _), ← zpow_mul] at hs_big
  have hexp : (16384 * t_lo.val + 21) * (16384 : Int) ≤ (if 0 ≤ N then 227141824 * N else 227141825 * N) := by
    split_ifs <;> omega
  have hbridge : y ^ ((16384 * t_lo.val + 21) * (16384 : Int)) ≤ ((2 : Rat) ^ (32768 : Int)) ^ N :=
    le_trans (zpow_le_zpow_right₀ (le_of_lt y_gt_one) hexp) (y_pow_bridge_bounds N).1
  have hp_big := pow_le_pow_left₀ (le_of_lt (two_zpow_pos _)) hp_lo 16384
  have h2eq : ((2 : Rat) ^ (2 * N)) ^ (16384 : Nat) = ((2 : Rat) ^ (32768 : Int)) ^ N := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_mul]; congr 1; ring
  rw [h2eq] at hp_big
  have hchain : (((s.val : Rat) / (2 : Rat) ^ 64) ^ (32768 : Nat)) ^ (16384 : Nat) ≤
      (((p.val : Rat) / (2 : Rat) ^ 64) ^ (32768 : Nat)) ^ (16384 : Nat) :=
    le_trans hs_big (le_trans hbridge hp_big)
  by_contra hgt
  have hlt : p.val < s.val := Nat.lt_of_not_le hgt
  have hlt_q : (p.val : Rat) / (2 : Rat) ^ 64 < (s.val : Rat) / (2 : Rat) ^ 64 := by
    exact div_lt_div_of_pos_right (by exact_mod_cast hlt) (by positivity)
  have hlt1 := pow_lt_pow_left₀ hlt_q (div_nonneg (Nat.cast_nonneg _) (by positivity)) (by decide : 32768 ≠ 0)
  have hlt2 := pow_lt_pow_left₀ hlt1 (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) _) (by decide : 16384 ≠ 0)
  exact not_lt.mpr hchain hlt2

private lemma p_lt_tick_high_succ (p : Std.U128) (t_hi_succ : Std.I32) (N : Int)
    (hN_lo : -524288 ≤ N) (hN_hi : N ≤ 524287)
    (hths_eq : t_hi_succ.val = (N * 15609067321753075712 + 15793534762490258745) / (2 ^ 64 : Int) + 1)
    (hths_hi : t_hi_succ.val ≤ 443636)
    (hp_hi : ((p.val : Rat) / (2 : Rat) ^ 64) ^ (32768 : Nat) ≤ (2 : Rat) ^ (2 * (N + 1)) * (1 + 1 / 10 ^ 9 : Rat))
    {s : Std.U128} (hs : math.tick_math.sqrt_price_from_tick_index t_hi_succ = Result.ok s) :
    p.val < s.val := by
  have hths_lo : (-443636 : Int) ≤ t_hi_succ.val := by omega
  obtain ⟨s', hs', hs_lo, _⟩ := sqrt_price_from_tick_index_bounds t_hi_succ hths_lo hths_hi
  rw [hs] at hs'; have heq : s = s' := result_ok_inj hs'; subst heq
  have hs_div : (1 - 1 / 10 ^ 7 : Rat) * y ^ t_hi_succ.val ≤ ((s.val : Rat) / (2 : Rat) ^ 64) ^ 2 := by
    rw [div_pow, show ((2 : Rat) ^ 64) ^ 2 = (2 : Rat) ^ 128 by norm_num, le_div_iff₀ (by positivity)]
    linarith [show (1 - 1 / 10 ^ 7 : Rat) * (2 : Rat) ^ 128 * y ^ t_hi_succ.val =
      (1 - 1 / 10 ^ 7 : Rat) * y ^ t_hi_succ.val * (2 : Rat) ^ 128 by ring]
  have hs32 : (1 - 1 / 10 ^ 7 : Rat) ^ (16384 : Nat) * y ^ (16384 * t_hi_succ.val) ≤
      ((s.val : Rat) / (2 : Rat) ^ 64) ^ (32768 : Nat) := by
    have h1 := pow_le_pow_left₀ (mul_nonneg (by norm_num) (le_of_lt (zpow_pos y_pos _))) hs_div 16384
    rw [← pow_mul, mul_pow, ← zpow_natCast (y ^ _), ← zpow_mul] at h1
    have hexp : t_hi_succ.val * ((16384 : Nat) : Int) = 16384 * t_hi_succ.val := by push_cast; ring
    rw [hexp] at h1
    exact h1
  have hfac_lo : y ^ (-(21 : Int)) ≤ (1 - 1 / 10 ^ 7 : Rat) ^ (16384 : Nat) := by
    have hb := bernoulli_rat (x := -(1 / 10 ^ 7 : Rat)) (by norm_num) 16384
    have heq1 : (1 + -(1 / 10 ^ 7 : Rat)) = (1 - 1 / 10 ^ 7 : Rat) := by ring
    rw [heq1] at hb
    have hge : (998 / 1000 : Rat) ≤ (1 - 1 / 10 ^ 7 : Rat) ^ (16384 : Nat) := le_trans (by norm_num) hb
    have hy21 : (1000 / 998 : Rat) ≤ y ^ (21 : Nat) := by
      have hb2 := bernoulli_rat (x := (1 / 10000 : Rat)) (by norm_num) 21
      have heq2 : (1 + 1 / 10000 : Rat) = y := by norm_num [y]
      rw [heq2] at hb2
      exact le_trans (by norm_num) hb2
    have hinv := inv_anti₀ (by norm_num : (0 : Rat) < 1000 / 998) hy21
    have h998 : (1000 / 998 : Rat)⁻¹ = 998 / 1000 := by norm_num
    rw [h998, ← zpow_natCast, ← zpow_neg] at hinv
    exact le_trans hinv hge
  have hs32' : y ^ (16384 * t_hi_succ.val - 21) ≤ ((s.val : Rat) / (2 : Rat) ^ 64) ^ (32768 : Nat) := by
    calc y ^ (16384 * t_hi_succ.val - 21)
        = y ^ (-(21 : Int)) * y ^ (16384 * t_hi_succ.val) := by
          rw [← zpow_add₀ (ne_of_gt y_pos)]; congr 1; ring
      _ ≤ (1 - 1 / 10 ^ 7 : Rat) ^ (16384 : Nat) * y ^ (16384 * t_hi_succ.val) :=
          mul_le_mul_of_nonneg_right hfac_lo (le_of_lt (zpow_pos y_pos _))
      _ ≤ ((s.val : Rat) / (2 : Rat) ^ 64) ^ (32768 : Nat) := hs32
  have hs_big := pow_le_pow_left₀ (le_of_lt (zpow_pos y_pos _)) hs32' 16384
  rw [← zpow_natCast (y ^ _), ← zpow_mul] at hs_big
  have hp_big := pow_le_pow_left₀ (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) _) hp_hi 16384
  rw [mul_pow] at hp_big
  have h2eq : ((2 : Rat) ^ (2 * (N + 1))) ^ (16384 : Nat) = ((2 : Rat) ^ (32768 : Int)) ^ (N + 1) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_mul]; congr 1; ring
  rw [h2eq] at hp_big
  have hfac_p : (1 + 1 / 10 ^ 9 : Rat) ^ (16384 : Nat) ≤ y ^ (1 : Int) := by
    have hb := bernoulli_rat (x := -(1 / 10 ^ 9 : Rat)) (by norm_num) 16384
    have heq1 : (1 + -(1 / 10 ^ 9 : Rat)) = (1 - 1 / 10 ^ 9 : Rat) := by ring
    rw [heq1] at hb
    have hge : (99995 / 100000 : Rat) ≤ (1 - 1 / 10 ^ 9 : Rat) ^ (16384 : Nat) := le_trans (by norm_num) hb
    have hprod : ((1 + 1 / 10 ^ 9 : Rat) * (1 - 1 / 10 ^ 9 : Rat)) ^ (16384 : Nat) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    rw [mul_pow] at hprod
    have h1 : (1 + 1 / 10 ^ 9 : Rat) ^ (16384 : Nat) * (99995 / 100000 : Rat) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hge (pow_nonneg (by norm_num) _)) hprod
    have h2 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : Rat) ≤ 100000 / 99995)
    have h3 : (1 + 1 / 10 ^ 9 : Rat) ^ (16384 : Nat) * (99995 / 100000 : Rat) * (100000 / 99995 : Rat) =
        (1 + 1 / 10 ^ 9 : Rat) ^ (16384 : Nat) := by rw [mul_assoc]; norm_num
    rw [h3] at h2
    exact le_trans h2 (by norm_num [y])
  have hp_y : (((p.val : Rat) / (2 : Rat) ^ 64) ^ (32768 : Nat)) ^ (16384 : Nat) ≤
      y ^ ((if 0 ≤ N + 1 then 227141825 * (N + 1) else 227141824 * (N + 1)) + 1) := by
    calc (((p.val : Rat) / (2 : Rat) ^ 64) ^ (32768 : Nat)) ^ (16384 : Nat)
        ≤ ((2 : Rat) ^ (32768 : Int)) ^ (N + 1) * (1 + 1 / 10 ^ 9 : Rat) ^ (16384 : Nat) := hp_big
      _ ≤ y ^ (if 0 ≤ N + 1 then 227141825 * (N + 1) else 227141824 * (N + 1)) * y ^ (1 : Int) :=
          mul_le_mul (y_pow_bridge_bounds (N + 1)).2 hfac_p (pow_nonneg (by norm_num) _) (le_of_lt (zpow_pos y_pos _))
      _ = y ^ ((if 0 ≤ N + 1 then 227141825 * (N + 1) else 227141824 * (N + 1)) + 1) := by
          rw [← zpow_add₀ (ne_of_gt y_pos)]
  have hexp : (if 0 ≤ N + 1 then 227141825 * (N + 1) else 227141824 * (N + 1)) + 1 <
      (16384 * t_hi_succ.val - 21) * (16384 : Int) := by
    split_ifs <;> omega
  have hchain : (((p.val : Rat) / (2 : Rat) ^ 64) ^ (32768 : Nat)) ^ (16384 : Nat) <
      (((s.val : Rat) / (2 : Rat) ^ 64) ^ (32768 : Nat)) ^ (16384 : Nat) :=
    lt_of_le_of_lt hp_y (lt_of_lt_of_le (zpow_lt_zpow_right₀ y_gt_one hexp) hs_big)
  by_contra hge
  have hle : s.val ≤ p.val := Nat.le_of_not_lt hge
  have hle_q : (s.val : Rat) / (2 : Rat) ^ 64 ≤ (p.val : Rat) / (2 : Rat) ^ 64 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)
  have hle1 := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (by positivity)) hle_q 32768
  have hle2 := pow_le_pow_left₀ (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) _) hle1 16384
  exact not_lt.mpr hle2 hchain

private lemma i32_of_int_bounds (x : Int) (hlo : -443636 ≤ x) (hhi : x ≤ 443636) :
    ∃ t : Std.I32, t.val = x := by
  have hb : IScalar.inBounds .I32 x := by
    simp only [IScalar.inBounds, IScalarTy.numBits]; omega
  obtain ⟨t, _, htv⟩ := iscalar_tryMk_ok .I32 x hb
  exact ⟨t, htv⟩

/-- Main theorem (b-032): for every valid `sqrt_price_x64` in
`[MIN_SQRT_PRICE_X64, MAX_SQRT_PRICE_X64]`, `tick_index_from_sqrt_price` succeeds
and returns the highest valid tick (`-443636 ≤ tick ≤ 443636`) whose
`sqrt_price_from_tick_index` is at or below `sqrt_price_x64`. -/
theorem tick_index_from_sqrt_price_highest_le
    (sqrt_price_x64 : Std.U128)
    (hmin : math.tick_math.MIN_SQRT_PRICE_X64 ≤ sqrt_price_x64)
    (hmax : sqrt_price_x64 ≤ math.tick_math.MAX_SQRT_PRICE_X64) :
    ∃ tick : Std.I32,
      math.tick_math.tick_index_from_sqrt_price sqrt_price_x64 = Result.ok tick ∧
      (-443636)#i32 ≤ tick ∧
      tick ≤ 443636#i32 ∧
      (∃ price : Std.U128,
        math.tick_math.sqrt_price_from_tick_index tick = Result.ok price ∧
        price ≤ sqrt_price_x64) ∧
      (∀ tick' : Std.I32,
        (-443636)#i32 ≤ tick' →
        tick' ≤ 443636#i32 →
        tick < tick' →
        ∃ price' : Std.U128,
          math.tick_math.sqrt_price_from_tick_index tick' = Result.ok price' ∧
          sqrt_price_x64 < price') := by
  have hmin_val : (math.tick_math.MIN_SQRT_PRICE_X64).val = 4295048016 := by
    unfold math.tick_math.MIN_SQRT_PRICE_X64; rfl
  have hmax_val : (math.tick_math.MAX_SQRT_PRICE_X64).val = 79226673515401279992447579055 := by
    unfold math.tick_math.MAX_SQRT_PRICE_X64; rfl
  have hmint_val : ((-443636)#i32).val = -443636 := rfl
  have hmaxt_val : (443636#i32).val = 443636 := rfl
  have hp_lo : 2 ^ 32 ≤ sqrt_price_x64.val := by
    have : (math.tick_math.MIN_SQRT_PRICE_X64).val ≤ sqrt_price_x64.val := hmin
    omega
  have hp_hi : sqrt_price_x64.val < 2 ^ 96 := by
    have : sqrt_price_x64.val ≤ (math.tick_math.MAX_SQRT_PRICE_X64).val := hmax
    omega
  have hlz_spec := leading_zeros_msb sqrt_price_x64 hp_lo hp_hi
  obtain ⟨hlz_val, hlog_lo, hlog_hi, hpow_lo, hpow_hi⟩ := hlz_spec
  set lz := core.num.U128.leading_zeros sqrt_price_x64
  set m := Nat.log 2 sqrt_price_x64.val
  obtain ⟨i1, hi1, hi1v⟩ := u32_sub_ok 128#u32 lz (by
    have h128 : (128#u32).val = 128 := rfl; omega)
  have hi1v' : i1.val = m + 1 := by
    have h128 : (128#u32).val = 128 := rfl; omega
  obtain ⟨msb, hmsb, hmsbv⟩ := u32_sub_ok i1 1#u32 (by
    have h1 : (1#u32).val = 1 := rfl; omega)
  have hmsbv' : msb.val = m := by
    have h1 : (1#u32).val = 1 := rfl; omega
  have hi2v : (UScalar.hcast .I128 msb).val = (m : Int) := by
    rw [u32_hcast_i128_val, hmsbv']
  obtain ⟨i3, hi3, hi3v⟩ := i128_sub_ok (UScalar.hcast .I128 msb) 64#i128
    (by have h64 : (64#i128).val = 64 := rfl; omega)
    (by have h64 : (64#i128).val = 64 := rfl; omega)
  have hi3v' : i3.val = (m : Int) - 64 := by
    have h64 : (64#i128).val = 64 := rfl; omega
  obtain ⟨log2p_int, hlog2p_int, hlog2p_intv⟩ := i128_shl_32_ok i3 (by omega) (by omega)
  have hlog2p_intv' : log2p_int.val = ((m : Int) - 64) * 2 ^ 32 := by
    rw [hlog2p_intv, hi3v']
  have hr_spec : ∃ r0 : Std.U128,
      (if msb >= 64#u32 then
        do let i4 ← msb - 63#u32; Shared0U128.Insts.CoreOpsBitShrU32U128.shr sqrt_price_x64 i4
       else
        do let i4 ← 63#u32 - msb; Shared0U128.Insts.CoreOpsBitShlU32U128.shl sqrt_price_x64 i4) = Result.ok r0 ∧
      2 ^ 63 ≤ r0.val ∧ r0.val < 2 ^ 64 ∧
      (r0.val : Rat) / (2 : Rat) ^ 63 ≤ (sqrt_price_x64.val : Rat) / (2 : Rat) ^ m ∧
      (sqrt_price_x64.val : Rat) / (2 : Rat) ^ m < ((r0.val : Rat) + 1) / (2 : Rat) ^ 63 := by
    by_cases hge : msb >= 64#u32
    · simp only [hge, ite_true]
      have hm64 : 64 ≤ m := by
        have : (64#u32).val ≤ msb.val := hge
        have h64 : (64#u32).val = 64 := rfl; omega
      obtain ⟨i4, hi4, hi4v⟩ := u32_sub_ok msb 63#u32 (by
        have h63 : (63#u32).val = 63 := rfl; omega)
      have hi4v' : i4.val = m - 63 := by
        have h63 : (63#u32).val = 63 := rfl; omega
      obtain ⟨r0, hr0, hr0v⟩ := u128_shr_u32 sqrt_price_x64 i4 (by omega)
      refine ⟨r0, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hi4, bind_ok]; exact hr0
      · rw [hr0v, hi4v']
        refine (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr ?_
        have : 2 ^ 63 * 2 ^ (m - 63) = 2 ^ m := by rw [← pow_add]; congr 1; omega
        omega
      · rw [hr0v, hi4v']
        refine Nat.div_lt_of_lt_mul ?_
        have : 2 ^ 64 * 2 ^ (m - 63) = 2 ^ (m + 1) := by rw [← pow_add]; congr 1; omega
        omega
      · have hmul : r0.val * 2 ^ (m - 63) ≤ sqrt_price_x64.val := by
          rw [hr0v, hi4v']; exact Nat.div_mul_le_self _ _
        have hq : (r0.val : Rat) * (2 : Rat) ^ (m - 63) ≤ (sqrt_price_x64.val : Rat) := by exact_mod_cast hmul
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpow : (2 : Rat) ^ m = (2 : Rat) ^ (m - 63) * (2 : Rat) ^ 63 := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; nlinarith [show (0 : Rat) ≤ (2 : Rat) ^ 63 by positivity]
      · have hlt : sqrt_price_x64.val < (r0.val + 1) * 2 ^ (m - 63) := by
          rw [hr0v, hi4v']
          have h1 := Nat.div_add_mod sqrt_price_x64.val (2 ^ (m - 63))
          have h2 := Nat.mod_lt sqrt_price_x64.val (Nat.two_pow_pos (m - 63))
          have h3 : 2 ^ (m - 63) * (sqrt_price_x64.val / 2 ^ (m - 63)) + 2 ^ (m - 63) =
              (sqrt_price_x64.val / 2 ^ (m - 63) + 1) * 2 ^ (m - 63) := by ring
          omega
        have hq : (sqrt_price_x64.val : Rat) < ((r0.val : Rat) + 1) * (2 : Rat) ^ (m - 63) := by exact_mod_cast hlt
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hpow : (2 : Rat) ^ m = (2 : Rat) ^ (m - 63) * (2 : Rat) ^ 63 := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; nlinarith [show (0 : Rat) ≤ (2 : Rat) ^ 63 by positivity]
    · simp only [hge, ite_false]
      have hm63 : m ≤ 63 := by
        have : ¬((64#u32).val ≤ msb.val) := hge
        have h64 : (64#u32).val = 64 := rfl; omega
      obtain ⟨i4, hi4, hi4v⟩ := u32_sub_ok 63#u32 msb (by
        have h63 : (63#u32).val = 63 := rfl; omega)
      have hi4v' : i4.val = 63 - m := by
        have h63 : (63#u32).val = 63 := rfl; omega
      obtain ⟨r0, hr0, hr0v⟩ := u128_shl_u32 sqrt_price_x64 i4 (by omega)
      have hshl_lt : sqrt_price_x64.val * 2 ^ (63 - m) < 2 ^ 64 := by
        have h1 : sqrt_price_x64.val * 2 ^ (63 - m) < 2 ^ (m + 1) * 2 ^ (63 - m) :=
          Nat.mul_lt_mul_of_pos_right hpow_hi (Nat.two_pow_pos _)
        have h2 : 2 ^ (m + 1) * 2 ^ (63 - m) = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
        omega
      have hr0v' : r0.val = sqrt_price_x64.val * 2 ^ (63 - m) := by
        rw [hr0v, hi4v']; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨r0, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hi4, bind_ok]; exact hr0
      · rw [hr0v']
        have h1 : 2 ^ m * 2 ^ (63 - m) ≤ sqrt_price_x64.val * 2 ^ (63 - m) :=
          Nat.mul_le_mul_right _ hpow_lo
        have h2 : 2 ^ m * 2 ^ (63 - m) = 2 ^ 63 := by rw [← pow_add]; congr 1; omega
        omega
      · omega
      · have hq : (r0.val : Rat) = (sqrt_price_x64.val : Rat) * (2 : Rat) ^ (63 - m) := by exact_mod_cast hr0v'
        rw [hq, div_le_div_iff₀ (by positivity) (by positivity)]
        have hpow : (2 : Rat) ^ 63 = (2 : Rat) ^ (63 - m) * (2 : Rat) ^ m := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; linarith
      · have hq : (r0.val : Rat) = (sqrt_price_x64.val : Rat) * (2 : Rat) ^ (63 - m) := by exact_mod_cast hr0v'
        rw [hq, div_lt_div_iff₀ (by positivity) (by positivity)]
        have hpow : (2 : Rat) ^ 63 = (2 : Rat) ^ (63 - m) * (2 : Rat) ^ m := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; nlinarith [show (0 : Rat) < (2 : Rat) ^ m by positivity]
  obtain ⟨r0, hr0, hr0_lo, hr0_hi, hx_lo, hx_hi⟩ := hr_spec
  obtain ⟨log2p_frac, F, hloop, hF, hlog2p_fracv, hloop_up, hloop_lo⟩ :=
    tick_index_from_sqrt_price_loop_spec 14 0 9223372036854775808#i128 0#u32 0#i128 r0 0
      ((r0.val : Rat) / (2 : Rat) ^ 63) (by decide) (by decide) (by decide) (by decide) (by decide)
      hr0_lo hr0_hi (div_nonneg (Nat.cast_nonneg _) (by positivity)) (by simp) (by simp)
  obtain ⟨log2p_frac32, hlog2p_frac32, hlog2p_frac32v⟩ :=
    i128_shr_i32_ok log2p_frac 32#i32 (by decide) (by decide)
  have hlog2p_frac32v' : log2p_frac32.val = (F : Int) * 2 ^ 18 := by
    have h32 : (32#i32).val.toNat = 32 := rfl
    rw [hlog2p_frac32v, h32, hlog2p_fracv]
    have h50 : (F : Int) * (2 ^ 50 : Int) = ((F : Int) * 2 ^ 18) * (2 ^ 32 : Int) := by ring
    rw [h50, Int.mul_ediv_cancel _ (by decide)]
  set N : Int := ((m : Int) - 64) * 16384 + (F : Int)
  have hN_lo : -524288 ≤ N := by omega
  have hN_hi : N ≤ 524287 := by omega
  obtain ⟨log2p_x32, hlog2p_x32, hlog2p_x32v⟩ :=
    i128_add_ok log2p_int log2p_frac32
      (by rw [hlog2p_intv', hlog2p_frac32v']; omega)
      (by rw [hlog2p_intv', hlog2p_frac32v']; omega)
  have hlog2p_x32v' : log2p_x32.val = N * 2 ^ 18 := by
    rw [hlog2p_x32v, hlog2p_intv', hlog2p_frac32v']; dsimp [N]; ring
  have hlogb2 : (math.tick_math.LOG_B_2_X32).val = 59543866431248 := by
    unfold math.tick_math.LOG_B_2_X32; rfl
  have herr_lo : (math.tick_math.LOG_B_P_ERR_MARGIN_LOWER_X64).val = 184467440737095516 := by
    unfold math.tick_math.LOG_B_P_ERR_MARGIN_LOWER_X64; rfl
  have herr_hi : (math.tick_math.LOG_B_P_ERR_MARGIN_UPPER_X64).val = 15793534762490258745 := by
    unfold math.tick_math.LOG_B_P_ERR_MARGIN_UPPER_X64; rfl
  obtain ⟨logbp_x64, hlogbp_x64, hlogbp_x64v⟩ :=
    i128_mul_ok log2p_x32 math.tick_math.LOG_B_2_X32
      (by rw [hlog2p_x32v', hlogb2]; omega)
      (by rw [hlog2p_x32v', hlogb2]; omega)
  have hlogbp_x64v' : logbp_x64.val = N * 15609067321753075712 := by
    rw [hlogbp_x64v, hlog2p_x32v', hlogb2]; ring
  obtain ⟨i4_lo, hi4_lo, hi4_lov⟩ :=
    i128_sub_ok logbp_x64 math.tick_math.LOG_B_P_ERR_MARGIN_LOWER_X64
      (by rw [hlogbp_x64v', herr_lo]; omega)
      (by rw [hlogbp_x64v', herr_lo]; omega)
  obtain ⟨i5_lo, hi5_lo, hi5_lov⟩ :=
    i128_shr_i32_ok i4_lo 64#i32 (by decide) (by decide)
  have hi5_lov' : i5_lo.val = (N * 15609067321753075712 - 184467440737095516) / (2 ^ 64 : Int) := by
    have h64 : (64#i32).val.toNat = 64 := rfl
    rw [hi5_lov, h64, hi4_lov, hlogbp_x64v', herr_lo]
  obtain ⟨tick_low, htl_try, htl_v⟩ :=
    i32_try_from_i128_ok i5_lo (by omega) (by omega)
  have htl_eq : tick_low.val = (N * 15609067321753075712 - 184467440737095516) / (2 ^ 64 : Int) := by omega
  obtain ⟨i6_hi, hi6_hi, hi6_hiv⟩ :=
    i128_add_ok logbp_x64 math.tick_math.LOG_B_P_ERR_MARGIN_UPPER_X64
      (by rw [hlogbp_x64v', herr_hi]; omega)
      (by rw [hlogbp_x64v', herr_hi]; omega)
  obtain ⟨i7_hi, hi7_hi, hi7_hiv⟩ :=
    i128_shr_i32_ok i6_hi 64#i32 (by decide) (by decide)
  have hi7_hiv' : i7_hi.val = (N * 15609067321753075712 + 15793534762490258745) / (2 ^ 64 : Int) := by
    have h64 : (64#i32).val.toNat = 64 := rfl
    rw [hi7_hiv, h64, hi6_hiv, hlogbp_x64v', herr_hi]
  obtain ⟨tick_high, hth_try, hth_v⟩ :=
    i32_try_from_i128_ok i7_hi (by omega) (by omega)
  have hth_eq : tick_high.val = (N * 15609067321753075712 + 15793534762490258745) / (2 ^ 64 : Int) := by omega
  have htl_range : -443637 ≤ tick_low.val ∧ tick_low.val ≤ 443635 := by omega
  have hth_range : -443636 ≤ tick_high.val ∧ tick_high.val ≤ 443636 := by omega
  have hgap : tick_low.val ≤ tick_high.val ∧ tick_high.val ≤ tick_low.val + 1 := by omega
  have hpow_bounds := p_pow_32768_bounds sqrt_price_x64 r0 m F
    hr0_lo hx_lo hx_hi hloop_up hloop_lo
  have hfn_eq : math.tick_math.tick_index_from_sqrt_price sqrt_price_x64 =
      (if tick_low = tick_high then Result.ok tick_low
       else do
         let actual_tick_high_sqrt_price_x64 ← math.tick_math.sqrt_price_from_tick_index tick_high
         if actual_tick_high_sqrt_price_x64 <= sqrt_price_x64 then Result.ok tick_high else Result.ok tick_low) := by
    unfold math.tick_math.tick_index_from_sqrt_price
    simp only [lift, bind_ok]
    rw [hi1, bind_ok, hmsb, bind_ok, hi3, bind_ok, hlog2p_int, bind_ok, hr0, bind_ok, hloop, bind_ok,
      hlog2p_frac32, bind_ok, hlog2p_x32, bind_ok, hlogbp_x64, bind_ok, hi4_lo, bind_ok, hi5_lo, bind_ok,
      htl_try, bind_ok, result_unwrap_ok, bind_ok, hi6_hi, bind_ok, hi7_hi, bind_ok, hth_try, bind_ok,
      result_unwrap_ok, bind_ok]
  rw [hfn_eq]
  have hsucc_lt : ∀ (tick' : Std.I32),
      (-443636)#i32 ≤ tick' →
      tick' ≤ 443636#i32 →
      tick_high < tick' →
      ∃ price' : Std.U128,
        math.tick_math.sqrt_price_from_tick_index tick' = Result.ok price' ∧
        sqrt_price_x64 < price' := by
    intro tick' h'lo h'hi h'gt
    have ht'lo : (-443636 : Int) ≤ tick'.val := by
      have : ((-443636)#i32).val ≤ tick'.val := h'lo; omega
    have ht'hi : tick'.val ≤ 443636 := by
      have : tick'.val ≤ (443636#i32).val := h'hi; omega
    have hgt_v : tick_high.val < tick'.val := h'gt
    obtain ⟨t_succ, hts_v⟩ := i32_of_int_bounds (tick_high.val + 1) (by omega) (by omega)
    obtain ⟨p_succ, hp_succ, _, _⟩ := sqrt_price_from_tick_index_bounds t_succ (by omega) (by omega)
    have hp_lt_succ : sqrt_price_x64.val < p_succ.val :=
      p_lt_tick_high_succ sqrt_price_x64 t_succ N hN_lo hN_hi (by omega) (by omega) hpow_bounds.2 hp_succ
    obtain ⟨p', hp', _, _⟩ := sqrt_price_from_tick_index_bounds tick' ht'lo ht'hi
    refine ⟨p', hp', ?_⟩
    change sqrt_price_x64.val < p'.val
    by_cases heq_t : t_succ.val = tick'.val
    · have hteq : t_succ = tick' := IScalar.eq_of_val_eq heq_t
      rw [hteq] at hp_succ
      rw [hp'] at hp_succ
      have hpeq : p' = p_succ := result_ok_inj hp_succ
      subst hpeq
      exact hp_lt_succ
    · have hlt_t : t_succ.val < tick'.val := by omega
      have hlt_p := sqrt_price_strict_mono t_succ tick' (by omega) (by omega) ht'lo ht'hi hlt_t hp_succ hp'
      omega
  by_cases hsame : tick_low = tick_high
  · simp only [hsame, ite_true]
    have htl_ge : (-443636 : Int) ≤ tick_low.val := by rw [hsame]; exact hth_range.1
    obtain ⟨p_lo, hp_lo_eq, _, _⟩ := sqrt_price_from_tick_index_bounds tick_low htl_ge (by omega)
    have hle_p : p_lo.val ≤ sqrt_price_x64.val :=
      tick_low_le_p sqrt_price_x64 tick_low N hN_lo hN_hi htl_eq htl_ge hpow_bounds.1 hp_lo_eq
    refine ⟨tick_low, by rw [hsame], ?_, ?_, ⟨p_lo, hp_lo_eq, hle_p⟩, ?_⟩
    · change ((-443636)#i32).val ≤ tick_low.val; omega
    · change tick_low.val ≤ (443636#i32).val; omega
    · intro tick' h'lo h'hi h'gt
      rw [hsame] at h'gt
      exact hsucc_lt tick' h'lo h'hi h'gt
  · simp only [hsame, ite_false]
    have hdiff : tick_high.val = tick_low.val + 1 := by
      have hne : tick_low.val ≠ tick_high.val := fun h => hsame (IScalar.eq_of_val_eq h)
      omega
    obtain ⟨p_hi, hp_hi_eq, _, _⟩ := sqrt_price_from_tick_index_bounds tick_high hth_range.1 hth_range.2
    rw [hp_hi_eq, bind_ok]
    by_cases hle_hi : p_hi <= sqrt_price_x64
    · simp only [hle_hi, ite_true]
      refine ⟨tick_high, rfl, ?_, ?_, ⟨p_hi, hp_hi_eq, hle_hi⟩, hsucc_lt⟩
      · change ((-443636)#i32).val ≤ tick_high.val; omega
      · change tick_high.val ≤ (443636#i32).val; omega
    · simp only [hle_hi, ite_false]
      have hp_lt_hi : sqrt_price_x64.val < p_hi.val := by
        have : ¬(p_hi.val ≤ sqrt_price_x64.val) := hle_hi; omega
      have htl_ge : (-443636 : Int) ≤ tick_low.val := by
        by_contra hlt_min
        have htl_neg : tick_low.val = -443637 := by omega
        have hth_min : tick_high = (-443636)#i32 := IScalar.eq_of_val_eq (by
          have hm : ((-443636)#i32).val = -443636 := rfl; omega)
        rw [hth_min, sqrt_price_from_tick_index_min] at hp_hi_eq
        have hpeq : math.tick_math.MIN_SQRT_PRICE_X64 = p_hi := result_ok_inj hp_hi_eq
        have hle_min : math.tick_math.MIN_SQRT_PRICE_X64.val ≤ sqrt_price_x64.val := hmin
        rw [hpeq] at hle_min
        omega
      obtain ⟨p_lo, hp_lo_eq, _, _⟩ := sqrt_price_from_tick_index_bounds tick_low htl_ge (by omega)
      have hle_p : p_lo.val ≤ sqrt_price_x64.val :=
        tick_low_le_p sqrt_price_x64 tick_low N hN_lo hN_hi htl_eq htl_ge hpow_bounds.1 hp_lo_eq
      refine ⟨tick_low, rfl, ?_, ?_, ⟨p_lo, hp_lo_eq, hle_p⟩, ?_⟩
      · change ((-443636)#i32).val ≤ tick_low.val; omega
      · change tick_low.val ≤ (443636#i32).val; omega
      · intro tick' h'lo h'hi h'gt
        have ht'lo : (-443636 : Int) ≤ tick'.val := by
          have : ((-443636)#i32).val ≤ tick'.val := h'lo; omega
        have ht'hi : tick'.val ≤ 443636 := by
          have : tick'.val ≤ (443636#i32).val := h'hi; omega
        have hgt_v : tick_low.val < tick'.val := h'gt
        by_cases heq_hi : tick_high.val = tick'.val
        · have hteq : tick_high = tick' := IScalar.eq_of_val_eq heq_hi
          rw [hteq] at hp_hi_eq
          exact ⟨p_hi, hp_hi_eq, hp_lt_hi⟩
        · have hgt_hi : tick_high < tick' := by change tick_high.val < tick'.val; omega
          exact hsucc_lt tick' h'lo h'hi hgt_hi

end PreProofB032

theorem orca_whirlpool_math.math.tick_math.tick_index_from_sqrt_price_spec
    (p : Aeneas.Std.U128) (hlo : 4295048016 ≤ p.val) (hhi : p.val ≤ 79226673515401279992447579055) :
    ∃ t : Aeneas.Std.I32,
      orca_whirlpool_math.math.tick_math.tick_index_from_sqrt_price p = Aeneas.Std.Result.ok t ∧
      -443636 ≤ t.val ∧ t.val ≤ 443636 ∧
      (∃ q : Aeneas.Std.U128,
        orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t = Aeneas.Std.Result.ok q ∧
        q.val ≤ p.val) ∧
      ∀ (t' : Aeneas.Std.I32) (q' : Aeneas.Std.U128), t.val < t'.val → t'.val ≤ 443636 →
        orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t' = Aeneas.Std.Result.ok q' →
        p.val < q'.val := by
  have hmin : orca_whirlpool_math.math.tick_math.MIN_SQRT_PRICE_X64 ≤ p := by
    change (orca_whirlpool_math.math.tick_math.MIN_SQRT_PRICE_X64).val ≤ p.val
    have hmv : (orca_whirlpool_math.math.tick_math.MIN_SQRT_PRICE_X64).val = 4295048016 := by
      unfold orca_whirlpool_math.math.tick_math.MIN_SQRT_PRICE_X64; rfl
    omega
  have hmax : p ≤ orca_whirlpool_math.math.tick_math.MAX_SQRT_PRICE_X64 := by
    change p.val ≤ (orca_whirlpool_math.math.tick_math.MAX_SQRT_PRICE_X64).val
    have hmv : (orca_whirlpool_math.math.tick_math.MAX_SQRT_PRICE_X64).val = 79226673515401279992447579055 := by
      unfold orca_whirlpool_math.math.tick_math.MAX_SQRT_PRICE_X64; rfl
    omega
  obtain ⟨t, ht_ok, ht_lo, ht_hi, ⟨q, hq_ok, hq_le⟩, hgt⟩ :=
    PreProofB032.tick_index_from_sqrt_price_highest_le p hmin hmax
  have ht_lo' : -443636 ≤ t.val := by
    have : ((-443636 : Int)) = ((-443636)#i32).val := rfl
    have hle : ((-443636)#i32).val ≤ t.val := ht_lo
    omega
  have ht_hi' : t.val ≤ 443636 := by
    have : (443636#i32).val = 443636 := rfl
    have hle : t.val ≤ (443636#i32).val := ht_hi
    omega
  refine ⟨t, ht_ok, ht_lo', ht_hi', ⟨q, hq_ok, hq_le⟩, ?_⟩
  intro t' q' hlt ht'_hi hq'_ok
  have ht'_lo : (-443636)#i32 ≤ t' := by
    change ((-443636)#i32).val ≤ t'.val
    have : ((-443636)#i32).val = -443636 := rfl
    omega
  have ht'_hi' : t' ≤ 443636#i32 := by
    change t'.val ≤ (443636#i32).val
    have : (443636#i32).val = 443636 := rfl
    omega
  have hlt' : t < t' := hlt
  obtain ⟨q'', hq''_ok, hp_lt⟩ := hgt t' ht'_lo ht'_hi' hlt'
  rw [hq'_ok] at hq''_ok
  have heq : q' = q'' := Aeneas.Std.Result.ok_injective hq''_ok
  rw [heq]
  exact hp_lt
