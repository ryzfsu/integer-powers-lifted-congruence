/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 100000 in
private theorem endpoint_of_balance {P k₀ κ : ℝ} (hk₀ : 1 ≤ k₀) (hk : k₀ ≤ κ)
    (hstart : Real.log (48000 * Real.exp 2 * k₀ ^ 3) ≤ 4 * P * Real.sqrt k₀) :
    Real.log (48000 * Real.exp 2 * κ ^ 3) ≤ 4 * P * Real.sqrt κ := by
  let C := 48000 * Real.exp 2 * k₀ ^ 3
  let u := Real.sqrt (κ / k₀)
  have hk₀pos : 0 < k₀ := by linarith
  have hκpos : 0 < κ := hk₀pos.trans_le hk
  have hC : 0 < C := by dsimp only [C]; positivity
  have hu : 1 ≤ u := by
    dsimp only [u]
    have hratio : 1 ≤ κ / k₀ := (le_div_iff₀ hk₀pos).2 (by simpa only [one_mul] using hk)
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hratio
  have hupos : 0 < u := zero_lt_one.trans_le hu
  have huSq : u ^ 2 = κ / k₀ := Real.sq_sqrt (by positivity)
  have hκ : κ = k₀ * u ^ 2 := by rw [huSq]; field_simp
  have hroot : Real.sqrt κ = Real.sqrt k₀ * u := by
    dsimp only [u]
    rw [← Real.sqrt_mul hk₀pos.le]
    congr 1
    field_simp
  have hCbig : 6 ≤ Real.log C := by
    have hexp6 : Real.exp 6 < 729 := calc
      Real.exp 6 = (Real.exp 1) ^ (6 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      _ < 3 ^ (6 : ℕ) := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos _).le (by decide)
      _ = _ := by norm_num
    have hE : 1 ≤ Real.exp 2 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by norm_num)
    have hCmin : 48000 ≤ C := by
      dsimp only [C]
      have hkpow : 1 ≤ k₀ ^ (3 : ℕ) := one_le_pow₀ hk₀
      nlinarith only [one_le_mul_of_one_le_of_one_le hE hkpow]
    have h := Real.log_le_log (Real.exp_pos 6) (hexp6.le.trans ((by norm_num : (729 : ℝ) ≤ 48000).trans hCmin))
    rwa [Real.log_exp] at h
  have hlogu := Real.log_le_sub_one_of_pos hupos
  have hlog : Real.log (48000 * Real.exp 2 * κ ^ 3) = Real.log C + 6 * Real.log u := by
    have he : 48000 * Real.exp 2 * κ ^ 3 = C * u ^ (6 : ℕ) := by
      rw [hκ]
      dsimp only [C]
      ring
    rw [he, Real.log_mul hC.ne' (pow_ne_zero _ hupos.ne'), Real.log_pow]
    norm_num
  change Real.log C ≤ 4 * P * Real.sqrt k₀ at hstart
  rw [hlog, hroot]
  have htu := mul_le_mul_of_nonneg_right hstart hupos.le
  nlinarith only [htu, hlogu, mul_nonneg (sub_nonneg.mpr hCbig) (sub_nonneg.mpr hu)]

set_option maxHeartbeats 100000 in
/-- The simpler endpoint test holds for all primes at least 29, or balance at least 10. -/
theorem close_grid_large_endpoint {p κ ν : ℝ} (hp : 5 ≤ p) (hκ : 1 ≤ κ)
    (hν : 0 < ν) (hν₂ : ν ≤ 2) (hlarge : 29 ≤ p ∨ 10 ≤ κ) :
    Real.log (24000 * Real.exp 2 * ν * κ ^ 3) ≤ 4 * Real.log p * Real.sqrt κ := by
  have hp₀ : 0 < p := by linarith
  have hκ₀ : 0 < κ := by linarith
  have hE : Real.exp 2 < 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith only [Real.exp_one_lt_three, Real.exp_pos 1,
      mul_pos (sub_pos.mpr Real.exp_one_lt_three) (Real.exp_pos 1)]
  apply (Real.log_le_log (by positivity : 0 < 24000 * Real.exp 2 * ν * κ ^ 3) ?_).trans
  · rcases hlarge with hp29 | hκ10
    · apply endpoint_of_balance (k₀ := 1) le_rfl hκ
      have hlog4 : Real.log (p ^ (4 : ℕ)) = 4 * Real.log p := by rw [Real.log_pow]; norm_num
      rw [Real.sqrt_one, mul_one, one_pow, mul_one, ← hlog4]
      refine Real.log_le_log (by positivity) ?_
      have hp4 : (29 : ℝ) ^ (4 : ℕ) ≤ p ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hp29 _
      norm_num at hp4
      nlinarith only [hE, hp4]
    · apply endpoint_of_balance (k₀ := 10) (by norm_num) hκ10
      have hsqrt : (25 : ℝ) / 2 ≤ 4 * Real.sqrt 10 := by
        have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)
        have hn := Real.sqrt_nonneg (10 : ℝ)
        by_contra! h
        nlinarith only [hs, hn,
          mul_nonneg (sub_nonneg.mpr h.le) (add_nonneg (by norm_num : (0 : ℝ) ≤ 25 / 2)
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hn))]
      have hP₀ : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
      have hlog : Real.log (48000 * Real.exp 2 * (10 : ℝ) ^ 3) ≤ (25 / 2) * Real.log p := by
        have hp25 : (5 : ℝ) ^ (25 : ℕ) ≤ p ^ (25 : ℕ) := pow_le_pow_left₀ (by norm_num) hp _
        have hbase : 0 < (48000 * Real.exp 2 * (10 : ℝ) ^ 3) := by positivity
        have hbase' : 48000 * Real.exp 2 * (10 : ℝ) ^ 3 < 432000000 := by nlinarith only [hE]
        have hnum : (432000000 : ℝ) ^ (2 : ℕ) ≤ 5 ^ (25 : ℕ) := by norm_num
        have hpow : (48000 * Real.exp 2 * (10 : ℝ) ^ 3) ^ (2 : ℕ) ≤ p ^ (25 : ℕ) :=
          (pow_le_pow_left₀ hbase.le hbase'.le 2).trans (hnum.trans hp25)
        have h := Real.log_le_log (pow_pos hbase 2) hpow
        rw [Real.log_pow, Real.log_pow] at h
        norm_num at h
        linarith only [h]
      exact hlog.trans (by
        simpa only [mul_assoc, mul_comm (Real.sqrt (10 : ℝ)) (Real.log p)] using
          mul_le_mul_of_nonneg_right hsqrt hP₀)
  · calc
      _ ≤ 24000 * Real.exp 2 * 2 * κ ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hν₂ (by positivity)) (by positivity)
      _ = _ := by ring

set_option maxHeartbeats 110000 in
/-- Absorb the weighted grid inequality at the threshold 6000. The ratio is the
balance factor κ³s divided by max(1,s) max(1,b). -/
theorem close_grid_ceiling {P scale ratio normalized : ℝ}
    (hP : 1 ≤ P) (hscale : 0 < scale) (hratio : 1 ≤ ratio)
    (hstart : Real.log (scale * 6000) ≤ 4 * P * Real.sqrt ratio)
    (hgrid : normalized < (632 / Real.sqrt 3) / ratio *
      (max 4 (Real.log (scale * normalized) / P)) ^ 2) :
    normalized < 6000 := by
  by_contra! hlarge
  let u := Real.sqrt (normalized / 6000)
  let r := Real.sqrt ratio
  have hu : 1 ≤ u := by
    dsimp only [u]
    exact (by norm_num : Real.sqrt 1 = 1) ▸
      Real.sqrt_le_sqrt ((le_div_iff₀ (by norm_num : (0 : ℝ) < 6000)).mpr (by linarith))
  have hr : 1 ≤ r := by
    dsimp only [r]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hratio
  have huSq : u ^ 2 = normalized / 6000 := Real.sq_sqrt (by positivity)
  have hrSq : r ^ 2 = ratio := Real.sq_sqrt (by positivity)
  have hnorm : normalized = 6000 * u ^ 2 := by linarith only [huSq]
  have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog : Real.log (scale * normalized) = Real.log (scale * 6000) + 2 * Real.log u := by
    rw [hnorm, ← mul_assoc, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hPr : 1 ≤ P * r := one_le_mul_of_one_le_of_one_le hP hr
  have hlogBound : Real.log (scale * normalized) ≤ 4 * P * r * u := by
    rw [hlog]
    have hstart' : Real.log (scale * 6000) ≤ 4 * P * r := hstart
    have hu₀ := sub_nonneg.mpr hu
    have hprod := mul_nonneg (sub_nonneg.mpr hPr) hu₀
    linarith only [hstart', hlogu, hu₀, hprod]
  have hD : max 4 (Real.log (scale * normalized) / P) ≤ 4 * r * u := by
    refine max_le ?_ ((div_le_iff₀ (by linarith : 0 < P)).2 ?_)
    · linarith only [one_le_mul_of_one_le_of_one_le hr hu]
    · convert hlogBound using 1
      ring
  have hDs : (max 4 (Real.log (scale * normalized) / P)) ^ 2 ≤
      16 * ratio * u ^ 2 := calc
    _ ≤ (4 * r * u) ^ 2 := pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 4).trans (le_max_left _ _)) hD _
    _ = _ := by rw [← hrSq]; ring
  have hratioPos : 0 < ratio := by linarith
  have hsqrt : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hconstant : (632 / Real.sqrt (3 : ℝ)) * 16 < 6000 := by
    have hsqrtSq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    rw [div_mul_eq_mul_div, div_lt_iff₀ hsqrt]
    by_contra! hbad
    nlinarith only [hsqrtSq, sq_nonneg (6000 * Real.sqrt (3 : ℝ) - 10112),
      mul_nonneg (sub_nonneg.mpr hbad) hsqrt.le]
  have hcut : normalized < (632 / Real.sqrt 3) * 16 * u ^ 2 := calc
    _ < (632 / Real.sqrt 3) / ratio *
        (max 4 (Real.log (scale * normalized) / P)) ^ 2 := hgrid
    _ ≤ (632 / Real.sqrt 3) / ratio * (16 * ratio * u ^ 2) :=
      mul_le_mul_of_nonneg_left hDs (by positivity)
    _ = _ := by field_simp
  rw [hnorm] at hcut
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hconstant.le (sq_nonneg u))) hcut

set_option maxHeartbeats 150000 in
/-- The principal-unit grid bound yields the close-range exponent cutoff
when the weighted height and coefficient parameters meet the endpoint test. -/
theorem weighted_close_grid_ceiling {P κ ν g s b M x S T : ℝ}
    (hP : 1 ≤ P) (hκ : 1 ≤ κ) (hν : 0 < ν) (hg : 0 < g) (hs : 0 < s)
    (hsLo : 1 / κ ≤ s) (hb : b ≤ κ)
    (hstart : Real.log (24000 * Real.exp 2 * ν * κ ^ 3) ≤
      4 * P * Real.sqrt (κ ^ 3 * s / (max 1 s * max 1 b)) ∨
      Real.log (24000 * Real.exp 2 * ν * κ ^ 3) ≤ 4 * P * Real.sqrt κ)
    (hclose : s * M ≤ 2 * x) (hT : 0 ≤ T)
    (hcoeff : T ≤ max 4 (Real.log (4 * Real.exp 2 * M / (g * ν)) / P))
    (hS : S ≤ 8 / Real.sqrt 3 * g * ν ^ 2 * max 1 s * max 1 b)
    (hgrid : x < (79 / 2) * S * T ^ 2) :
    M < 6000 * ν ^ 2 * κ ^ 3 * g := by
  let L := max 1 s * max 1 b
  let r := κ ^ 3 * s / L
  let d := ν ^ 2 * κ ^ 3 * g
  let scale := 4 * Real.exp 2 * ν * κ ^ 3
  let t := M / d
  have hκ₀ : 0 < κ := by linarith
  have hL : 0 < L := mul_pos (zero_lt_one.trans_le (le_max_left _ _))
    (zero_lt_one.trans_le (le_max_left _ _))
  have hd : 0 < d := by dsimp only [d]; positivity
  have hκr : κ ≤ r := by
    change κ ≤ κ ^ 3 * s / L
    apply (le_div_iff₀ hL).2
    have h₁ : max 1 s ≤ κ * s := max_le
      ((div_le_iff₀ hκ₀).1 hsLo |>.trans_eq (mul_comm s κ))
      (le_mul_of_one_le_left hs.le hκ)
    have h₂ : max 1 b ≤ κ := max_le hκ hb
    have hLbound : L ≤ (κ * s) * κ :=
      mul_le_mul h₁ h₂ (zero_le_one.trans (le_max_left _ _)) (by positivity)
    calc
      κ * L ≤ κ * ((κ * s) * κ) := mul_le_mul_of_nonneg_left hLbound hκ₀.le
      _ = κ ^ 3 * s := by ring
  have hr : 1 ≤ r := hκ.trans hκr
  have hscale : 0 < scale := by dsimp only [scale]; positivity
  have hstartRatio : Real.log (24000 * Real.exp 2 * ν * κ ^ 3) ≤ 4 * P * Real.sqrt r :=
    hstart.elim id fun h =>
      h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hκr) (by positivity))
  have hstart' : Real.log (scale * 6000) ≤ 4 * P * Real.sqrt r := by
    dsimp only [scale, r, L]
    convert hstartRatio using 2
    ring
  have harg : 4 * Real.exp 2 * M / (g * ν) = scale * t := by
    dsimp only [scale, t, d]
    field_simp
  rw [harg] at hcoeff
  have hbound : s * M < (632 / Real.sqrt 3) * g * ν ^ 2 * L *
      (max 4 (Real.log (scale * t) / P)) ^ 2 := calc
    _ ≤ 2 * x := hclose
    _ < 2 * ((79 / 2) * S * T ^ 2) := mul_lt_mul_of_pos_left hgrid (by norm_num)
    _ = 79 * S * T ^ 2 := by ring
    _ ≤ 79 * (8 / Real.sqrt 3 * g * ν ^ 2 * L) * T ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      convert hS using 1
      dsimp only [L]
      ring
    _ ≤ 79 * (8 / Real.sqrt 3 * g * ν ^ 2 * L) *
        (max 4 (Real.log (scale * t) / P)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT hcoeff _) (by positivity)
    _ = _ := by ring
  have ht : t < (632 / Real.sqrt 3) / r *
      (max 4 (Real.log (scale * t) / P)) ^ 2 := by
    let parameter := (max 4 (Real.log (scale * t) / P)) ^ 2
    change t < (632 / Real.sqrt 3) / r * parameter
    change s * M < (632 / Real.sqrt 3) * g * ν ^ 2 * L * parameter at hbound
    have hsD : 0 < s * d := mul_pos hs hd
    have htL : t = s * M / (s * d) := by
      dsimp only [t]
      field_simp
    rw [htL]
    apply (div_lt_iff₀ hsD).2
    convert hbound using 1
    dsimp only [r, d]
    field_simp
  have hcut := close_grid_ceiling hP hscale hr hstart' ht
  have hMd : M < 6000 * d := (div_lt_iff₀ hd).1 hcut
  convert hMd using 1
  dsimp only [d]
  ring

end LiftedCongruence

#print axioms LiftedCongruence.close_grid_large_endpoint
#print axioms LiftedCongruence.close_grid_ceiling
#print axioms LiftedCongruence.weighted_close_grid_ceiling
