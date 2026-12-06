/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

private theorem propagate_endpoint {P k κ : ℝ} (hP : 1 ≤ P) (hk : 1 ≤ k) (hκ : k ≤ κ)
    (hstart : Real.log (12000 * Real.exp 2 * k ^ 4) ≤ 4 * k * P) :
    Real.log (12000 * Real.exp 2 * κ ^ 4) ≤ 4 * κ * P := by
  have hkpos := zero_lt_one.trans_le hk
  have hκpos := hkpos.trans_le hκ
  have hratio : 0 < κ / k := div_pos hκpos hkpos
  have hge : 1 ≤ κ / k := (one_le_div hkpos).mpr hκ
  have hkP : 1 ≤ k * P := one_le_mul_of_one_le_of_one_le hk hP
  have hlog := Real.log_le_sub_one_of_pos hratio
  have hmul := mul_nonneg (sub_nonneg.mpr hge) (sub_nonneg.mpr hkP)
  have hcancel : κ / k * (k * P) = κ * P := by field_simp
  have hid : 12000 * Real.exp 2 * κ ^ 4 =
      (12000 * Real.exp 2 * k ^ 4) * (κ / k) ^ 4 := by field_simp
  rw [hid, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  norm_num
  nlinarith only [hstart, hlog, hmul, hcancel]

/-- The endpoint holds for every p at least 19, and for large base labels at every p at least 5.
The physical balance bounds imply the premise log(40) ≤ κ log(p) when max(A,B) ≥ 40. -/
theorem positive_kernel_endpoint {p κ : ℝ} (hp : 5 ≤ p) (hκ : 1 ≤ κ)
    (hlarge : 19 ≤ p ∨ Real.log 40 ≤ κ * Real.log p) :
    Real.log (12000 * Real.exp 2 * κ ^ 4) ≤ 4 * κ * Real.log p := by
  let P := Real.log p
  have h5 : Real.log 5 ≤ P := Real.log_le_log (by norm_num) hp
  have hP : 1 ≤ P := by linarith only [Real.log_five_gt_d9,h5]
  have hPpos := zero_lt_one.trans_le hP
  have he : Real.exp 2 < 15/2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    have h := Real.exp_one_lt_d9
    nlinarith only [mul_self_le_mul_self (Real.exp_pos 1).le h.le]
  by_cases hp19 : 19 ≤ p
  · apply propagate_endpoint (k := 1) hP le_rfl hκ
    have h4 : (19:ℝ)^4 ≤ p^4 := pow_le_pow_left₀ (by norm_num) hp19 _
    have hE : 12000 * Real.exp 2 ≤ p^4 := by linarith only [he,h4]
    have h := Real.log_le_log (by positivity) hE
    rw [Real.log_pow] at h
    simpa only [one_pow,mul_one,Nat.cast_ofNat] using h
  · let k := Real.log 40 / P
    have hk : 1 ≤ k := (one_le_div hPpos).mpr
      (Real.log_le_log (by linarith : 0 < p) (by linarith : p ≤ 40))
    have hbase := hlarge.resolve_left hp19
    have hkκ : k ≤ κ := (div_le_iff₀ hPpos).mpr hbase
    have hkP : k * P = Real.log 40 := div_mul_cancel₀ _ hPpos.ne'
    have hcomp := Real.log_le_log (by norm_num : (0:ℝ) < 40^10)
      (by norm_num : (40:ℝ)^10 ≤ 5^23)
    rw [Real.log_pow,Real.log_pow] at hcomp
    norm_num at hcomp
    have hk23 : k ≤ 23/10 := (div_le_iff₀ hPpos).mpr (by linarith only [hcomp,h5])
    have h4 := pow_le_pow_left₀ (zero_le_one.trans hk) hk23 4
    have hL : 12000 * Real.exp 2 * k^4 ≤ (40:ℝ)^4 := by
      have h := mul_le_mul he.le h4 (pow_nonneg (zero_le_one.trans hk) _) (by norm_num)
      linarith only [h]
    apply propagate_endpoint hP hk hkκ
    have h := Real.log_le_log (mul_pos (by positivity) (pow_pos (zero_lt_one.trans_le hk) _)) hL
    rw [Real.log_pow] at h
    simpa only [mul_assoc, hkP, Nat.cast_ofNat] using h

/-- A positive-kernel grid estimate at the logarithmic endpoint gives the close-range bound. -/
theorem positive_kernel_close_price {P κ I s M x S T : ℝ} (hP : 1 ≤ P) (hκ : 1 ≤ κ)
    (hI : 0 < I) (hs : 0 < s) (hclose : s*M ≤ 2*x)
    (hS : S / s ≤ 4 / Real.sqrt 3 * I * κ)
    (hT : 0 ≤ T) (hcoeff : T ≤ max 4 (Real.log (4 * Real.exp 2 * M * κ / I) / P))
    (hgrid : x < (79/2) * S * T^2)
    (hstart : Real.log (12000 * Real.exp 2 * κ^4) ≤ 4 * κ * P) :
    M < 3000 * κ^3 * I := by
  have hk := zero_lt_one.trans_le hκ
  have hPpos := zero_lt_one.trans_le hP
  let cap := 3000 * κ^3 * I
  have hcap : 0 < cap := by dsimp [cap]; positivity
  by_contra! hlarge
  change cap ≤ M at hlarge
  let u := Real.sqrt (M/cap)
  have hu : 1 ≤ u := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ((one_le_div hcap).mpr hlarge)
  have huPos := zero_lt_one.trans_le hu
  have hnorm : M = cap * u^2 := by
    have h := Real.sq_sqrt (div_nonneg (hcap.le.trans hlarge) hcap.le)
    change u^2 = M/cap at h
    rw [h]
    field_simp
  have harg : 4 * Real.exp 2 * M * κ / I = (12000 * Real.exp 2 * κ^4) * u^2 := by
    rw [hnorm]
    dsimp only [cap]
    field_simp
    ring
  have ht' : T ≤ 4*κ*u := by
    apply hcoeff.trans (max_le ?_ ((div_le_iff₀ hPpos).mpr ?_))
    · linarith only [one_le_mul_of_one_le_of_one_le hκ hu]
    · rw [harg,Real.log_mul (by positivity) (by positivity),Real.log_pow]
      norm_num
      have hPk : 1 ≤ κ*P := one_le_mul_of_one_le_of_one_le hκ hP
      have hstep := mul_nonneg (sub_nonneg.mpr hPk) (sub_nonneg.mpr hu)
      nlinarith only [hstart,hstep,hu, Real.log_le_sub_one_of_pos huPos]
  have hS' := (div_le_iff₀ hs).mp hS
  have hxM : s*M < 79*S*T^2 := by linarith only [hclose,hgrid]
  have hSD := mul_le_mul_of_nonneg_right hS' (mul_nonneg (by norm_num : (0:ℝ) ≤ 79) (sq_nonneg T))
  have hTsq := pow_le_pow_left₀ hT ht' 2
  have hroot : 0 < Real.sqrt (3:ℝ) := by positivity
  have hTs := mul_le_mul_of_nonneg_left hTsq (by positivity : 0 ≤ 79 * (4 / Real.sqrt 3 * I * κ * s))
  have hprice : s*M < (5056/Real.sqrt 3) * κ^3 * I * s * u^2 := by
    calc
      _ < 79*S*T^2 := hxM
      _ ≤ 79*(4 / Real.sqrt 3 * I * κ * s)*T^2 := by linarith only [hSD]
      _ ≤ _ := hTs.trans_eq (by ring)
  have hconst : (5056:ℝ)/Real.sqrt 3 < 3000 := by
    rw [div_lt_iff₀ hroot]
    have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    by_contra! bad
    have bound := mul_self_le_mul_self (by positivity : 0 ≤ 3000*Real.sqrt (3:ℝ)) bad
    nlinarith only [bound,hr]
  have hend := mul_lt_mul_of_pos_right hconst (by positivity : 0 < κ^3 * I * s * u^2)
  rw [hnorm] at hprice
  dsimp only [cap] at hprice
  nlinarith only [hprice,hend]

/-- The large-label branch in the variables of the frozen close ceiling. -/
theorem positive_kernel_large_labels {p A B ν : ℕ} {κ I g M x S T : ℝ}
    (hp : 5 ≤ p) (hA : 2 ≤ A) (hB : 2 ≤ B) (hν : 0 < ν) (hκ : 1 ≤ κ)
    (hAhi : Real.log A ≤ κ * Real.log p) (hBhi : Real.log B ≤ κ * Real.log p)
    (hlarge : 19 ≤ p ∨ 40 ≤ max A B) (hI : 0 < I) (horder : I ≤ 2*g)
    (hclose : min (Real.log A) (Real.log B) / Real.log p * M ≤ 2*x)
    (hS : S / (min (Real.log A) (Real.log B) / Real.log p) ≤ 4 / Real.sqrt 3 * I * κ)
    (hT : 0 ≤ T) (hcoeff : T ≤ max 4 (Real.log (4 * Real.exp 2 * M * κ / I) / Real.log p))
    (hgrid : x < (79/2) * S * T^2) :
    M ≤ 6000 * (ν:ℝ)^2 * κ^3 * g := by
  have hpR : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hP5 := Real.log_le_log (by norm_num) hpR
  have hP : 1 ≤ Real.log p := by linarith only [Real.log_five_gt_d9, hP5]
  have hs : 0 < min (Real.log A) (Real.log B) / Real.log p := div_pos (lt_min (Real.log_pos (by exact_mod_cast (show 1 < A by omega)))
    (Real.log_pos (by exact_mod_cast (show 1 < B by omega)))) (zero_lt_one.trans_le hP)
  have hgate : (19:ℝ) ≤ p ∨ Real.log 40 ≤ κ * Real.log p := by
    rcases hlarge with h | h
    · exact Or.inl (by exact_mod_cast h)
    · right
      rcases le_max_iff.mp h with h | h
      · exact (Real.log_le_log (by norm_num) (show (40:ℝ) ≤ A by exact_mod_cast h)).trans hAhi
      · exact (Real.log_le_log (by norm_num) (show (40:ℝ) ≤ B by exact_mod_cast h)).trans hBhi
  have hsmall := positive_kernel_close_price hP hκ hI hs hclose hS hT hcoeff hgrid
    (positive_kernel_endpoint hpR hκ hgate)
  have hg : 0 ≤ g := by linarith only [horder,hI]
  have hνone : (1:ℝ) ≤ ν := by exact_mod_cast hν
  have hνsq : 1 ≤ (ν:ℝ)^2 := one_le_pow₀ hνone
  have hfirst := mul_le_mul_of_nonneg_left horder (by positivity : 0 ≤ 3000 * κ^3)
  have hsecond := mul_le_mul_of_nonneg_right hνsq (by positivity : 0 ≤ 6000 * κ^3 * g)
  linarith only [hsmall,hfirst,hsecond]

end LiftedCongruence

#print axioms LiftedCongruence.positive_kernel_endpoint
#print axioms LiftedCongruence.positive_kernel_close_price
#print axioms LiftedCongruence.positive_kernel_large_labels
