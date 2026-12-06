/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

/-- Above the absolute threshold, Laurent's normalized squared logarithm costs
less than one quarter of the available height. -/
theorem laurent_quarter {W : ℝ} (hW : 2 ^ 26 ≤ W) :
    2 + 10413 * (max 4 (Real.log W)) ^ 2 < W / 4 := by
  let v := Real.sqrt (W / 2 ^ 26)
  have hv : 1 ≤ v := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 26)]
    simpa using hW
  have hvpos : 0 < v := zero_lt_one.trans_le hv
  have hWpos : 0 < W := lt_of_lt_of_le (by norm_num) hW
  have hvsq : v ^ 2 = W / 2 ^ 26 := Real.sq_sqrt (by positivity)
  have hwrep : W = (2 : ℝ) ^ 26 * v ^ 2 := by
    rw [hvsq]
    ring
  have hlogtwo : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogv := Real.log_le_sub_one_of_pos hvpos
  have hlog : Real.log W ≤ 26 * v := by
    rw [hwrep, Real.log_mul (by norm_num) (pow_ne_zero _ hvpos.ne'),
      Real.log_pow, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith
  have hmax : max 4 (Real.log W) ≤ 26 * v := max_le (by linarith) hlog
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ max 4 (Real.log W)) hmax 2
  have hv₁ : 1 ≤ v ^ 2 := by nlinarith [sq_nonneg (v-1)]
  nlinarith only [hs, hv₁, hwrep]

/-- Use the occupied difference estimate and the Laurent bound in its scaled
coefficient to bound the largest logarithmic power on the wide branch. -/
theorem laurent_wide_height {L P Q R x budget : ℝ}
    (hQR : 0 < Q * R) (hfloor : Real.log 2 ≤ 2 * (Q * R))
    (hwide : x * P < L / 2)
    (hgap : L ≤ (x + budget) * P + Real.log 2 +
      10413 * (Q * R) * (max 4 (Real.log (L / (Q * R)))) ^ 2) :
    L ≤ max (4 * budget * P) (2 ^ 26 * (Q * R)) := by
  by_contra! h
  have hbudget := (le_max_left _ _).trans_lt h
  have hlarge := (le_max_right _ _).trans_lt h
  have hW : (2 : ℝ) ^ 26 ≤ L / (Q * R) := (le_div_iff₀ hQR).mpr hlarge.le
  have hquarter := mul_lt_mul_of_pos_right (laurent_quarter hW) hQR
  have hcancel : L / (Q * R) / 4 * (Q * R) = L / 4 := by
    rw [div_right_comm, div_mul_cancel₀ _ hQR.ne']
  rw [hcancel] at hquarter
  linarith only [hwide, hbudget, hfloor, hquarter, hgap]

/-- Convert a Laurent bound on a nonzero additive form into the real
height inequality for the physical multiplicative difference. -/
theorem laurent_physical_gap {δ C L P x budget : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hform : -Real.log δ ≤ C)
    (hphysical : Real.exp L * (1 - Real.exp (-δ)) ≤ Real.exp ((x + budget) * P)) :
    L ≤ (x + budget) * P + Real.log 2 + C := by
  have hpositive : 0 < Real.exp (-C) := Real.exp_pos _
  have hone : Real.exp (-C) ≤ 1 := by simpa using (Real.exp_le_exp.mpr (neg_nonpos.mpr hC))
  have hd : Real.exp (-C) ≤ δ := by
    rw [← Real.exp_log hδ]
    apply Real.exp_le_exp.mpr
    linarith
  have he : 1 + δ ≤ Real.exp δ := by linarith only [Real.add_one_le_exp δ]
  have hh : (Real.exp (-C) / 2) * (1 + δ) ≤ δ := by
    nlinarith only [hd, mul_le_mul_of_nonneg_right hone hδ.le]
  have hrecip : Real.exp (-δ) ≤ (1 + δ)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) he
  have hgap : Real.exp (-C) / 2 ≤ 1 - Real.exp (-δ) := by
    have : Real.exp (-C) / 2 ≤ δ / (1 + δ) := (le_div_iff₀ (by positivity)).mpr hh
    have heq : δ / (1 + δ) = 1 - (1 + δ)⁻¹ := by field_simp; ring
    linarith only [this, heq, hrecip]
  have hcomp := (mul_le_mul_of_nonneg_left hgap (Real.exp_pos L).le).trans hphysical
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos L) (by positivity)) hcomp
  rw [Real.log_mul (Real.exp_ne_zero _) (by positivity),
    Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp, Real.log_exp,
    Real.log_exp] at hlog
  linarith only [hlog]

end LiftedCongruence

#print axioms LiftedCongruence.laurent_quarter
#print axioms LiftedCongruence.laurent_wide_height
#print axioms LiftedCongruence.laurent_physical_gap
