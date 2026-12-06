/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import LiftedCongruence.WeightedKernelBasis
public import AbcTwoNinths.Paper.S2_PolyCap.FactorizationMonomialHeight
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

open AbcTwoNinths.Basic

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 110000 in
/-- A monomial in the positive presentations of the original bases fits
the height attached to its weighted lattice vector. -/
theorem weighted_monomial_height {A B ν : ℕ} {P H₁ H₂ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hP : 0 < P)
    (h₁ : 0 ≤ H₁) (h₂ : 0 ≤ H₂)
    (hQ : (ν : ℝ) * Real.log A ≤ H₁ * P)
    (hR : (ν : ℝ) * Real.log B ≤ H₂ * P)
    (v : ℤ × ℤ) :
    padicRationalHeight (((A : ℚ) ^ ν) ^ v.1 * ((B : ℚ) ^ ν) ^ v.2) ≤
      (Real.sqrt 2 * Real.sqrt (weightedNormSq H₁ H₂ v)) * P := by
  have hmon := AbcTwoNinths.PolyCap.monomialHeightLe
    (![A, B] : Fin 2 → ℕ) (![ (ν : ℤ) * v.1, (ν : ℤ) * v.2] : Fin 2 → ℤ)
    (by intro i; fin_cases i <;> assumption)
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zpow_mul, zpow_natCast, Int.cast_mul,
    Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ν)] at hmon
  let u := H₁ * |(v.1 : ℝ)|
  let w := H₂ * |(v.2 : ℝ)|
  have hu : 0 ≤ u := mul_nonneg h₁ (abs_nonneg _)
  have hw : 0 ≤ w := mul_nonneg h₂ (abs_nonneg _)
  have hsq : u ^ 2 + w ^ 2 = weightedNormSq H₁ H₂ v := by
    dsimp only [u, w, weightedNormSq]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]
  have hnorm : u + w ≤ Real.sqrt 2 * Real.sqrt (weightedNormSq H₁ H₂ v) := by
    apply (sq_le_sq₀ (add_nonneg hu hw) (by positivity)).1
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by rw [← hsq]; positivity), ← hsq]
    nlinarith only [sq_nonneg (u - w)]
  have hcost₁ := mul_le_mul_of_nonneg_right hQ (abs_nonneg (v.1 : ℝ))
  have hcost₂ := mul_le_mul_of_nonneg_right hR (abs_nonneg (v.2 : ℝ))
  calc
    _ ≤ (ν : ℝ) * |(v.1 : ℝ)| * Real.log A + (ν : ℝ) * |(v.2 : ℝ)| * Real.log B := hmon
    _ ≤ (u + w) * P := by dsimp only [u, w]; nlinarith only [hcost₁, hcost₂]
    _ ≤ _ := mul_le_mul_of_nonneg_right hnorm hP.le

end LiftedCongruence

#print axioms LiftedCongruence.weighted_monomial_height
