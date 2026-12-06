/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 110000 in
/-- The wide sum branch reaches the frozen ceiling from the exact cofactor equation. -/
theorem wide_sum_ceiling {p A B x y z t : ℕ} {κ budget : ℝ}
    (hp : 1 < p) (hA : 0 < A) (hB : 0 < B) (ht : 0 < t)
    (hκ : 0 < κ)
    (hQ : Real.log p / κ ≤ Real.log A) (hR : Real.log p / κ ≤ Real.log B)
    (hcap : (t : ℝ) ≤ (p : ℝ) ^ budget)
    (hres : ((A : ℤ) ^ y - (-1 : ℤ) * (B : ℤ) ^ z).natAbs = t * p ^ x)
    (hwide : 2 * (x : ℝ) <
      min (Real.log A) (Real.log B) / Real.log p * (max y z : ℝ)) :
    (max y z : ℝ) ≤ 2 * κ * budget := by
  let P := Real.log (p : ℝ)
  let Q := Real.log (A : ℝ)
  let R := Real.log (B : ℝ)
  have hpR : (0 : ℝ) < p := by exact_mod_cast (zero_lt_one.trans hp)
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hP : 0 < P := Real.log_pos (by exact_mod_cast hp)
  have hs : A ^ y + B ^ z = t * p ^ x := by
    simpa only [neg_one_mul, sub_neg_eq_add, ← Nat.cast_pow, ← Nat.cast_add,
      Int.natAbs_natCast] using hres
  have hlogt := Real.log_le_log htR hcap
  rw [Real.log_rpow hpR] at hlogt
  have log_bound {X n : ℕ} (hX : 0 < X) (hXpow : X ^ n ≤ t * p ^ x) :
      (n : ℝ) * Real.log X ≤ ((x : ℝ) + budget) * P := by
    have hX_R : (0 : ℝ) < X := by exact_mod_cast hX
    have hpowers : (X : ℝ) ^ n ≤ (t : ℝ) * (p : ℝ) ^ x := by exact_mod_cast hXpow
    have hlog := Real.log_le_log (pow_pos hX_R _) hpowers
    rw [Real.log_pow, Real.log_mul htR.ne' (pow_pos hpR _).ne', Real.log_pow] at hlog
    calc
      _ ≤ Real.log (t : ℝ) + (x : ℝ) * P := hlog
      _ ≤ (budget + (x : ℝ)) * P := by rw [add_mul]; exact add_le_add_left hlogt _
      _ = _ := by rw [add_comm budget]
  have hL : min Q R * (max y z : ℝ) ≤ ((x : ℝ) + budget) * P := by
    rw [mul_max_of_nonneg _ _ (le_min (Real.log_nonneg (by exact_mod_cast hA))
      (Real.log_nonneg (by exact_mod_cast hB)))]
    exact max_le
      ((mul_le_mul_of_nonneg_right (min_le_left Q R) (Nat.cast_nonneg y)).trans
        (by rw [mul_comm]; apply log_bound hA; rw [← hs]; exact Nat.le_add_right ..))
      ((mul_le_mul_of_nonneg_right (min_le_right Q R) (Nat.cast_nonneg z)).trans
        (by rw [mul_comm]; apply log_bound hB; rw [← hs]; exact Nat.le_add_left ..))
  have hscaled : min Q R / P * (max y z : ℝ) ≤ (x : ℝ) + budget := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hP]
    exact hL
  have hx : (x : ℝ) < budget := by linarith only [hwide, hscaled]
  have hM : P / κ * (max y z : ℝ) ≤ ((x : ℝ) + budget) * P :=
    (mul_le_mul_of_nonneg_right (le_min hQ hR)
      ((Nat.cast_nonneg y).trans (le_max_left _ _))).trans hL
  rw [div_mul_eq_mul_div, div_le_iff₀ hκ, mul_comm P,
    mul_right_comm _ P] at hM
  have hM' := le_of_mul_le_mul_right hM hP
  calc
    _ ≤ ((x : ℝ) + budget) * κ := hM'
    _ ≤ (2 * budget) * κ := mul_le_mul_of_nonneg_right (by linarith only [hx]) hκ.le
    _ = _ := by ring

set_option maxHeartbeats 75000 in
/-- Combine the close estimate and wide difference estimate with the exact wide sum. -/
theorem coefficient_ceiling_of_branches {p A B x y z t : ℕ} {κ budget closeCap diffCap : ℝ}
    {σ : ℤ} (hp : 1 < p) (hA : 0 < A) (hB : 0 < B) (ht : 0 < t)
    (hκ : 0 < κ) (hQ : Real.log p / κ ≤ Real.log A) (hR : Real.log p / κ ≤ Real.log B)
    (hcap : (t : ℝ) ≤ (p : ℝ) ^ budget)
    (hres : ((A : ℤ) ^ y - σ * (B : ℤ) ^ z).natAbs = t * p ^ x)
    (hσ : σ = -1 ∨ σ = 1)
    (hclose : min (Real.log A) (Real.log B) / Real.log p * (max y z : ℝ) ≤ 2 * (x : ℝ) →
      (max y z : ℝ) ≤ closeCap)
    (hwideDiff : σ = 1 → 2 * (x : ℝ) <
      min (Real.log A) (Real.log B) / Real.log p * (max y z : ℝ) → (max y z : ℝ) ≤ diffCap) :
    (max y z : ℝ) ≤ if σ = -1 then max closeCap (2 * κ * budget) else max closeCap diffCap := by
  by_cases hc : min (Real.log A) (Real.log B) / Real.log p * (max y z : ℝ) ≤ 2 * (x : ℝ)
  · exact (hclose hc).trans (by split <;> exact le_max_left _ _)
  rcases hσ with rfl | rfl
  · rw [ite_eq_left rfl]
    exact (wide_sum_ceiling hp hA hB ht hκ hQ hR hcap hres (lt_of_not_ge hc)).trans
      (le_max_right _ _)
  · rw [ite_eq_right (by decide : (1 : ℤ) ≠ -1)]
    exact (hwideDiff rfl (lt_of_not_ge hc)).trans (le_max_right _ _)

end LiftedCongruence

#print axioms LiftedCongruence.wide_sum_ceiling
#print axioms LiftedCongruence.coefficient_ceiling_of_branches
