/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 160000 in
/-- The strict label guard forces the preliminary logarithmic parameter to ten. -/
theorem capped_coefficient_of_preliminary {p κ g M : ℝ}
    (hp : 5 ≤ p) (hκ : 1 ≤ κ) (hgp : g ≤ p) (hM : 0 < M)
    (hguard : 12000 * Real.exp 1 * κ ^ 3 < p ^ 9)
    (hbound : M ≤ 60 * κ ^ 3 * g *
      (max 10 (Real.log (2 * Real.exp 1 * M) / Real.log p)) ^ 2) :
    M ≤ 6000 * κ ^ 3 * g := by
  let P := Real.log p
  let Z := Real.log (2 * Real.exp 1 * M) / P
  have hP : 0 < P := Real.log_pos (by linarith)
  have hPsmall : (1 / 5 : ℝ) ≤ P := by
    have hinv : (1 / 5 : ℝ) ≤ 1 - p⁻¹ := by
      have h : p⁻¹ ≤ (1 / 5 : ℝ) := by
        simpa only [one_div] using
          (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5) hp)
      linarith
    exact hinv.trans (Real.one_sub_inv_le_log_of_pos (by linarith))
  change M ≤ 60 * κ ^ 3 * g * (max 10 Z) ^ 2 at hbound
  have hZ : Z ≤ 10 := by
    by_contra! hZ
    rw [max_eq_right hZ.le] at hbound
    let c := 12000 * Real.exp 1 * κ ^ 3
    have hc : 0 < c := by dsimp [c]; positivity
    have hguardlog := Real.log_lt_log hc hguard
    rw [Real.log_pow] at hguardlog
    change Real.log c < 9 * P at hguardlog
    have hr : 2 * Real.exp 1 * M ≤ c * p * (Z / 10) ^ 2 := by
      have h₁ := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 2 * Real.exp 1)
      have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgp hc.le)
        (sq_nonneg (Z / 10))
      calc
        _ ≤ 2 * Real.exp 1 * (60 * κ ^ 3 * g * Z ^ 2) := h₁
        _ = c * g * (Z / 10) ^ 2 := by dsimp [c]; ring
        _ ≤ _ := h₂
    have hl := Real.log_le_log (by positivity : 0 < 2 * Real.exp 1 * M) hr
    have hp0 : p ≠ 0 := by linarith
    have hZdiv : 0 < Z / 10 := by linarith
    rw [Real.log_mul (mul_ne_zero hc.ne' hp0) (pow_ne_zero _ hZdiv.ne'),
      Real.log_mul hc.ne' hp0, Real.log_pow] at hl
    change Real.log (2 * Real.exp 1 * M) ≤ Real.log c + P + 2 * Real.log (Z / 10) at hl
    have hZP : Z * P = Real.log (2 * Real.exp 1 * M) :=
      div_mul_cancel₀ _ hP.ne'
    have hlog := Real.log_le_sub_one_of_pos hZdiv
    have hdiff := mul_le_mul_of_nonneg_left hPsmall (show 0 ≤ Z - 10 by linarith)
    rw [← hZP] at hl
    linarith only [hl, hguardlog, hlog, hdiff]
  rw [max_eq_left hZ] at hbound
  convert hbound using 1
  ring

end LiftedCongruence

#print axioms LiftedCongruence.capped_coefficient_of_preliminary
