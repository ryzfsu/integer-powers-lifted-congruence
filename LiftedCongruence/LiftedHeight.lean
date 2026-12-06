/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Ring

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false

set_option maxHeartbeats 100000 in
set_option profiler true in
/-- The bound on the direction parameters turns the lifted height bound into the bound with
coefficient `κ ^ 3 + (1 + cofactorBudget) * κ ^ 2`. -/
theorem liftedHeight {p x h m t g : ℕ} {κ cofactorBudget Q R ρ : ℝ} :
    let P := Real.log (p : ℝ)
    let S := Real.exp (Real.log (g : ℝ) ^ ρ)
    5 ≤ p → 1 ≤ t → 1 ≤ κ → 1 ≤ cofactorBudget →
    P / κ ≤ Q → Q ≤ κ * P → P / κ ≤ R → R ≤ κ * P →
    1 ≤ (h : ℝ) * (m : ℝ) →
    (t : ℝ) ≤ (p : ℝ) ^ cofactorBudget →
    (x : ℝ) * P ≤ (h : ℝ) * (m : ℝ) * max Q R + Real.log 2 + Real.log (t : ℝ) →
    (h : ℝ) * (m : ℝ) ≤ P * S →
    (x : ℝ) * P ≤ (κ ^ 3 + (1 + cofactorBudget) * κ ^ 2) * Q * R * S := by
  intro P S hp ht hκ hBudget hQlower hQupper hRlower hRupper hhm htCap hHeight hFee
  have hpTwo : (2 : ℝ) ≤ p := by
    exact_mod_cast (le_trans (by decide : 2 ≤ 5) hp)
  have hpOne : (1 : ℝ) < p := (by norm_num : (1 : ℝ) < 2).trans_le hpTwo
  have hpPos : (0 : ℝ) < p := zero_lt_one.trans hpOne
  have hP : 0 < P := Real.log_pos hpOne
  have htPos : (0 : ℝ) < t := by
    exact_mod_cast (Nat.zero_lt_one.trans_le ht)
  have hκPos : 0 < κ := zero_lt_one.trans_le hκ
  have hBudgetPos : 0 ≤ 1 + cofactorBudget :=
    add_nonneg zero_le_one (zero_le_one.trans hBudget)
  have hLogTwo : Real.log 2 ≤ P := Real.log_le_log (by norm_num) hpTwo
  have hLogT : Real.log (t : ℝ) ≤ cofactorBudget * P := by
    simpa only [Real.log_rpow hpPos] using Real.log_le_log htPos htCap
  have hHmPos : 0 ≤ (h : ℝ) * (m : ℝ) := zero_le_one.trans hhm
  have hMax := mul_le_mul_of_nonneg_left (max_le hQupper hRupper) hHmPos
  have hPdivPos : 0 < P / κ := div_pos hP hκPos
  have hQR : P * P ≤ κ ^ 2 * Q * R := by
    have hProduct := mul_le_mul ((div_le_iff₀ hκPos).mp hQlower)
      ((div_le_iff₀ hκPos).mp hRlower) hP.le
      (mul_nonneg (hPdivPos.trans_le hQlower).le hκPos.le)
    calc
      P * P ≤ (Q * κ) * (R * κ) := hProduct
      _ = κ ^ 2 * Q * R := by ring
  have hPpaid : P ≤ ((h : ℝ) * (m : ℝ)) * P := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hhm hP.le
  have hCoeff : 0 ≤ κ + (1 + cofactorBudget) := add_nonneg hκPos.le hBudgetPos
  calc
    (x : ℝ) * P
        ≤ ((h : ℝ) * (m : ℝ)) * (κ * P) + P + cofactorBudget * P :=
      hHeight.trans (add_le_add (add_le_add hMax hLogTwo) hLogT)
    _ = κ * (((h : ℝ) * (m : ℝ)) * P) + (1 + cofactorBudget) * P := by ring
    _ ≤ κ * (((h : ℝ) * (m : ℝ)) * P) +
          (1 + cofactorBudget) * (((h : ℝ) * (m : ℝ)) * P) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hPpaid hBudgetPos)
    _ = (κ + (1 + cofactorBudget)) * (((h : ℝ) * (m : ℝ)) * P) := by rw [← add_mul]
    _ ≤ (κ + (1 + cofactorBudget)) * ((P * S) * P) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFee hP.le) hCoeff
    _ = ((κ + (1 + cofactorBudget)) * S) * (P * P) := by ring
    _ ≤ ((κ + (1 + cofactorBudget)) * S) * (κ ^ 2 * Q * R) :=
      mul_le_mul_of_nonneg_left hQR (mul_nonneg hCoeff (Real.exp_pos _).le)
    _ = (κ ^ 3 + (1 + cofactorBudget) * κ ^ 2) * Q * R * S := by ring

end LiftedCongruence

#print axioms LiftedCongruence.liftedHeight
