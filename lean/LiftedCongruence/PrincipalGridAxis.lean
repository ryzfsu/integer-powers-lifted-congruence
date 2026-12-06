/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import AbcTwoNinths.Paper.S2_PolyCap.DepthAndQuotientHeight
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

open AbcTwoNinths.Basic

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 90000 in
/-- The one-generator valuation is bounded by its normalized height and the
logarithm of the absolute exponent. -/
theorem principal_axis_depth {p n : ℕ} [Fact p.Prime] {a : ℚ} {A : ℝ}
    (hp : Odd p) (hn : 0 < n) (ha : IsPadicPositivePrincipalUnit p a)
    (hne : a ^ n ≠ 1) (hA : padicRationalHeight a ≤ A * Real.log p) :
    (padicValRat p (a ^ n - 1) : ℝ) < A + Real.log n / Real.log p := by
  have hp₁ : 1 < p := (Fact.out : p.Prime).one_lt
  have hpR : 0 < (p : ℝ) := by exact_mod_cast (zero_lt_one.trans hp₁)
  have hP : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp₁)
  have ha₁ : a ≠ 1 := fun h => hne (by simp [h])
  have hval := AbcTwoNinths.PolyCap.depthLtHeight ha.1 ha.2.2.1 ha₁
  have hA' := (lt_div_iff₀ hP).2 (hval.trans_le hA)
  rw [mul_div_cancel_right₀ _ hP.ne'] at hA'
  have hpower : p ^ padicValNat p n ≤ n :=
    Nat.le_of_dvd hn (pow_padicValNat_dvd (p := p) (n := n))
  have hlog := Real.log_le_log (pow_pos hpR (padicValNat p n))
    (by exact_mod_cast hpower : (p : ℝ) ^ padicValNat p n ≤ n)
  rw [Real.log_pow] at hlog
  have hvaln := (le_div_iff₀ hP).2 hlog
  have hprincipalOne : PadicRationalPrincipalUnit p (1 : ℚ) := ⟨one_ne_zero, by simp, Or.inl rfl⟩
  have hne' : a ^ n ≠ (1 : ℚ) ^ n := by simpa only [one_pow] using hne
  have hLTE := ltePair hp hn ha.2 hprincipalOne hne'
  rw [one_pow] at hLTE
  rw [hLTE, Int.cast_add, Int.cast_natCast]
  exact add_lt_add_of_lt_of_le hA' hvaln

set_option maxHeartbeats 90000 in
/-- The grid multiplier also bounds the axis where the other exponent is zero. -/
theorem principal_axis_grid_bound {p n : ℕ} [Fact p.Prime] {a : ℚ} {A B T : ℝ}
    (hp : Odd p) (hP : 1 ≤ Real.log (p : ℝ)) (hn : 0 < n)
    (ha : IsPadicPositivePrincipalUnit p a) (hne : a ^ n ≠ 1)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hT : 4 ≤ T)
    (hheight : padicRationalHeight a ≤ A * Real.log p)
    (hscale : Real.log ((n : ℝ) / B) / Real.log p ≤ T) :
    (padicValRat p (a ^ n - 1) : ℝ) < (79 / 2) * (A * B) * T ^ 2 := by
  have hP₀ := zero_lt_one.trans_le hP
  have hB₀ := zero_lt_one.trans_le hB
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlogB : Real.log B / Real.log p ≤ B := by
    apply (div_le_iff₀ hP₀).2
    linarith only [Real.log_le_sub_one_of_pos hB₀, le_mul_of_one_le_right hB₀.le hP]
  have hlogn : Real.log (n : ℝ) / Real.log p ≤ T + B := by
    rw [Real.log_div hn₀.ne' hB₀.ne', sub_div] at hscale
    linarith only [hscale, hlogB]
  have hAB₀ : 1 ≤ A * B := one_le_mul_of_one_le_of_one_le hA hB
  have hAB : A + (T + B) ≤ (2 + T) * (A * B) := by
    have ht₀ : 0 ≤ T := by linarith
    have hTa := le_mul_of_one_le_right ht₀ hAB₀
    have ha := le_mul_of_one_le_right (zero_le_one.trans hA) hB
    have hb := le_mul_of_one_le_left hB₀.le hA
    linarith only [hTa, ha, hb]
  have hscalar : 2 + T ≤ (79 / 2) * T ^ 2 := by
    nlinarith only [hT, sq_nonneg (T - 4)]
  calc
    _ < A + Real.log n / Real.log p := principal_axis_depth hp hn ha hne hheight
    _ ≤ A + (T + B) := add_le_add_right hlogn A
    _ ≤ (2 + T) * (A * B) := hAB
    _ ≤ (79 / 2) * T ^ 2 * (A * B) := mul_le_mul_of_nonneg_right hscalar (by positivity)
    _ = _ := by ring

end LiftedCongruence

#print axioms LiftedCongruence.principal_axis_depth
#print axioms LiftedCongruence.principal_axis_grid_bound
