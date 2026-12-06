/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 100000 in
private theorem prime_pow_le_abs {p j : ℕ} {N : ℤ}
    (hN : N ≠ 0) (hd : (p : ℤ) ^ j ∣ N) : p ^ j ≤ N.natAbs := by
  have hn := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hn
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN)) hn

set_option maxHeartbeats 180000 in
/-- Even in the squared presentation, the whole p-power divides one linear factor. -/
theorem lifted_residual_power_le {p j X Y ν : ℕ} [Fact p.Prime] {e f : ℤ}
    (hp : 2 < p) (hXY : X ≠ Y) (hX : 0 < X) (hY : 0 < Y)
    (hunit : ¬ p ∣ X) (he : e = -1 ∨ e = 1) (hf : f = -1 ∨ f = 1)
    (hν : ν = 1 ∨ ν = 2)
    (hd : (p : ℤ) ^ j ∣ (e * (X : ℤ)) ^ ν - (f * (Y : ℤ)) ^ ν) :
    p ^ j ≤ X + Y := by
  rcases hν with rfl | rfl
  · simp only [pow_one] at hd
    have hn : e * (X : ℤ) - f * (Y : ℤ) ≠ 0 := by
      intro hz
      have habs := congrArg Int.natAbs (sub_eq_zero.mp hz)
      rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
        exact hXY (by simpa only [neg_one_mul, one_mul, Int.natAbs_neg, Int.natAbs_natCast] using habs)
    apply (prime_pow_le_abs hn hd).trans
    have hb := Int.natAbs_sub_le (e * (X : ℤ)) (f * (Y : ℤ))
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
      simpa only [neg_one_mul, one_mul, Int.natAbs_neg, Int.natAbs_natCast] using hb
  · have hfactor : (e * (X : ℤ)) ^ 2 - (f * (Y : ℤ)) ^ 2 =
        ((X : ℤ) - (Y : ℤ)) * ((X : ℤ) + (Y : ℤ)) := by
      have he₂ : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
      have hf₂ : f ^ 2 = 1 := by rcases hf with rfl | rfl <;> norm_num
      linear_combination (X : ℤ) ^ 2 * he₂ - (Y : ℤ) ^ 2 * hf₂
    rw [hfactor] at hd
    have hpZ := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
    by_cases hminus : (p : ℤ) ∣ (X : ℤ) - (Y : ℤ)
    · have hplus : ¬ (p : ℤ) ∣ (X : ℤ) + (Y : ℤ) := by
        intro h
        have htwo : (p : ℤ) ∣ 2 * X := by
          convert dvd_add hminus h using 1
          ring
        rcases hpZ.dvd_or_dvd htwo with h2 | hX'
        · exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide)
            (Int.natCast_dvd_natCast.mp h2))
        · exact hunit (Int.natCast_dvd_natCast.mp hX')
      have hne : (X : ℤ) - (Y : ℤ) ≠ 0 := by
        intro hz
        exact hXY (by exact_mod_cast sub_eq_zero.mp hz)
      exact (prime_pow_le_abs hne (hpZ.pow_dvd_of_dvd_mul_right j hplus hd)).trans
        (by simpa only [Int.natAbs_natCast] using Int.natAbs_sub_le (X : ℤ) (Y : ℤ))
    · have hne : (X : ℤ) + (Y : ℤ) ≠ 0 := by positivity
      have h := prime_pow_le_abs hne (hpZ.pow_dvd_of_dvd_mul_left j hminus hd)
      simpa only [← Nat.cast_add, Int.natAbs_natCast] using h

set_option maxHeartbeats 120000 in
/-- The depth of the auxiliary lifted residual gives the exact height charge. -/
theorem lifted_residual_log_le {p j A B a b h : ℕ}
    (hp : 0 < p) (hA : 0 < A) (hB : 0 < B)
    (hab : p ^ j ≤ A ^ (a * h) + B ^ (b * h)) :
    (j : ℝ) * Real.log p ≤
      (h : ℝ) * (max a b : ℝ) * max (Real.log A) (Real.log B) + Real.log 2 := by
  let M := max (A ^ (a * h)) (B ^ (b * h))
  have hM : 0 < M := (pow_pos hA _).trans_le (le_max_left _ _)
  have hsum : A ^ (a * h) + B ^ (b * h) ≤ 2 * M := by
    have h1 : A ^ (a * h) ≤ M := le_max_left _ _
    have h2 : B ^ (b * h) ≤ M := le_max_right _ _
    omega
  have hpow : (p : ℝ) ^ j ≤ 2 * (M : ℝ) := by exact_mod_cast hab.trans hsum
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hMR : 0 < (M : ℝ) := by exact_mod_cast hM
  have hlog := Real.log_le_log (pow_pos hpR j) hpow
  rw [Real.log_pow, Real.log_mul (by norm_num) hMR.ne'] at hlog
  have hML : Real.log (M : ℝ) ≤
      (h : ℝ) * (max a b : ℝ) * max (Real.log A) (Real.log B) := by
    change Real.log ((max (A ^ (a * h)) (B ^ (b * h)) : ℕ) : ℝ) ≤ _
    rcases max_choice (A ^ (a * h)) (B ^ (b * h)) with hmax | hmax
    · rw [hmax, Nat.cast_pow, Real.log_pow, Nat.cast_mul]
      have ha : (a : ℝ) ≤ (max a b : ℝ) := by exact_mod_cast le_max_left a b
      have hterm := mul_le_mul (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (h : ℝ)))
        (le_max_left (Real.log A) (Real.log B))
        (Real.log_nonneg (by exact_mod_cast hA)) (by positivity)
      simpa only [mul_comm (a : ℝ), mul_comm (max a b : ℝ)] using hterm
    · rw [hmax, Nat.cast_pow, Real.log_pow, Nat.cast_mul]
      have hb : (b : ℝ) ≤ (max a b : ℝ) := by exact_mod_cast le_max_right a b
      have hterm := mul_le_mul (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (h : ℝ)))
        (le_max_right (Real.log A) (Real.log B))
        (Real.log_nonneg (by exact_mod_cast hB)) (by positivity)
      simpa only [mul_comm (b : ℝ), mul_comm (max a b : ℝ)] using hterm
  linarith only [hlog, hML]

end LiftedCongruence

#print axioms LiftedCongruence.lifted_residual_power_le
#print axioms LiftedCongruence.lifted_residual_log_le
