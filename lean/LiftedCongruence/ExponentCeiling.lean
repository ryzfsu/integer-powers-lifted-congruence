/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 120000 in
private theorem preliminary_log_parameter {p κ g M : ℝ} {ν : ℕ}
    (hP : 1 < Real.log p) (hp : 0 < p) (hκ : 1 ≤ κ) (hν : 0 < ν)
    (hg : g ≤ p) (hM : 0 < M)
    (bound : M ≤ 60 * (ν : ℝ) ^ 2 * κ ^ 3 * g *
      (max 10 (Real.log (2 * Real.exp 1 * M) / Real.log p)) ^ 2) :
    max 10 (Real.log (2 * Real.exp 1 * M) / Real.log p) ≤
      if 12000 * Real.exp 1 * (ν : ℝ) ^ 2 * κ ^ 3 < p ^ 9 then 10
      else max 10 (2 + 2 * Real.log (120 * Real.exp 1 * (ν : ℝ) ^ 2 * κ ^ 3)) := by
  let P := Real.log p
  let z := Real.log (2 * Real.exp 1 * M) / P
  let c := 120 * Real.exp 1 * (ν : ℝ) ^ 2 * κ ^ 3
  change max 10 z ≤ _
  have hκpos : 0 < κ := zero_lt_one.trans_le hκ
  have hνpos : (0 : ℝ) < ν := Nat.cast_pos.mpr hν
  have hc : 0 < c := by dsimp only [c]; positivity
  change 1 < P at hP
  have hPpos : 0 < P := zero_lt_one.trans hP
  have h10 : 10 ≤
      (if 12000 * Real.exp 1 * (ν : ℝ) ^ 2 * κ ^ 3 < p ^ 9 then 10
       else max 10 (2 + 2 * Real.log c)) := by
    split <;> first | exact le_rfl | exact le_max_left _ _
  by_cases hz : z ≤ 10
  · rw [max_eq_left hz]
    exact h10
  have hz10 : 10 < z := lt_of_not_ge hz
  have hzpos : 0 < z := (by norm_num : (0 : ℝ) < 10).trans hz10
  change M ≤ 60 * (ν : ℝ) ^ 2 * κ ^ 3 * g * (max 10 z) ^ 2 at bound
  rw [max_eq_right hz10.le] at bound ⊢
  have harg : 2 * Real.exp 1 * M ≤ c * p * z ^ 2 := calc
    _ ≤ 2 * Real.exp 1 * (60 * (ν : ℝ) ^ 2 * κ ^ 3 * g * z ^ 2) :=
      mul_le_mul_of_nonneg_left bound (by positivity)
    _ = c * g * z ^ 2 := by dsimp only [c]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hc.le) (sq_nonneg _)
  have hlog := Real.log_le_log (show 0 < 2 * Real.exp 1 * M by positivity) harg
  rw [Real.log_mul (mul_ne_zero hc.ne' hp.ne') (pow_ne_zero _ hzpos.ne'),
    Real.log_mul hc.ne' hp.ne', Real.log_pow] at hlog
  have hzP : z * P = Real.log (2 * Real.exp 1 * M) :=
    div_mul_cancel₀ _ hPpos.ne'
  have hbasic : P * (z - 1) ≤ Real.log c + 2 * Real.log z := by
    rw [mul_sub, mul_one, mul_comm P z, hzP]
    change _ ≤ Real.log c + P + 2 * Real.log z at hlog
    linarith only [hlog]
  split
  · rename_i guard
    have hguard : c * 100 < p ^ 9 := by
      calc
        c * 100 = 12000 * Real.exp 1 * (ν : ℝ) ^ 2 * κ ^ 3 := by
          dsimp only [c]
          ring
        _ < _ := guard
    have hlogGuard := Real.log_lt_log (mul_pos hc (by norm_num : (0 : ℝ) < 100)) hguard
    have hlog100 : Real.log 100 = 2 * Real.log 10 := by
      rw [show (100 : ℝ) = 10 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [Real.log_mul hc.ne' (by norm_num), hlog100, Real.log_pow] at hlogGuard
    change Real.log c + 2 * Real.log 10 < 9 * P at hlogGuard
    have hratio := Real.log_le_sub_one_of_pos
      (div_pos hzpos (by norm_num : (0 : ℝ) < 10))
    rw [Real.log_div hzpos.ne' (by norm_num)] at hratio
    have hgrowth : z - 10 ≤ P * (z - 10) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hP.le (sub_nonneg.mpr hz10.le)
    have hshift : P * (z - 10) ≤ Real.log c + 2 * Real.log z - 9 * P := calc
      _ = P * (z - 1) - 9 * P := by ring
      _ ≤ _ := sub_le_sub_right hbasic _
    linarith only [hlogGuard, hratio, hgrowth, hshift]
  · have hlog10 : Real.log 10 ≤ 5 / 2 := by
      rw [Real.log_ten_eq]
      linarith only [Real.log_two_lt_d9, Real.log_five_lt_d9]
    have hratio := Real.log_le_sub_one_of_pos
      (div_pos hzpos (by norm_num : (0 : ℝ) < 10))
    rw [Real.log_div hzpos.ne' (by norm_num)] at hratio
    have hlogHalf : 2 * Real.log z ≤ z / 2 := by
      linarith only [hratio, hlog10, hz10]
    have hgrowth : z - 1 ≤ P * (z - 1) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hP.le (show 0 ≤ z - 1 by linarith only [hz10])
    apply le_trans _ (le_max_right 10 _)
    change z ≤ 2 + 2 * Real.log c
    linarith only [hbasic, hlogHalf, hgrowth]

set_option maxHeartbeats 100000 in
private theorem difference_ceiling {P Q R κ budget D x y z : ℝ}
    (hP : 0 < P) (hκ : 1 ≤ κ) (hbudget : 1 ≤ budget) (hD : 0 < D)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hM : 1 ≤ max y z)
    (hQlo : P / κ ≤ Q) (hQhi : Q ≤ κ * P)
    (hRlo : P / κ ≤ R) (hRhi : R ≤ κ * P)
    (hwide : 2 * κ * x < max y z)
    (hheight : max (y * Q) (z * R) ≤ (x + budget) * P +
      D * Q * R * (1 + Real.log (max y z))) :
    let K := κ * budget + D * κ ^ 3 * P
    max y z < 4 * K * (1 + Real.log (2 * K)) := by
  dsimp only
  let M := max y z
  let K := κ * budget + D * κ ^ 3 * P
  change M < 4 * K * (1 + Real.log (2 * K))
  have hκpos : 0 < κ := zero_lt_one.trans_le hκ
  have hbudgetpos : 0 < budget := zero_lt_one.trans_le hbudget
  have hK : 0 < K := by dsimp only [K]; positivity
  have hPκ : 0 < P / κ := div_pos hP hκpos
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hfactor : 0 ≤ 1 + Real.log M := by linarith only [hlogM]
  have hweighted : M * (P / κ) ≤ max (y * Q) (z * R) := by
    rcases le_total y z with hyz | hzy
    · rw [show M = z from max_eq_right hyz]
      exact (mul_le_mul_of_nonneg_left hRlo hz).trans (le_max_right _ _)
    · rw [show M = y from max_eq_left hzy]
      exact (mul_le_mul_of_nonneg_left hQlo hy).trans (le_max_left _ _)
  have hQR : Q * R ≤ (κ * P) ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hQhi hRhi (hPκ.le.trans hRlo) (mul_nonneg hκpos.le hP.le)
  have hupper : max (y * Q) (z * R) ≤ (x + budget) * P + D * (κ * P) ^ 2 * (1 + Real.log M) := by
    refine hheight.trans (add_le_add_right ?_ _)
    rw [mul_assoc D Q R]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQR hD.le) hfactor
  have hnorm : M ≤ κ * x + κ * budget + D * κ ^ 3 * P * (1 + Real.log M) := calc
    _ ≤ ((x + budget) * P + D * (κ * P) ^ 2 * (1 + Real.log M)) / (P / κ) :=
      (le_div_iff₀ hPκ).2 (hweighted.trans hupper)
    _ = _ := by
      field_simp [hP.ne', hκpos.ne']
  have hbase : κ * budget ≤ κ * budget * (1 + Real.log M) := by
    calc
      _ = κ * budget * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by linarith only [hlogM]) (mul_nonneg hκpos.le hbudgetpos.le)
  have hbound : M ≤ κ * x + K * (1 + Real.log M) := calc
    _ ≤ κ * x + κ * budget * (1 + Real.log M) + D * κ ^ 3 * P * (1 + Real.log M) :=
      hnorm.trans (add_le_add_left (add_le_add_right hbase _) _)
    _ = _ := by dsimp only [K]; ring
  change 2 * κ * x < M at hwide
  have htwice : M < 2 * (K * (1 + Real.log M)) := by
    have hx : 2 * κ * x = 2 * (κ * x) := mul_assoc _ _ _
    rw [hx] at hwide
    linarith only [hbound, hwide]
  let w := M / (2 * K)
  have h2K : 0 < 2 * K := by positivity
  have hw : 0 < w := div_pos hMpos h2K
  have hwEq : 2 * K * w = M := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ h2K.ne'
  have hlogEq : Real.log M = Real.log (2 * K) + Real.log w := by
    rw [← Real.log_mul h2K.ne' hw.ne', hwEq]
  have hwBound : w < 1 + Real.log (2 * K) + Real.log w := by
    apply (div_lt_iff₀ h2K).2
    rw [add_assoc, ← hlogEq]
    calc
      M < 2 * (K * (1 + Real.log M)) := htwice
      _ = _ := by ring
  have hwLog : 2 * Real.log w ≤ w := by
    simpa only [Real.exp_log hw] using (Real.two_mul_le_exp (x := Real.log w))
  have hwFinal : w < 2 * (1 + Real.log (2 * K)) := by
    linarith only [hwBound, hwLog]
  calc
    M = 2 * K * w := hwEq.symm
    _ < 2 * K * (2 * (1 + Real.log (2 * K))) := mul_lt_mul_of_pos_left hwFinal h2K
    _ = _ := by ring

set_option maxHeartbeats 120000 in
/-- The scalar ceiling from the normalized BL96 and real-logarithm estimates.
The sum input is the elementary bound from comparing the sum to either power.
The difference input is the real estimate after inserting the cofactor budget. -/
theorem exponent_ceiling {p κ budget g x y z Q R : ℝ} {ν : ℕ} {σ : ℤ}
    (hp : 5 ≤ p) (hκ : 1 ≤ κ) (hbudget : 1 ≤ budget) (hν : 0 < ν)
    (hg₀ : 0 ≤ g) (hgp : g ≤ p) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hM : 1 ≤ max y z)
    (hQlo : Real.log p / κ ≤ Q) (hQhi : Q ≤ κ * Real.log p)
    (hRlo : Real.log p / κ ≤ R) (hRhi : R ≤ κ * Real.log p)
    (hσ : σ = -1 ∨ σ = 1)
    (bl96 : x ≤ 30 * (ν : ℝ) ^ 2 * κ ^ 2 * g *
      (max 10 (Real.log (2 * Real.exp 1 * max y z) / Real.log p)) ^ 2)
    (sum_bound : σ = -1 → max y z ≤ κ * (x + budget))
    (real_log_bound : σ = 1 → max (y * Q) (z * R) ≤ (x + budget) * Real.log p +
      ((14 : ℝ) / 10 * 30 ^ (5 : ℕ) * (2 : ℝ) ^ (9 / 2 : ℝ)) *
        Q * R * (1 + Real.log (max y z))) :
    let Z : ℝ :=
      if 12000 * Real.exp 1 * (ν : ℝ) ^ 2 * κ ^ 3 < p ^ 9 then 10
      else max 10 (2 + 2 * Real.log (120 * Real.exp 1 * (ν : ℝ) ^ 2 * κ ^ 3))
    let C := 60 * (ν : ℝ) ^ 2 * κ ^ 3 * Z ^ 2
    let D := (14 : ℝ) / 10 * 30 ^ (5 : ℕ) * (2 : ℝ) ^ (9 / 2 : ℝ)
    let K := κ * budget + D * κ ^ 3 * Real.log p
    let M₀ := if σ = -1 then max (C * g) (2 * κ * budget)
      else max (C * g) (4 * K * (1 + Real.log (2 * K)))
    max y z ≤ M₀ := by
  intro Z C D K M₀
  let M := max y z
  let z₁ := max 10 (Real.log (2 * Real.exp 1 * M) / Real.log p)
  have hκpos : 0 < κ := zero_lt_one.trans_le hκ
  have hνpos : (0 : ℝ) < ν := Nat.cast_pos.mpr hν
  have hP : 1 < Real.log p := by
    have hpExp : Real.exp 1 < p :=
      Real.exp_one_lt_three.trans_le ((by norm_num : (3 : ℝ) ≤ 5).trans hp)
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hpExp
  have hp₀ : 0 < p := (by norm_num : (0 : ℝ) < 5).trans_le hp
  change M ≤ M₀
  by_cases hclose : M ≤ 2 * κ * x
  · have hpreliminary : M ≤ 60 * (ν : ℝ) ^ 2 * κ ^ 3 * g * z₁ ^ 2 := calc
      _ ≤ 2 * κ * x := hclose
      _ ≤ 2 * κ * (30 * (ν : ℝ) ^ 2 * κ ^ 2 * g * z₁ ^ 2) :=
        mul_le_mul_of_nonneg_left bl96 (by positivity)
      _ = _ := by ring
    have hZ : z₁ ≤ Z :=
      preliminary_log_parameter hP hp₀ hκ hν hgp (zero_lt_one.trans_le hM) hpreliminary
    have hz₁ : 0 ≤ z₁ := (by norm_num : (0 : ℝ) ≤ 10).trans (le_max_left _ _)
    have hCg : M ≤ C * g := calc
      _ ≤ 60 * (ν : ℝ) ^ 2 * κ ^ 3 * g * z₁ ^ 2 := hpreliminary
      _ ≤ 60 * (ν : ℝ) ^ 2 * κ ^ 3 * g * Z ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₁ hZ _) (by positivity)
      _ = _ := by dsimp only [C]; ring
    exact hCg.trans (show C * g ≤ M₀ by dsimp only [M₀]; split <;> exact le_max_left _ _)
  · have hwide : 2 * κ * x < M := lt_of_not_ge hclose
    rcases hσ with hsum | hdiff
    · have hs : M ≤ κ * (x + budget) := sum_bound hsum
      have hcap : M < 2 * κ * budget := by
        rw [mul_add] at hs
        calc
          M < 2 * (κ * budget) := by
            rw [mul_assoc] at hwide
            linarith only [hwide, hs]
          _ = _ := (mul_assoc _ _ _).symm
      exact hcap.le.trans (show 2 * κ * budget ≤ M₀ by
        dsimp only [M₀]
        rw [ite_eq_left hsum]
        exact le_max_right _ _)
    · have hD : 0 < D := by dsimp only [D]; positivity
      have hcap : M < 4 * K * (1 + Real.log (2 * K)) :=
        difference_ceiling (zero_lt_one.trans hP) hκ hbudget hD hy hz hM
          hQlo hQhi hRlo hRhi hwide (real_log_bound hdiff)
      have hnotSum : σ ≠ -1 := by rw [hdiff]; decide
      exact hcap.le.trans (show 4 * K * (1 + Real.log (2 * K)) ≤ M₀ by
        dsimp only [M₀]
        rw [ite_eq_right hnotSum]
        exact le_max_right _ _)

end LiftedCongruence

#print axioms LiftedCongruence.exponent_ceiling
