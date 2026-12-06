/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import LiftedCongruence.LaurentWide
public import AbcTwoNinths.Paper.S3_ExteriorE1.CoprimeTwoLogarithmEstimate
public import AbcTwoNinths.Paper.S3_ExteriorE1.VariableRadiusLogarithmEstimate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

private theorem rational_independent {A B : ℕ} (hA : 2 ≤ A) (hB : 2 ≤ B)
    (hind : ∀ i j : ℕ, A ^ i = B ^ j → i = 0 ∧ j = 0) :
    ∀ i j : ℤ, (A : ℚ) ^ i * (B : ℚ) ^ j = 1 → i = 0 ∧ j = 0 := by
  have hA' : 1 < (A : ℚ) := by exact_mod_cast (show 1 < A by omega)
  have hB' : 1 < (B : ℚ) := by exact_mod_cast (show 1 < B by omega)
  have same {i j : ℕ} (h : (A : ℚ)^i * (B : ℚ)^j = 1) : i = 0 ∧ j = 0 := by
    have h1 := one_le_pow₀ hA'.le (n := i)
    have h2 := one_le_pow₀ hB'.le (n := j)
    constructor
    · by_contra hi
      have := one_lt_pow₀ hA' hi
      nlinarith [mul_nonneg (zero_le_one.trans h1) (sub_nonneg.mpr h2)]
    · by_contra hj
      have := one_lt_pow₀ hB' hj
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (zero_le_one.trans h2)]
  intro i j hij
  rcases i with i | i <;> rcases j with j | j
  · simpa using same (by simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hij)
  · simp only [Int.ofNat_eq_natCast, zpow_natCast, zpow_negSucc] at hij
    have hn : (B : ℚ)^(j+1) ≠ 0 := pow_ne_zero _ (by positivity)
    have hp := (mul_inv_eq_one₀ hn).mp hij
    obtain ⟨_,h⟩ := hind i (j+1) (by exact_mod_cast hp)
    omega
  · simp only [Int.ofNat_eq_natCast, zpow_natCast, zpow_negSucc, mul_comm] at hij
    have hn : (A : ℚ)^(i+1) ≠ 0 := pow_ne_zero _ (by positivity)
    have hp := (mul_inv_eq_one₀ hn).mp hij
    obtain ⟨h,_⟩ := hind (i+1) j (by exact_mod_cast hp.symm)
    omega
  · simp only [zpow_negSucc, ← mul_inv, inv_eq_one] at hij
    obtain ⟨h,_⟩ := same hij
    omega

private theorem exp_gap_identity (u v : ℝ) :
    Real.exp (max u v) * (1 - Real.exp (-|u-v|)) = |Real.exp u - Real.exp v| := by
  have ordered {a b : ℝ} (hab : b ≤ a) :
      Real.exp a * (1 - Real.exp (-(a-b))) = Real.exp a - Real.exp b := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  rcases le_total v u with h | h
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
    exact ordered h
  · rw [max_eq_right h, abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr h),
      abs_sub_comm (Real.exp u) (Real.exp v),
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
    exact ordered h

private theorem int_height_floor {A : ℕ} (ha : 2 ≤ A) :
    max (Real.log (((max (A : ℚ).num.natAbs (A : ℚ).den : ℕ) : ℝ)))
      (max (Real.exp 1 * |Real.log ((A : ℚ) : ℝ)|) 1) ≤ 3 * Real.log A := by
  have ha₁ : 1 ≤ A := by omega
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ A by exact_mod_cast ha)
  have hhalf : (1/2:ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  simp only [Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast, max_eq_left ha₁,
    Rat.cast_natCast, abs_of_nonneg (show 0 ≤ Real.log (A : ℝ) by linarith)]
  exact max_le (by linarith) (max_le
    (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by linarith)) (by linarith))

/-- Frozen integer labels on the wide difference branch. The normalization
uses the physical equation and the released real Laurent estimate. -/
theorem laurent_wide_difference {A B p x y z t : ℕ} {κ budget : ℝ}
    (hA : 2 ≤ A) (hB : 2 ≤ B) (hp : 5 ≤ p)
    (hind : ∀ i j : ℕ, A ^ i = B ^ j → i = 0 ∧ j = 0)
    (hy : 0 < y) (hz : 0 < z) (hκ : 1 ≤ κ) (hb : 1 ≤ budget)
    (hAlo : Real.log p / κ ≤ Real.log A) (hBlo : Real.log p / κ ≤ Real.log B)
    (hAhi : Real.log A ≤ κ * Real.log p) (hBhi : Real.log B ≤ κ * Real.log p)
    (hres : ((A : ℤ)^y - (B : ℤ)^z).natAbs = t * p^x)
    (htCap : (t : ℝ) ≤ (p : ℝ)^budget)
    (hwide : 2 * (x : ℝ) * Real.log p <
      min (Real.log A) (Real.log B) * max (y : ℝ) z) :
    max (y : ℝ) z ≤ max (4 * κ * budget) (2^26 * κ * Real.log p) := by
  let Q := Real.log A
  let R := Real.log B
  let P := Real.log p
  let L : ℝ := max (y * Q) (z * R)
  let δ : ℝ := |(z : ℝ) * R - y * Q|
  let μ := min Q R
  have Qh : Real.log 2 ≤ Q := Real.log_le_log (by norm_num) (by exact_mod_cast hA)
  have Rh : Real.log 2 ≤ R := Real.log_le_log (by norm_num) (by exact_mod_cast hB)
  have hhalf : (1/2:ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have Qp : 0 < Q := by linarith
  have Rp : 0 < R := by linarith
  have μp : 0 < μ := lt_min Qp Rp
  have Pp : 0 < P := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hlq : (y:ℝ)*Q ≤ L := le_max_left _ _
  have hlr : (z:ℝ)*R ≤ L := le_max_right _ _
  have hcoef : (y : ℝ)/(3*R) + (z : ℝ)/(3*Q) ≤ L/(Q*R) := by
    field_simp
    nlinarith only [hlq, hlr, (show 0 ≤ L by exact le_trans (by positivity) hlq)]
  have hT := Real.log_le_log (by positivity : 0 < (y : ℝ)/(3*R)+(z : ℝ)/(3*Q)) hcoef
  have hder := AbcTwoNinths.ExteriorE1.realVarRadiusLaurent1157
    AbcTwoNinths.ExteriorE1.realVarRadiusLaurentCoprime
    (A : ℚ) (B : ℚ) y z 1 (3*Q) (3*R)
    (by exact_mod_cast (show 1 < A by omega)) (by exact_mod_cast (show 1 < B by omega))
    (rational_independent hA hB hind) hy hz (by norm_num) (int_height_floor hA) (int_height_floor hB)
  dsimp only at hder
  simp only [Rat.cast_natCast, div_one] at hder
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ max 4 (Real.log ((y:ℝ)/(3*R)+z/(3*Q))))
    (max_le_max_left 4 hT) 2
  let cost := 10413 * (Q*R) * (max 4 (Real.log (L/(Q*R)))) ^ 2
  have hcost : 0 ≤ cost := by dsimp [cost]; positivity
  have hform : -Real.log δ ≤ cost := by
    dsimp only [cost, δ]
    exact hder.trans (by
      convert mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 10413 * (Q*R)) using 1
      ring)
  have hAexp : Real.exp ((y : ℝ) * Q) = (A : ℝ)^y := by
    rw [← Real.log_pow, Real.exp_log (by positivity : 0 < (A : ℝ)^y)]
  have hBexp : Real.exp ((z : ℝ) * R) = (B : ℝ)^z := by
    rw [← Real.log_pow, Real.exp_log (by positivity : 0 < (B : ℝ)^z)]
  have hδ : 0 < δ := by
    apply abs_pos.mpr
    intro h
    have he := congrArg Real.exp (sub_eq_zero.mp h)
    rw [hBexp,hAexp] at he
    exact hy.ne' (hind y z (by exact_mod_cast he.symm)).1
  have hreal : |(A : ℝ)^y - (B : ℝ)^z| = (t : ℝ) * p^x := by
    have hcast := congrArg (fun m : ℕ => (m : ℤ)) hres
    rw [Int.natCast_natAbs] at hcast
    exact_mod_cast hcast
  have hcof : Real.exp L * (1-Real.exp (-δ)) ≤ Real.exp ((x+budget)*P) := by
    dsimp only [L,δ]
    rw [abs_sub_comm ((z:ℝ)*R) (y*Q), exp_gap_identity, hAexp,hBexp,hreal, add_mul,
      Real.exp_add, mul_comm (x:ℝ), ← Real.rpow_def_of_pos (by positivity : 0<(p:ℝ)),
      Real.rpow_natCast, mul_comm budget, ← Real.rpow_def_of_pos (by positivity : 0<(p:ℝ))]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right htCap (by positivity : 0 ≤ (p:ℝ)^x)
  have hμ : μ * max (y:ℝ) z ≤ L := by
    rcases le_total (z:ℝ) y with h | h
    · rw [max_eq_left h, mul_comm]
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans hlq
    · rw [max_eq_right h, mul_comm]
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans hlr
  have hwide' : (x:ℝ) * P < L/2 := by change 2 * (x:ℝ) * P < μ * max (y:ℝ) z at hwide; linarith
  have hfloor : Real.log 2 ≤ 2*(Q*R) := by
    nlinarith only [Qh, Rh, hhalf, mul_le_mul_of_nonneg_right (show 1 ≤ 2*Q by linarith) Rp.le]
  have hL := laurent_wide_height (mul_pos Qp Rp) hfloor hwide' (laurent_physical_gap hδ hcost hform hcof)
  have hκp : 0 < κ := by linarith
  have hPμ : P ≤ μ*κ := (div_le_iff₀ hκp).mp (le_min hAlo hBlo)
  have hQRμ : Q*R ≤ μ*(κ*P) := by
    rcases le_total Q R with h | h
    · exact (by simpa only [μ,min_eq_left h] using mul_le_mul_of_nonneg_left hBhi Qp.le)
    · rw [show μ=R from min_eq_right h, mul_comm Q R]
      exact mul_le_mul_of_nonneg_left hAhi Rp.le
  rcases max_choice (4*budget*P) (2^26*(Q*R)) with h | h
  · rw [h] at hL
    apply le_trans _ (le_max_left _ _)
    apply le_of_mul_le_mul_right (a := μ)
    · nlinarith only [hμ, hL, mul_le_mul_of_nonneg_left hPμ (show 0 ≤ 4*budget by linarith)]
    · exact μp
  · rw [h] at hL
    apply le_trans _ (le_max_right _ _)
    apply le_of_mul_le_mul_right (a := μ)
    · nlinarith only [hμ, hL, hQRμ]
    · exact μp

/-- The wide difference estimate gives the constant in the main theorem. -/
theorem laurent_le_frozen_difference_cap {κ budget P M : ℝ} (hκ : 1 ≤ κ)
    (hb : 1 ≤ budget) (hP : 0 ≤ P)
    (hM : M ≤ max (4 * κ * budget) (2^26 * κ * P)) :
    let D := (14/10 : ℝ) * 30^(5:ℕ) * (2:ℝ)^(9/2:ℝ)
    let K := κ * budget + D * κ^3 * P
    M ≤ 4 * K * (1 + Real.log (2 * K)) := by
  intro D K
  have hpow : 1 ≤ (2:ℝ)^(9/2:ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hD : (2:ℝ)^26 ≤ 4 * D := by dsimp [D]; linarith only [hpow]
  have hDp : 0 ≤ D := by linarith
  have hκp : 0 ≤ κ := by linarith
  have hk3 : κ ≤ κ^3 := by nlinarith [mul_nonneg hκp (sq_nonneg (κ-1)), sq_nonneg (κ-1)]
  have hbprod : 1 ≤ κ*budget := one_le_mul_of_one_le_of_one_le hκ hb
  have hK : 1 ≤ K := hbprod.trans (le_add_of_nonneg_right (by positivity))
  have hbig : 2^26 * κ * P ≤ 4 * (D * κ^3 * P) := by
    calc
      _ ≤ 4*D * κ^3 * P := mul_le_mul_of_nonneg_right
        (mul_le_mul hD hk3 hκp (by positivity)) hP
      _ = _ := by ring
  have hresult : M ≤ 4*K := by
    apply hM.trans (max_le _ _)
    · dsimp [K]; nlinarith only [show 0 ≤ D * κ^3 * P by positivity]
    · dsimp [K]; linarith only [hbig, hbprod]
  have hlog : 0 ≤ Real.log (2*K) := Real.log_nonneg (by linarith)
  exact hresult.trans (le_mul_of_one_le_right (by linarith) (by linarith))

end LiftedCongruence

#print axioms LiftedCongruence.laurent_wide_difference
#print axioms LiftedCongruence.laurent_le_frozen_difference_cap
