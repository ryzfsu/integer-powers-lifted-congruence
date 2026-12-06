/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import LiftedCongruence.CloseGridCeiling
public import LiftedCongruence.PrincipalGridContact
public import LiftedCongruence.WeightedCramer
public import LiftedCongruence.WeightedMonomialHeight
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

open AbcTwoNinths.Basic

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 180000 in
/-- A weighted basis and its two positive principal monomials supply the
close exponent ceiling once the physical contact is expressed in that basis. -/
theorem weighted_close_of_contact {p A B ν x y z e₀ g I : ℕ} [Fact p.Prime]
    {κ : ℝ} {v w : ℤ × ℤ} {c d : ℤ}
    (hp : 5 ≤ p) (hA : 2 ≤ A) (hB : 2 ≤ B) (hν : 0 < ν)
    (hx : 0 < x) (hy : 0 < y) (hg : 0 < g) (hI : g ≤ I) (he : e₀ ≤ 2)
    (hκ : 1 ≤ κ) (hdet : (latticeDet v w).natAbs = I)
    (hcoord : (e₀ : ℤ) • ((y : ℤ), -(z : ℤ)) = c • v + d • w) :
    let P := Real.log (p : ℝ)
    let Q := Real.log (A : ℝ)
    let R := Real.log (B : ℝ)
    let s := min Q R / P
    let b := max Q R / P
    let M := max (y : ℝ) z
    let H₁ := (ν : ℝ) * max 1 (Q / P)
    let H₂ := (ν : ℝ) * max 1 (R / P)
    let A' := Real.sqrt 2 * Real.sqrt (weightedNormSq H₁ H₂ v)
    let B' := Real.sqrt 2 * Real.sqrt (weightedNormSq H₁ H₂ w)
    let u := ((A : ℚ) ^ ν) ^ v.1 * ((B : ℚ) ^ ν) ^ v.2
    let t := ((A : ℚ) ^ ν) ^ w.1 * ((B : ℚ) ^ ν) ^ w.2
    1 / κ ≤ s → b ≤ κ →
    (Real.log (24000 * Real.exp 2 * ν * κ ^ 3) ≤
      4 * P * Real.sqrt (κ ^ 3 * s / (max 1 s * max 1 b)) ∨
      Real.log (24000 * Real.exp 2 * ν * κ ^ 3) ≤ 4 * P * Real.sqrt κ) →
    s * M ≤ 2 * (x : ℝ) →
    1 ≤ A' → 1 ≤ B' → 2 ≤ A' * B' →
    A' * B' ≤ 8 * (g : ℝ) * H₁ * H₂ / Real.sqrt 3 →
    IsPadicPositivePrincipalUnit p u → IsPadicPositivePrincipalUnit p t →
    PadicRationalMulIndependent u t →
    padicValRat p (u ^ c * t ^ d - 1) = (x : ℤ) →
    M < 6000 * (ν : ℝ) ^ 2 * κ ^ 3 * (g : ℝ) := by
  intro P Q R s b M H₁ H₂ A' B' u t hsLo hb hstart hclose hA' hB' hS hprod hu ht hind hcontact
  have hP : 1 ≤ P := (Real.le_log_iff_exp_le (by positivity)).2
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast (show 3 ≤ p by omega)))
  have hP₀ := zero_lt_one.trans_le hP
  have hQ : 0 < Q := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have hR : 0 < R := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hs : 0 < s := div_pos (lt_min hQ hR) hP₀
  have hM : 0 < M := (Nat.cast_pos.mpr hy).trans_le (le_max_left _ _)
  have hν₀ : 0 < (ν : ℝ) := Nat.cast_pos.mpr hν
  have hg₀ : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  have h₁ : (ν : ℝ) ≤ H₁ := le_mul_of_one_le_right hν₀.le (le_max_left _ _)
  have h₂ : (ν : ℝ) ≤ H₂ := le_mul_of_one_le_right hν₀.le (le_max_left _ _)
  have hq : (ν : ℝ) * Real.log A ≤ H₁ * P := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hP₀).1 (le_max_right _ _)) hν₀.le
  have hr : (ν : ℝ) * Real.log B ≤ H₂ * P := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hP₀).1 (le_max_right _ _)) hν₀.le
  have hU := weighted_monomial_height (by omega : 0 < A) (by omega : 0 < B) hP₀
    (hν₀.le.trans h₁) (hν₀.le.trans h₂) hq hr v
  have hV := weighted_monomial_height (by omega : 0 < A) (by omega : 0 < B) hP₀
    (hν₀.le.trans h₁) (hν₀.le.trans h₂) hq hr w
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra! hz
    simp only [hz.1, hz.2, zpow_zero, mul_one, sub_self, padicValRat.zero] at hcontact
    omega
  have hGrid := principal_grid_contact hp hu ht hind hcd hA' hB' hS hU hV
  rw [hcontact, Int.cast_natCast] at hGrid
  let E := (c.natAbs : ℝ) / B' + (d.natAbs : ℝ) / A'
  have hE : 0 < E := by
    have ha := zero_lt_one.trans_le hA'
    have hb := zero_lt_one.trans_le hB'
    rcases hcd with hc | hd
    · exact add_pos_of_pos_of_nonneg (div_pos (by exact_mod_cast Int.natAbs_pos.mpr hc) hb) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (div_pos (by exact_mod_cast Int.natAbs_pos.mpr hd) ha)
  have hCoeff : E ≤ 4 * M / ((g : ℝ) * ν) := by
    have h := weightedCramer_coefficients hg hν hI he h₁ h₂ hdet hcoord
    dsimp only at h
    simpa only [E, M, A', B', Nat.cast_max, ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast] using h
  have hT : unboundedD p c.natAbs d.natAbs A' B' ≤
      max 4 (Real.log (4 * Real.exp 2 * M / ((g : ℝ) * ν)) / P) := by
    apply max_le_max_left
    apply div_le_div_of_nonneg_right _ hP₀.le
    have h := Real.log_le_log (mul_pos (Real.exp_pos 2) hE)
      (mul_le_mul_of_nonneg_left hCoeff (Real.exp_nonneg 2))
    rw [Real.log_mul (Real.exp_pos 2).ne' hE.ne', Real.log_exp] at h
    convert h using 2
    ring
  have hBalance : H₁ * H₂ = (ν : ℝ) ^ 2 * max 1 s * max 1 b := by
    dsimp only [H₁, H₂, s, b]
    rcases le_total Q R with hlo | hlo
    · rw [min_eq_left hlo, max_eq_right hlo]
      ring
    · rw [min_eq_right hlo, max_eq_left hlo]
      ring
  have hUpper : A' * B' ≤ 8 / Real.sqrt 3 * (g : ℝ) * (ν : ℝ) ^ 2 * max 1 s * max 1 b := by
    convert hprod using 1
    calc
      _ = 8 * (g : ℝ) * ((ν : ℝ) ^ 2 * max 1 s * max 1 b) / Real.sqrt 3 := by ring
      _ = _ := by rw [← hBalance]; ring
  exact weighted_close_grid_ceiling hP hκ hν₀ hg₀ hs hsLo hb hstart hclose
    (zero_le_four.trans (le_max_left _ _)) hT hUpper hGrid

end LiftedCongruence

#print axioms LiftedCongruence.weighted_close_of_contact
