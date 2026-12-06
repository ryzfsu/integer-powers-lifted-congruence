/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 100000 in
theorem determinant_bound (a b y z : ℕ) :
    (((a : ℤ) * z) - (b : ℤ) * y).natAbs ≤ max a b * max y z := by
  have h₁ : a * z ≤ max a b * max y z :=
    Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
  have h₂ : b * y ≤ max a b * max y z :=
    Nat.mul_le_mul (le_max_right _ _) (le_max_left _ _)
  have h₁' : (a : ℤ) * z ≤ ((max a b * max y z : ℕ) : ℤ) := by exact_mod_cast h₁
  have h₂' : (b : ℤ) * y ≤ ((max a b * max y z : ℕ) : ℤ) := by exact_mod_cast h₂
  have ha : 0 ≤ (a : ℤ) * z := by positivity
  have hb : 0 ≤ (b : ℤ) * y := by positivity
  omega

set_option maxHeartbeats 150000 in
/-- The strict lifted order bound forces the determinant to vanish. -/
theorem collinear_of_lifted_order {a b y z h g order : ℕ} {C : ℝ}
    (hh : 0 < h) (hg : 0 < g)
    (hM : (max y z : ℝ) ≤ C * (g : ℝ))
    (hgate : C * (h : ℝ) * (max a b : ℝ) < (order : ℝ))
    (hindex : g * order ∣ h * (((a : ℤ) * z) - (b : ℤ) * y).natAbs) :
    a * z = b * y := by
  let d := (((a : ℤ) * z) - (b : ℤ) * y).natAbs
  have hd : d = 0 := by
    by_contra hne
    have hdiv := Nat.le_of_dvd (Nat.mul_pos hh (Nat.pos_of_ne_zero hne)) hindex
    have hlow : (g : ℝ) * order ≤ (h : ℝ) * d := by exact_mod_cast hdiv
    have ha : (d : ℝ) ≤ (max a b : ℝ) * (max y z : ℝ) := by
      have hdle : d ≤ max a b * max y z := determinant_bound a b y z
      exact_mod_cast hdle
    have hu := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ h)
    have hm := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ (h : ℝ) * (max a b : ℝ))
    have hgR : (0 : ℝ) < g := by exact_mod_cast hg
    have hf := mul_lt_mul_of_pos_right hgate hgR
    nlinarith only [hlow, hu, hm, hf]
  have hzero : (a : ℤ) * z - (b : ℤ) * y = 0 := Int.natAbs_eq_zero.mp hd
  exact_mod_cast sub_eq_zero.mp hzero

set_option maxHeartbeats 100000 in
/-- A positive vector proportional to a primitive positive direction is a positive
integer multiple of that direction. -/
theorem ray_of_collinear {a b y z : ℕ} (ha : 0 < a) (hy : 0 < y)
    (hab : a.Coprime b) (h : a * z = b * y) :
    ∃ n : ℕ, 0 < n ∧ y = n * a ∧ z = n * b := by
  have hd' : a ∣ b * y := by rw [← h]; exact dvd_mul_right a z
  have hd : a ∣ y := hab.dvd_of_dvd_mul_left hd'
  obtain ⟨n, rfl⟩ := hd
  have hn : 0 < n := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hy
  have hz : a * z = a * (n * b) := h.trans (by ring)
  exact ⟨n, hn, Nat.mul_comm _ _, Nat.eq_of_mul_eq_mul_left ha hz⟩

end LiftedCongruence

#print axioms LiftedCongruence.determinant_bound
#print axioms LiftedCongruence.collinear_of_lifted_order
#print axioms LiftedCongruence.ray_of_collinear
