/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

private theorem order_divides_abs_difference {G : Type*} [Group G] (u : G)
    {m n : ℕ} (h : u ^ m = u ^ n) :
    orderOf u ∣ ((m : ℤ) - n).natAbs := by
  have hz : u ^ (m : ℤ) = u ^ (n : ℤ) := by simpa only [zpow_natCast] using h
  have hd : (orderOf u : ℤ) ∣ (m : ℤ) - n :=
    (orderOf_dvd_sub_iff_zpow_eq_zpow (x := u)).mpr hz
  simpa using Int.natAbs_dvd_natAbs.mpr hd

set_option maxHeartbeats 120000 in
/-- Two relations in any group give a common return exponent for the two bases. -/
theorem determinant_return {G : Type*} [Group G] (u v : G) {a b h y z : ℕ}
    (hdirection : u ^ (a * h) = v ^ (b * h)) (hpoint : u ^ y = v ^ z) :
    let d := h * (((a : ℤ) * z) - (b : ℤ) * y).natAbs
    u ^ d = 1 ∧ v ^ d = 1 := by
  have hu : u ^ ((a * h) * z) = u ^ (y * (b * h)) := by
    calc
      _ = (u ^ (a * h)) ^ z := pow_mul _ _ _
      _ = (v ^ (b * h)) ^ z := congrArg (fun w : G => w ^ z) hdirection
      _ = (v ^ z) ^ (b * h) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm z]
      _ = (u ^ y) ^ (b * h) := congrArg (fun w : G => w ^ (b * h)) hpoint.symm
      _ = _ := (pow_mul _ _ _).symm
  have hv : v ^ (z * (a * h)) = v ^ ((b * h) * y) := by
    calc
      _ = (v ^ z) ^ (a * h) := pow_mul _ _ _
      _ = (u ^ y) ^ (a * h) := congrArg (fun w : G => w ^ (a * h)) hpoint.symm
      _ = (u ^ (a * h)) ^ y := by rw [← pow_mul, ← pow_mul, Nat.mul_comm y]
      _ = (v ^ (b * h)) ^ y := congrArg (fun w : G => w ^ y) hdirection
      _ = _ := (pow_mul _ _ _).symm
  have hu' : ((↑((a * h) * z) : ℤ) - ↑(y * (b * h))).natAbs =
      h * (((a : ℤ) * z) - (b : ℤ) * y).natAbs := calc
    _ = ((h : ℤ) * ((a : ℤ) * z - (b : ℤ) * y)).natAbs := by
      congr 1
      push_cast
      ring
    _ = _ := by rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hv' : ((↑(z * (a * h)) : ℤ) - ↑((b * h) * y)).natAbs =
      h * (((a : ℤ) * z) - (b : ℤ) * y).natAbs := calc
    _ = ((h : ℤ) * ((a : ℤ) * z - (b : ℤ) * y)).natAbs := by
      congr 1
      push_cast
      ring
    _ = _ := by rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hU := order_divides_abs_difference u hu
  have hV := order_divides_abs_difference v hv
  rw [hu'] at hU
  rw [hv'] at hV
  exact ⟨(orderOf_dvd_iff_pow_eq_one.mp hU), (orderOf_dvd_iff_pow_eq_one.mp hV)⟩

end LiftedCongruence

#print axioms LiftedCongruence.determinant_return
