/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import LiftedCongruence.ResidueReturn
public import LiftedCongruence.ResidueOrder
public import LiftedCongruence.LiftedValuation
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 80000 in
private theorem isUnit_intCast_prime_pow {p j : ℕ} [Fact p.Prime] {U : ℤ}
    (hU : ¬ (p : ℤ) ∣ U) : IsUnit (U : ZMod (p ^ j)) := by
  have hnat : ¬ p ∣ U.natAbs := by
    intro hd
    exact hU (Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using hd))
  have hc := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hnat).symm.pow_right j
  have hu : IsUnit (U.natAbs : ZMod (p ^ j)) := (ZMod.isUnit_iff_coprime _ _).mpr hc
  rcases U with n | n
  · change IsUnit ((n : ℕ) : ZMod (p ^ j)) at hu
    change IsUnit (((n : ℕ) : ℤ) : ZMod (p ^ j))
    rw [Int.cast_natCast]
    exact hu
  · simpa [Int.cast_negSucc] using hu.neg

set_option maxHeartbeats 130000 in
/-- The two integer congruences give a common return modulo the same prime power. -/
theorem int_determinant_return {p j a b h y z : ℕ} [Fact p.Prime] {U V : ℤ}
    (hU : ¬ (p : ℤ) ∣ U) (hV : ¬ (p : ℤ) ∣ V)
    (hdir : (p : ℤ) ^ j ∣ U ^ (a * h) - V ^ (b * h))
    (hpoint : (p : ℤ) ^ j ∣ U ^ y - V ^ z) :
    let d := h * (((a : ℤ) * z) - (b : ℤ) * y).natAbs
    (p : ℤ) ^ j ∣ U ^ d - 1 ∧ (p : ℤ) ^ j ∣ V ^ d - 1 := by
  let M := p ^ j
  let u := (isUnit_intCast_prime_pow (j := j) hU).unit
  let v := (isUnit_intCast_prime_pow (j := j) hV).unit
  have hu : (u : ZMod M) = (U : ZMod M) := IsUnit.unit_spec _
  have hv : (v : ZMod M) = (V : ZMod M) := IsUnit.unit_spec _
  have hred {i k : ℕ} (hd : (p : ℤ) ^ j ∣ U ^ i - V ^ k) : u ^ i = v ^ k := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hu, hv]
    have hz : ((U ^ i - V ^ k : ℤ) : ZMod M) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa [M] using hd)
    push_cast at hz
    exact sub_eq_zero.mp hz
  obtain ⟨hdu, hdv⟩ := determinant_return u v (hred hdir) (hred hpoint)
  have hback (Z : ℤ) (w : (ZMod M)ˣ) (hw : (w : ZMod M) = (Z : ZMod M))
      {d : ℕ} (hd : w ^ d = 1) : (p : ℤ) ^ j ∣ Z ^ d - 1 := by
    have hz : (Z : ZMod M) ^ d = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one, hw] using
        congrArg (fun w' : (ZMod M)ˣ => (w' : ZMod M)) hd
    have hcast : ((Z ^ d - 1 : ℤ) : ZMod M) = 0 := by
      push_cast
      exact sub_eq_zero.mpr hz
    simpa [M] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  exact ⟨hback U u hu hdu, hback V v hv hdv⟩

end LiftedCongruence

#print axioms LiftedCongruence.int_determinant_return
