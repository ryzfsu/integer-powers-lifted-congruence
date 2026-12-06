/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 100000 in
/-- Odd-prime lifting at a nonzero signed residual. -/
theorem padicValInt_pow_sub_pow {p k : ℕ} [Fact p.Prime] {U V : ℤ}
    (hodd : Odd p) (hk : 0 < k) (hdiv : (p : ℤ) ∣ U - V)
    (hunit : ¬ (p : ℤ) ∣ U) (hUV : U - V ≠ 0)
    (hpow : U ^ k - V ^ k ≠ 0) :
    padicValInt p (U ^ k - V ^ k) = padicValInt p (U - V) + padicValNat p k := by
  have hlift := Int.emultiplicity_pow_sub_pow (Fact.out : p.Prime) hodd hdiv hunit k
  have h₁ := (padicValRat.finite_int_prime_iff.mpr hUV :
    FiniteMultiplicity (p : ℤ) (U - V)).emultiplicity_eq_multiplicity
  have h₂ := (padicValRat.finite_int_prime_iff.mpr hpow :
    FiniteMultiplicity (p : ℤ) (U ^ k - V ^ k)).emultiplicity_eq_multiplicity
  rw [h₂, h₁, ← padicValInt.of_ne_one_ne_zero, ← padicValInt.of_ne_one_ne_zero,
    ← padicValNat_eq_emultiplicity_of_ne_one (Fact.out : p.Prime).ne_one hk.ne',
    ← Nat.cast_add] at hlift
  exact Nat.cast_injective hlift

set_option maxHeartbeats 100000 in
/-- The common return at precision j lifts the modulus of the determinant. -/
theorem lifted_return_dvd {p g k j : ℕ} [Fact p.Prime] {U : ℤ}
    (hodd : Odd p) (hk : 0 < k) (hunit : ¬ (p : ℤ) ∣ U)
    (hfirst : (p : ℤ) ∣ U ^ g - 1) (hfinite : U ^ g - 1 ≠ 0)
    (hreturn : (p : ℤ) ^ j ∣ U ^ (g * k) - 1)
    (hreturn_ne : U ^ (g * k) - 1 ≠ 0) :
    g * p ^ (j - padicValInt p (U ^ g - 1)) ∣ g * k := by
  have hgunit : ¬ (p : ℤ) ∣ U ^ g := fun h =>
    hunit ((Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).dvd_of_dvd_pow h)
  rw [pow_mul] at hreturn hreturn_ne
  have hlift := padicValInt_pow_sub_pow (V := 1) hodd hk hfirst hgunit hfinite
    (by simpa only [one_pow] using hreturn_ne)
  rw [one_pow] at hlift
  have hj := ((padicValInt_dvd_iff j _).mp hreturn).resolve_left hreturn_ne
  rw [hlift] at hj
  refine Nat.mul_dvd_mul_left _ ?_
  apply (padicValNat_dvd_iff_le_of_ne_one (Fact.out : p.Prime).ne_one hk.ne').2
  omega

end LiftedCongruence

#print axioms LiftedCongruence.padicValInt_pow_sub_pow
#print axioms LiftedCongruence.lifted_return_dvd
