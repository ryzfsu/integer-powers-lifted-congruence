/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 100000 in
/-- The p-free cofactor determines the exact valuation of the signed residual. -/
theorem valuation_of_natAbs_eq {p t x : ℕ} [Fact p.Prime] {F : ℤ}
    (ht : 0 < t) (hfree : ¬ p ∣ t) (heq : F.natAbs = t * p ^ x) :
    padicValInt p F = x := by
  change padicValNat p F.natAbs = x
  rw [heq, padicValNat.mul ht.ne' (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
    padicValNat.eq_zero_of_not_dvd hfree, padicValNat.prime_pow, zero_add]

set_option maxHeartbeats 150000 in
/-- The two admissible signed presentations preserve the exact p-adic depth.
Here X and Y are the two positive powers, while e and f are their signs. -/
theorem signed_presentation_valuation {p x t ν : ℕ} [Fact p.Prime]
    {X Y σ e f : ℤ} (hp : 2 < p) (hx : 0 < x) (ht : 0 < t)
    (hσ : σ = -1 ∨ σ = 1) (he : e = -1 ∨ e = 1) (hf : f = -1 ∨ f = 1)
    (hν : ν = 1 ∨ ν = 2) (hcompat : (σ * e * f) ^ ν = 1)
    (hunit : ¬ (p : ℤ) ∣ X) (hfree : ¬ p ∣ t)
    (heq : (X - σ * Y).natAbs = t * p ^ x) :
    padicValInt p ((e * X) ^ ν - (f * Y) ^ ν) = x := by
  have hv := valuation_of_natAbs_eq ht hfree heq
  rcases hν with rfl | rfl
  · have he₂ : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
    have hσ₂ : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    simp only [pow_one] at hcompat ⊢
    have hsign : f = e * σ := by
      linear_combination e * σ * hcompat - σ ^ 2 * f * he₂ - f * hσ₂
    have hres : e * X - f * Y = e * (X - σ * Y) := by rw [hsign]; ring
    rw [hres]
    rcases he with rfl | rfl
    · rw [neg_one_mul]
      simpa only [padicValInt, Int.natAbs_neg] using hv
    · simpa only [one_mul] using hv
  · have hsquare : (e * X) ^ 2 - (f * Y) ^ 2 = (X - σ * Y) * (X + σ * Y) := by
      have he₂ : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
      have hf₂ : f ^ 2 = 1 := by rcases hf with rfl | rfl <;> norm_num
      have hσ₂ : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
      linear_combination X ^ 2 * he₂ - Y ^ 2 * hf₂ + Y ^ 2 * hσ₂
    have hminus : (p : ℤ) ∣ X - σ * Y := by
      have h := padicValInt_dvd (p := p) (X - σ * Y)
      rw [hv] at h
      exact (dvd_pow_self _ hx.ne').trans h
    have hplus : ¬ (p : ℤ) ∣ X + σ * Y := by
      intro h
      have htwo : (p : ℤ) ∣ 2 * X := by
        convert dvd_add hminus h using 1
        ring
      have hpZ := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
      rcases hpZ.dvd_or_dvd htwo with hd | hd
      · exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide)
          (Int.natCast_dvd_natCast.mp hd))
      · exact hunit hd
    have hnonzero : X - σ * Y ≠ 0 := by
      intro h
      simp [h] at hv
      exact hx.ne' hv.symm
    have hplus_ne : X + σ * Y ≠ 0 := by
      intro h
      exact hplus (by rw [h]; exact dvd_zero _)
    rw [hsquare, padicValInt.mul hnonzero hplus_ne, hv,
      padicValInt.eq_zero_of_not_dvd hplus, add_zero]

end LiftedCongruence

#print axioms LiftedCongruence.valuation_of_natAbs_eq
#print axioms LiftedCongruence.signed_presentation_valuation
