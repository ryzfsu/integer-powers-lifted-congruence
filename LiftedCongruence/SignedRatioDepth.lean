/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import AbcTwoNinths.Basic.PrimeValuation
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 65000 in
private theorem valuation_zero_of_not_dvd {p : ℕ} [Fact p.Prime] {n : ℤ}
    (h : ¬ (p : ℤ) ∣ n) : padicValInt p n = 0 := by
  by_contra hne
  apply h
  have hd : (p : ℤ) ^ (1 : ℕ) ∣ n :=
    (padicValInt_dvd_iff 1 n).mpr (Or.inr (Nat.pos_of_ne_zero hne))
  simpa only [pow_one] using hd

set_option maxHeartbeats 90000 in
/-- Dividing the physical difference by its unit denominator preserves its depth. -/
theorem signed_ratio_depth {p x : ℕ} [Fact p.Prime] {a b : ℤ}
    (hb : ¬ (p : ℤ) ∣ b) (hx : 0 < x) (hdepth : padicValInt p (a - b) = x) :
    padicValRat p ((a : ℚ) / b - 1) = (x : ℤ) := by
  have hb₀ : b ≠ 0 := fun h => hb (h ▸ dvd_zero _)
  have hab : a - b ≠ 0 := by
    intro h
    simp only [h, padicValInt.zero] at hdepth
    omega
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb₀
  have he : (a : ℚ) / b - 1 = ((a - b : ℤ) : ℚ) / b := by
    rw [Int.cast_sub, sub_div, div_self hbQ]
  rw [he, padicValRat.div (by exact_mod_cast hab) hbQ, padicValRat.of_int,
    padicValRat.of_int, valuation_zero_of_not_dvd hb, hdepth]
  simp

set_option maxHeartbeats 110000 in
/-- At an odd prime, doubling the exponent of the physical unit ratio preserves depth. -/
theorem squared_signed_ratio_depth {p x : ℕ} [Fact p.Prime] {a b : ℤ}
    (hp : 2 < p) (hb : ¬ (p : ℤ) ∣ b) (hx : 0 < x)
    (hdepth : padicValInt p (a - b) = x) :
    padicValRat p (((a : ℚ) / b) ^ 2 - 1) = (x : ℤ) := by
  have hd : (p : ℤ) ∣ a - b := by
    have hpos : 1 ≤ padicValInt p (a - b) := by rw [hdepth]; omega
    simpa only [pow_one] using ((padicValInt_dvd_iff 1 (a - b)).mpr (Or.inr hpos))
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hsum : ¬ (p : ℤ) ∣ a + b := by
    intro he
    have htwo : (p : ℤ) ∣ 2 * b := by
      convert dvd_sub he hd using 1
      ring
    rcases hprime.dvd_or_dvd htwo with htwo | hb'
    · exact hp.not_ge (Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp htwo))
    · exact hb hb'
  have hab : a - b ≠ 0 := by
    intro h
    simp only [h, padicValInt.zero] at hdepth
    omega
  have hsum₀ : a + b ≠ 0 := fun h => hsum (h ▸ dvd_zero _)
  have hsquareDepth : padicValInt p (a ^ 2 - b ^ 2) = x := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, padicValInt.mul hab hsum₀,
      hdepth, valuation_zero_of_not_dvd hsum, add_zero]
  simpa only [div_pow, Int.cast_pow] using
    signed_ratio_depth (a := a ^ 2) (b := b ^ 2) (fun hdvd => hb (hprime.dvd_of_dvd_pow hdvd))
      hx hsquareDepth

end LiftedCongruence

#print axioms LiftedCongruence.signed_ratio_depth
#print axioms LiftedCongruence.squared_signed_ratio_depth
