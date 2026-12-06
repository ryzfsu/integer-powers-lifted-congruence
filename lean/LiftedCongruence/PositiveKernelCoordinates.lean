/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import LiftedCongruence.PositiveKernelContact
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

open AbcTwoNinths.Basic

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 110000 in
/-- Natural-power independence of positive integer bases extends to rational products. -/
theorem positive_integer_independent {A B : ℕ} (hA : 2 ≤ A) (hB : 2 ≤ B)
    (hind : ∀ i j : ℕ, A ^ i = B ^ j → i = 0 ∧ j = 0) :
    PadicRationalMulIndependent (A : ℚ) (B : ℚ) := by
  have hAq : 1 < (A : ℚ) := by exact_mod_cast (show 1 < A by omega)
  have hBq : 1 < (B : ℚ) := by exact_mod_cast (show 1 < B by omega)
  have same {i j : ℕ} (h : (A : ℚ) ^ i * (B : ℚ) ^ j = 1) : i = 0 ∧ j = 0 := by
    have hi : 1 ≤ (A : ℚ) ^ i := one_le_pow₀ hAq.le
    have hj : 1 ≤ (B : ℚ) ^ j := one_le_pow₀ hBq.le
    constructor
    · by_contra hi₀
      have hlt := one_lt_pow₀ hAq hi₀
      nlinarith only [h, hlt, mul_nonneg (zero_le_one.trans hi) (sub_nonneg.mpr hj)]
    · by_contra hj₀
      have hlt := one_lt_pow₀ hBq hj₀
      nlinarith only [h, hlt, mul_nonneg (sub_nonneg.mpr hi) (zero_le_one.trans hj)]
  intro i j hij
  rcases i with i | i <;> rcases j with j | j
  · simpa using same (by simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hij)
  · simp only [Int.ofNat_eq_natCast, zpow_natCast, zpow_negSucc] at hij
    have hn : (B : ℚ) ^ (j + 1) ≠ 0 := pow_ne_zero _ (by positivity)
    have he := (mul_inv_eq_one₀ hn).mp hij
    obtain ⟨_, hj⟩ := hind i (j + 1) (by exact_mod_cast he)
    omega
  · simp only [Int.ofNat_eq_natCast, zpow_natCast, zpow_negSucc, mul_comm] at hij
    have hn : (A : ℚ) ^ (i + 1) ≠ 0 := pow_ne_zero _ (by positivity)
    have he := (mul_inv_eq_one₀ hn).mp hij
    obtain ⟨hi, _⟩ := hind (i + 1) j (by exact_mod_cast he.symm)
    omega
  · simp only [zpow_negSucc, ← mul_inv, inv_eq_one] at hij
    obtain ⟨hi, _⟩ := same hij
    omega

set_option maxHeartbeats 65000 in
/-- Evaluation carries lattice coordinates to powers of the two basis monomials. -/
theorem positive_monomial_coordinates {A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (v w : ℤ × ℤ) (c d : ℤ) :
    positiveMonomial A B (c • v + d • w) =
      positiveMonomial A B v ^ c * positiveMonomial A B w ^ d := by
  have hAq : (A : ℚ) ≠ 0 := by positivity
  have hBq : (B : ℚ) ≠ 0 := by positivity
  change (A : ℚ) ^ (c * v.1 + d * w.1) * (B : ℚ) ^ (c * v.2 + d * w.2) = _
  rw [positiveMonomial, positiveMonomial, zpow_add₀ hAq, zpow_add₀ hBq, mul_zpow, mul_zpow]
  rw [← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
  simp only [mul_comm c, mul_comm d, mul_mul_mul_comm]

set_option maxHeartbeats 80000 in
/-- A nonzero determinant preserves independence under the basis change. -/
theorem positive_basis_independent {A B : ℕ} {v w : ℤ × ℤ}
    (hA : 0 < A) (hB : 0 < B) (hdet : latticeDet v w ≠ 0)
    (hind : PadicRationalMulIndependent (A : ℚ) (B : ℚ)) :
    PadicRationalMulIndependent (positiveMonomial A B v) (positiveMonomial A B w) := by
  intro c d h
  rw [← positive_monomial_coordinates hA hB] at h
  obtain ⟨h₁, h₂⟩ := hind _ _ h
  change c * v.1 + d * w.1 = 0 at h₁
  change c * v.2 + d * w.2 = 0 at h₂
  have hc : c * latticeDet v w = 0 := by
    unfold latticeDet
    linear_combination w.2 * h₁ - w.1 * h₂
  have hd : d * latticeDet v w = 0 := by
    unfold latticeDet
    linear_combination v.1 * h₂ - v.2 * h₁
  exact ⟨(mul_eq_zero.mp hc).resolve_right hdet, (mul_eq_zero.mp hd).resolve_right hdet⟩

end LiftedCongruence

#print axioms LiftedCongruence.positive_integer_independent
#print axioms LiftedCongruence.positive_monomial_coordinates
#print axioms LiftedCongruence.positive_basis_independent
