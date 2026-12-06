/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import LiftedCongruence.PrincipalGridConstant
public import LiftedCongruence.PrincipalGridAxis
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

open AbcTwoNinths.Basic

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 65000 in
private theorem inverse_depth {p : ℕ} [Fact p.Prime] {a : ℚ}
    (ha : a ≠ 0) (hval : padicValRat p a = 0) :
    padicValRat p (a⁻¹ - 1) = padicValRat p (a - 1) := by
  by_cases ha₁ : a = 1
  · simp [ha₁]
  have hid : a⁻¹ - 1 = -(a - 1) / a := by field_simp; ring
  rw [hid, padicValRat.div (neg_ne_zero.mpr (sub_ne_zero.mpr ha₁)) ha,
    padicValRat.neg, hval, sub_zero]

set_option maxHeartbeats 65000 in
private theorem principal_inverse {p : ℕ} [Fact p.Prime] {a : ℚ}
    (ha : IsPadicPositivePrincipalUnit p a) : IsPadicPositivePrincipalUnit p a⁻¹ := by
  refine ⟨inv_pos.mpr ha.1, inv_ne_zero ha.2.1, ?_, ?_⟩
  · rw [padicValRat.inv, ha.2.2.1, neg_zero]
  · rcases ha.2.2.2 with h | h
    · exact Or.inl (by rw [h, inv_one])
    · exact Or.inr (by rwa [inverse_depth ha.2.1 ha.2.2.1])

set_option maxHeartbeats 65000 in
private theorem height_inverse {a : ℚ} (ha : 0 < a) :
    padicRationalHeight a⁻¹ = padicRationalHeight a := by
  have hnum : 0 < a.num := by
    rw [← a.num_div_den] at ha
    exact_mod_cast (div_pos_iff_of_pos_right (by positivity : (0 : ℚ) < a.den)).mp ha
  rw [padicRationalHeight, padicRationalHeight, Rat.num_inv, Int.natAbs_mul,
    Int.natAbs_natCast, Rat.den_inv_of_ne_zero ha.ne']
  simp [Int.sign_eq_one_of_pos hnum, max_comm]

set_option maxHeartbeats 75000 in
private theorem orient_power (a : ℚ) (c : ℤ) :
    (if 0 ≤ c then a else a⁻¹) ^ c.natAbs = a ^ c := by
  rcases Int.eq_nat_or_neg c with ⟨n, rfl | rfl⟩
  · simp
  · by_cases hn : n = 0
    · simp [hn]
    · have hn' : ¬ 0 ≤ -(n : ℤ) := by omega
      simp only [ite_eq_right hn', Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast, inv_pow]

set_option maxHeartbeats 180000 in
/-- A signed product of two positive principal generators has the same
coefficient bound after inverting the appropriate generators. -/
theorem principal_grid_contact {p : ℕ} [Fact p.Prime] {a b : ℚ} {c d : ℤ} {A B : ℝ}
    (hp : 5 ≤ p) (ha : IsPadicPositivePrincipalUnit p a)
    (hb : IsPadicPositivePrincipalUnit p b) (hi : PadicRationalMulIndependent a b)
    (hcd : c ≠ 0 ∨ d ≠ 0) (hA : 1 ≤ A) (hB : 1 ≤ B) (hS : 2 ≤ A * B)
    (haH : padicRationalHeight a ≤ A * Real.log p) (hbH : padicRationalHeight b ≤ B * Real.log p) :
    (padicValRat p (a ^ c * b ^ d - 1) : ℝ) <
      (79 / 2) * (A * B) * unboundedD p c.natAbs d.natAbs A B ^ 2 := by
  let m := c.natAbs
  let n := d.natAbs
  let u := if 0 ≤ c then a else a⁻¹
  let v := if 0 ≤ -d then b else b⁻¹
  let T := unboundedD p m n A B
  have hu := show IsPadicPositivePrincipalUnit p u from by
    dsimp only [u]
    split <;> first | exact ha | exact principal_inverse ha
  have hv := show IsPadicPositivePrincipalUnit p v from by
    dsimp only [v]
    split <;> first | exact hb | exact principal_inverse hb
  have huH : padicRationalHeight u ≤ A * Real.log p := by
    dsimp only [u]
    split
    · exact haH
    · rwa [height_inverse ha.1]
  have hvH : padicRationalHeight v ≤ B * Real.log p := by
    dsimp only [v]
    split
    · exact hbH
    · rwa [height_inverse hb.1]
  have hi' : PadicRationalMulIndependent u v := by
    intro i j h
    dsimp only [u, v] at h
    split at h <;> split at h <;> try simp only [inv_zpow, ← zpow_neg] at h
    · exact hi _ _ h
    · obtain ⟨h1, h2⟩ := hi _ _ h
      exact ⟨h1, by omega⟩
    · obtain ⟨h1, h2⟩ := hi _ _ h
      exact ⟨by omega, h2⟩
    · obtain ⟨h1, h2⟩ := hi _ _ h
      exact ⟨by omega, by omega⟩
  have huPow : u ^ m = a ^ c := orient_power a c
  have hvPow : v ^ n = b ^ (-d) := by simpa only [v, n, Int.natAbs_neg] using orient_power b (-d)
  have hne : u ^ m - v ^ n ≠ 0 := by
    intro he
    have heq := sub_eq_zero.mp he
    rw [huPow, hvPow, zpow_neg] at heq
    have hr : a ^ c * b ^ d = 1 := by rw [heq, inv_mul_cancel₀ (zpow_ne_zero _ hb.2.1)]
    obtain ⟨hc, hd⟩ := hi _ _ hr
    exact hcd.elim (fun h => h hc) (fun h => h hd)
  have hval : padicValRat p (a ^ c * b ^ d - 1) = padicValRat p (u ^ m - v ^ n) := by
    have hvn : v ^ n ≠ 0 := pow_ne_zero _ hv.2.1
    have heq : a ^ c * b ^ d - 1 = (u ^ m - v ^ n) / v ^ n := by
      rw [sub_div, div_self hvn, huPow, hvPow, zpow_neg, div_inv_eq_mul]
    rw [heq, padicValRat.div hne hvn, padicValRat.pow, hv.2.2.1, mul_zero, sub_zero]
  rw [hval]
  change (padicValRat p (u ^ m - v ^ n) : ℝ) < (79 / 2) * (A * B) * T ^ 2
  have hPrime : p.Prime := Fact.out
  have hOdd : Odd p := hPrime.odd_of_ne_two (by omega)
  have hP : 1 ≤ Real.log (p : ℝ) := (Real.le_log_iff_exp_le (by positivity)).2
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast (show 3 ≤ p by omega)))
  have hT : 4 ≤ T := le_max_left _ _
  have hScale : (2 + Real.log ((m : ℝ) / B + (n : ℝ) / A)) / Real.log p ≤ T :=
    le_max_right _ _
  have scale_without_offset {e : ℝ} (he : (2 + Real.log e) / Real.log p ≤ T) :
      Real.log e / Real.log p ≤ T :=
    (div_le_div_of_nonneg_right (by linarith) ((Real.log_nonneg
      (by exact_mod_cast hPrime.one_lt.le)) : 0 ≤ Real.log (p : ℝ))).trans he
  by_cases hm : m = 0
  · have hn : 0 < n := by
      dsimp only [m, n] at *
      omega
    rw [hm, pow_zero, ← padicValRat.neg, neg_sub]
    have hL : Real.log ((n : ℝ) / A) / Real.log p ≤ T :=
      scale_without_offset (by simpa only [hm, Nat.cast_zero, zero_div, zero_add] using hScale)
    have hneV : v ^ n ≠ 1 := by
      intro he
      exact hne (by simp [hm, he])
    simpa only [mul_comm B A] using principal_axis_grid_bound hOdd hP hn hv hneV hB hA hT hvH hL
  · by_cases hn : n = 0
    · rw [hn, pow_zero]
      have hL : Real.log ((m : ℝ) / B) / Real.log p ≤ T :=
        scale_without_offset (by simpa only [hn, Nat.cast_zero, zero_div, add_zero] using hScale)
      have hneU : u ^ m ≠ 1 := by
        intro he
        exact hne (by simp [hn, he])
      exact principal_axis_grid_bound hOdd hP (Nat.pos_of_ne_zero hm) hu hneU hA hB hT huH hL
    · simpa only [T, mul_right_comm (79 / 2 : ℝ)] using
        principal_grid_constant p m n u v A B Fact.out hp hu hv hi'
          (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hA hB hS huH hvH

end LiftedCongruence

#print axioms LiftedCongruence.principal_grid_contact
