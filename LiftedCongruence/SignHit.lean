/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import LiftedCongruence.LeastHit
public import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Ring.Parity

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 100000 in
theorem signed_residual_dvd_iff_unit_hit {p a b n : ℕ} {A B σ : ℤ}
    (α β : (ZMod p)ˣ) (hα : (α : ZMod p) = A) (hβ : (β : ZMod p) = B)
    (hσ : σ = -1 ∨ σ = 1) :
    (p : ℤ) ∣ A ^ (n * a) - σ * B ^ (n * b) ↔
      (α ^ a * (β ^ b)⁻¹) ^ n = (if σ = -1 then (-1 : (ZMod p)ˣ) else 1) := by
  let s : (ZMod p)ˣ := if σ = -1 then -1 else 1
  have hs : (s : ZMod p) = σ := by
    rcases hσ with rfl | rfl <;> simp [s]
  change _ ↔ (α ^ a * (β ^ b)⁻¹) ^ n = s
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul,
    Int.cast_pow, Int.cast_pow, sub_eq_zero]
  have hpower (u : (ZMod p)ˣ) (m : ℕ) : ((u ^ m : (ZMod p)ˣ) : ZMod p) =
      (u : ZMod p) ^ m := Units.val_pow_eq_pow_val u m
  rw [← hα, ← hβ, ← hs, ← hpower, ← hpower, ← Units.val_mul, Units.val_inj]
  rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm a n, Nat.mul_comm b n,
    mul_inv_eq_iff_eq_mul]

set_option maxHeartbeats 100000 in
theorem original_sign_hit_of_natAbs_eq {p A B a b n x t : ℕ} {σ : ℤ}
    (hAp : A.Coprime p) (hBp : B.Coprime p) (hσ : σ = -1 ∨ σ = 1)
    (hx : 0 < x)
    (hres : ((A : ℤ) ^ (n * a) - σ * (B : ℤ) ^ (n * b)).natAbs = t * p ^ x) :
    ((ZMod.unitOfCoprime A hAp) ^ a * ((ZMod.unitOfCoprime B hBp) ^ b)⁻¹) ^ n =
      (if σ = -1 then (-1 : (ZMod p)ˣ) else 1) := by
  refine (signed_residual_dvd_iff_unit_hit (A := (A : ℤ)) (B := (B : ℤ))
    (ZMod.unitOfCoprime A hAp) (ZMod.unitOfCoprime B hBp) (by simp) (by simp) hσ).mp ?_
  rw [← Int.natAbs_dvd_natAbs]
  simp only [Int.natAbs_natCast]
  rw [hres]
  exact dvd_mul_of_dvd_right (dvd_pow_self p (Nat.ne_of_gt hx)) t

set_option maxHeartbeats 75000 in
theorem odd_cofactor_of_involution_hits {G : Type*} [Group G] {r s : G} {n₀ k : ℕ}
    (hs : s ^ 2 = 1) (hs_ne : s ≠ 1) (h₀ : r ^ n₀ = s) (h : r ^ (n₀ * k) = s) :
    Odd k := by
  rw [pow_mul, h₀] at h
  rcases Nat.even_or_odd k with ⟨q, hq⟩ | hk
  · rw [hq, ← two_mul, pow_mul, hs, one_pow] at h
    exact (hs_ne h.symm).elim
  · exact hk

set_option maxHeartbeats 100000 in
theorem least_zmod_sign_hit {p n : ℕ} [Fact p.Prime] (hp : 2 < p)
    (r : (ZMod p)ˣ) {σ : ℤ} (hn : 0 < n)
    (hhit : r ^ n = (if σ = -1 then (-1 : (ZMod p)ˣ) else 1)) :
    ∃ n₀ k : ℕ, 0 < n₀ ∧ 0 < k ∧ n = n₀ * k ∧
      r ^ n₀ = (if σ = -1 then (-1 : (ZMod p)ˣ) else 1) ∧
      (∀ m : ℕ, 0 < m → r ^ m = (if σ = -1 then (-1 : (ZMod p)ˣ) else 1) → n₀ ≤ m) ∧
      (∀ m : ℕ, 0 < m → r ^ m = (if σ = -1 then (-1 : (ZMod p)ˣ) else 1) → n₀ ∣ m) ∧
      (¬ p ∣ n₀) ∧ (σ = -1 → Odd k) := by
  let s : (ZMod p)ˣ := if σ = -1 then -1 else 1
  have hs : s ^ 2 = 1 := by
    by_cases hσ : σ = -1 <;> simp [s, hσ, pow_two]
  obtain ⟨n₀, hpos, h₀, hmin, hdiv, horder⟩ := least_involution_hit r s hs hn hhit
  obtain ⟨k, hk⟩ := hdiv n hn hhit
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun hzero => by
    rw [hzero, mul_zero] at hk
    exact (Nat.ne_of_gt hn) hk
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]
  have hperiod : n₀ ∣ p - 1 := hcard ▸ dvd_trans horder (orderOf_dvd_natCard r)
  have hnp : ¬ p ∣ n₀ := fun hdvd =>
    (Nat.not_dvd_of_pos_of_lt (by omega : 0 < p - 1) (by omega : p - 1 < p))
      (dvd_trans hdvd hperiod)
  refine ⟨n₀, k, hpos, hkpos, hk, h₀, hmin, hdiv, hnp, fun hσ => ?_⟩
  have : Fact (2 < p) := ⟨hp⟩
  have hs_ne : s ≠ 1 := by
    rw [show s = -1 by simp [s, hσ]]
    intro heq
    exact ZMod.neg_one_ne_one (congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) heq)
  exact odd_cofactor_of_involution_hits hs hs_ne h₀ (hk ▸ hhit)

end LiftedCongruence

#print axioms LiftedCongruence.signed_residual_dvd_iff_unit_hit
#print axioms LiftedCongruence.original_sign_hit_of_natAbs_eq
#print axioms LiftedCongruence.odd_cofactor_of_involution_hits
#print axioms LiftedCongruence.least_zmod_sign_hit
