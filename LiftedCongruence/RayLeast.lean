/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import LiftedCongruence.RayCofactor
public import LiftedCongruence.SignHit
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 35000 in
private theorem natAbs_cast_sub_of_le {X Y : ℕ} (h : Y ≤ X) :
    ((X : ℤ) - (Y : ℤ)).natAbs = X - Y := by
  rw [← Int.ofNat_sub h, Int.natAbs_natCast]

set_option maxHeartbeats 35000 in
private theorem natAbs_sub_swap (X Y : ℤ) :
    (X - Y).natAbs = (Y - X).natAbs := by
  rw [← neg_sub Y X, Int.natAbs_neg]

set_option maxHeartbeats 110000 in
private theorem difference_hit_cofactor_of_natAbs {p X Y k t x : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (hX : 2 ≤ X) (hY : 2 ≤ Y)
    (hbase : (p : ℤ) ∣ (X : ℤ) - (Y : ℤ)) (hXp : ¬ p ∣ X) (hYp : ¬ p ∣ Y)
    (hk : 0 < k) (ht : 0 < t) (hfree : ¬ p ∣ t)
    (hfull : ((X : ℤ) ^ k - (Y : ℤ) ^ k).natAbs = t * p ^ x) :
    p ^ padicValNat p k ≤ t ∧ (t ≤ p → k = 1) := by
  have ordered {C D : ℕ} (hD : 2 ≤ D) (hDC : D < C) (hCp : ¬ p ∣ C)
      (hDvd : (p : ℤ) ∣ (C : ℤ) - (D : ℤ))
      (hEq : ((C : ℤ) ^ k - (D : ℤ) ^ k).natAbs = t * p ^ x) :=
    difference_hit_cofactor hp hD hDC
      (by simpa only [Int.natAbs_natCast, natAbs_cast_sub_of_le hDC.le]
        using Int.natAbs_dvd_natAbs.mpr hDvd)
      hCp hk ht hfree (by
        simpa only [← Nat.cast_pow,
          natAbs_cast_sub_of_le (Nat.pow_lt_pow_left hDC hk.ne').le] using hEq)
  rcases lt_trichotomy Y X with hYX | hEq | hXY
  · exact ordered hY hYX hXp hbase hfull
  · subst Y
    simp only [sub_self, Int.natAbs_zero] at hfull
    exact ((Nat.mul_pos ht (pow_pos (by omega : 0 < p) _)).ne' hfull.symm).elim
  · exact ordered hX hXY hYp (by rwa [← neg_sub (X : ℤ) (Y : ℤ), dvd_neg])
      (by rwa [natAbs_sub_swap])

set_option maxHeartbeats 180000 in
/-- On an original signed ray the p-part of the actual index is at most the
cofactor. A cofactor at most p forces the actual index to be the least hit. -/
theorem ray_least_hit_and_cofactor {p A B a b n x t : ℕ} {σ : ℤ} [Fact p.Prime]
    (hp : 5 ≤ p) (hA : 2 ≤ A) (hB : 2 ≤ B)
    (hAp : A.Coprime p) (hBp : B.Coprime p)
    (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hx : 0 < x) (ht : 0 < t)
    (hσ : σ = -1 ∨ σ = 1) (hfree : ¬ p ∣ t)
    (hres : ((A : ℤ) ^ (n * a) - σ * (B : ℤ) ^ (n * b)).natAbs = t * p ^ x) :
    let α := ZMod.unitOfCoprime A hAp
    let β := ZMod.unitOfCoprime B hBp
    let signHit := fun m : ℕ =>
      (α ^ a * (β ^ b)⁻¹) ^ m = (if σ = -1 then (-1 : (ZMod p)ˣ) else 1)
    p ^ padicValNat p n ≤ t ∧
      ∃ n₀ : ℕ, 0 < n₀ ∧ signHit n₀ ∧
        (∀ m : ℕ, 0 < m → signHit m → n₀ ≤ m) ∧ (t ≤ p → n = n₀) := by
  dsimp only
  let α := ZMod.unitOfCoprime A hAp
  let β := ZMod.unitOfCoprime B hBp
  have hhit := original_sign_hit_of_natAbs_eq hAp hBp hσ hx hres
  obtain ⟨n₀, k, hn₀, hk, hnk, h₀, hmin, _, hn₀p, hodd⟩ :=
    least_zmod_sign_hit (by omega : 2 < p) (α ^ a * (β ^ b)⁻¹) hn hhit
  have hbase := (signed_residual_dvd_iff_unit_hit (A := (A : ℤ)) (B := (B : ℤ))
    α β (by simp [α]) (by simp [β]) hσ).mpr h₀
  let X := A ^ (n₀ * a)
  let Y := B ^ (n₀ * b)
  have hX : 2 ≤ X := hA.trans (Nat.le_self_pow (Nat.mul_pos hn₀ ha).ne' A)
  have hY : 2 ≤ Y := hB.trans (Nat.le_self_pow (Nat.mul_pos hn₀ hb).ne' B)
  have prime : p.Prime := Fact.out
  have hXp : ¬ p ∣ X := fun hd => (prime.dvd_iff_not_coprime.mp
    (prime.dvd_of_dvd_pow hd)) hAp.symm
  have hYp : ¬ p ∣ Y := fun hd => (prime.dvd_iff_not_coprime.mp
    (prime.dvd_of_dvd_pow hd)) hBp.symm
  have hbase' : (p : ℤ) ∣ (X : ℤ) - σ * (Y : ℤ) := by
    simpa only [X, Y, Nat.cast_pow] using hbase
  have hres' : ((X : ℤ) ^ k - σ * (Y : ℤ) ^ k).natAbs = t * p ^ x := by
    rw [hnk] at hres
    simpa only [X, Y, Nat.cast_pow, ← pow_mul, Nat.mul_right_comm n₀] using hres
  have hcofactor : p ^ padicValNat p k ≤ t ∧ (t ≤ p → k = 1) := by
    rcases hσ with hneg | hpos
    · have hsum : p ∣ X + Y := by
        apply Int.natCast_dvd_natCast.mp
        simpa only [hneg, neg_one_mul, sub_neg_eq_add, Nat.cast_add] using hbase'
      have hfull : X ^ k + Y ^ k = t * p ^ x := by
        simpa only [hneg, neg_one_mul, sub_neg_eq_add,
          ← Nat.cast_pow, ← Nat.cast_add, Int.natAbs_natCast] using hres'
      exact sum_hit_cofactor hp hX hY hsum hXp (hodd hneg) ht hfree hfull
    · rw [hpos, one_mul] at hbase' hres'
      exact difference_hit_cofactor_of_natAbs hp hX hY hbase' hXp hYp hk ht hfree hres'
  have hval : padicValNat p n = padicValNat p k := by
    rw [hnk, padicValNat.mul hn₀.ne' hk.ne', padicValNat.eq_zero_of_not_dvd hn₀p, zero_add]
  refine ⟨hval ▸ hcofactor.1, n₀, hn₀, h₀, hmin, fun htp => ?_⟩
  exact hnk.trans (by rw [hcofactor.2 htp, mul_one])

end LiftedCongruence

#print axioms LiftedCongruence.ray_least_hit_and_cofactor
