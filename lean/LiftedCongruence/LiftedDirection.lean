/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import LiftedCongruence.DeterminantCongruence
public import LiftedCongruence.Direction

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 100000 in
private theorem field_return {p n : ℕ} {X : ℤ} (u : (ZMod p)ˣ)
    (hu : (u : ZMod p) = (X : ZMod p)) :
    u ^ n = 1 ↔ (p : ℤ) ∣ X ^ n - 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero, ← hu]
  exact Units.ext_iff

set_option maxHeartbeats 100000 in
private theorem lifted_at_generator {p d j : ℕ} [Fact p.Prime] {X : ℤ}
    (H : Subgroup (ZMod p)ˣ) (u : (ZMod p)ˣ) (hu : u ∈ H)
    (hcast : (u : ZMod p) = (X : ZMod p))
    (hodd : Odd p) (hunit : ¬ (p : ℤ) ∣ X)
    (hfinite : ∀ n > 0, X ^ n - 1 ≠ 0)
    (hd : 0 < d) (hgd : Nat.card H ∣ d)
    (hreturn : (p : ℤ) ^ j ∣ X ^ d - 1) :
    Nat.card H * p ^ (j - padicValInt p (X ^ Nat.card H - 1)) ∣ d := by
  have hg : 0 < Nat.card H := Nat.card_pos
  have hu_pow : u ^ Nat.card H = 1 := by
    exact congrArg (fun w : H => (w : (ZMod p)ˣ)) (pow_card_eq_one' (x := (⟨u, hu⟩ : H)))
  obtain ⟨k, hk⟩ := hgd
  have hkpos : 0 < k := by
    by_contra! h
    rw [hk, Nat.eq_zero_of_le_zero h, Nat.mul_zero] at hd
    exact (Nat.lt_irrefl 0) hd
  rw [hk] at hreturn ⊢
  exact lifted_return_dvd hodd hkpos hunit ((field_return u hcast).1 hu_pow)
    (hfinite _ hg) hreturn (hfinite _ (Nat.mul_pos hg hkpos))

set_option maxHeartbeats 180000 in
/-- The two congruences at precision j force a solution onto the prescribed ray
when the lifted determinant modulus exceeds the coefficient bound. -/
theorem collinear_of_integer_congruences {p j a b h y z : ℕ} [Fact p.Prime]
    {U V : ℤ} (u v : (ZMod p)ˣ)
    (hu : (u : ZMod p) = (U : ZMod p)) (hv : (v : ZMod p) = (V : ZMod p))
    (hodd : Odd p) (hj : 0 < j) (hh : 0 < h)
    (hU : ¬ (p : ℤ) ∣ U) (hV : ¬ (p : ℤ) ∣ V)
    (hUf : ∀ n > 0, U ^ n - 1 ≠ 0) (hVf : ∀ n > 0, V ^ n - 1 ≠ 0)
    (hdir : (p : ℤ) ^ j ∣ U ^ (a * h) - V ^ (b * h))
    (hpoint : (p : ℤ) ^ j ∣ U ^ y - V ^ z)
    (M : ℝ) (hM : (max y z : ℝ) ≤ M)
    (hgate : (h : ℝ) * (max a b : ℝ) * M <
      (residueOrder u v : ℝ) * (p : ℝ) ^
        (j - min (padicValInt p (U ^ residueOrder u v - 1))
          (padicValInt p (V ^ residueOrder u v - 1)))) :
    a * z = b * y := by
  let d := h * (((a : ℤ) * z) - (b : ℤ) * y).natAbs
  let g := residueOrder u v
  let eU := padicValInt p (U ^ g - 1)
  let eV := padicValInt p (V ^ g - 1)
  by_contra hne
  have he : ((a : ℤ) * z - (b : ℤ) * y).natAbs ≠ 0 := by
    intro hz
    apply hne
    exact_mod_cast sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz)
  have hd : 0 < d := Nat.mul_pos hh (Nat.pos_of_ne_zero he)
  obtain ⟨hdu, hdv⟩ := int_determinant_return hU hV hdir hpoint
  have hpj : (p : ℤ) ∣ (p : ℤ) ^ j := dvd_pow_self _ hj.ne'
  have hgd : g ∣ d := residueOrder_dvd_of_returns u v
    ((field_return u hu).2 (hpj.trans hdu)) ((field_return v hv).2 (hpj.trans hdv))
  let H := Subgroup.closure ({u, v} : Set (ZMod p)ˣ)
  have hL : g * p ^ (j - min eU eV) ∣ d := by
    rcases le_total eU eV with h | h
    · rw [min_eq_left h]
      exact lifted_at_generator H u (Subgroup.subset_closure (by simp)) hu hodd hU hUf hd hgd hdu
    · rw [min_eq_right h]
      exact lifted_at_generator H v (Subgroup.subset_closure (by simp)) hv hodd hV hVf hd hgd hdv
  have hD : d ≤ h * (max a b * max y z) :=
    Nat.mul_le_mul_left _ (determinant_bound a b y z)
  have hlow : (g : ℝ) * (p : ℝ) ^ (j - min eU eV) ≤ (d : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hd hL
  have hupp : (d : ℝ) ≤ (h : ℝ) * ((max a b : ℝ) * (max y z : ℝ)) := by
    exact_mod_cast hD
  have hprice : (d : ℝ) ≤ (h : ℝ) * (max a b : ℝ) * M := calc
    _ ≤ _ := hupp
    _ = (h : ℝ) * (max a b : ℝ) * (max y z : ℝ) := by rw [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (by positivity)
  exact (not_lt_of_ge (hlow.trans hprice)) hgate

end LiftedCongruence

#print axioms LiftedCongruence.collinear_of_integer_congruences
