/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import LiftedCongruence.Direction
public import LiftedCongruence.LiftedDirection
public import LiftedCongruence.RayValuation
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 200000 in
/-- Under the order and valuation inequality, a sufficiently deep signed residual lies on
the auxiliary ray, with its actual excess valuation. -/
theorem ray_alternative {p a b x y z : ℕ} [Fact p.Prime] {U V : ℤ}
    (u v : (ZMod p)ˣ)
    (hu : (u : ZMod p) = (U : ZMod p)) (hv : (v : ZMod p) = (V : ZMod p))
    (hodd : Odd p) (ha : 0 < a) (hy : 0 < y) (hab : a.Coprime b)
    (hU : ¬ (p : ℤ) ∣ U) (hV : ¬ (p : ℤ) ∣ V)
    (hUf : ∀ n > 0, U ^ n - 1 ≠ 0) (hVf : ∀ n > 0, V ^ n - 1 ≠ 0)
    (hpoint_ne : U ^ y - V ^ z ≠ 0)
    (hdepth : padicValInt p (U ^ y - V ^ z) = x)
    (M : ℝ) (hM : (max y z : ℝ) ≤ M) :
    let h := orderOf (u ^ a * (v ^ b)⁻¹)
    let g := residueOrder u v
    let j := padicValInt p (U ^ (a * h) - V ^ (b * h))
    let d₀ := min (padicValInt p (U ^ g - 1)) (padicValInt p (V ^ g - 1))
    U ^ (a * h) - V ^ (b * h) ≠ 0 →
    (h : ℝ) * (max a b : ℝ) * M < (g : ℝ) * (p : ℝ) ^ (j - d₀) →
    x < j ∨ ∃ n : ℕ, 0 < n ∧ y = n * a ∧ z = n * b ∧
      h ∣ n ∧ x = j + padicValNat p (n / h) := by
  intro h g j d₀ hdir_ne hgate
  have hh : 0 < h := orderOf_pos _
  have hrel : u ^ (a * h) = v ^ (b * h) := by
    have hh' : (u ^ a * (v ^ b)⁻¹) ^ h = 1 := pow_orderOf_eq_one _
    rwa [mul_pow, inv_pow, mul_inv_eq_one, ← pow_mul, ← pow_mul] at hh'
  have hfirst : (p : ℤ) ∣ U ^ (a * h) - V ^ (b * h) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sub_eq_zero, ← hu, ← hv]
    exact_mod_cast congrArg (fun w : (ZMod p)ˣ => (w : ZMod p)) hrel
  have hj : 0 < j := by
    have he := ((padicValInt_dvd_iff 1 _).mp (by simpa only [pow_one] using hfirst))
      |>.resolve_left hdir_ne
    exact he
  by_cases hl : x < j
  · exact Or.inl hl
  have hpoint := (padicValInt_dvd_iff j _).mpr
    (Or.inr (show j ≤ padicValInt p (U ^ y - V ^ z) by rw [hdepth]; omega))
  have hdir : (p : ℤ) ^ j ∣ U ^ (a * h) - V ^ (b * h) := padicValInt_dvd _
  have hcol := collinear_of_integer_congruences u v hu hv hodd hj hh hU hV
    hUf hVf hdir hpoint M hM hgate
  obtain ⟨n, hn, hyn, hzn⟩ := ray_of_collinear ha hy hab hcol
  have hpow : (U ^ a) ^ n - (V ^ b) ^ n = U ^ y - V ^ z := by
    rw [hyn, hzn, ← pow_mul, ← pow_mul, Nat.mul_comm n a, Nat.mul_comm n b]
  have hpoint_first : (p : ℤ) ∣ U ^ y - V ^ z :=
    (dvd_pow_self _ hj.ne').trans hpoint
  have hU' : ¬ (p : ℤ) ∣ U ^ a := fun hd =>
    hU ((Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).dvd_of_dvd_pow hd)
  obtain ⟨hhn, hval⟩ := ray_valuation (X := U ^ a) (Y := V ^ b) (u ^ a) (v ^ b)
    (by simp only [Units.val_pow_eq_pow_val, Int.cast_pow, hu])
    (by simp only [Units.val_pow_eq_pow_val, Int.cast_pow, hv])
    hodd hn hU' (by rwa [hpow]) (by rwa [hpow])
  refine Or.inr ⟨n, hn, hyn, hzn, hhn, ?_⟩
  rw [hpow, hdepth] at hval
  simpa only [← pow_mul, h, j] using hval

end LiftedCongruence

#print axioms LiftedCongruence.ray_alternative
