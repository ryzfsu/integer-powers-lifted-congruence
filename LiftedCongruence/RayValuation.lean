/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import LiftedCongruence.LiftedValuation
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 160000 in
/-- A positive multiplier on the prescribed ray is divisible by the residual
order, and its excess depth is exactly the valuation of that quotient. -/
theorem ray_valuation {p n : ℕ} [Fact p.Prime] {X Y : ℤ}
    (α β : (ZMod p)ˣ)
    (hα : (α : ZMod p) = (X : ZMod p))
    (hβ : (β : ZMod p) = (Y : ZMod p))
    (hodd : Odd p) (hn : 0 < n) (hX : ¬ (p : ℤ) ∣ X)
    (hres : (p : ℤ) ∣ X ^ n - Y ^ n)
    (hres_ne : X ^ n - Y ^ n ≠ 0) :
    let h := orderOf (α * β⁻¹)
    h ∣ n ∧ padicValInt p (X ^ n - Y ^ n) =
      padicValInt p (X ^ h - Y ^ h) + padicValNat p (n / h) := by
  dsimp only
  let h := orderOf (α * β⁻¹)
  have hh : 0 < h := orderOf_pos _
  have hreduce : ∀ k : ℕ, (p : ℤ) ∣ X ^ k - Y ^ k ↔ α ^ k = β ^ k := by
    intro k
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sub_eq_zero, ← hα, ← hβ]
    exact_mod_cast (Units.val_inj : (↑(α ^ k) : ZMod p) = ↑(β ^ k) ↔ _)
  have horder : ∀ k : ℕ, h ∣ k ↔ α ^ k = β ^ k := by
    intro k
    change orderOf (α * β⁻¹) ∣ k ↔ _
    rw [orderOf_dvd_iff_pow_eq_one, mul_pow, inv_pow, mul_inv_eq_one]
  have hhn : h ∣ n := (horder n).2 ((hreduce n).1 hres)
  refine ⟨hhn, ?_⟩
  let k := n / h
  have hnk : h * k = n := Nat.mul_div_cancel' hhn
  have hk : 0 < k := by
    by_contra! hzero
    simp [Nat.eq_zero_of_le_zero hzero] at hnk
    exact hn.ne' hnk.symm
  have hlocal : (p : ℤ) ∣ X ^ h - Y ^ h := (hreduce h).2 ((horder h).1 (dvd_refl h))
  have hloc_ne : X ^ h - Y ^ h ≠ 0 := by
    intro heq
    apply hres_ne
    rw [← hnk, pow_mul, pow_mul, sub_eq_zero.mp heq, sub_self]
  have hhigh_ne : (X ^ h) ^ k - (Y ^ h) ^ k ≠ 0 := by
    simpa only [← pow_mul, hnk] using hres_ne
  have hu : ¬ (p : ℤ) ∣ X ^ h := fun hd =>
    hX ((Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).dvd_of_dvd_pow hd)
  have hlift := padicValInt_pow_sub_pow hodd hk hlocal hu hloc_ne hhigh_ne
  simpa only [← pow_mul, hnk] using hlift

end LiftedCongruence

#print axioms LiftedCongruence.ray_valuation
