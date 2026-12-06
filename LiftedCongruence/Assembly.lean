/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import LiftedCongruence.RayLeast
public import LiftedCongruence.LiftedHeight
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 160000 in
/-- Assemble the cofactor and height conclusions from the lifted ray alternative
and the auxiliary residual height. -/
theorem assemble_point {p A B a b h g j x y z t : ℕ} {σ : ℤ}
    [Fact p.Prime] {κ cofactorBudget : ℝ}
    (hp : 5 ≤ p) (hA : 2 ≤ A) (hB : 2 ≤ B)
    (hAp : A.Coprime p) (hBp : B.Coprime p)
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (hx : 0 < x) (ht : 0 < t) (hσ : σ = -1 ∨ σ = 1) (hfree : ¬ p ∣ t)
    (hres : ((A : ℤ) ^ y - σ * (B : ℤ) ^ z).natAbs = t * p ^ x)
    (hκ : 1 ≤ κ) (hBudget : 1 ≤ cofactorBudget)
    (hQlower : Real.log p / κ ≤ Real.log A) (hQupper : Real.log A ≤ κ * Real.log p)
    (hRlower : Real.log p / κ ≤ Real.log B) (hRupper : Real.log B ≤ κ * Real.log p)
    (htCap : (t : ℝ) ≤ (p : ℝ) ^ cofactorBudget)
    (hJ : (j : ℝ) * Real.log p ≤
      (h : ℝ) * ((max a b : ℕ) : ℝ) * max (Real.log A) (Real.log B) + Real.log 2)
    (hray : x < j ∨ ∃ n : ℕ, 0 < n ∧ y = n * a ∧ z = n * b ∧
      h ∣ n ∧ x = j + padicValNat p (n / h)) :
    let P := Real.log p
    let Q := Real.log A
    let R := Real.log B
    let signHit := fun n : ℕ =>
      ((ZMod.unitOfCoprime A hAp) ^ a * ((ZMod.unitOfCoprime B hBp) ^ b)⁻¹) ^ n =
        (if σ = -1 then (-1 : (ZMod p)ˣ) else 1)
    (x < j ∨ ∃ n : ℕ, 0 < n ∧ y = n * a ∧ z = n * b ∧ h ∣ n ∧
      x = j + padicValNat p (n / h) ∧ signHit n) ∧
    ((x : ℝ) * P ≤ (h : ℝ) * ((max a b : ℕ) : ℝ) * max Q R + Real.log 2 + Real.log (t : ℝ)) ∧
    (t ≤ p → x ≤ j ∧
      (x : ℝ) * P ≤ (h : ℝ) * ((max a b : ℕ) : ℝ) * max Q R + Real.log 2 ∧
      (j ≤ x → ∃ n₀ : ℕ, 0 < n₀ ∧ signHit n₀ ∧
        (∀ n : ℕ, 0 < n → signHit n → n₀ ≤ n) ∧ y = n₀ * a ∧ z = n₀ * b)) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      let S := Real.exp (Real.log (g : ℝ) ^ ρ)
      (h : ℝ) * ((max a b : ℕ) : ℝ) ≤ P * S →
      (x : ℝ) * P ≤ (κ ^ 3 + (1 + cofactorBudget) * κ ^ 2) * Q * R * S) := by
  dsimp only
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hP : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  have hbnd : ∀ k : ℕ, k ≤ j → (k : ℝ) * Real.log p ≤
      (h : ℝ) * ((max a b : ℕ) : ℝ) * max (Real.log A) (Real.log B) + Real.log 2 :=
    fun k hk => (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hP).trans hJ
  have hlogt : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast ht)
  have hfee : 1 ≤ (h : ℝ) * ((max a b : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hh (ha.trans_le (le_max_left a b))
  have hpriced := fun (hbound : (x : ℝ) * Real.log p ≤
      (h : ℝ) * ((max a b : ℕ) : ℝ) * max (Real.log A) (Real.log B) + Real.log 2 + Real.log (t : ℝ)) =>
    fun (ρ : ℝ) (_ : 0 < ρ) (_ : ρ < 1) price =>
      liftedHeight (g := g) (ρ := ρ) (h := h) (m := max a b) (x := x)
        hp ht hκ hBudget hQlower hQupper hRlower hRupper
        hfee htCap hbound price
  rcases hray with hshallow | ⟨n, hn, hy, hz, hhn, hval⟩
  · have hbase := hbnd x hshallow.le
    have hbound := hbase.trans (le_add_of_nonneg_right hlogt)
    exact ⟨Or.inl hshallow, hbound, fun _ => ⟨hshallow.le, hbase,
      fun hjx => (not_le_of_gt hshallow hjx).elim⟩, hpriced hbound⟩
  · have hphysical := hres
    rw [hy, hz] at hphysical
    have hhit := original_sign_hit_of_natAbs_eq hAp hBp hσ hx hphysical
    obtain ⟨hpart, n₀, hn₀, hhit₀, hmin, hleast⟩ :=
      ray_least_hit_and_cofactor hp hA hB hAp hBp ha hb hn hx ht hσ hfree hphysical
    have hndiv : n / h ∣ n := ⟨h, by rw [mul_comm, Nat.mul_div_cancel' hhn]⟩
    have hpower : p ^ padicValNat p (n / h) ≤ t := by
      have hd := pow_padicValNat_dvd (p := p) (n := n / h)
      have hle := (padicValNat_dvd_iff_le hn.ne').1 (hd.trans hndiv)
      exact (Nat.pow_le_pow_right (by omega) hle).trans hpart
    have hexcess : (padicValNat p (n / h) : ℝ) * Real.log p ≤ Real.log (t : ℝ) := by
      have hlog := Real.log_le_log (pow_pos hpR _) (by exact_mod_cast hpower : _ ≤ (t : ℝ))
      rwa [Real.log_pow] at hlog
    have hbound : (x : ℝ) * Real.log p ≤
        (h : ℝ) * ((max a b : ℕ) : ℝ) * max (Real.log A) (Real.log B) + Real.log 2 + Real.log (t : ℝ) := by
      rw [hval, Nat.cast_add, add_mul]
      linarith only [hJ, hexcess]
    refine ⟨Or.inr ⟨n, hn, hy, hz, hhn, hval, hhit⟩, hbound, ?_, hpriced hbound⟩
    intro htp
    have htp' : t < p := lt_of_le_of_ne htp (fun h => hfree (h ▸ dvd_refl p))
    have hzero : padicValNat p (n / h) = 0 := by
      by_contra hz
      have hp_le : p ≤ p ^ padicValNat p (n / h) := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < p)
          (Nat.pos_of_ne_zero hz)
      exact (not_le_of_gt htp') (hp_le.trans hpower)
    have hxj : x = j := by simpa only [hzero, add_zero] using hval
    have hnn : n = n₀ := hleast htp
    exact ⟨hxj.le, hxj ▸ hJ, fun _ => ⟨n₀, hn₀, hhit₀, hmin, hy.trans (by rw [hnn]),
      hz.trans (by rw [hnn])⟩⟩

end LiftedCongruence

#print axioms LiftedCongruence.assemble_point
