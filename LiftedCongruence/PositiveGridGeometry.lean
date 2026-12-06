/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import LiftedCongruence.WeightedCramer
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

private theorem scaled_grid_length (κ H K : ℝ) (v : ℤ × ℤ) (hk : 0 ≤ κ) :
    Real.sqrt 2 * Real.sqrt (weightedNormSq (κ*H) (κ*K) v) =
      κ * (Real.sqrt 2 * Real.sqrt (weightedNormSq H K v)) := by
  have h : weightedNormSq (κ*H) (κ*K) v = κ^2 * weightedNormSq H K v := by
    unfold weightedNormSq
    ring
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk]
  ring

/-- Cramer coefficients at the physical weights, including weights below one.
The grid may increase its second height from its raw length to any larger value. -/
theorem positive_grid_coefficients {κ H K : ℝ} {I y z : ℕ}
    (hk : 0 < κ) (hH : 1 ≤ κ*H) (hK : 1 ≤ κ*K) (hI : 0 < I)
    {v w : ℤ × ℤ} {c d : ℤ} (hdet : (latticeDet v w).natAbs = I)
    (hcoord : (2 : ℤ) • ((y : ℤ), -(z : ℤ)) = c • v + d • w) {b : ℝ}
    (hpad : Real.sqrt 2 * Real.sqrt (weightedNormSq H K w) ≤ b) :
    let a := Real.sqrt 2 * Real.sqrt (weightedNormSq H K v)
    (c.natAbs : ℝ)/b + (d.natAbs : ℝ)/a ≤ 4 * max (y:ℝ) z * κ / I := by
  intro a
  let b₀ := Real.sqrt 2 * Real.sqrt (weightedNormSq H K w)
  have raw := weightedCramer_coefficients (g := I) (I := I) (ν := 1) (e₀ := 2)
    hI (by decide) le_rfl (by decide) (by simpa using hH) (by simpa using hK) hdet hcoord
  dsimp only at raw
  rw [scaled_grid_length κ H K v hk.le, scaled_grid_length κ H K w hk.le] at raw
  simp only [Nat.cast_one, mul_one, Nat.cast_max, ← Int.cast_abs, ← Int.natCast_natAbs,
    Int.cast_natCast] at raw
  have hraw :
      (c.natAbs:ℝ) / (κ*b₀) + (d.natAbs:ℝ) / (κ*a) ≤ 4*max (y:ℝ) z / I := raw
  have hHp : 0 < H := pos_of_mul_pos_right (zero_lt_one.trans_le hH) hk.le
  have hKp : 0 < K := pos_of_mul_pos_right (zero_lt_one.trans_le hK) hk.le
  have hw : w ≠ 0 := by
    intro hz
    simp [hz,latticeDet] at hdet
    omega
  have hb₀ : 0 < b₀ := mul_pos (by positivity) (Real.sqrt_pos.mpr (weightedNormSq_pos hHp hKp hw))
  have cancel (e t : ℝ) : κ * (e/(κ*t)) = e/t := by
    rw [div_mul_eq_div_div_swap]
    exact mul_div_cancel₀ _ hk.ne'
  have hscaled := mul_le_mul_of_nonneg_left hraw hk.le
  rw [mul_add,cancel,cancel] at hscaled
  calc
    _ ≤ (c.natAbs:ℝ)/b₀ + (d.natAbs:ℝ)/a :=
      add_le_add_left (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hb₀ hpad) _
    _ ≤ _ := hscaled.trans_eq (by ring)

/-- Pad just the second height to enforce a grid product of at least two.
The reduced-basis product at physical weights pays at most (4/√3) I κ per unit of min(H,K). -/
theorem positive_grid_height_product {κ H K I l₁ l₂ : ℝ}
    (hH : 0 < H) (hK : 0 < K) (hI : 1 ≤ I)
    (hlo : 1 ≤ κ * min H K) (hhi : max H K ≤ κ)
    (ha : 1 ≤ Real.sqrt 2*l₁) (hb : 1 ≤ Real.sqrt 2*l₂)
    (hred : l₁*l₂ ≤ 2*I*H*K / Real.sqrt 3) :
    let a := Real.sqrt 2*l₁
    let b := max (Real.sqrt 2*l₂) (2/a)
    1 ≤ a ∧ 1 ≤ b ∧ 2 ≤ a*b ∧ a*b / min H K ≤ 4 / Real.sqrt 3 * I * κ := by
  intro a b
  have hap : 0 < a := zero_lt_one.trans_le ha
  have hs : 0 < min H K := lt_min hH hK
  have hr : 0 < Real.sqrt (3:ℝ) := by positivity
  have hthree := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hroot : Real.sqrt (3:ℝ) ≤ 2 := by nlinarith only [hthree,sq_nonneg (Real.sqrt 3 - 2)]
  have htwo : (2:ℝ) ≤ 4 / Real.sqrt 3 := (le_div_iff₀ hr).mpr (by linarith only [hroot])
  have hprod : a*b = max (2*(l₁*l₂)) 2 := by
    change a * max _ _ = _
    rw [mul_max_of_nonneg _ _ hap.le]
    congr 1
    · dsimp [a]
      nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
        congrArg (fun t : ℝ => t*(l₁*l₂)) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]
    · field_simp
  refine ⟨ha,hb.trans (le_max_left _ _),hprod.symm ▸ le_max_right _ _,?_⟩
  rw [hprod,div_le_iff₀ hs]
  apply max_le
  · have hcost : H*K ≤ κ * min H K := by
      rw [← min_mul_max H K, mul_comm κ]
      exact mul_le_mul_of_nonneg_left hhi hs.le
    have hI0 := zero_le_one.trans hI
    have h := mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 4/Real.sqrt 3 * I)
    calc
      _ ≤ 2*(2*I*H*K/Real.sqrt 3) := mul_le_mul_of_nonneg_left hred (by norm_num)
      _ = (4/Real.sqrt 3*I)*(H*K) := by ring
      _ ≤ _ := h.trans_eq (by ring)
  · have hIscale : 1 ≤ I * (κ*min H K) := one_le_mul_of_one_le_of_one_le hI hlo
    have h := mul_le_mul htwo hIscale (by norm_num : (0:ℝ) ≤ 1) (by positivity)
    linarith only [h]

end LiftedCongruence

#print axioms LiftedCongruence.positive_grid_coefficients
#print axioms LiftedCongruence.positive_grid_height_product
