/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import LiftedCongruence.WeightedKernelBasis
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false

set_option maxHeartbeats 65000 in
set_option profiler true in
theorem weightedDet_le_length_product (H₁ H₂ : ℝ) (h₁ : 0 < H₁) (h₂ : 0 < H₂)
    (v w : ℤ × ℤ) :
    (latticeDet v w).natAbs * H₁ * H₂ ≤
      Real.sqrt (weightedNormSq H₁ H₂ v) * Real.sqrt (weightedNormSq H₁ H₂ w) := by
  have hNorm (a : ℤ × ℤ) : 0 ≤ weightedNormSq H₁ H₂ a :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  let D := H₁ * H₂ * (latticeDet v w : ℝ)
  have hAbs : |D| = (latticeDet v w).natAbs * H₁ * H₂ := by
    dsimp only [D]
    rw [abs_mul, abs_mul, abs_of_pos h₁, abs_of_pos h₂, ← Int.cast_abs, ← Nat.cast_natAbs]
    ring
  have hGram : D ^ 2 + weightedDot H₁ H₂ v w ^ 2 =
      weightedNormSq H₁ H₂ v * weightedNormSq H₁ H₂ w := by
    dsimp only [D, latticeDet, weightedDot, weightedNormSq]
    push_cast
    ring
  rw [← hAbs]
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [sq_abs]
  conv_rhs => rw [mul_pow, Real.sq_sqrt (hNorm v), Real.sq_sqrt (hNorm w)]
  rw [← hGram]
  exact le_add_of_nonneg_right (sq_nonneg _)

set_option maxHeartbeats 80000 in
set_option profiler true in
/-- Cramer's rule in the scaled lattice, with the physical vector's length on the right. -/
theorem weightedCramer_length {H₁ H₂ : ℝ} (h₁ : 0 < H₁) (h₂ : 0 < H₂)
    {I : ℕ} (hI : 0 < I) {v w z : ℤ × ℤ}
    (hDet : (latticeDet v w).natAbs = I) {c₁ c₂ : ℤ}
    (hCoord : z = c₁ • v + c₂ • w) :
    let l₁ := Real.sqrt (weightedNormSq H₁ H₂ v)
    let l₂ := Real.sqrt (weightedNormSq H₁ H₂ w)
    let lz := Real.sqrt (weightedNormSq H₁ H₂ z)
    |(c₁ : ℝ)| / (Real.sqrt 2 * l₂) + |(c₂ : ℝ)| / (Real.sqrt 2 * l₁)
      ≤ Real.sqrt 2 * lz / ((I : ℝ) * H₁ * H₂) := by
  intro l₁ l₂ lz
  have hDetNz : (latticeDet v w).natAbs ≠ 0 := by rw [hDet]; exact hI.ne'
  have hv : v ≠ 0 := fun hz ↦ hDetNz (by simp [hz, latticeDet])
  have hw : w ≠ 0 := fun hz ↦ hDetNz (by simp [hz, latticeDet])
  have hl₁ : 0 < l₁ := Real.sqrt_pos.2 (weightedNormSq_pos h₁ h₂ hv)
  have hl₂ : 0 < l₂ := Real.sqrt_pos.2 (weightedNormSq_pos h₁ h₂ hw)
  let D : ℝ := (I : ℝ) * H₁ * H₂
  have hD : 0 < D := mul_pos (mul_pos (Nat.cast_pos.mpr hI) h₁) h₂
  have hScale : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hDet₁ : latticeDet z w = c₁ * latticeDet v w := by
    rw [hCoord]
    change ((c₁ * v.1 + c₂ * w.1) * w.2 - (c₁ * v.2 + c₂ * w.2) * w.1) = _
    unfold latticeDet
    ring
  have hDet₂ : latticeDet v z = c₂ * latticeDet v w := by
    rw [hCoord]
    change (v.1 * (c₁ * v.2 + c₂ * w.2) - v.2 * (c₁ * v.1 + c₂ * w.1)) = _
    unfold latticeDet
    ring
  have hRewrite (d c : ℤ) (hd : d = c * latticeDet v w) :
      (d.natAbs : ℝ) * H₁ * H₂ = |(c : ℝ)| * D := by
    rw [hd, Int.natAbs_mul, hDet, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
    unfold D
    ring
  have hc₁ : |(c₁ : ℝ)| * D ≤ lz * l₂ := by
    rw [← hRewrite _ _ hDet₁]
    exact weightedDet_le_length_product H₁ H₂ h₁ h₂ z w
  have hc₂ : |(c₂ : ℝ)| * D ≤ lz * l₁ := by
    rw [← hRewrite _ _ hDet₂, mul_comm lz l₁]
    exact weightedDet_le_length_product H₁ H₂ h₁ h₂ v z
  have hCancel (c : ℤ) (l : ℝ) (hl : 0 < l) (hc : |(c : ℝ)| * D ≤ lz * l) :
      |(c : ℝ)| / (Real.sqrt 2 * l) ≤ lz / (Real.sqrt 2 * D) := by
    apply (div_le_div_iff₀ (mul_pos hScale hl) (mul_pos hScale hD)).mpr
    calc
      _ = Real.sqrt 2 * (|(c : ℝ)| * D) := by ring
      _ ≤ Real.sqrt 2 * (lz * l) := mul_le_mul_of_nonneg_left hc hScale.le
      _ = _ := by ring
  calc
    _ ≤ lz / (Real.sqrt 2 * D) + lz / (Real.sqrt 2 * D) :=
      add_le_add (hCancel c₁ l₂ hl₂ hc₁) (hCancel c₂ l₁ hl₁ hc₂)
    _ = Real.sqrt 2 * lz / D := by
      field_simp [hD.ne', hScale.ne']
      linear_combination -lz * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))

set_option maxHeartbeats 90000 in
set_option profiler true in
/-- The coefficient sum for the signed exponent vector. -/
theorem weightedCramer_coefficients {H₁ H₂ : ℝ} {g I ν e₀ y z : ℕ}
    (hg : 0 < g) (hν : 0 < ν) (hIndex : g ≤ I) (hMult : e₀ ≤ 2)
    (h₁ : (ν : ℝ) ≤ H₁) (h₂ : (ν : ℝ) ≤ H₂)
    {v w : ℤ × ℤ} (hDet : (latticeDet v w).natAbs = I)
    {c₁ c₂ : ℤ} (hCoord : (e₀ : ℤ) • ((y : ℤ), -(z : ℤ)) = c₁ • v + c₂ • w) :
    let M := max y z
    let A' := Real.sqrt 2 * Real.sqrt (weightedNormSq H₁ H₂ v)
    let B' := Real.sqrt 2 * Real.sqrt (weightedNormSq H₁ H₂ w)
    |(c₁ : ℝ)| / B' + |(c₂ : ℝ)| / A' ≤ 4 * (M : ℝ) / ((g : ℝ) * ν) := by
  intro M A' B'
  have hνPos : 0 < (ν : ℝ) := Nat.cast_pos.mpr hν
  have h₁Pos : 0 < H₁ := hνPos.trans_le h₁
  have h₂Pos : 0 < H₂ := hνPos.trans_le h₂
  have hI : 0 < I := hg.trans_le hIndex
  have hIPos : 0 < (I : ℝ) := Nat.cast_pos.mpr hI
  have hgPos : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  have hMin : (ν : ℝ) ≤ min H₁ H₂ := le_min h₁ h₂
  have hMinPos : 0 < min H₁ H₂ := hνPos.trans_le hMin
  have hMax : 0 < max H₁ H₂ := h₁Pos.trans_le (le_max_left _ _)
  have hY : (y : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_max_left y z)
  have hZ : (z : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_max_right y z)
  have hMSq (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 :=
    pow_le_pow_left₀ ha hab 2
  have hVector :
      Real.sqrt (weightedNormSq H₁ H₂ ((e₀ : ℤ) • ((y : ℤ), -(z : ℤ)))) ≤
        (e₀ : ℝ) * M * Real.sqrt (H₁ ^ 2 + H₂ ^ 2) := by
    rw [weightedNormSq_zsmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    push_cast
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hSquareY := mul_le_mul_of_nonneg_left (hMSq (y : ℝ) M (by positivity) hY)
      (sq_nonneg H₁)
    have hSquareZ := mul_le_mul_of_nonneg_left (hMSq (z : ℝ) M (by positivity) hZ)
      (sq_nonneg H₂)
    unfold weightedNormSq
    push_cast
    nlinarith only [hSquareY, hSquareZ]
  have hDiagonal : Real.sqrt (H₁ ^ 2 + H₂ ^ 2) ≤ Real.sqrt 2 * max H₁ H₂ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hMax₁ := hMSq H₁ _ h₁Pos.le (le_max_left H₁ H₂)
    have hMax₂ := hMSq H₂ _ h₂Pos.le (le_max_right H₁ H₂)
    linarith only [hMax₁, hMax₂]
  have hArea : 0 < (I : ℝ) * H₁ * H₂ := mul_pos (mul_pos hIPos h₁Pos) h₂Pos
  have hSqrtTwo : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  calc
    _ ≤ Real.sqrt 2 * Real.sqrt (weightedNormSq H₁ H₂ ((e₀ : ℤ) • ((y : ℤ), -(z : ℤ)))) /
        ((I : ℝ) * H₁ * H₂) := weightedCramer_length h₁Pos h₂Pos hI hDet hCoord
    _ ≤ Real.sqrt 2 * ((e₀ : ℝ) * M * Real.sqrt (H₁ ^ 2 + H₂ ^ 2)) /
        ((I : ℝ) * H₁ * H₂) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hVector hSqrtTwo) hArea.le
    _ ≤ Real.sqrt 2 * ((e₀ : ℝ) * M * (Real.sqrt 2 * max H₁ H₂)) / ((I : ℝ) * H₁ * H₂) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hDiagonal (by positivity)) hSqrtTwo) hArea.le
    _ = (2 * (e₀ : ℝ) * M * max H₁ H₂) / ((I : ℝ) * H₁ * H₂) := by
      congr 1
      calc
        _ = Real.sqrt 2 ^ 2 * (e₀ : ℝ) * M * max H₁ H₂ := by ring
        _ = _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    _ = 2 * (e₀ : ℝ) * M / ((I : ℝ) * min H₁ H₂) := by
      rw [mul_assoc (I : ℝ), ← min_mul_max H₁ H₂, ← mul_assoc (I : ℝ)]
      exact mul_div_mul_right _ _ hMax.ne'
    _ ≤ 4 * (M : ℝ) / ((I : ℝ) * min H₁ H₂) := by
      have he : (e₀ : ℝ) ≤ 2 := by exact_mod_cast hMult
      apply div_le_div_of_nonneg_right _ (mul_nonneg hIPos.le hMinPos.le)
      calc
        _ ≤ 2 * (2 : ℝ) * M := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left he (by norm_num)) (Nat.cast_nonneg _)
        _ = _ := by ring
    _ ≤ 4 * (M : ℝ) / ((g : ℝ) * ν) := by
      apply div_le_div_of_nonneg_left (by positivity) (mul_pos hgPos hνPos)
      exact mul_le_mul (by exact_mod_cast hIndex) hMin hνPos.le hIPos.le

end LiftedCongruence

#print axioms LiftedCongruence.weightedDet_le_length_product
#print axioms LiftedCongruence.weightedCramer_length
#print axioms LiftedCongruence.weightedCramer_coefficients
