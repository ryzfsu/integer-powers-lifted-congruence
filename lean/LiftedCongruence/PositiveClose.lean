/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import LiftedCongruence.PositiveKernelCoordinates
public import LiftedCongruence.PositiveKernelIndex
public import LiftedCongruence.PositiveKernelCutoff
public import LiftedCongruence.WeightedMonomialHeight
public import LiftedCongruence.WeightedCramer
public import LiftedCongruence.PrincipalGridContact
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

open AbcTwoNinths.Basic

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 300000 in
/-- The positive residue lattice supplies the close coefficient ceiling on the large labels. -/
theorem physical_positive_close {p A B ν x y z t : ℕ} [Fact p.Prime] {κ : ℝ} {σ u v : ℤ}
    (hp : 5 ≤ p) (hA : 2 ≤ A) (hB : 2 ≤ B) (hAp : A.Coprime p) (hBp : B.Coprime p)
    (hν : ν = 1 ∨ ν = 2) (hκ : 1 ≤ κ)
    (hind : ∀ i j : ℕ, A ^ i = B ^ j → i = 0 ∧ j = 0)
    (hAlo : Real.log p / κ ≤ Real.log A) (hBlo : Real.log p / κ ≤ Real.log B)
    (hAhi : Real.log A ≤ κ * Real.log p) (hBhi : Real.log B ≤ κ * Real.log p)
    (hx : 0 < x) (ht : 0 < t) (hfree : ¬ p ∣ t)
    (hσ : σ = -1 ∨ σ = 1) (hres : ((A : ℤ) ^ y - σ * (B : ℤ) ^ z).natAbs = t * p ^ x)
    (hlarge : 19 ≤ p ∨ 40 ≤ max A B)
    (hclose : min (Real.log A) (Real.log B) / Real.log p * max (y : ℝ) z ≤ 2 * (x : ℝ)) :
    let a := ZMod.unitOfCoprime A hAp
    let b := ZMod.unitOfCoprime B hBp
    let g := residueOrder (((if u = -1 then -1 else 1) * a) ^ ν)
      (((if v = -1 then -1 else 1) * b) ^ ν)
    max (y : ℝ) z ≤ 6000 * (ν : ℝ) ^ 2 * κ ^ 3 * g := by
  intro a b g
  let L := weightedCongruenceKernel a b 0 0
  let I := L.index
  let P := Real.log (p : ℝ)
  let Q := Real.log (A : ℝ)
  let R := Real.log (B : ℝ)
  let s := min Q R / P
  let M := max (y : ℝ) z
  let H := κ * Q / P
  let K := κ * R / P
  have hκp := zero_lt_one.trans_le hκ
  have hP : 0 < P := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hQ : 0 < Q := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have hR : 0 < R := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hA₀ : 0 < A := by omega
  have hB₀ : 0 < B := by omega
  have hH : 1 ≤ H := (one_le_div hP).2 (by
    have h := (div_le_iff₀ hκp).1 hAlo
    simpa only [mul_comm] using h)
  have hK : 1 ≤ K := (one_le_div hP).2 (by
    have h := (div_le_iff₀ hκp).1 hBlo
    simpa only [mul_comm] using h)
  obtain ⟨hI, hIg⟩ := positive_kernel_index_le_twice_signed a b u v hν
  obtain ⟨e, f, _, hspan, hdet, hprod⟩ := exists_weighted_reduced_basis L hI.ne'
    (zero_lt_one.trans_le hH) (zero_lt_one.trans_le hK)
  have hdet₀ : latticeDet e f ≠ 0 := by
    intro h
    rw [h] at hdet
    exact hI.ne' hdet.symm
  let U := positiveMonomial A B e
  let V := positiveMonomial A B f
  have hU : IsPadicPositivePrincipalUnit p U := positive_monomial_principal hA₀ hB₀ hAp hBp e e.property
  have hV : IsPadicPositivePrincipalUnit p V := positive_monomial_principal hA₀ hB₀ hAp hBp f f.property
  have hUV := positive_basis_independent hA₀ hB₀ hdet₀ (positive_integer_independent hA hB hind)
  let J := Real.sqrt 2 * Real.sqrt (weightedNormSq H K e)
  let G := Real.sqrt 2 * Real.sqrt (weightedNormSq H K f)
  let α := J / κ
  let β₀ := G / κ
  let β := max β₀ (2 / α)
  have height_bound (w : ℤ × ℤ) :
      padicRationalHeight (positiveMonomial A B w) ≤
        (Real.sqrt 2 * Real.sqrt (weightedNormSq H K w) / κ) * P := by
    have hH' : H * (P / κ) = Q := by dsimp only [H]; field_simp
    have hK' : K * (P / κ) = R := by dsimp only [K]; field_simp
    have h := weighted_monomial_height (ν := 1) hA₀ hB₀ (div_pos hP hκp)
      (zero_le_one.trans hH) (zero_le_one.trans hK)
      (by rw [hH']; simp [Q]) (by rw [hK']; simp [R]) w
    simp only [pow_one] at h
    rw [show Real.sqrt 2 * Real.sqrt (weightedNormSq H K w) / κ * P =
      (Real.sqrt 2 * Real.sqrt (weightedNormSq H K w)) * (P / κ) by ring]
    exact h
  have unit_floor {w : ℚ} {C : ℝ} (hw : IsPadicPositivePrincipalUnit p w) (hne : w ≠ 1)
      (hC : padicRationalHeight w ≤ C * P) : 1 ≤ C := by
    have hv : 0 < padicValRat p (w - 1) := hw.2.2.2.resolve_left hne
    have hv₁ : (1 : ℝ) ≤ (padicValRat p (w - 1) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ _ by omega)
    have hb := AbcTwoNinths.PolyCap.depthLtHeight hw.1 hw.2.2.1 hne
    exact le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_right hv₁ hP.le).trans (hb.le.trans hC)) hP
  have hU₁ : U ≠ 1 := by
    intro h
    have he := (hUV 1 0 (by simp [U, h])).1
    omega
  have hV₁ : V ≠ 1 := by
    intro h
    have he := (hUV 0 1 (by simp [V, h])).2
    omega
  have hα : 1 ≤ α := unit_floor hU hU₁ (height_bound e)
  have hβ₀ : 1 ≤ β₀ := unit_floor hV hV₁ (height_bound f)
  have hβ : 1 ≤ β := hβ₀.trans (le_max_left _ _)
  have hαp := zero_lt_one.trans_le hα
  have hβp := zero_lt_one.trans_le hβ
  have hβ₀p := zero_lt_one.trans_le hβ₀
  have hS : α * β = max (α * β₀) 2 := by
    rw [show β = max β₀ (2 / α) from rfl, mul_max_of_nonneg _ _ hαp.le,
      mul_comm α (2 / α), div_mul_cancel₀ _ hαp.ne']
  have hs : 0 < s := div_pos (lt_min hQ hR) hP
  have hsκ : 1 ≤ κ * s := by
    have hQR := le_min hAlo hBlo
    have hh := (div_le_iff₀ hκp).1 hQR
    dsimp only [s]
    rw [← mul_div_assoc]
    exact (one_le_div hP).2 (by simpa only [mul_comm] using hh)
  have hSprice : α * β / s ≤ 4 / Real.sqrt 3 * (I : ℝ) * κ := by
    apply (div_le_iff₀ hs).2
    rw [hS]
    have hroot : 0 < Real.sqrt (3 : ℝ) := by positivity
    have hI₁ : (1 : ℝ) ≤ I := by exact_mod_cast hI
    have hMax : max Q R / P ≤ κ := (div_le_iff₀ hP).2 (max_le hAhi hBhi)
    apply max_le
    · have hlength : J * G ≤ 4 * (I : ℝ) * H * K / Real.sqrt 3 := by
        have heq : J * G = 2 * (Real.sqrt (weightedNormSq H K e) *
            Real.sqrt (weightedNormSq H K f)) := by
          dsimp only [J, G]
          have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
          linear_combination Real.sqrt (weightedNormSq H K e) *
            Real.sqrt (weightedNormSq H K f) * h
        rw [heq]
        exact (mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by
          change 2 * (2 * (I : ℝ) * H * K / Real.sqrt 3) = _
          ring)
      have hbase : α * β₀ ≤ (4 / Real.sqrt 3 * (I : ℝ)) * (s * (max Q R / P)) := by
        change J / κ * (G / κ) ≤ _
        have heq : s * (max Q R / P) = Q * R / P ^ 2 := by
          dsimp only [s]
          rw [div_mul_div_comm, min_mul_max]
          ring
        rw [heq, div_mul_div_comm]
        apply (div_le_iff₀ (mul_pos hκp hκp)).2
        convert hlength using 1
        dsimp only [H, K]
        ring
      exact hbase.trans (by
        have h := mul_le_mul_of_nonneg_left hMax (show 0 ≤ 4 / Real.sqrt 3 * (I : ℝ) * s by positivity)
        convert h using 1 <;> ring)
    · have hroot₂ : Real.sqrt (3 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hfour : 2 ≤ 4 / Real.sqrt (3 : ℝ) := (le_div_iff₀ hroot).2 (by linarith)
      calc
        2 ≤ 4 / Real.sqrt (3 : ℝ) := hfour
        _ ≤ (4 / Real.sqrt 3) * ((I : ℝ) * (κ * s)) :=
          le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hI₁ hsκ)
        _ = _ := by ring
  obtain ⟨hpMem, hpDepth⟩ := physical_positive_kernel_contact (by omega : 2 < p)
    hAp hBp hx ht hfree hσ hres
  let w : L := ⟨_, hpMem⟩
  obtain ⟨c, d, hcd⟩ := hspan w
  have hcoord : (2 : ℤ) • ((y : ℤ), -(z : ℤ)) = c • (e : ℤ × ℤ) + d • (f : ℤ × ℤ) :=
    congrArg Subtype.val hcd
  rw [hcoord, positive_monomial_coordinates hA₀ hB₀] at hpDepth
  have hnonzero : c ≠ 0 ∨ d ≠ 0 := by
    by_contra! hzero
    simp only [hzero.1, hzero.2, zpow_zero, one_mul, sub_self, padicValRat.zero] at hpDepth
    omega
  have hGrid := principal_grid_contact hp hU hV hUV hnonzero hα hβ
    (hS.symm ▸ le_max_right _ _) (height_bound e)
    ((height_bound f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hP.le))
  rw [hpDepth, Int.cast_natCast] at hGrid
  let E := (c.natAbs : ℝ) / β + (d.natAbs : ℝ) / α
  have hE : 0 < E := by
    rcases hnonzero with hc | hd
    · exact add_pos_of_pos_of_nonneg (div_pos (by exact_mod_cast Int.natAbs_pos.mpr hc) hβp) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (div_pos (by exact_mod_cast Int.natAbs_pos.mpr hd) hαp)
  have hEprice : E ≤ 4 * M * κ / (I : ℝ) := by
    have hbase := weightedCramer_coefficients hI (ν := 1) (by decide) le_rfl
      (by decide : (2 : ℕ) ≤ 2) (by simpa using hH) (by simpa using hK) hdet hcoord
    dsimp only at hbase
    have hbase' : (c.natAbs : ℝ) / G + (d.natAbs : ℝ) / J ≤ 4 * M / (I : ℝ) := by
      simpa only [M, J, G, Nat.cast_one, mul_one, Nat.cast_max, ← Int.cast_abs,
        ← Int.natCast_natAbs, Int.cast_natCast] using hbase
    calc
      E ≤ (c.natAbs : ℝ) / β₀ + (d.natAbs : ℝ) / α :=
        add_le_add_left (div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) c.natAbs)
          hβ₀p (show β₀ ≤ β from le_max_left _ _)) _
      _ = ((c.natAbs : ℝ) / G + (d.natAbs : ℝ) / J) * κ := by
        dsimp only [α, β₀]
        rw [add_mul, div_div_eq_mul_div, div_div_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
      _ ≤ (4 * M / (I : ℝ)) * κ := mul_le_mul_of_nonneg_right hbase' hκp.le
      _ = _ := by rw [div_mul_eq_mul_div]
  have hT : unboundedD p c.natAbs d.natAbs α β ≤
      max 4 (Real.log (4 * Real.exp 2 * M * κ / (I : ℝ)) / P) := by
    apply max_le_max_left
    apply div_le_div_of_nonneg_right _ hP.le
    have h := Real.log_le_log (mul_pos (Real.exp_pos 2) hE)
      (mul_le_mul_of_nonneg_left hEprice (Real.exp_nonneg 2))
    rw [Real.log_mul (Real.exp_pos 2).ne' hE.ne', Real.log_exp] at h
    convert h using 2
    ring
  exact positive_kernel_large_labels hp hA hB (by omega) hκ hAhi hBhi hlarge
    (by exact_mod_cast hI) (by exact_mod_cast hIg) hclose hSprice
    ((by norm_num : (0 : ℝ) ≤ 4).trans (le_max_left _ _)) hT hGrid

end LiftedCongruence

#print axioms LiftedCongruence.physical_positive_close
