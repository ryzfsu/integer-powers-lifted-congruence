/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import LiftedCongruence.MainFromCeiling
public import LiftedCongruence.WideSumCeiling
public import LiftedCongruence.LaurentWideDifference
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

/-- The close-range coefficient bound for the signed equation. -/
def CloseCoefficientCeiling : Prop :=
  ∀ (p A B ν : ℕ) (κ : ℝ) (σ u v : ℤ) (hp : p.Prime)
    (hAp : A.Coprime p) (hBp : B.Coprime p),
    letI : Fact p.Prime := ⟨hp⟩
    let P := Real.log (p : ℝ)
    let Q := Real.log (A : ℝ)
    let R := Real.log (B : ℝ)
    let αu := ((if u = -1 then (-1 : (ZMod p)ˣ) else 1) * ZMod.unitOfCoprime A hAp) ^ ν
    let βv := ((if v = -1 then (-1 : (ZMod p)ˣ) else 1) * ZMod.unitOfCoprime B hBp) ^ ν
    let g := residueOrder αu βv
    5 ≤ p → 2 ≤ A → 2 ≤ B →
    (∀ r s : ℕ, A ^ r = B ^ s → r = 0 ∧ s = 0) →
    1 ≤ κ → P / κ ≤ Q → Q ≤ κ * P → P / κ ≤ R → R ≤ κ * P →
    (σ = -1 ∨ σ = 1) → (u = -1 ∨ u = 1) → (v = -1 ∨ v = 1) →
    (ν = 1 ∨ ν = 2) →
    ∀ (x y z t : ℕ), 0 < x → 0 < y → 0 < z → 1 ≤ t → (¬ p ∣ t) →
      (σ * u ^ y * v ^ z) ^ ν = 1 →
      ((A : ℤ) ^ y - σ * (B : ℤ) ^ z).natAbs = t * p ^ x →
      min Q R / P * max (y : ℝ) z ≤ 2 * (x : ℝ) →
      max (y : ℝ) z ≤ 6000 * (ν : ℝ) ^ 2 * κ ^ 3 * (g : ℝ)

set_option maxHeartbeats 100000 in
/-- Assemble the coefficient bound from the close-range estimate. -/
theorem coefficient_ceiling_of_close (hClose : CloseCoefficientCeiling) : CoefficientCeiling := by
  unfold CoefficientCeiling
  intro p A B a b ν κ budget σ u v hp hAp hBp P Q R α β αu βv g Z C D K M₀ hp5 hA hB hind ha hb hab
    hκ hBudget hQlo hQhi hRlo hRhi hσ hu hv hν x y z t hx hy hz ht hcap hfree hcompat hres
  have hP : 0 < P := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hZ : 10 ≤ Z := by
    dsimp only [Z]
    split
    · exact le_rfl
    · exact le_max_left _ _
  have hcapClose : 6000 * (ν : ℝ) ^ 2 * κ ^ 3 * (g : ℝ) ≤ C * (g : ℝ) := by
    have hZsq : 100 ≤ Z ^ 2 := by
      simpa only [show (10 : ℝ) ^ (2 : ℕ) = 100 by norm_num] using
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hZ 2
    have hκ₀ : 0 ≤ κ := zero_le_one.trans hκ
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hZsq (show 0 ≤ 60 * (ν : ℝ) ^ 2 * κ ^ 3 by positivity))
      (Nat.cast_nonneg (α := ℝ) g)
    convert h using 1
    ring
  rw [Nat.cast_max]
  refine coefficient_ceiling_of_branches (closeCap := C * (g : ℝ))
    (diffCap := 4 * K * (1 + Real.log (2 * K)))
    (by omega) (by omega) (by omega) ht (zero_lt_one.trans_le hκ)
    hQlo hRlo hcap hres hσ ?_ ?_
  · intro hclose
    exact (hClose p A B ν κ σ u v hp hAp hBp hp5 hA hB hind hκ
      hQlo hQhi hRlo hRhi hσ hu hv hν x y z t hx hy hz ht hfree hcompat hres hclose).trans hcapClose
  · intro hdiff hwide
    have hwide' : 2 * (x : ℝ) * P < min Q R * max (y : ℝ) z := by
      rw [div_mul_eq_mul_div] at hwide
      exact (lt_div_iff₀ hP).1 hwide
    have heq : ((A : ℤ) ^ y - (B : ℤ) ^ z).natAbs = t * p ^ x := by
      simpa only [hdiff, one_mul] using hres
    exact laurent_le_frozen_difference_cap hκ hBudget hP.le
      (laurent_wide_difference hA hB hp5 hind hy hz hκ hBudget hQlo hRlo hQhi hRhi heq hcap hwide')

set_option maxHeartbeats 20000 in
/-- The main theorem follows from the close-range coefficient bound. -/
theorem main_of_close_coefficient_ceiling (hClose : CloseCoefficientCeiling) : MainStatement :=
  main_of_coefficient_ceiling (coefficient_ceiling_of_close hClose)

end LiftedCongruence

#print axioms LiftedCongruence.coefficient_ceiling_of_close
#print axioms LiftedCongruence.main_of_close_coefficient_ceiling
