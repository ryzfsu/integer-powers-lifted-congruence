/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import LiftedCongruence.MainFromClose
public import LiftedCongruence.PositiveClose
import IntegerBoxClose
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 90000 in
theorem close_coefficient_ceiling : CloseCoefficientCeiling := by
  unfold CloseCoefficientCeiling
  intro p A B ν κ σ u v hp hAp hBp P Q R α β g hp5 hA hB hind hκ hQlo hQhi hRlo hRhi hσ _ _
    hν x y z t hx hy hz ht hfree _ hres hclose
  let : Fact p.Prime := ⟨hp⟩
  by_cases hlarge : 19 ≤ p ∨ 40 ≤ max A B
  · exact physical_positive_close (u := u) (v := v) hp5 hA hB hAp hBp hν hκ hind
      hQlo hRlo hQhi hRhi hx ht hfree hσ hres hlarge hclose
  · have hp17 : p ≤ 17 := by
      have hp18 : p < 19 := lt_of_not_ge (fun h => hlarge (Or.inl h))
      have hne : p ≠ 18 := fun h => (by decide : ¬ Nat.Prime 18) (h ▸ hp)
      omega
    have hAB : max A B < 40 := lt_of_not_ge (fun h => hlarge (Or.inr h))
    have hM := (integer_box_small_labels hp hp5 hp17 hA hB
      ((le_max_left A B).trans_lt hAB) ((le_max_right A B).trans_lt hAB)
      hAp hBp hind hy hz hσ hres hclose).2
    have hM' : max (y : ℝ) z ≤ 950 := by
      rw [← Nat.cast_max]
      exact_mod_cast hM.le
    have hν₁ : (1 : ℝ) ≤ ν := by exact_mod_cast (show 1 ≤ ν by omega)
    have hg₁ : (1 : ℝ) ≤ g := by
      have hg : 0 < g := Nat.card_pos
      exact_mod_cast hg
    have hprod := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hν₁) (one_le_pow₀ (n := 3) hκ)) hg₁
    nlinarith only [hM', hprod]

set_option maxHeartbeats 20000 in
/-- The main lifted congruence theorem for signed powers. -/
theorem main : MainStatement :=
  main_of_close_coefficient_ceiling close_coefficient_ceiling

/-- The squared presentation is compatible with every exponent parity. -/
theorem squared_presentation_compatible {σ u v : ℤ} {y z : ℕ}
    (hσ : σ = -1 ∨ σ = 1) (hu : u = -1 ∨ u = 1) (hv : v = -1 ∨ v = 1) :
    (σ * u ^ y * v ^ z) ^ 2 = 1 := by
  have hσ₂ : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hu₂ : u ^ 2 = 1 := by rcases hu with rfl | rfl <;> norm_num
  have hv₂ : v ^ 2 = 1 := by rcases hv with rfl | rfl <;> norm_num
  have huy : (u ^ y) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm y 2, pow_mul, hu₂, one_pow]
  have hvz : (v ^ z) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm z 2, pow_mul, hv₂, one_pow]
  simp only [mul_pow, hσ₂, huy, hvz, one_mul]

/-- If the target residue has no positive hit, the ray alternative is
impossible. Apply this to the first conjunct of `LiftedCongruence.main` at a solution. -/
theorem shallow_of_no_sign_hit {p a b h j x y z : ℕ} {σ : ℤ}
    (α β : (ZMod p)ˣ) :
    let signHit := fun n : ℕ =>
      (α ^ a * (β ^ b)⁻¹) ^ n = (if σ = -1 then (-1 : (ZMod p)ˣ) else 1)
    (x < j ∨ ∃ n : ℕ, 0 < n ∧ y = n * a ∧ z = n * b ∧
      h ∣ n ∧ x = j + padicValNat p (n / h) ∧ signHit n) →
    (∀ n : ℕ, 0 < n → ¬ signHit n) → x < j := by
  dsimp only
  intro hAlternative hNoHit
  rcases hAlternative with hShallow | ⟨n, hn, _, _, _, _, hHit⟩
  · exact hShallow
  · exact (hNoHit n hn hHit).elim

end LiftedCongruence

#print axioms LiftedCongruence.main
#print axioms LiftedCongruence.squared_presentation_compatible
#print axioms LiftedCongruence.shallow_of_no_sign_hit
