/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import LiftedCongruence.Statement
public import LiftedCongruence.Assembly
public import LiftedCongruence.RayAlternative
public import LiftedCongruence.SignedPresentation
public import LiftedCongruence.LiftedResidualHeight
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 50000 in
private theorem sign_pow_cases {e : ℤ} (he : e = -1 ∨ e = 1) (n : ℕ) :
    e ^ n = -1 ∨ e ^ n = 1 := by
  induction n with
  | zero => exact Or.inr (pow_zero _)
  | succ n ih =>
    rw [pow_succ]
    rcases ih with ih | ih <;> rcases he with he | he <;> rw [ih, he] <;> norm_num

set_option maxHeartbeats 70000 in
private theorem signed_natAbs (A : ℕ) {u : ℤ} (hu : u = -1 ∨ u = 1) (ν r : ℕ) :
    (((u * (A : ℤ)) ^ ν) ^ r).natAbs = A ^ (ν * r) := by
  rw [Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast, pow_mul]
  rcases hu with rfl | rfl <;> simp

set_option maxHeartbeats 80000 in
private theorem signed_residue_eq {p A ν : ℕ} (hAp : A.Coprime p) {u : ℤ}
    (hu : u = -1 ∨ u = 1) :
    ((((if u = -1 then (-1 : (ZMod p)ˣ) else 1) * ZMod.unitOfCoprime A hAp) ^ ν :
      (ZMod p)ˣ) : ZMod p) = ((((u * (A : ℤ)) ^ ν : ℤ)) : ZMod p) := by
  rcases hu with rfl | rfl <;> simp

/-- The coefficient bound needed to assemble the main theorem. -/
def CoefficientCeiling : Prop :=
  ∀ (p A B a b ν : ℕ) (κ cofactorBudget : ℝ) (σ u v : ℤ) (hp : p.Prime)
    (hAp : A.Coprime p) (hBp : B.Coprime p),
    letI : Fact p.Prime := ⟨hp⟩
    let P := Real.log (p : ℝ)
    let Q := Real.log (A : ℝ)
    let R := Real.log (B : ℝ)
    let α := ZMod.unitOfCoprime A hAp
    let β := ZMod.unitOfCoprime B hBp
    let αu := ((if u = -1 then (-1 : (ZMod p)ˣ) else 1) * α) ^ ν
    let βv := ((if v = -1 then (-1 : (ZMod p)ˣ) else 1) * β) ^ ν
    let g := residueOrder αu βv
    let Z : ℝ :=
      if 12000 * Real.exp 1 * (ν : ℝ) ^ 2 * κ ^ 3 < (p : ℝ) ^ 9 then 10
      else max 10 (2 + 2 * Real.log (120 * Real.exp 1 * (ν : ℝ) ^ 2 * κ ^ 3))
    let C := 60 * (ν : ℝ) ^ 2 * κ ^ 3 * Z ^ 2
    let D := (14 : ℝ) / 10 * 30 ^ (5 : ℕ) * (2 : ℝ) ^ (9 / 2 : ℝ)
    let K := κ * cofactorBudget + D * κ ^ 3 * P
    let M₀ := if σ = -1 then max (C * (g : ℝ)) (2 * κ * cofactorBudget)
      else max (C * (g : ℝ)) (4 * K * (1 + Real.log (2 * K)))
    5 ≤ p → 2 ≤ A → 2 ≤ B →
    (∀ r s : ℕ, A ^ r = B ^ s → r = 0 ∧ s = 0) →
    0 < a → 0 < b → a.Coprime b →
    1 ≤ κ → 1 ≤ cofactorBudget →
    P / κ ≤ Q → Q ≤ κ * P → P / κ ≤ R → R ≤ κ * P →
    (σ = -1 ∨ σ = 1) → (u = -1 ∨ u = 1) → (v = -1 ∨ v = 1) →
    (ν = 1 ∨ ν = 2) →
    ∀ (x y z t : ℕ), 0 < x → 0 < y → 0 < z →
      1 ≤ t → (t : ℝ) ≤ (p : ℝ) ^ cofactorBudget → (¬ p ∣ t) →
      (σ * u ^ y * v ^ z) ^ ν = 1 →
      ((A : ℤ) ^ y - σ * (B : ℤ) ^ z).natAbs = t * p ^ x →
      ((max y z : ℕ) : ℝ) ≤ M₀

set_option maxHeartbeats 250000 in
/-- The full frozen proposition follows from its exponent-ceiling provider. -/
theorem main_of_coefficient_ceiling (provider : CoefficientCeiling) : MainStatement := by
  unfold MainStatement
  intro p A B a b ν κ cofactorBudget σ u v hp hAp hBp P Q R U V α β αu βv g d₀ m h j Z C D K M₀ signHit
  let : Fact p.Prime := ⟨hp⟩
  intro hp5 hA hB hind ha hb hab hκ hBudget hQlo hQhi hRlo hRhi hσ hu hv hν hgate x y z t hx hy hz ht
    hcap hfree hcompat hres
  have hM := provider p A B a b ν κ cofactorBudget σ u v hp hAp hBp hp5 hA hB hind
    ha hb hab hκ hBudget hQlo hQhi hRlo hRhi hσ hu hv hν x y z t hx hy hz ht hcap hfree hcompat hres
  have hpodd := hp.odd_of_ne_two (by omega)
  have hνpos : 0 < ν := by omega
  have hh : 0 < h := orderOf_pos _
  have hUcast : (αu : ZMod p) = (U : ZMod p) := signed_residue_eq hAp hu
  have hVcast : (βv : ZMod p) = (V : ZMod p) := signed_residue_eq hBp hv
  have hAp' : ¬ p ∣ A := hp.coprime_iff_not_dvd.mp hAp.symm
  have hBp' : ¬ p ∣ B := hp.coprime_iff_not_dvd.mp hBp.symm
  have hUunit : ¬ (p : ℤ) ∣ U := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hUcast]
    exact Units.ne_zero _
  have hVunit : ¬ (p : ℤ) ∣ V := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hVcast]
    exact Units.ne_zero _
  have hUf : ∀ n > 0, U ^ n - 1 ≠ 0 := by
    intro n hn he
    have hAeq := congrArg Int.natAbs (sub_eq_zero.mp he)
    rw [show (U ^ n).natAbs = A ^ (ν * n) from signed_natAbs A hu ν n] at hAeq
    change A ^ (ν * n) = 1 at hAeq
    have hgreater : 1 < A ^ (ν * n) := (by omega : 1 < A).trans_le
      (Nat.le_self_pow (Nat.mul_pos hνpos hn).ne' A)
    exact hgreater.ne' hAeq
  have hVf : ∀ n > 0, V ^ n - 1 ≠ 0 := by
    intro n hn he
    have hBeq := congrArg Int.natAbs (sub_eq_zero.mp he)
    rw [show (V ^ n).natAbs = B ^ (ν * n) from signed_natAbs B hv ν n] at hBeq
    change B ^ (ν * n) = 1 at hBeq
    have hgreater : 1 < B ^ (ν * n) := (by omega : 1 < B).trans_le
      (Nat.le_self_pow (Nat.mul_pos hνpos hn).ne' B)
    exact hgreater.ne' hBeq
  have hdir_ne : U ^ (a * h) - V ^ (b * h) ≠ 0 := by
    intro he
    have habs := congrArg Int.natAbs (sub_eq_zero.mp he)
    rw [show (U ^ (a * h)).natAbs = A ^ (ν * (a * h)) from signed_natAbs A hu ν _,
      show (V ^ (b * h)).natAbs = B ^ (ν * (b * h)) from signed_natAbs B hv ν _] at habs
    exact (Nat.mul_pos hνpos (Nat.mul_pos ha hh)).ne' (hind _ _ habs).1
  have hpointVal : padicValInt p (U ^ y - V ^ z) = x := by
    have hXp : ¬ (p : ℤ) ∣ (A : ℤ) ^ y := by
      intro hd
      apply hAp'
      exact hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by simpa only [Nat.cast_pow] using hd))
    have hval := signed_presentation_valuation (by omega : 2 < p) hx ht hσ
      (sign_pow_cases hu y) (sign_pow_cases hv z) hν hcompat hXp hfree hres
    simpa only [U, V, mul_pow, ← pow_mul, Nat.mul_comm ν y, Nat.mul_comm ν z] using hval
  have hpoint_ne : U ^ y - V ^ z ≠ 0 := by
    intro he
    rw [he, padicValInt.zero] at hpointVal
    exact hx.ne' hpointVal.symm
  have hAlternative := ray_alternative αu βv hUcast hVcast hpodd ha hy hab hUunit hVunit
    hUf hVf hpoint_ne hpointVal M₀ (by simpa only [Nat.cast_max] using hM) hdir_ne
    (by simpa only [m, Nat.cast_max] using hgate)
  have hXne : A ^ (a * h) ≠ B ^ (b * h) := fun hd =>
    (Nat.mul_pos ha hh).ne' (hind _ _ hd).1
  have hXp : ¬ p ∣ A ^ (a * h) := fun hd => hAp' (hp.dvd_of_dvd_pow hd)
  have hpDvd : (p : ℤ) ^ j ∣ U ^ (a * h) - V ^ (b * h) := padicValInt_dvd _
  have hDvd : (p : ℤ) ^ j ∣
      (u ^ (a * h) * (A ^ (a * h) : ℕ)) ^ ν -
        (v ^ (b * h) * (B ^ (b * h) : ℕ)) ^ ν := by
    simpa only [U, V, Nat.cast_pow, mul_pow, ← pow_mul, Nat.mul_comm ν (a * h),
      Nat.mul_comm ν (b * h)] using hpDvd
  have hPower := lifted_residual_power_le (by omega : 2 < p) hXne
    (pow_pos (by omega : 0 < A) _) (pow_pos (by omega : 0 < B) _) hXp
    (sign_pow_cases hu _) (sign_pow_cases hv _) hν hDvd
  have hHeight := lifted_residual_log_le hp.pos (by omega : 0 < A) (by omega : 0 < B) hPower
  exact assemble_point (g := g) hp5 hA hB hAp hBp ha hb hh hx ht hσ hfree hres hκ
    hBudget hQlo hQhi hRlo hRhi hcap (by simpa only [Nat.cast_max] using hHeight) hAlternative

end LiftedCongruence

#print axioms LiftedCongruence.main_of_coefficient_ceiling
