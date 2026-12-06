/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import LiftedCongruence.SignedPresentation
public import LiftedCongruence.SignedRatioDepth
public import LiftedCongruence.WeightedKernelBasis
public import AbcTwoNinths.Paper.S2_PolyCap.FactorizationMonomialPowers
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

open AbcTwoNinths.Basic

set_option autoImplicit false
set_option warningAsError true

/-- Evaluate an integral exponent pair on the positive rational bases. -/
def positiveMonomial (A B : ℕ) (v : ℤ × ℤ) : ℚ :=
  (A : ℚ) ^ v.1 * (B : ℚ) ^ v.2

set_option maxHeartbeats 120000 in
/-- An unsigned residue-kernel vector evaluates to a positive principal rational. -/
theorem positive_monomial_principal {p A B : ℕ} [Fact p.Prime]
    (hA : 0 < A) (hB : 0 < B) (hAp : A.Coprime p) (hBp : B.Coprime p) (v : ℤ × ℤ)
    (hv : v ∈ weightedCongruenceKernel (ZMod.unitOfCoprime A hAp)
      (ZMod.unitOfCoprime B hBp) 0 0) :
    IsPadicPositivePrincipalUnit p (positiveMonomial A B v) := by
  let N := A ^ v.1.toNat * B ^ v.2.toNat
  let D := A ^ (-v.1).toNat * B ^ (-v.2).toNat
  have hN : 0 < N := by dsimp only [N]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  have he : positiveMonomial A B v = (N : ℚ) / D := by
    have h := AbcTwoNinths.PolyCap.monomialSplit (![A, B] : Fin 2 → ℕ)
      (![v.1, v.2] : Fin 2 → ℤ) (by intro i; fin_cases i <;> assumption)
    simpa only [positiveMonomial, N, D, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] using h
  have hp : p.Prime := Fact.out
  have hf (i j : ℕ) : ¬ p ∣ A ^ i * B ^ j := by
    intro hh
    rcases hp.dvd_mul.mp hh with hi | hj
    · exact (hp.coprime_iff_not_dvd.mp hAp.symm) (hp.dvd_of_dvd_pow hi)
    · exact (hp.coprime_iff_not_dvd.mp hBp.symm) (hp.dvd_of_dvd_pow hj)
  let α := ZMod.unitOfCoprime A hAp
  let β := ZMod.unitOfCoprime B hBp
  have hrel : α ^ v.1 * β ^ v.2 = 1 :=
    ((mem_weightedCongruenceKernel α β 0 0 v).mp hv).1
  have pow_split (a : (ZMod p)ˣ) (i : ℤ) :
      a ^ i = a ^ i.toNat / a ^ (-i).toNat := by
    rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_natCast, ← zpow_sub]
    congr 1
    omega
  rw [pow_split α, pow_split β, div_mul_div_comm, div_eq_one] at hrel
  have hmod := congrArg (fun a : (ZMod p)ˣ => (a : ZMod p)) hrel
  have hmod' : (N : ZMod p) = (D : ZMod p) := by
    simpa only [N, D, α, β, Units.val_mul, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime,
      Nat.cast_mul, Nat.cast_pow] using hmod
  have hdiv : (p : ℤ) ∣ (N : ℤ) - (D : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      sub_eq_zero]
    exact hmod'
  rw [he]
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · rw [padicValRat.div (by positivity) (by positivity), padicValRat.of_nat, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd (hf _ _), padicValNat.eq_zero_of_not_dvd (hf _ _)]
    simp
  · by_cases hND : N = D
    · exact Or.inl (by rw [hND, div_self (by positivity)])
    · have hneq : (N : ℤ) - (D : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hND)
      have hval : 0 < padicValInt p ((N : ℤ) - (D : ℤ)) := by
        have hd := (padicValInt_dvd_iff (p := p) 1 _).mp (by simpa only [pow_one] using hdiv)
        exact (hd.resolve_left hneq)
      have hDfree : ¬ (p : ℤ) ∣ (D : ℤ) := fun hd => hf _ _ (Int.natCast_dvd_natCast.mp hd)
      have h := signed_ratio_depth hDfree hval (rfl : padicValInt p ((N : ℤ) - (D : ℤ)) = _)
      right
      push_cast at h
      rw [h]
      exact_mod_cast hval

set_option maxHeartbeats 125000 in
/-- Doubling the physical exponent pair gives an unsigned kernel contact of exactly the original depth. -/
theorem physical_positive_kernel_contact {p A B x y z t : ℕ} {σ : ℤ} [Fact p.Prime]
    (hp : 2 < p) (hAp : A.Coprime p) (hBp : B.Coprime p)
    (hx : 0 < x) (ht : 0 < t) (hfree : ¬ p ∣ t) (hσ : σ = -1 ∨ σ = 1)
    (hres : ((A : ℤ) ^ y - σ * (B : ℤ) ^ z).natAbs = t * p ^ x) :
    let v := (2 : ℤ) • ((y : ℤ), -(z : ℤ))
    v ∈ weightedCongruenceKernel (ZMod.unitOfCoprime A hAp) (ZMod.unitOfCoprime B hBp) 0 0 ∧
      padicValRat p (positiveMonomial A B v - 1) = (x : ℤ) := by
  intro v
  have hBfree : ¬ (p : ℤ) ∣ σ * (B : ℤ) ^ z := by
    intro hd
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    rcases hprime.dvd_or_dvd hd with hs | hb
    · rcases hσ with rfl | rfl
      · exact hprime.not_dvd_one (by simpa only [dvd_neg] using hs)
      · exact hprime.not_dvd_one hs
    · exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hBp.symm)
        (Int.natCast_dvd_natCast.mp (by simpa only [Nat.cast_pow] using hprime.dvd_of_dvd_pow hb))
  have hdepth := valuation_of_natAbs_eq ht hfree hres
  have hsq := squared_signed_ratio_depth hp hBfree hx hdepth
  have hdvd : (p : ℤ) ∣ (A : ℤ) ^ y - σ * (B : ℤ) ^ z := by
    have hd := padicValInt_dvd (p := p) ((A : ℤ) ^ y - σ * (B : ℤ) ^ z)
    rw [hdepth] at hd
    exact (dvd_pow_self _ hx.ne').trans hd
  have hmod : (A : ZMod p) ^ y = (σ : ZMod p) * (B : ZMod p) ^ z := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd
    push_cast at h
    exact sub_eq_zero.mp h
  have hσ₂ : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσMod : (σ : ZMod p) ^ 2 = 1 := by
    simpa only [Int.cast_pow, Int.cast_one] using congrArg (fun n : ℤ => (n : ZMod p)) hσ₂
  have hσRat : (σ : ℚ) ^ 2 = 1 := by exact_mod_cast hσ₂
  let α := ZMod.unitOfCoprime A hAp
  let β := ZMod.unitOfCoprime B hBp
  have hv : v = (((2 * y : ℕ) : ℤ), -((2 * z : ℕ) : ℤ)) := by
    change ((2 : ℤ) * y, 2 * -(z : ℤ)) = _
    push_cast
    simp only [mul_neg]
  constructor
  · apply (mem_weightedCongruenceKernel α β 0 0 v).2
    refine ⟨?_, by simp⟩
    rw [hv, zpow_neg, zpow_natCast, zpow_natCast, mul_inv_eq_one]
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, α, β, ZMod.coe_unitOfCoprime]
    rw [Nat.mul_comm 2 y, Nat.mul_comm 2 z, pow_mul, pow_mul, hmod, mul_pow, hσMod, one_mul]
  · rw [hv, positiveMonomial, zpow_neg, zpow_natCast, zpow_natCast, ← div_eq_mul_inv,
      Nat.mul_comm 2 y, Nat.mul_comm 2 z, pow_mul, pow_mul]
    push_cast at hsq
    rwa [div_pow, mul_pow, hσRat, one_mul] at hsq

end LiftedCongruence

#print axioms LiftedCongruence.positive_monomial_principal
#print axioms LiftedCongruence.physical_positive_kernel_contact
