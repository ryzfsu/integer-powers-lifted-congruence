/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 130000 in
/-- If the residual at a hit is a multiple of the residual at the least hit,
the p-free part of their quotient is a divisor of the original cofactor. -/
theorem quotient_ordCompl_dvd {p t x N N₀ S : ℕ} [Fact p.Prime]
    (hfree : ¬ p ∣ t) (hquot : N = N₀ * S) (hfull : N = t * p ^ x) :
    ordCompl[p] S ∣ t := by
  have hd : S ∣ N := ⟨N₀, by rw [hquot, mul_comm]⟩
  have h := Nat.ordCompl_dvd_ordCompl_of_dvd hd p
  rw [hfull, mul_comm t, Nat.ordCompl_pow_mul_of_not_dvd x (Fact.out : p.Prime) hfree] at h
  exact h

set_option maxHeartbeats 170000 in
/-- The two integer growth bounds on the geometric quotient yield the small
cofactor restriction and a uniform bound on the p-part of the multiplier. -/
theorem cofactor_of_quotient_growth {p k t S : ℕ} [Fact p.Prime]
    (hk : 0 < k) (ht : 0 < t) (hval : padicValNat p S = padicValNat p k)
    (hquot : ordCompl[p] S ∣ t)
    (hfirst : 1 < k → ¬ p ∣ k → p < S)
    (hprime : p ∣ k → k ^ 2 < S) :
    p ^ padicValNat p k ≤ t ∧ (t ≤ p → k = 1) := by
  let q := p ^ padicValNat p k
  have hqk : q ∣ k := pow_padicValNat_dvd
  have hq_le := Nat.le_of_dvd hk hqk
  have hstrip : q * ordCompl[p] S = S := by
    dsimp only [q]
    rw [← hval]
    simpa only [Nat.factorization_def _ (Fact.out : p.Prime)] using
      Nat.ordProj_mul_ordCompl_eq_self S p
  have hcomp : ordCompl[p] S ≤ t := Nat.le_of_dvd ht hquot
  by_cases hpk : p ∣ k
  · have hlt : q * k < q * ordCompl[p] S := by
      rw [hstrip]
      exact (Nat.mul_le_mul_right k hq_le).trans_lt (by simpa only [pow_two] using hprime hpk)
    have hcomp_gt : k < ordCompl[p] S := by
      by_contra! hc
      exact (not_le_of_gt hlt) (Nat.mul_le_mul_left q hc)
    exact ⟨hq_le.trans (hcomp_gt.le.trans hcomp), fun htp => by
      have hpkle := Nat.le_of_dvd hk hpk
      omega⟩
  · have hq : q = 1 := by simp [q, padicValNat.eq_zero_of_not_dvd hpk]
    have hS : S = ordCompl[p] S := by simpa [hq] using hstrip.symm
    refine ⟨by change q ≤ t; rw [hq]; exact ht, fun htp => ?_⟩
    by_contra hne
    have hgt := hfirst (by omega) hpk
    omega

end LiftedCongruence

#print axioms LiftedCongruence.quotient_ordCompl_dvd
#print axioms LiftedCongruence.cofactor_of_quotient_growth
