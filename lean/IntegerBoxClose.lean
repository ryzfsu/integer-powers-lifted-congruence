/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import IntegerBoxCoverage
public import LiftedCongruence.IntegerBoxBound

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 80000 in
/-- The checked finite witnesses give the close-branch estimates in either physical order. -/
theorem integer_box_small_labels {p A B x y z t : ℕ} {σ : ℤ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hp17 : p ≤ 17) (hA : 2 ≤ A) (hB : 2 ≤ B)
    (hA40 : A < 40) (hB40 : B < 40) (hAc : A.Coprime p) (hBc : B.Coprime p)
    (hind : ∀ i j : ℕ, A ^ i = B ^ j → i = 0 ∧ j = 0)
    (hy : 0 < y) (hz : 0 < z) (hσ : σ = -1 ∨ σ = 1)
    (hres : ((A : ℤ)^y - σ * (B : ℤ)^z).natAbs = t*p^x)
    (hclose : min (Real.log A) (Real.log B) / Real.log p * max (y : ℝ) z ≤ 2*x) :
    x ≤ 95 ∧ max y z < 950 := by
  have hAp : A ≤ p^3 := (show A ≤ 5^3 by omega).trans (Nat.pow_le_pow_left hp5 _)
  have hBp : B ≤ p^6 := (show B ≤ 5^6 by omega).trans (Nat.pow_le_pow_left hp5 _)
  have hpA := hp.coprime_iff_not_dvd.mp hAc.symm
  have hpB := hp.coprime_iff_not_dvd.mp hBc.symm
  refine integer_box_of_no_contact hp hp5 (by omega) hA hB hAc hBc hAp hBp
    hind hy hz hσ hres hclose ?_
  intro i j hi hj hiE hjE
  exact IntegerBoxVerifier.no_contact hp hp5 hp17 hA hB hA40 hB40 hpA hpB hind hi hj hiE hjE hσ

end LiftedCongruence

#print axioms LiftedCongruence.integer_box_small_labels
