/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import LiftedCongruence.Statement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 100000 in
/-- Any common return exponent is a multiple of the signed residue group order. -/
theorem residueOrder_dvd_of_returns {p d : ℕ} [Fact p.Prime] (a b : (ZMod p)ˣ)
    (ha : a ^ d = 1) (hb : b ^ d = 1) : residueOrder a b ∣ d := by
  let H := Subgroup.closure ({a, b} : Set (ZMod p)ˣ)
  have hker : H ≤ (powMonoidHom d : (ZMod p)ˣ →* (ZMod p)ˣ).ker := by
    apply (Subgroup.closure_le _).mpr
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact ha
    · rw [Set.mem_singleton_iff] at hu
      subst u
      exact hb
  change Nat.card H ∣ d
  rw [← IsCyclic.exponent_eq_card, Monoid.exponent_dvd_iff_forall_pow_eq_one]
  intro u
  apply Subtype.ext
  exact hker u.property

end LiftedCongruence

#print axioms LiftedCongruence.residueOrder_dvd_of_returns
