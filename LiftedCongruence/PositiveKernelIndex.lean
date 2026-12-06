/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import LiftedCongruence.ResidueOrder
public import LiftedCongruence.WeightedKernelBasis
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

/-- With both sign bits zero the congruence lattice has exactly the positive subgroup order. -/
theorem positive_kernel_index_eq {p : ℕ} (a b : (ZMod p)ˣ) :
    (weightedCongruenceKernel a b 0 0).index = residueOrder a b := by
  let f := exponentCharacter a b
  have hker : weightedCongruenceKernel a b 0 0 = Subgroup.toAddSubgroup' f.ker := by
    ext z
    rw [mem_weightedCongruenceKernel]
    change (_ ∧ _) ↔ a ^ z.1 * b ^ z.2 = 1
    simp
  rw [hker]
  change f.ker.index = Nat.card (Subgroup.closure ({a,b} : Set (ZMod p)ˣ))
  rw [Subgroup.index_ker, ← exponentCharacter_range a b]

private theorem generator_pow_residue_order {p : ℕ} [Fact p.Prime] (a b : (ZMod p)ˣ)
    {c : (ZMod p)ˣ} (hc : c ∈ Subgroup.closure ({a,b} : Set (ZMod p)ˣ)) :
    c ^ residueOrder a b = 1 := by
  let H := Subgroup.closure ({a,b} : Set (ZMod p)ˣ)
  let w : H := ⟨c,hc⟩
  have h : w ^ Nat.card H = 1 := pow_card_eq_one'
  exact congrArg Subtype.val h

/-- Both signed presentations give a common return on the unsigned generators at 2g. -/
theorem positive_order_dvd_twice_signed {p ν : ℕ} [Fact p.Prime]
    (a b : (ZMod p)ˣ) (u v : ℤ) (hν : ν = 1 ∨ ν = 2) :
    let A := ((if u = -1 then (-1 : (ZMod p)ˣ) else 1)*a)^ν
    let B := ((if v = -1 then (-1 : (ZMod p)ˣ) else 1)*b)^ν
    residueOrder a b ∣ 2 * residueOrder A B := by
  intro A B
  let g := residueOrder A B
  have return_two {w : (ZMod p)ˣ} {s : ℤ}
      (h : (((if s = -1 then (-1 : (ZMod p)ˣ) else 1)*w)^ν)^g = 1) :
      w^(2*g) = 1 := by
    let t : (ZMod p)ˣ := if s = -1 then -1 else 1
    have ht : t^2=1 := by dsimp only [t]; split <;> simp
    change ((t*w)^ν)^g=1 at h
    rw [pow_mul]
    rcases hν with rfl | rfl
    · rw [pow_one] at h
      calc
        (w^2)^g = ((t*w)^2)^g := by rw [mul_pow,ht,one_mul]
        _ = ((t*w)^g)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ = 1 := by rw [h,one_pow]
    · simpa only [mul_pow t w 2,ht,one_mul] using h
  apply residueOrder_dvd_of_returns
  · apply return_two (s := u)
    exact generator_pow_residue_order A B (Subgroup.subset_closure (by simp : A ∈ ({A,B}:Set _)))
  · apply return_two (s := v)
    exact generator_pow_residue_order A B (Subgroup.subset_closure (by simp : B ∈ ({A,B}:Set _)))

/-- The exact lattice index fits the factor two used in the positive-kernel close ceiling. -/
theorem positive_kernel_index_le_twice_signed {p ν : ℕ} [Fact p.Prime]
    (a b : (ZMod p)ˣ) (u v : ℤ) (hν : ν = 1 ∨ ν = 2) :
    let A := ((if u = -1 then (-1 : (ZMod p)ˣ) else 1)*a)^ν
    let B := ((if v = -1 then (-1 : (ZMod p)ˣ) else 1)*b)^ν
    0 < (weightedCongruenceKernel a b 0 0).index ∧
      (weightedCongruenceKernel a b 0 0).index ≤ 2 * residueOrder A B := by
  intro A B
  rw [positive_kernel_index_eq]
  have hg : 0 < residueOrder A B := Nat.card_pos
  exact ⟨Nat.card_pos,Nat.le_of_dvd (by omega) (positive_order_dvd_twice_signed a b u v hν)⟩

end LiftedCongruence

#print axioms LiftedCongruence.positive_kernel_index_eq
#print axioms LiftedCongruence.positive_order_dvd_twice_signed
#print axioms LiftedCongruence.positive_kernel_index_le_twice_signed
