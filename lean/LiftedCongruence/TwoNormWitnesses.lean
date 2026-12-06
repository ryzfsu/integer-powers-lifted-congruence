/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import LiftedCongruence.TwoNormBound

@[expose] public section

namespace LiftedCongruence.TwoNormWitnesses

open LiftedCongruence.TwoNormBound

def firstExample : Certificate :=
  ⟨11, 16, 2, 1, 5, true, ⟨-1894, 3, [(7, 451), (7, 451)], [(77, 41)]⟩⟩

def secondExample : Certificate :=
  ⟨295, 414, 1, 2, 709, false, ⟨-289211, 90, [(170, 13402)], [(17, 134020), (17, 134020)]⟩⟩

def thirdExample : Certificate :=
  ⟨129, 154, 3, 2, 283, false, ⟨451227, -118, [(10, 108218), (5, 216436), (5, 216436)],
    [(55, 19676), (5, 216436)]⟩⟩

def evenExponentExample : Certificate :=
  ⟨1, 10, 1, 1, 11, false, ⟨71, -1, [(6, 130)], [(15, 52)]⟩⟩

def zeroShiftExample : Certificate :=
  ⟨0, 12, 1, 1, 13, false, ⟨-143, 4, [(3, 155)], [(15, 31)]⟩⟩

set_option maxHeartbeats 10000 in
theorem first_example :
    (11 : ℕ)^3 + 41 = 4 * 7^3 ∧ firstExample.Valid 7 (11 * 41) ∧
      firstExample.sameAtP 7 = false ∧ firstExample.index 7 = 3 := by decide

set_option maxHeartbeats 10000 in
theorem second_example :
    (5 : ℕ)^5 + 6701 = 2 * 17^3 ∧ secondExample.Valid 17 (5 * 6701) ∧
      secondExample.sameAtP 17 = true ∧ secondExample.index 17 = 3 := by decide

set_option maxHeartbeats 10000 in
theorem third_example :
    (11 : ℕ)^3 + 4919 = 2 * 5^5 ∧ thirdExample.Valid 5 (11 * 4919) ∧
      thirdExample.sameAtP 5 = true ∧ thirdExample.index 5 = 5 := by decide

set_option maxHeartbeats 10000 in
theorem even_exponent_example :
    (5 : ℕ) + 13 = 2 * 3^2 ∧ evenExponentExample.Valid 3 (5 * 13) ∧
      evenExponentExample.sameAtP 3 = true ∧ evenExponentExample.index 3 = 2 := by decide

set_option maxHeartbeats 10000 in
theorem zero_shift_example :
    (5 : ℕ) + 31 = 4 * 3^2 ∧ zeroShiftExample.Valid 3 (5 * 31) ∧
      zeroShiftExample.sameAtP 3 = true ∧ zeroShiftExample.index 3 = 2 := by decide

end LiftedCongruence.TwoNormWitnesses
