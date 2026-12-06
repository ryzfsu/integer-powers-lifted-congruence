/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 100000 in
private theorem pow_involution {G : Type*} [Group G] {s : G} (hs : s ^ 2 = 1)
    (k : ℕ) : s ^ k = 1 ∨ s ^ k = s := by
  induction k with
  | zero => exact Or.inl (pow_zero _)
  | succ k ih =>
    rw [pow_succ]
    rcases ih with h | h
    · exact Or.inr (by rw [h, one_mul])
    · exact Or.inl (by rw [h, ← pow_two, hs])

set_option maxHeartbeats 150000 in
/-- A least positive hit of an involutive target divides every positive hit
    and the order of the base, even when the target is not the identity. -/
theorem least_involution_hit {G : Type*} [Group G] (r s : G) {n : ℕ}
    (hs : s ^ 2 = 1) (hn : 0 < n) (hhit : r ^ n = s) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ r ^ n₀ = s ∧
      (∀ m : ℕ, 0 < m → r ^ m = s → n₀ ≤ m) ∧
      (∀ m : ℕ, 0 < m → r ^ m = s → n₀ ∣ m) ∧ n₀ ∣ orderOf r := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ r ^ k = s := ⟨n, hn, hhit⟩
  let n₀ := Nat.find hex
  obtain ⟨hpos, h₀⟩ := Nat.find_spec hex
  have hmin : ∀ m : ℕ, 0 < m → r ^ m = s → n₀ ≤ m :=
    fun m hmp hm => Nat.find_min' hex ⟨hmp, hm⟩
  have hdiv : ∀ m : ℕ, 0 < m → r ^ m = s → n₀ ∣ m := by
    intro m _ hm
    apply Nat.dvd_of_mod_eq_zero
    let j := m % n₀
    have hlt : j < n₀ := Nat.mod_lt m hpos
    by_contra hj
    have hpre : r ^ j * s ^ (m / n₀) = s := by
      rw [← h₀, ← pow_mul, ← pow_add, Nat.mod_add_div]
      exact hm.trans h₀.symm
    rcases pow_involution hs (m / n₀) with hq | hq
    · rw [hq, mul_one] at hpre
      exact (not_le_of_gt hlt) (hmin j (Nat.pos_of_ne_zero hj) hpre)
    · have hidentity : r ^ j = 1 := by
        rw [hq] at hpre
        exact mul_right_cancel (hpre.trans (one_mul s).symm)
      have hshort : r ^ (n₀ - j) = s := by
        have hsum : n₀ - j + j = n₀ := Nat.sub_add_cancel hlt.le
        calc
          _ = r ^ (n₀ - j) * r ^ j := by rw [hidentity, mul_one]
          _ = r ^ n₀ := by rw [← pow_add, hsum]
          _ = s := h₀
      exact (by omega : ¬ n₀ ≤ n₀ - j) (hmin _ (by omega) hshort)
  have hperiod_hit : r ^ (n₀ + orderOf r) = s := by
    rw [pow_add, pow_orderOf_eq_one, mul_one, h₀]
  have hperiod := Nat.dvd_sub (hdiv _ (by omega) hperiod_hit) (dvd_refl n₀)
  exact ⟨n₀, hpos, h₀, hmin, hdiv, by simpa using hperiod⟩

end LiftedCongruence

#print axioms LiftedCongruence.least_involution_hit
