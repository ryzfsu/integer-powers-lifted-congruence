/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import Mathlib.Data.Nat.Init
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace LiftedCongruence.DifferenceQuotient

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 40000 in
/-- The quotient of two distinct natural powers is at least its leading term. -/
theorem pow_pred_le {X Y k S : ℕ} (hYX : Y < X) (hk : 0 < k)
    (hS : S * (X - Y) = X ^ k - Y ^ k) : X ^ (k - 1) ≤ S := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hterm : X ^ n * (X - Y) ≤ X ^ (n + 1) - Y ^ (n + 1) := by
    apply Nat.le_sub_of_add_le
    calc
      X ^ n * (X - Y) + Y ^ (n + 1)
        ≤ X ^ n * (X - Y) + X ^ n * Y := by
          rw [Nat.pow_succ Y]
          exact Nat.add_le_add_left
            (Nat.mul_le_mul_right Y (Nat.pow_le_pow_left (Nat.le_of_lt hYX) n)) _
      _ = X ^ (n + 1) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hYX), Nat.pow_succ]
  rw [← hS] at hterm
  exact Nat.le_of_mul_le_mul_right hterm (Nat.sub_pos_of_lt hYX)

set_option maxHeartbeats 30000 in
private theorem divisor_lt_base {X Y p : ℕ} (hYX : Y < X) (hY : 0 < Y)
    (hp : p ∣ X - Y) : p < X :=
  Nat.lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt hYX) hp)
    (Nat.sub_lt (Nat.lt_trans hY hYX) hY)

set_option maxHeartbeats 30000 in
/-- Any divisor of the positive gap is strictly below the quotient for exponent at least two. -/
theorem prime_lt {X Y p k S : ℕ} (hYX : Y < X) (hY : 2 ≤ Y)
    (hp : p ∣ X - Y) (hk : 1 < k) (hS : S * (X - Y) = X ^ k - Y ^ k) : p < S := by
  have hXpos : 0 < X := by omega
  have hpower : X ≤ X ^ (k - 1) := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hXpos (show 1 ≤ k - 1 by omega)
  exact Nat.lt_of_lt_of_le (divisor_lt_base hYX (by omega) hp)
    (Nat.le_trans hpower (pow_pred_le hYX (by omega) hS))

set_option maxHeartbeats 40000 in
private theorem sq_lt_pow_five {k : ℕ} (hk : 5 ≤ k) : k ^ 2 < 5 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hdouble : k + 1 ≤ 2 * k := by omega
    calc
      (k + 1) ^ 2 ≤ (2 * k) ^ 2 := Nat.pow_le_pow_left hdouble 2
      _ = 4 * k ^ 2 := by rw [Nat.mul_pow]
      _ ≤ 5 * k ^ 2 := Nat.mul_le_mul_right _ (by decide)
      _ < 5 * 5 ^ (k - 1) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 5 ^ (k + 1 - 1) := by
        rw [Nat.mul_comm 5, ← Nat.pow_succ]
        congr 1
        omega

set_option maxHeartbeats 30000 in
/-- If the gap divisor also divides the positive exponent, the quotient exceeds its square. -/
theorem sq_lt_of_dvd {X Y p k S : ℕ} (hYX : Y < X) (hY : 2 ≤ Y) (hp5 : 5 ≤ p)
    (hp : p ∣ X - Y) (hk : 0 < k) (hpk : p ∣ k) (hS : S * (X - Y) = X ^ k - Y ^ k) :
    k ^ 2 < S := by
  have hk5 : 5 ≤ k := Nat.le_trans hp5 (Nat.le_of_dvd hk hpk)
  have hX5 : 5 ≤ X := Nat.le_trans hp5 (Nat.le_of_lt (divisor_lt_base hYX (by omega) hp))
  exact Nat.lt_of_lt_of_le (sq_lt_pow_five hk5)
    (Nat.le_trans (Nat.pow_le_pow_left hX5 (k - 1)) (pow_pred_le hYX hk hS))

end LiftedCongruence.DifferenceQuotient

#print axioms LiftedCongruence.DifferenceQuotient.pow_pred_le
#print axioms LiftedCongruence.DifferenceQuotient.prime_lt
#print axioms LiftedCongruence.DifferenceQuotient.sq_lt_of_dvd
