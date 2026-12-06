/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

set_option autoImplicit false

namespace LiftedCongruence.SumQuotient

set_option maxHeartbeats 40000 in
private theorem sum_mul_power_sum_le_of_ge {X Y n : ℕ} (hXY : Y ≤ X) :
    (X + Y) * (X ^ n + Y ^ n) ≤ 2 * (X ^ (n + 1) + Y ^ (n + 1)) := by
  have hpow : Y ^ n ≤ X ^ n := Nat.pow_le_pow_left hXY n
  zify
  have hdiff : 0 ≤ (X : ℤ) - Y := sub_nonneg.mpr (by exact_mod_cast hXY)
  have hpowdiff : 0 ≤ (X : ℤ) ^ n - (Y : ℤ) ^ n :=
    sub_nonneg.mpr (by exact_mod_cast hpow)
  rw [pow_succ (X : ℤ), pow_succ (Y : ℤ)]
  linear_combination (mul_nonneg hdiff hpowdiff)

set_option maxHeartbeats 10000 in
private theorem sum_mul_power_sum_le (X Y n : ℕ) :
    (X + Y) * (X ^ n + Y ^ n) ≤ 2 * (X ^ (n + 1) + Y ^ (n + 1)) := by
  rcases le_total Y X with hYX | hXY
  · exact sum_mul_power_sum_le_of_ge hYX
  · simpa only [add_comm] using sum_mul_power_sum_le_of_ge (n := n) hXY

set_option maxHeartbeats 30000 in
private theorem power_sum_bound (X Y n : ℕ) :
    (X + Y) ^ (n + 1) ≤ 2 ^ n * (X ^ (n + 1) + Y ^ (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (X + Y) ^ (n + 1 + 1) = (X + Y) * (X + Y) ^ (n + 1) := by
        rw [pow_succ']
      _ ≤ (X + Y) * (2 ^ n * (X ^ (n + 1) + Y ^ (n + 1))) :=
        Nat.mul_le_mul_left _ ih
      _ = 2 ^ n * ((X + Y) * (X ^ (n + 1) + Y ^ (n + 1))) := by ring
      _ ≤ 2 ^ n * (2 * (X ^ (n + 1 + 1) + Y ^ (n + 1 + 1))) :=
        Nat.mul_le_mul_left _ (sum_mul_power_sum_le X Y (n + 1))
      _ = 2 ^ (n + 1) * (X ^ (n + 1 + 1) + Y ^ (n + 1 + 1)) := by
        rw [pow_succ 2 n, Nat.mul_assoc]

set_option maxHeartbeats 10000 in
private theorem scaled_quotient_lower_bound {X Y p n S : ℕ}
    (hsum : 0 < X + Y) (hp : p ∣ X + Y)
    (hS : S * (X + Y) = X ^ (n + 1) + Y ^ (n + 1)) :
    p ^ n ≤ 2 ^ n * S := by
  have hbound := power_sum_bound X Y n
  rw [← hS, pow_succ (X + Y) n, ← Nat.mul_assoc] at hbound
  exact (Nat.pow_le_pow_left (Nat.le_of_dvd hsum hp) n).trans
    (Nat.le_of_mul_le_mul_right hbound hsum)

set_option maxHeartbeats 30000 in
private theorem prime_lt_scaled_power {p n : ℕ} (hp : 5 ≤ p) (hn : 2 ≤ n) :
    2 ^ n * p < p ^ n := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = 2 + m := ⟨n - 2, by omega⟩
  have hbase : 2 ^ 2 * p < p ^ 2 := by
    rw [pow_two p]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  calc
    2 ^ n * p = (2 ^ 2 * p) * 2 ^ m := by rw [hm, pow_add]; ring
    _ < p ^ 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_right hbase (Nat.pow_pos (by omega))
    _ ≤ p ^ 2 * p ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) m)
    _ = p ^ n := by rw [hm, pow_add]

set_option maxHeartbeats 40000 in
private theorem square_lt_scaled_power (n : ℕ) :
    2 ^ (n + 4) * (n + 5) ^ 2 < 5 ^ (n + 4) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hstep : 2 * (n + 1 + 5) ^ 2 ≤ 5 * (n + 5) ^ 2 := by
      calc
        _ ≤ 2 * (n + 1 + 5) ^ 2 + (3 * n ^ 2 + 26 * n + 53) := Nat.le_add_right _ _
        _ = _ := by ring
    have hn : n + 1 + 4 = n + 4 + 1 := by omega
    calc
      2 ^ (n + 1 + 4) * (n + 1 + 5) ^ 2 =
          2 ^ (n + 4) * (2 * (n + 1 + 5) ^ 2) := by rw [hn, pow_succ, Nat.mul_assoc]
      _ ≤ 2 ^ (n + 4) * (5 * (n + 5) ^ 2) := Nat.mul_le_mul_left _ hstep
      _ = (2 ^ (n + 4) * (n + 5) ^ 2) * 5 := by ring
      _ < 5 ^ (n + 4) * 5 := Nat.mul_lt_mul_of_pos_right ih (by omega)
      _ = 5 ^ (n + 1 + 4) := by rw [hn, pow_succ 5 (n + 4)]

@[expose] public section

set_option maxHeartbeats 20000 in
/-- The quotient of an odd power sum by the base sum exceeds a divisor at least five. -/
theorem prime_lt {X Y p k S : ℕ} (hX : 2 ≤ X) (hY : 2 ≤ Y)
    (hp : 5 ≤ p) (hpSum : p ∣ X + Y) (hkOdd : Odd k)
    (hS : S * (X + Y) = X ^ k + Y ^ k) (hk : 1 < k) : p < S := by
  have hk3 : 3 ≤ k := by
    obtain ⟨j, hj⟩ := hkOdd
    omega
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨k - 1, by omega⟩
  have hstrict := (prime_lt_scaled_power hp (show 2 ≤ n by omega)).trans_le
    (scaled_quotient_lower_bound (by omega) hpSum hS)
  exact Nat.lt_of_mul_lt_mul_left hstrict

set_option maxHeartbeats 20000 in
/-- If that divisor also divides the odd exponent, the quotient exceeds its square. -/
theorem sq_lt_of_dvd {X Y p k S : ℕ} (hX : 2 ≤ X) (hY : 2 ≤ Y)
    (hp : 5 ≤ p) (hpSum : p ∣ X + Y) (hkOdd : Odd k)
    (hS : S * (X + Y) = X ^ k + Y ^ k) (hpK : p ∣ k) : k ^ 2 < S := by
  have hk : 0 < k := by
    obtain ⟨j, hj⟩ := hkOdd
    omega
  have hk5 := hp.trans (Nat.le_of_dvd hk hpK)
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 5 := ⟨k - 5, by omega⟩
  have hstrict := (square_lt_scaled_power n).trans_le
    ((Nat.pow_le_pow_left hp (n + 4)).trans
      (scaled_quotient_lower_bound (by omega) hpSum (n := n + 4) hS))
  exact Nat.lt_of_mul_lt_mul_left hstrict

#print axioms prime_lt
#print axioms sq_lt_of_dvd

end

end LiftedCongruence.SumQuotient
