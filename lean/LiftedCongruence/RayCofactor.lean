/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import LiftedCongruence.CofactorQuotient
public import LiftedCongruence.DifferenceQuotient
public import LiftedCongruence.LiftedValuation
public import LiftedCongruence.SumQuotient
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 100000 in
private theorem multiplier_of_factorization {p k t x N N₀ S : ℕ} [Fact p.Prime]
    (hk : 0 < k) (ht : 0 < t) (hfree : ¬ p ∣ t) (hN₀ : 0 < N₀) (hS : 0 < S)
    (hfull : N = t * p ^ x) (hquot : N = N₀ * S)
    (hval : padicValNat p N = padicValNat p N₀ + padicValNat p k)
    (hfirst : 1 < k → p < S) (hprime : p ∣ k → k ^ 2 < S) :
    p ^ padicValNat p k ≤ t ∧ (t ≤ p → k = 1) := by
  have hval' : padicValNat p S = padicValNat p k := by
    rw [hquot, padicValNat.mul hN₀.ne' hS.ne'] at hval
    exact Nat.add_left_cancel hval
  exact cofactor_of_quotient_growth hk ht hval'
    (quotient_ordCompl_dvd hfree hquot hfull) (fun hk' _ => hfirst hk') hprime

set_option maxHeartbeats 160000 in
/-- The multiplier above a sum hit pays its p-part in the original cofactor. -/
theorem sum_hit_cofactor {p X Y k t x : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (hX : 2 ≤ X) (hY : 2 ≤ Y)
    (hbase : p ∣ X + Y) (hunit : ¬ p ∣ X) (hodd : Odd k)
    (ht : 0 < t) (hfree : ¬ p ∣ t) (hfull : X ^ k + Y ^ k = t * p ^ x) :
    p ^ padicValNat p k ≤ t ∧ (t ≤ p → k = 1) := by
  have hk : 0 < k := by obtain ⟨n, hn⟩ := hodd; omega
  obtain ⟨S, hS⟩ := hodd.nat_add_dvd_pow_add_pow X Y
  rw [mul_comm] at hS
  have hN : 0 < X ^ k + Y ^ k := by positivity
  have hSpos : 0 < S := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at hS
    exact hN.ne' hS
  have hpodd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hbaseZ : (p : ℤ) ∣ (X : ℤ) - -(Y : ℤ) := by
    simpa only [sub_neg_eq_add, Nat.cast_add] using Int.natCast_dvd_natCast.mpr hbase
  have hunitZ : ¬ (p : ℤ) ∣ (X : ℤ) := fun hd => hunit (Int.natCast_dvd_natCast.mp hd)
  have hnZ : (X : ℤ) ^ k - (-(Y : ℤ)) ^ k = ((X ^ k + Y ^ k : ℕ) : ℤ) := by
    rw [hodd.neg_pow, sub_neg_eq_add]
    push_cast
    rfl
  have hbase_eq : (X : ℤ) - -(Y : ℤ) = ((X + Y : ℕ) : ℤ) := by simp
  have hval := padicValInt_pow_sub_pow hpodd hk hbaseZ hunitZ
    (by rw [hbase_eq]; exact Int.natCast_ne_zero.mpr (by omega))
    (by rw [hnZ]; exact Int.natCast_ne_zero.mpr hN.ne')
  rw [hnZ, hbase_eq, padicValInt.of_nat, padicValInt.of_nat] at hval
  exact multiplier_of_factorization hk ht hfree (by omega) hSpos hfull
    (hS.trans (mul_comm _ _)) hval
    (SumQuotient.prime_lt hX hY hp hbase hodd hS.symm)
    (SumQuotient.sq_lt_of_dvd hX hY hp hbase hodd hS.symm)

set_option maxHeartbeats 160000 in
/-- The analogous bound for a difference with its positive powers ordered. -/
theorem difference_hit_cofactor {p X Y k t x : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (hY : 2 ≤ Y) (hXY : Y < X)
    (hbase : p ∣ X - Y) (hunit : ¬ p ∣ X) (hk : 0 < k)
    (ht : 0 < t) (hfree : ¬ p ∣ t) (hfull : X ^ k - Y ^ k = t * p ^ x) :
    p ^ padicValNat p k ≤ t ∧ (t ≤ p → k = 1) := by
  obtain ⟨S, hS⟩ := Nat.sub_dvd_pow_sub_pow X Y k
  rw [mul_comm] at hS
  have hpow : Y ^ k < X ^ k := Nat.pow_lt_pow_left hXY hk.ne'
  have hN : 0 < X ^ k - Y ^ k := Nat.sub_pos_of_lt hpow
  have hSpos : 0 < S := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at hS
    exact hN.ne' hS
  have hpodd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hbase_eq : (X : ℤ) - (Y : ℤ) = ((X - Y : ℕ) : ℤ) :=
    (Int.ofNat_sub hXY.le).symm
  have hnZ : (X : ℤ) ^ k - (Y : ℤ) ^ k = ((X ^ k - Y ^ k : ℕ) : ℤ) := by
    rw [Int.ofNat_sub hpow.le, Nat.cast_pow, Nat.cast_pow]
  have hbaseZ : (p : ℤ) ∣ (X : ℤ) - (Y : ℤ) := by
    rw [hbase_eq, Int.natCast_dvd_natCast]
    exact hbase
  have hunitZ : ¬ (p : ℤ) ∣ (X : ℤ) := fun hd => hunit (Int.natCast_dvd_natCast.mp hd)
  have hval := padicValInt_pow_sub_pow hpodd hk hbaseZ hunitZ
    (by rw [hbase_eq]; exact Int.natCast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hXY))
    (by rw [hnZ]; exact Int.natCast_ne_zero.mpr hN.ne')
  rw [hnZ, hbase_eq, padicValInt.of_nat, padicValInt.of_nat] at hval
  exact multiplier_of_factorization hk ht hfree (Nat.sub_pos_of_lt hXY) hSpos
    hfull (hS.trans (mul_comm _ _)) hval
    (fun hk' => DifferenceQuotient.prime_lt hXY hY hbase hk' hS.symm)
    (fun hpk => DifferenceQuotient.sq_lt_of_dvd hXY hY hp hbase hk hpk hS.symm)

end LiftedCongruence

#print axioms LiftedCongruence.sum_hit_cofactor
#print axioms LiftedCongruence.difference_hit_cofactor
