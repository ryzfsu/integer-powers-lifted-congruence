/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import IntegerBoxP5
public import IntegerBoxP7
public import IntegerBoxP11
public import IntegerBoxP13
public import IntegerBoxP17

@[expose] public section

namespace LiftedCongruence.IntegerBoxVerifier

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 45000 in
private theorem label_no_contact {p A B : ℕ}
    (hp : 0 < p) (heven : Even (liftingExponent p))
    (hind : ∀ i j : ℕ, A ^ i = B ^ j → i = 0 ∧ j = 0)
    {a b : ℤ} (hA : checkLift p A a = true) (hB : checkLift p B b = true)
    (hEntries : ∃ v, checkPair p A B a b v = true) :
    ∀ (y z : ℕ) (σ : ℤ), 0 < y → 0 < z → y ≤ exponentLimit → z ≤ exponentLimit →
      (σ = -1 ∨ σ = 1) → ¬ modulus p ∣ (A : ℤ)^y - σ * (B : ℤ)^z := by
  obtain ⟨_, hEntry⟩ := hEntries
  intro y z σ hy hz hyE hzE hσ
  exact checkPair_sound hp heven hind hA hB hEntry hy hz hyE hzE hσ

set_option maxHeartbeats 30000 in
private theorem even_lifting {p : ℕ} (hodd : Odd p) : Even (liftingExponent p) := by
  obtain ⟨k, hk⟩ := hodd
  refine ⟨k * p ^ 47, ?_⟩
  unfold liftingExponent
  rw [show p - 1 = k + k by omega, add_mul]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 20000 in
/-- Every independent ordered label in the five-prime box has a checked witness. -/
theorem ordered_no_contact {p A B : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h17 : p ≤ 17)
    (hA : 2 ≤ A) (hAB : A ≤ B) (hB : B < 40)
    (hpA : ¬ p ∣ A) (hpB : ¬ p ∣ B)
    (hind : ∀ i j : ℕ, A ^ i = B ^ j → i = 0 ∧ j = 0) :
    ∀ (y z : ℕ) (σ : ℤ), 0 < y → 0 < z → y ≤ exponentLimit → z ≤ exponentLimit →
      (σ = -1 ∨ σ = 1) → ¬ modulus p ∣ (A : ℤ)^y - σ * (B : ℤ)^z := by
  have hB2 := hA.trans hAB
  have hA40 := hAB.trans_lt hB
  interval_cases p <;> try (solve | norm_num at hp)
  · exact label_no_contact (by decide) (even_lifting (by decide)) hind
        (P5.lift_checked A hA hA40 hpA) (P5.lift_checked B hB2 hB hpB)
        (P5.row_checked A B hA hAB hB hpA hpB)
  · exact label_no_contact (by decide) (even_lifting (by decide)) hind
        (P7.lift_checked A hA hA40 hpA) (P7.lift_checked B hB2 hB hpB)
        (P7.row_checked A B hA hAB hB hpA hpB)
  · exact label_no_contact (by decide) (even_lifting (by decide)) hind
        (P11.lift_checked A hA hA40 hpA) (P11.lift_checked B hB2 hB hpB)
        (P11.row_checked A B hA hAB hB hpA hpB)
  · exact label_no_contact (by decide) (even_lifting (by decide)) hind
        (P13.lift_checked A hA hA40 hpA) (P13.lift_checked B hB2 hB hpB)
        (P13.row_checked A B hA hAB hB hpA hpB)
  · exact label_no_contact (by decide) (even_lifting (by decide)) hind
        (P17.lift_checked A hA hA40 hpA) (P17.lift_checked B hB2 hB hpB)
        (P17.row_checked A B hA hAB hB hpA hpB)

set_option maxHeartbeats 50000 in
/-- The checked finite exclusion in the original physical orientation and either sign. -/
theorem no_contact {p A B y z : ℕ} {σ : ℤ} (hp : p.Prime) (h5 : 5 ≤ p) (h17 : p ≤ 17)
    (hA : 2 ≤ A) (hB : 2 ≤ B) (hA40 : A < 40) (hB40 : B < 40)
    (hpA : ¬ p ∣ A) (hpB : ¬ p ∣ B)
    (hind : ∀ i j : ℕ, A ^ i = B ^ j → i = 0 ∧ j = 0)
    (hy : 0 < y) (hz : 0 < z) (hyE : y ≤ 10 ^ 11) (hzE : z ≤ 10 ^ 11)
    (hσ : σ = -1 ∨ σ = 1) :
    ¬ (p : ℤ) ^ 96 ∣ (A : ℤ)^y - σ * (B : ℤ)^z := by
  by_cases hAB : A ≤ B
  · exact ordered_no_contact hp h5 h17 hA hAB hB40 hpA hpB hind y z σ hy hz hyE hzE hσ
  · have hind' (i j : ℕ) (heq : B ^ i = A ^ j) : i = 0 ∧ j = 0 :=
      (hind j i heq.symm).symm
    intro hd
    have hswap : (B : ℤ)^z - σ * (A : ℤ)^y = -σ * ((A : ℤ)^y - σ * (B : ℤ)^z) := by
      rcases hσ with rfl | rfl <;> ring
    apply ordered_no_contact hp h5 h17 hB (by omega) hA40 hpB hpA hind'
      z y σ hz hy hzE hyE hσ
    rw [hswap]
    exact dvd_mul_of_dvd_right hd _

end LiftedCongruence.IntegerBoxVerifier

#print axioms LiftedCongruence.IntegerBoxVerifier.no_contact
