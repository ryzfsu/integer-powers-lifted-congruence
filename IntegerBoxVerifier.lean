/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence.IntegerBoxVerifier

set_option autoImplicit false
set_option warningAsError true

open scoped Int

abbrev exponentLimit : ℕ := 10 ^ 11
abbrev modulus (p : ℕ) : ℤ := (p : ℤ) ^ 96
abbrev liftingExponent (p : ℕ) : ℕ := (p - 1) * p ^ 47

/-- Fixed-fuel square-and-multiply. An incomplete computation carries false. -/
def powMod (m : ℤ) (base : ℤ) : ℕ → ℕ → ℤ × Bool
  | 0, k => (1 % m, k == 0)
  | fuel + 1, k =>
    let (r, done) := powMod m base fuel (k / 2)
    (((r * r % m) * (if k % 2 = 0 then 1 else base) % m), done)

set_option maxHeartbeats 90000 in
theorem powMod_sound (m base : ℤ) (fuel k : ℕ) :
    (powMod m base fuel k).2 = true →
      base ^ k ≡ (powMod m base fuel k).1 [ZMOD m] := by
  induction fuel generalizing k with
  | zero =>
    intro h
    have hk : k = 0 := by simpa [powMod] using h
    subst k
    exact Int.modEq_iff_dvd.mpr (by simp [powMod, Int.emod_def, dvd_mul_right])
  | succ fuel ih =>
    simp only [powMod]
    intro h
    obtain hr := ih (k / 2) h
    have hp (a : ℤ) : a ≡ a % m [ZMOD m] := by simp [Int.ModEq]
    have hs := (hr.mul hr).trans (hp _)
    have hk : k = k / 2 + k / 2 + k % 2 := by omega
    have hsplit : base ^ k = base ^ (k / 2) * base ^ (k / 2) * base ^ (k % 2) := by
      rw [← pow_add, ← pow_add, ← hk]
    rw [hsplit]
    have hi : base ^ (k % 2) = if k % 2 = 0 then 1 else base := by
      split <;> rename_i hh
      · simp [hh]
      · rw [show k % 2 = 1 by omega, pow_one]
    rw [hi]
    exact (hs.mul_right _).trans (hp _)

/-- Verify a supplied principal residue minus one by modular powering and a square check. -/
def checkLift (p base : ℕ) (h : ℤ) : Bool :=
  let result := powMod (modulus p) base 224 (liftingExponent p)
  result.2 && decide (result.1 = h + 1) && decide (h * h % modulus p = 0)

set_option maxHeartbeats 27000 in
private theorem checkLift_sound {p base : ℕ} {h : ℤ} (checked : checkLift p base h = true) :
    ((base : ℤ) ^ liftingExponent p ≡ 1 + h [ZMOD modulus p]) ∧
      (h * h ≡ 0 [ZMOD modulus p]) := by
  simp only [checkLift, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨hdone, heq⟩, hnil⟩ := checked
  constructor
  · rw [add_comm 1, ← heq]
    exact powMod_sound _ _ _ _ hdone
  · simpa only [Int.ModEq, Int.zero_emod] using hnil

set_option maxHeartbeats 60000 in
private theorem binomial_linear {m h : ℤ} (hnil : h * h ≡ 0 [ZMOD m]) (k : ℕ) :
    (1 + h) ^ k ≡ 1 + (k : ℤ) * h [ZMOD m] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    apply (ih.mul_right _).trans
    have he : (1 + (k : ℤ) * h) * (1 + h) =
        (1 + (k.succ : ℤ) * h) + (k : ℤ) * (h * h) := by
      push_cast
      ring
    rw [he]
    simpa only [mul_zero, add_zero] using (hnil.mul_left k).add_left (1 + (k.succ : ℤ) * h)

set_option maxHeartbeats 63000 in
private theorem signed_contact_linear {p A B y z : ℕ} {σ a b : ℤ}
    (heven : Even (liftingExponent p)) (hσ : σ = -1 ∨ σ = 1)
    (hA : checkLift p A a = true) (hB : checkLift p B b = true)
    (h : modulus p ∣ (A : ℤ) ^ y - σ * (B : ℤ) ^ z) :
    (y : ℤ) * a ≡ (z : ℤ) * b [ZMOD modulus p] := by
  have hh : (A : ℤ) ^ y ≡ σ * (B : ℤ) ^ z [ZMOD modulus p] := by
    apply Int.modEq_iff_dvd.mpr
    exact dvd_neg.mp (by rw [neg_sub]; exact h)
  have heq : σ ^ liftingExponent p = 1 := by
    rcases hσ with rfl | rfl
    · rw [heven.neg_pow, one_pow]
    · exact one_pow _
  have hLift := hh.pow (liftingExponent p)
  rw [mul_pow, heq, one_mul, pow_right_comm _ y, pow_right_comm _ z] at hLift
  obtain ⟨ha, ha0⟩ := checkLift_sound hA
  obtain ⟨hb, hb0⟩ := checkLift_sound hB
  exact Int.ModEq.add_left_cancel' 1
    ((binomial_linear ha0 y).symm.trans ((ha.pow y).symm.trans
      (hLift.trans ((hb.pow z).trans (binomial_linear hb0 z)))))

/-- The signed table entry is a common base when negative and a multiplier when positive. -/
def checkPair (p A B : ℕ) (a b entry : ℤ) : Bool :=
  if entry < 0 then
    let c := (-entry).toNat
    ((List.range 6).any fun i => decide (A = c ^ (i + 1))) &&
      ((List.range 6).any fun j => decide (B = c ^ (j + 1)))
  else
    let m := modulus p
    let l := (entry * a) % m
    let r := (-entry * b) % m
    decide (0 < entry ∧ entry < (p : ℤ) ^ 48 ∧ 0 < l + r ∧
      (l + r) * (exponentLimit : ℤ) < m)

set_option maxHeartbeats 75000 in
/-- Each accepted entry excludes both signs for independently generated bases. -/
theorem checkPair_sound {p A B y z : ℕ} {σ a b entry : ℤ} (hp : 0 < p)
    (heven : Even (liftingExponent p))
    (hind : ∀ i j : ℕ, A ^ i = B ^ j → i = 0 ∧ j = 0)
    (hA : checkLift p A a = true) (hB : checkLift p B b = true)
    (hcheck : checkPair p A B a b entry = true)
    (hy : 0 < y) (hz : 0 < z) (hyE : y ≤ exponentLimit) (hzE : z ≤ exponentLimit)
    (hσ : σ = -1 ∨ σ = 1) :
    ¬ modulus p ∣ (A : ℤ) ^ y - σ * (B : ℤ) ^ z := by
  intro hh
  unfold checkPair at hcheck
  split at hcheck
  · simp only [Bool.and_eq_true] at hcheck
    obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hcheck.1
    obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hcheck.2
    have hpow : A ^ (j + 1) = B ^ (i + 1) := by
      rw [of_decide_eq_true hi, of_decide_eq_true hj, ← pow_mul, ← pow_mul, Nat.mul_comm (i + 1)]
    exact Nat.succ_ne_zero _ (hind _ _ hpow).1
  · dsimp only at hcheck
    obtain ⟨_, _, hpos, hsize⟩ := of_decide_eq_true hcheck
    let m := modulus p
    let l := (entry * a) % m
    let r := (-entry * b) % m
    have hm : 0 < m := pow_pos (by exact_mod_cast hp) _
    have hl : 0 ≤ l := Int.emod_nonneg _ hm.ne'
    have hr : 0 ≤ r := Int.emod_nonneg _ hm.ne'
    have hy' : (1 : ℤ) ≤ y := by exact_mod_cast hy
    have hz' : (1 : ℤ) ≤ z := by exact_mod_cast hz
    have hlow : l + r ≤ l * (y : ℤ) + r * (z : ℤ) := by
      simpa only [mul_one] using
        add_le_add (mul_le_mul_of_nonneg_left hy' hl) (mul_le_mul_of_nonneg_left hz' hr)
    have hhigh : l * (y : ℤ) + r * (z : ℤ) ≤ (l + r) * (exponentLimit : ℤ) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hyE) hl)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hzE) hr)
    have hc := (signed_contact_linear heven hσ hA hB hh).mul_left entry
    have hlr : l * (y : ℤ) + r * (z : ℤ) ≡ 0 [ZMOD m] := by
      have hlc : l ≡ entry * a [ZMOD m] := by simp [l, Int.ModEq]
      have hrc : r ≡ -entry * b [ZMOD m] := by simp [r, Int.ModEq]
      apply ((hlc.mul_right y).add (hrc.mul_right z)).trans
      have he : entry * a * (y : ℤ) + -entry * b * (z : ℤ) =
          entry * ((y : ℤ) * a) - entry * ((z : ℤ) * b) := by ring
      rw [he]
      simpa only [sub_self] using hc.sub (Int.ModEq.refl (entry * ((z : ℤ) * b)))
    have hd := Int.modEq_zero_iff_dvd.mp hlr
    exact (not_lt_of_ge (Int.le_of_dvd (hpos.trans_le hlow) hd)) (hhigh.trans_lt hsize)

def admissibleBases (p : ℕ) : List ℕ :=
  (List.range 40).filter fun a => decide (2 ≤ a ∧ ¬ p ∣ a)

def admissibleRightBases (p A : ℕ) : List ℕ :=
  (admissibleBases p).filter fun B => decide (A ≤ B)

/-- A row explicitly indexes the entries by the second base, in increasing order. -/
def checkRow (p A : ℕ) (lift : ℕ → ℤ) (row : List (ℕ × ℤ)) : Bool :=
  decide (row.map Prod.fst = admissibleRightBases p A) &&
    row.all (fun (B, v) => checkPair p A B (lift A) (lift B) v)

set_option maxHeartbeats 55000 in
theorem checkRow_sound {p A B : ℕ} {lift : ℕ → ℤ} {row : List (ℕ × ℤ)}
    (horder : A ≤ B) (hB2 : 2 ≤ B) (hB40 : B < 40) (hBd : ¬ p ∣ B)
    (hc : checkRow p A lift row = true) :
    ∃ entry, checkPair p A B (lift A) (lift B) entry = true := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hmem : B ∈ row.map Prod.fst := by
    rw [hc.1]
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hB40,
      decide_eq_true ⟨hB2, hBd⟩⟩, decide_eq_true horder⟩
  obtain ⟨⟨_, entry⟩, ht, rfl⟩ := List.mem_map.mp hmem
  exact ⟨entry, List.all_eq_true.mp hc.2 _ ht⟩

end LiftedCongruence.IntegerBoxVerifier

#print axioms LiftedCongruence.IntegerBoxVerifier.checkPair_sound
#print axioms LiftedCongruence.IntegerBoxVerifier.checkRow_sound
