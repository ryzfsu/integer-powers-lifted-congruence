/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import IntegerBoxCoverage
import all IntegerBoxVerifier
import all IntegerBoxP5
import all IntegerBoxP7
import all IntegerBoxP11
import all IntegerBoxP13
import all IntegerBoxP17
import Mathlib.Data.Nat.Totient

@[expose] public section

namespace LiftedCongruence.IntegerBoxVerifier

open scoped Int

set_option autoImplicit false
set_option warningAsError true

/-- The ordered base labels and corresponding entries in the five verifier tables. -/
def materializedBoxEntries : List (ℕ × ℕ × ℕ × ℤ) :=
  let flatten (p : ℕ) (rows : List (ℕ × List (ℕ × ℤ))) : List (ℕ × ℕ × ℕ × ℤ) :=
    rows.flatMap fun (A, row) => row.map fun (B, entry) => (p, A, B, entry)
  flatten 5 [
    (2, P5.row2), (3, P5.row3), (4, P5.row4), (6, P5.row6),
    (7, P5.row7), (8, P5.row8), (9, P5.row9), (11, P5.row11),
    (12, P5.row12), (13, P5.row13), (14, P5.row14), (16, P5.row16),
    (17, P5.row17), (18, P5.row18), (19, P5.row19), (21, P5.row21),
    (22, P5.row22), (23, P5.row23), (24, P5.row24), (26, P5.row26),
    (27, P5.row27), (28, P5.row28), (29, P5.row29), (31, P5.row31),
    (32, P5.row32), (33, P5.row33), (34, P5.row34), (36, P5.row36),
    (37, P5.row37), (38, P5.row38), (39, P5.row39)] ++
  flatten 7 [
    (2, P7.row2), (3, P7.row3), (4, P7.row4), (5, P7.row5),
    (6, P7.row6), (8, P7.row8), (9, P7.row9), (10, P7.row10),
    (11, P7.row11), (12, P7.row12), (13, P7.row13), (15, P7.row15),
    (16, P7.row16), (17, P7.row17), (18, P7.row18), (19, P7.row19),
    (20, P7.row20), (22, P7.row22), (23, P7.row23), (24, P7.row24),
    (25, P7.row25), (26, P7.row26), (27, P7.row27), (29, P7.row29),
    (30, P7.row30), (31, P7.row31), (32, P7.row32), (33, P7.row33),
    (34, P7.row34), (36, P7.row36), (37, P7.row37), (38, P7.row38),
    (39, P7.row39)] ++
  flatten 11 [
    (2, P11.row2), (3, P11.row3), (4, P11.row4), (5, P11.row5),
    (6, P11.row6), (7, P11.row7), (8, P11.row8), (9, P11.row9),
    (10, P11.row10), (12, P11.row12), (13, P11.row13), (14, P11.row14),
    (15, P11.row15), (16, P11.row16), (17, P11.row17), (18, P11.row18),
    (19, P11.row19), (20, P11.row20), (21, P11.row21), (23, P11.row23),
    (24, P11.row24), (25, P11.row25), (26, P11.row26), (27, P11.row27),
    (28, P11.row28), (29, P11.row29), (30, P11.row30), (31, P11.row31),
    (32, P11.row32), (34, P11.row34), (35, P11.row35), (36, P11.row36),
    (37, P11.row37), (38, P11.row38), (39, P11.row39)] ++
  flatten 13 [
    (2, P13.row2), (3, P13.row3), (4, P13.row4), (5, P13.row5),
    (6, P13.row6), (7, P13.row7), (8, P13.row8), (9, P13.row9),
    (10, P13.row10), (11, P13.row11), (12, P13.row12), (14, P13.row14),
    (15, P13.row15), (16, P13.row16), (17, P13.row17), (18, P13.row18),
    (19, P13.row19), (20, P13.row20), (21, P13.row21), (22, P13.row22),
    (23, P13.row23), (24, P13.row24), (25, P13.row25), (27, P13.row27),
    (28, P13.row28), (29, P13.row29), (30, P13.row30), (31, P13.row31),
    (32, P13.row32), (33, P13.row33), (34, P13.row34), (35, P13.row35),
    (36, P13.row36), (37, P13.row37), (38, P13.row38)] ++
  flatten 17 [
    (2, P17.row2), (3, P17.row3), (4, P17.row4), (5, P17.row5),
    (6, P17.row6), (7, P17.row7), (8, P17.row8), (9, P17.row9),
    (10, P17.row10), (11, P17.row11), (12, P17.row12), (13, P17.row13),
    (14, P17.row14), (15, P17.row15), (16, P17.row16), (18, P17.row18),
    (19, P17.row19), (20, P17.row20), (21, P17.row21), (22, P17.row22),
    (23, P17.row23), (24, P17.row24), (25, P17.row25), (26, P17.row26),
    (27, P17.row27), (28, P17.row28), (29, P17.row29), (30, P17.row30),
    (31, P17.row31), (32, P17.row32), (33, P17.row33), (35, P17.row35),
    (36, P17.row36), (37, P17.row37), (38, P17.row38), (39, P17.row39)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- The materialized table contains exactly the admissible ordered base labels,
in prime order and then in increasing base order. -/
theorem materialized_box_labels :
    materializedBoxEntries.map (fun (p, A, B, _) => (p, A, B)) =
      ([5, 7, 11, 13, 17] : List ℕ).flatMap fun p =>
        (admissibleBases p).flatMap fun A =>
          (admissibleRightBases p A).map fun B => (p, A, B) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- Counts of all entries, negative common-base witnesses, and positive
multiplier witnesses in the verifier's actual branch split. -/
theorem materialized_box_counts :
    materializedBoxEntries.length = 2983 ∧
      materializedBoxEntries.countP (fun (_, _, _, entry) => decide (entry < 0)) = 244 ∧
      materializedBoxEntries.countP (fun (_, _, _, entry) => decide (0 < entry)) = 2739 := by
  decide +kernel

/-- Euler's theorem at precision 48 for the exponent used by the box checker. -/
theorem lifting_exponent_dvd_sub_one {p w : ℕ} (hp : p.Prime) (hwp : w.Coprime p) :
    (p : ℤ) ^ 48 ∣ (w : ℤ) ^ liftingExponent p - 1 := by
  let : NeZero (p ^ (48 : ℕ)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hCoprime : w.Coprime (p ^ 48) :=
    (Nat.coprime_pow_right_iff (by decide : 0 < (48 : ℕ)) w p).2 hwp
  let u : (ZMod (p ^ 48))ˣ := ZMod.unitOfCoprime w hCoprime
  have hCard : Nat.card ((ZMod (p ^ 48))ˣ) = liftingExponent p := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    exact (Nat.totient_prime_pow_succ hp 47).trans (Nat.mul_comm _ _)
  have hReturn : u ^ liftingExponent p = 1 := hCard ▸ pow_card_eq_one' (x := u)
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one,
    sub_eq_zero, Units.val_pow_eq_pow_val, Units.val_one, u, ZMod.coe_unitOfCoprime] using
    congrArg (fun r : (ZMod (p ^ 48))ˣ => (r : ZMod (p ^ 48))) hReturn

/-- The representative used in the verifier remains divisible by p^48
after reduction modulo p^96. -/
theorem lifting_residue_dvd {p w : ℕ} {h : ℤ} (hp : p.Prime) (hwp : w.Coprime p)
    (hLift : (w : ℤ) ^ liftingExponent p ≡ 1 + h [ZMOD modulus p]) :
    (p : ℤ) ^ 48 ∣ h := by
  have hDiff : (p : ℤ) ^ 48 ∣ 1 + h - (w : ℤ) ^ liftingExponent p :=
    (pow_dvd_pow _ (by decide : 48 ≤ 96)).trans (Int.modEq_iff_dvd.mp hLift)
  convert dvd_add (lifting_exponent_dvd_sub_one hp hwp) hDiff using 1
  ring

end LiftedCongruence.IntegerBoxVerifier

#print axioms LiftedCongruence.IntegerBoxVerifier.materialized_box_labels
#print axioms LiftedCongruence.IntegerBoxVerifier.materialized_box_counts
#print axioms LiftedCongruence.IntegerBoxVerifier.lifting_exponent_dvd_sub_one
#print axioms LiftedCongruence.IntegerBoxVerifier.lifting_residue_dvd

