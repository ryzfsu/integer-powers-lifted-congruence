/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import AbcTwoNinths.Basic.UnboundedTwoLogarithmEstimate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

namespace LiftedCongruence

open AbcTwoNinths.Basic
set_option autoImplicit false
set_option warningAsError true

private theorem exponent_box_absorption {P M x : ℝ} (hP : 1 ≤ P)
    (hp5 : Real.log 5 ≤ P) (hclose : M ≤ 10*x)
    (hx : x ≤ 147 * (66*132) * (max 4 ((2+Real.log (2*M))/P))^2) :
    M < 4000000000 := by
  by_contra! hlarge
  let u := Real.sqrt (M/4000000000)
  have hu : 1 ≤ u := by
    dsimp [u]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      ((le_div_iff₀ (by norm_num : (0:ℝ)<4000000000)).mpr (by linarith : 1*4000000000 ≤ M))
  have huPos : 0 < u := zero_lt_one.trans_le hu
  have huSq : u^2 = M/4000000000 := Real.sq_sqrt (by positivity)
  have hval : M = 4000000000*u^2 := by linarith only [huSq]
  have he : Real.exp 2 < 9 := by
    rw [show (2:ℝ)=1+1 by norm_num, Real.exp_add]
    nlinarith only [Real.exp_one_lt_three, Real.exp_pos 1,
      mul_pos (sub_pos.mpr Real.exp_one_lt_three) (Real.exp_pos 1)]
  have hnum : Real.exp 2 * 8000000000 ≤ (5:ℝ)^16 := by linarith only [he]
  have hend := Real.log_le_log (by positivity) hnum
  rw [Real.log_mul (Real.exp_ne_zero _) (by norm_num), Real.log_exp,Real.log_pow] at hend
  norm_num at hend
  have hlog : Real.log (2*M) = Real.log 8000000000 + 2*Real.log u := by
    rw [show 2*M = 8000000000*u^2 by linarith only [hval],
      Real.log_mul (by norm_num) (pow_ne_zero 2 huPos.ne'), Real.log_pow]
    norm_num
  have hT : max 4 ((2+Real.log (2*M))/P) ≤ 16*u := by
    apply max_le (by linarith only [hu])
    apply (div_le_iff₀ (zero_lt_one.trans_le hP)).mpr
    rw [hlog]
    have hstep := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hP)
    nlinarith only [hend, hp5, hP, hu, hstep, Real.log_le_sub_one_of_pos huPos]
  have hSq := pow_le_pow_left₀ (show 0 ≤ max 4 ((2+Real.log (2*M))/P) by positivity) hT 2
  have hu2 := sq_pos_of_pos huPos
  nlinarith only [hx, hclose, hSq, hval, hu2]

private theorem rational_independent {A B : ℕ} (hA : 2 ≤ A) (hB : 2 ≤ B)
    (hind : ∀ i j : ℕ, A ^ i = B ^ j → i = 0 ∧ j = 0) :
    ∀ i j : ℤ, (A : ℚ) ^ i * (B : ℚ) ^ j = 1 → i = 0 ∧ j = 0 := by
  have hA' : 1 < (A : ℚ) := by exact_mod_cast (show 1 < A by omega)
  have hB' : 1 < (B : ℚ) := by exact_mod_cast (show 1 < B by omega)
  have same {i j : ℕ} (h : (A : ℚ)^i * (B : ℚ)^j = 1) : i = 0 ∧ j = 0 := by
    have h1 := one_le_pow₀ hA'.le (n := i)
    have h2 := one_le_pow₀ hB'.le (n := j)
    constructor
    · by_contra hi
      have := one_lt_pow₀ hA' hi
      nlinarith [mul_nonneg (zero_le_one.trans h1) (sub_nonneg.mpr h2)]
    · by_contra hj
      have := one_lt_pow₀ hB' hj
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (zero_le_one.trans h2)]
  intro i j hij
  rcases i with i | i <;> rcases j with j | j
  · simpa using same (by simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hij)
  · simp only [Int.ofNat_eq_natCast, zpow_natCast, zpow_negSucc] at hij
    have hn : (B : ℚ)^(j+1) ≠ 0 := pow_ne_zero _ (by positivity)
    have hp := (mul_inv_eq_one₀ hn).mp hij
    obtain ⟨_,h⟩ := hind i (j+1) (by exact_mod_cast hp)
    omega
  · simp only [Int.ofNat_eq_natCast, zpow_natCast, zpow_negSucc, mul_comm] at hij
    have hn : (A : ℚ)^(i+1) ≠ 0 := pow_ne_zero _ (by positivity)
    have hp := (mul_inv_eq_one₀ hn).mp hij
    obtain ⟨h,_⟩ := hind (i+1) j (by exact_mod_cast hp.symm)
    omega
  · simp only [zpow_negSucc, ← mul_inv, inv_eq_one] at hij
    obtain ⟨h,_⟩ := same hij
    omega

private theorem fermat_box_unit {p N : ℕ} (hp : p.Prime) (hN : 2 ≤ N)
    (hfree : N.Coprime p) :
    IsPadicPositivePrincipalUnit p ((N:ℚ)^(p-1)) := by
  let : Fact p.Prime := ⟨hp⟩
  let X := N^(p-1)
  have hn : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hf : ¬ p ∣ X := fun hd => hp.coprime_iff_not_dvd.mp hfree.symm (hp.dvd_of_dvd_pow hd)
  have hnz : (N : ZMod p) ≠ 0 := by
    simpa only [ZMod.coe_unitOfCoprime] using (ZMod.unitOfCoprime N hfree).ne_zero
  have hd : (p:ℤ) ∣ (X:ℤ) - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simpa [X] using sub_eq_zero.mpr (ZMod.pow_card_sub_one_eq_one hnz)
  change IsPadicPositivePrincipalUnit p ((N:ℚ)^(p-1))
  rw [← Nat.cast_pow]
  change 0 < (X:ℚ) ∧ (X:ℚ) ≠ 0 ∧ _ ∧ _
  have hpos : (0:ℚ) < X := by exact_mod_cast (show 0 < X by omega)
  refine ⟨hpos,hpos.ne',?_,?_⟩
  · rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hf, Nat.cast_zero]
  · rcases (padicValInt_dvd_iff (p := p) 1 ((X:ℤ)-1)).mp (by simpa using hd) with h | h
    · left
      exact_mod_cast sub_eq_zero.mp h
    · right
      rw [show (X:ℚ)-1 = (((X:ℤ)-1:ℤ):ℚ) by push_cast; rfl, padicValRat.of_int]
      omega

private theorem fermat_box_height {p N k : ℕ} (hp : 5 ≤ p) (hp' : p ≤ 23)
    (hN : 2 ≤ N) (hbound : N ≤ p^k) :
    padicRationalHeight ((N:ℚ)^(p-1)) ≤ (22*(k:ℝ))*Real.log p := by
  have hl := Real.log_le_log (show 0 < (N:ℝ) by positivity)
    (show (N:ℝ) ≤ (p:ℝ)^k by exact_mod_cast hbound)
  rw [Real.log_pow] at hl
  have hN' : 1 ≤ N^(p-1) := Nat.one_le_pow _ _ (by omega)
  rw [← Nat.cast_pow (α := ℚ)]
  simp only [padicRationalHeight, Rat.num_natCast,
    Int.natAbs_natCast, Rat.den_natCast, max_eq_left hN', Nat.cast_pow (α := ℝ), Real.log_pow]
  have hl0 : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have he : ((p-1:ℕ):ℝ) ≤ 22 := by exact_mod_cast (show p-1 ≤ 22 by omega)
  linarith only [mul_le_mul_of_nonneg_right he hl0, hl]

/-- On the residual finite envelope, signed divisibility on the physical bases
and the close-range inequality put both exponents inside the integer verifier. -/
theorem integer_box_close_exponents {p A B x y z : ℕ} {σ : ℤ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hp23 : p ≤ 23) (hA : 2 ≤ A) (hB : 2 ≤ B)
    (hAc : A.Coprime p) (hBc : B.Coprime p) (hAbox : A ≤ p^3) (hBbox : B ≤ p^6)
    (indep : ∀ i j : ℕ, A^i = B^j → i=0 ∧ j=0)
    (hy : 0 < y) (hz : 0 < z) (hsign : σ = -1 ∨ σ = 1)
    (hhit : (p:ℤ)^x ∣ (A:ℤ)^y - σ*(B:ℤ)^z)
    (hclose : min (Real.log A) (Real.log B) / Real.log p * max (y:ℝ) z ≤ 2*x) :
    max y z < 4000000000 := by
  let : Fact p.Prime := ⟨hp⟩
  let e := p-1
  let X := A^e
  let Y := B^e
  let M := max (y:ℝ) z
  let P := Real.log (p:ℝ)
  have he : 0 < e := by dsimp [e]; omega
  have hpowA : 2 ≤ X := hA.trans (Nat.le_self_pow he.ne' _)
  have hpowB : 2 ≤ Y := hB.trans (Nat.le_self_pow he.ne' _)
  have hind : ∀ i j : ℕ, X^i = Y^j → i=0 ∧ j=0 := by
    intro i j eq
    obtain ⟨hi,hj⟩ := indep (e*i) (e*j) (by simpa only [pow_mul] using eq)
    exact ⟨(Nat.mul_eq_zero.mp hi).resolve_left he.ne', (Nat.mul_eq_zero.mp hj).resolve_left he.ne'⟩
  have hf : σ^e = 1 := by
    have ho := hp.odd_of_ne_two (by omega)
    obtain ⟨k,hk⟩ := ho
    have heq : e = k+k := by dsimp [e]; omega
    rcases hsign with rfl | rfl
    · rw [heq, ← two_mul, pow_mul]
      norm_num
    · simp
  have hdiv : (p:ℤ)^x ∣ (X:ℤ)^y - (Y:ℤ)^z := by
    have lifted := hhit.trans (sub_dvd_pow_sub_pow ((A:ℤ)^y) (σ*(B:ℤ)^z) e)
    rw [mul_pow, hf, one_mul] at lifted
    simpa only [X,Y,Nat.cast_pow,← pow_mul,Nat.mul_comm] using lifted
  have hne : (X:ℤ)^y - (Y:ℤ)^z ≠ 0 := by
    intro eq
    exact hy.ne' (hind y z (by exact_mod_cast sub_eq_zero.mp eq)).1
  have hv := ((padicValInt_dvd_iff (p := p) x _).mp hdiv).resolve_left hne
  have hdepth : (x:ℝ) ≤ (padicValRat p ((X:ℚ)^y - (Y:ℚ)^z):ℝ) := by
    rw [show (X:ℚ)^y - (Y:ℚ)^z = (((X:ℤ)^y - (Y:ℤ)^z : ℤ):ℚ) by push_cast; rfl,
      padicValRat.of_int]
    exact_mod_cast hv
  have hu {N:ℕ} (hn:2≤N) (hc:N.Coprime p) : IsPadicPositivePrincipalUnit p ((N^e:ℕ):ℚ) := by
    simpa only [Nat.cast_pow] using fermat_box_unit hp hn hc
  have hAheight : padicRationalHeight (X:ℚ) ≤ 66*P := by
    convert fermat_box_height hp5 hp23 hA hAbox using 1 <;> norm_num [X,e,P]
  have hBheight : padicRationalHeight (Y:ℚ) ≤ 132*P := by
    convert fermat_box_height hp5 hp23 hB hBbox using 1 <;> norm_num [Y,e,P]
  have grid := unboundedNormalized p y z X Y 66 132 hp (by omega) (hu hA hAc) (hu hB hBc)
    (rational_independent hpowA hpowB hind) hy hz (by norm_num) (by norm_num) hAheight hBheight
  have hP5 : Real.log 5 ≤ P := Real.log_le_log (by norm_num) (by exact_mod_cast hp5)
  have hP1 : 1 ≤ P := by linarith only [hP5, Real.log_five_gt_d9]
  have hP : 0 < P := zero_lt_one.trans_le hP1
  have hpos : 0 < (y:ℝ)/132 + (z:ℝ)/66 := by positivity
  have hscale : (y:ℝ)/132 + (z:ℝ)/66 ≤ 2*M := by
    linarith only [le_max_left (y:ℝ) (z:ℝ), le_max_right (y:ℝ) (z:ℝ), (Nat.cast_nonneg y : 0 ≤ (y:ℝ)), (Nat.cast_nonneg z : 0 ≤ (z:ℝ))]
  have hT := max_le_max_left (4:ℝ) (div_le_div_of_nonneg_right
    (add_le_add_right (Real.log_le_log hpos hscale) 2) hP.le)
  have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ max 4 ((2 + Real.log ((y:ℝ)/132+(z:ℝ)/66))/P)) hT 2
  have hx : (x:ℝ) ≤ 147*(66*132)*(max 4 ((2+Real.log (2*M))/P))^2 := by
    change (unboundedD p y z 66 132)^2 ≤ _ at hsquare
    nlinarith only [hdepth, grid, hsquare]
  have hmin : Real.log 2 ≤ min (Real.log A) (Real.log B) :=
    le_min (Real.log_le_log (by norm_num) (by exact_mod_cast hA))
      (Real.log_le_log (by norm_num) (by exact_mod_cast hB))
  have hple := Real.log_le_log (show (0:ℝ)<p by positivity)
    (show (p:ℝ) ≤ (2:ℝ)^5 by exact_mod_cast (show p ≤ 2^5 by omega))
  rw [Real.log_pow] at hple
  norm_num at hple
  have hlo : 1/5 ≤ min (Real.log A) (Real.log B)/P := by
    apply (le_div_iff₀ hP).mpr
    change 1 / 5 * Real.log (p:ℝ) ≤ _
    linarith only [hmin, hple]
  have hM : 0 ≤ M := (Nat.cast_nonneg y).trans (le_max_left _ _)
  have hclose' : M ≤ 10*x := by
    linarith only [mul_le_mul_of_nonneg_right hlo hM,hclose]
  have := exponent_box_absorption hP1 hP5 hclose' hx
  change max (y:ℝ) (z:ℝ) < 4000000000 at this
  rw [← Nat.cast_max] at this
  exact_mod_cast this

/-- Transfer a bounded modular exclusion to the physical residual on the same label. -/
theorem integer_box_of_no_contact {p A B x y z t : ℕ} {σ : ℤ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hp23 : p ≤ 23) (hA : 2 ≤ A) (hB : 2 ≤ B)
    (hAc : A.Coprime p) (hBc : B.Coprime p) (hAbox : A ≤ p^3) (hBbox : B ≤ p^6)
    (indep : ∀ i j : ℕ, A^i = B^j → i=0 ∧ j=0)
    (hy : 0 < y) (hz : 0 < z) (hsign : σ = -1 ∨ σ = 1)
    (hres : ((A:ℤ)^y - σ*(B:ℤ)^z).natAbs = t*p^x)
    (hclose : min (Real.log A) (Real.log B) / Real.log p * max (y:ℝ) z ≤ 2*x)
    (hexclude : ∀ i j : ℕ, 0 < i → 0 < j → i ≤ 10^11 → j ≤ 10^11 →
      ¬ (p:ℤ)^96 ∣ (A:ℤ)^i - σ*(B:ℤ)^j) :
    x ≤ 95 ∧ max y z < 950 := by
  have hh : (p:ℤ)^x ∣ (A:ℤ)^y - σ*(B:ℤ)^z := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_pow, Int.natAbs_natCast, hres]
    exact dvd_mul_left _ _
  have hM := integer_box_close_exponents hp hp5 hp23 hA hB hAc hBc hAbox hBbox
    indep hy hz hsign hh hclose
  have hbound : max y z ≤ 10^11 := hM.le.trans (by decide)
  have hx : x ≤ 95 := by
    by_contra! h
    have hd := pow_dvd_pow (p:ℤ) (show 96 ≤ x by omega)
    exact hexclude y z hy hz ((le_max_left _ _).trans hbound) ((le_max_right _ _).trans hbound)
      (hd.trans hh)
  have hP : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hmin : Real.log 2 ≤ min (Real.log A) (Real.log B) :=
    le_min (Real.log_le_log (by norm_num) (by exact_mod_cast hA))
      (Real.log_le_log (by norm_num) (by exact_mod_cast hB))
  have hpl := Real.log_lt_log (show (0:ℝ)<p by positivity)
    (show (p:ℝ) < (2:ℝ)^5 by exact_mod_cast (show p < 2^5 by omega))
  rw [Real.log_pow] at hpl
  norm_num at hpl
  have hs : (1:ℝ)/5 < min (Real.log A) (Real.log B)/Real.log p := by
    apply (lt_div_iff₀ hP).mpr
    linarith only [hpl,hmin]
  have hpos : 0 < max (y:ℝ) z := (Nat.cast_pos.mpr hy).trans_le (le_max_left _ _)
  have hstrict := (mul_lt_mul_of_pos_right hs hpos).trans_le hclose
  have hmax : max (y:ℝ) z < 950 := by
    linarith only [hstrict,(show (x:ℝ) ≤ 95 by exact_mod_cast hx)]
  rw [← Nat.cast_max] at hmax
  exact ⟨hx, by exact_mod_cast hmax⟩

end LiftedCongruence

#print axioms LiftedCongruence.integer_box_close_exponents
#print axioms LiftedCongruence.integer_box_of_no_contact
