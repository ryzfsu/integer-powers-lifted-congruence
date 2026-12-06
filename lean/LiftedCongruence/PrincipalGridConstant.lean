/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import AbcTwoNinths.Basic.NormalizedTwoLogarithmEstimate
import AbcTwoNinths.Basic.PrimitiveGrid
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace LiftedCongruence

open AbcTwoNinths.Basic Real

set_option autoImplicit false
set_option warningAsError true

set_option maxHeartbeats 180000 in
private theorem primitiveDepthLt {T S P U L J m₀ : ℝ}
    (hT : T < (L + 1) / 3) (hS : 2 ≤ S) (hP : 3 / 2 ≤ P) (hU : 0 < U)
    (hL : 12 ≤ L) (hJ : 4 * L * S ≤ J) (hlogU : log (exp 2 * U) / P ≤ T)
    (grid : let V := (1 + sqrt J) * sqrt (L * S)
      let N := (J + 1) * L
      m₀ < 1 + 2 * sqrt (J * L * S) ∨
        (N ≤ m₀ → ∃ M C : ℝ, 0 < M ∧ M ≤ V * U ∧ C ≤ V ∧
          (J + 1) * (L - 1) < 2 * log N / P + J * (log (exp 2 * M / J) / P) + L * C)) :
    m₀ < (J + 1) * L := by
  let V := (1 + sqrt J) * sqrt (L * S)
  let N := (J + 1) * L
  have hL₀ : 0 ≤ L := by linarith only [hL]
  have hP₀ : 0 < P := by linarith only [hP]
  have hJ₈ : 8 * L ≤ J := by
    have hb := mul_le_mul_of_nonneg_left hS (show 0 ≤ 4 * L by positivity)
    linarith only [hJ, hb]
  have hJ₉₆ : 96 ≤ J := by linarith only [hJ₈, hL]
  have hJ₀ : 0 < J := by linarith only [hJ₉₆]
  have hN : 0 < N := by dsimp only [N]; positivity
  change m₀ < N
  rcases grid with shallow | deep
  · have hsq : J * L * S ≤ (J / 2) ^ 2 := by
      have hb := mul_le_mul_of_nonneg_left hJ hJ₀.le
      linear_combination hb / 4
    have hs := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (show 0 ≤ J / 2 by positivity)] at hs
    have hJN : J + 1 ≤ N := by
      have h := mul_le_mul_of_nonneg_left (show 1 ≤ L by linarith only [hL])
        (show 0 ≤ J + 1 by positivity)
      simpa only [mul_one, N] using h
    linarith only [shallow, hs, hJN]
  by_contra! hdeep
  obtain ⟨M, C, hM, hMU, hCV, hdet⟩ := deep hdeep
  change M ≤ V * U at hMU
  change C ≤ V at hCV
  change (J + 1) * (L - 1) <
    2 * log N / P + J * (log (exp 2 * M / J) / P) + L * C at hdet
  have hsqrt : sqrt (L * S) ≤ sqrt J / 2 := calc
    _ ≤ sqrt (J / 4) := Real.sqrt_le_sqrt (by linarith only [hJ])
    _ = _ := by rw [Real.sqrt_div hJ₀.le]; norm_num
  have hroot : 48 / 5 ≤ sqrt J := calc
    (48 : ℝ) / 5 = sqrt ((48 / 5 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ sqrt J := Real.sqrt_le_sqrt ((by norm_num : (48 / 5 : ℝ) ^ 2 ≤ 96).trans hJ₉₆)
  have hroot₂ : sqrt J / 2 ≤ (5 / 96) * J := by
    have h := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg J)
    have hs := Real.sq_sqrt hJ₀.le
    linear_combination (5 / 96) * h + (5 / 96) * hs
  have hV : V ≤ (53 / 96) * J := calc
    _ ≤ (1 + sqrt J) * (sqrt J / 2) :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = J / 2 + sqrt J / 2 := by
      linear_combination (Real.sq_sqrt hJ₀.le) / 2
    _ ≤ _ := by linarith only [hroot₂]
  have hVJ : V ≤ J :=
    hV.trans (mul_le_mul_of_nonneg_right (by norm_num : (53 / 96 : ℝ) ≤ 1) hJ₀.le |>.trans_eq (one_mul _))
  have hlogM : log (exp 2 * M / J) / P ≤ T := by
    refine (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hP₀.le).trans hlogU
    apply (div_le_iff₀ hJ₀).2
    calc
      _ ≤ exp 2 * (V * U) := mul_le_mul_of_nonneg_left hMU (Real.exp_nonneg _)
      _ ≤ exp 2 * (J * U) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hVJ hU.le) (Real.exp_nonneg _)
      _ = _ := by ring
  have hNJ : N ≤ J ^ 2 := calc
    _ ≤ (J + 1) * (J / 8) :=
      mul_le_mul_of_nonneg_left (by linarith only [hJ₈]) (by positivity)
    _ ≤ (8 * J) * (J / 8) :=
      mul_le_mul_of_nonneg_right (by linarith only [hJ₉₆]) (by positivity)
    _ = _ := by ring
  have hlogN : log N ≤ 2 * log J := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hN hNJ
  have hlogJ₀ : 0 ≤ log J := Real.log_nonneg (by linarith only [hJ₉₆])
  have hlog96 : log 96 ≤ 5 := by
    rw [show (96 : ℝ) = 3 * 2 ^ (5 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_three_lt_d9, Real.log_two_lt_d9]
  have hlogJ : log J ≤ 4 + J / 96 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hJ₀ (by norm_num : (0 : ℝ) < 96))
    rw [Real.log_div hJ₀.ne' (by norm_num)] at h
    linarith only [h, hlog96]
  have hsize : 2 * log N / P ≤ L - 1 + J / 36 := calc
    _ ≤ (4 * log J) / P := div_le_div_of_nonneg_right (by linarith only [hlogN]) hP₀.le
    _ ≤ (8 / 3) * log J := by
      apply (div_le_iff₀ hP₀).2
      have h := mul_le_mul_of_nonneg_left hP (show 0 ≤ (8 / 3) * log J by positivity)
      linarith only [h]
    _ ≤ _ := by linarith only [hlogJ, hL]
  have hdet' : J * (L - 1) < J * (T + (53 / 96) * L + 1 / 36) := by
    have hlog := mul_le_mul_of_nonneg_left hlogM hJ₀.le
    have hcost := mul_le_mul_of_nonneg_left (hCV.trans hV) hL₀
    calc
      J * (L - 1) < 2 * log N / P + J * (log (exp 2 * M / J) / P) + L * C - (L - 1) := by
        rw [add_mul, one_mul] at hdet
        linarith only [hdet]
      _ ≤ (L - 1 + J / 36) + J * T + L * ((53 / 96) * J) - (L - 1) := by
        linarith only [hsize, hlog, hcost]
      _ = _ := by ring
  have hcontra := (mul_lt_mul_iff_right₀ hJ₀).mp hdet'
  linarith only [hcontra, hT, hL]

set_option maxHeartbeats 120000 in
private theorem principalGridConstantFromNative (native : NativeGrid)
    (p m n : ℕ) (a b : ℚ) (A B : ℝ)
    (hp : p.Prime) (hp₅ : 5 ≤ p)
    (ha : IsPadicPositivePrincipalUnit p a) (hb : IsPadicPositivePrincipalUnit p b)
    (hi : PadicRationalMulIndependent a b) (hm : 0 < m) (hn : 0 < n)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hS : 2 ≤ A * B)
    (haH : padicRationalHeight a ≤ A * log p) (hbH : padicRationalHeight b ≤ B * log p) :
    (padicValRat p (a ^ m - b ^ n) : ℝ) < (79 / 2) * unboundedD p m n A B ^ 2 * (A * B) := by
  let T := unboundedD p m n A B
  let S := A * B
  let P := log (p : ℝ)
  let U := (m : ℝ) / B + (n : ℝ) / A
  have hodd : 2 < p := (by norm_num : 2 < 5).trans_le hp₅
  have hT : 4 ≤ T := le_max_left _ _
  have hT₀ : 0 ≤ T := by linarith only [hT]
  have hS₀ : 0 ≤ S := by linarith only [hS]
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hP : 3 / 2 ≤ P := by
    have hp₅' : (5 : ℝ) ≤ p := by exact_mod_cast hp₅
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 5) hp₅'
    linarith only [h, Real.log_five_gt_d9]
  have hU : 0 < U := by dsimp only [U]; positivity
  have hlog : log (exp 2 * U) / P ≤ T := by
    rw [Real.log_mul (Real.exp_ne_zero _) hU.ne', Real.log_exp]
    exact le_max_right _ _
  let L : ℕ := ⌊3 * T⌋₊
  let J : ℕ := ⌈4 * (L : ℝ) * S⌉₊
  have hLupper : (L : ℝ) ≤ 3 * T := Nat.floor_le (by positivity)
  have hLnext : 3 * T < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hLlower : (12 : ℝ) ≤ L := by
    have h : (12 : ℕ) ≤ L := by
      apply Nat.le_floor
      norm_num
      linarith only [hT]
    exact_mod_cast h
  have hL₀ : 0 < L := by exact_mod_cast (show (0 : ℝ) < L by linarith only [hLlower])
  have hJlower : 4 * (L : ℝ) * S ≤ J := Nat.le_ceil _
  have hJupper : (J : ℝ) < 4 * (L : ℝ) * S + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hJ₀ : 0 < J := by
    exact_mod_cast ((show 0 < 4 * (L : ℝ) * S by positivity).trans_le hJlower)
  obtain ⟨c, d, hc, hd, hcd, hcm, hdn, hred⟩ :=
    unboundedLteReduce p m n a b A B hp hodd ha hb hi hm hn hA hB
  have hmono : (c : ℝ) / B + (d : ℝ) / A ≤ U := add_le_add
    (div_le_div_of_nonneg_right (by exact_mod_cast hcm) hB₀.le)
    (div_le_div_of_nonneg_right (by exact_mod_cast hdn) hA₀.le)
  have hgrid := native p c d L J a b A B hp hodd ha hb hi hcd hc hd hL₀ hJ₀ hA hB haH hbH
  have hprimitive : (padicValRat p (a ^ c - b ^ d) : ℝ) < ((J : ℝ) + 1) * L := by
    apply primitiveDepthLt (show T < ((L : ℝ) + 1) / 3 by linarith only [hLnext])
      hS hP hU hLlower hJlower hlog
    rcases hgrid with h | h
    · exact Or.inl h
    · right
      intro hh
      obtain ⟨M, C, hM, hMu, hCu, hdet⟩ := h hh
      exact ⟨M, C, hM, hMu.trans (mul_le_mul_of_nonneg_left hmono (by positivity)), hCu, hdet⟩
  have hgridSize : ((J : ℝ) + 1) * L ≤ (4 * (L : ℝ) ^ 2 + 2 * L) * S := calc
    _ ≤ (4 * (L : ℝ) * S + 2) * L :=
      mul_le_mul_of_nonneg_right (by linarith only [hJupper]) (Nat.cast_nonneg L)
    _ = 4 * (L : ℝ) ^ 2 * S + 2 * L := by ring
    _ ≤ 4 * (L : ℝ) ^ 2 * S + (2 * L) * S := by
      exact add_le_add_right (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (show 1 ≤ S by linarith only [hS]) (show 0 ≤ 2 * (L : ℝ) by positivity)) _
    _ = _ := by ring
  have hbudget : 4 * (L : ℝ) ^ 2 + 2 * L ≤ (75 / 2) * T ^ 2 := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg L) hLupper 2
    have hlin := mul_le_mul_of_nonneg_right hT hT₀
    linarith only [hsq, hlin, hLupper]
  calc
    (padicValRat p (a ^ m - b ^ n) : ℝ) ≤
        (padicValRat p (a ^ c - b ^ d) : ℝ) + 2 * T ^ 2 * S := hred
    _ < ((J : ℝ) + 1) * L + 2 * T ^ 2 * S := add_lt_add_left hprimitive _
    _ ≤ (4 * (L : ℝ) ^ 2 + 2 * L) * S + 2 * T ^ 2 * S := add_le_add_left hgridSize _
    _ ≤ (75 / 2) * T ^ 2 * S + 2 * T ^ 2 * S :=
      add_le_add_left (mul_le_mul_of_nonneg_right hbudget hS₀) _
    _ = _ := by change _ = (79 / 2) * T ^ 2 * S; ring

set_option maxHeartbeats 20000 in
/-- The released principal-unit grid gives a strict (79/2) normalized
valuation bound when the product of the height parameters is at least two. -/
theorem principal_grid_constant
    (p m n : ℕ) (a b : ℚ) (A B : ℝ)
    (hp : p.Prime) (hp₅ : 5 ≤ p)
    (ha : IsPadicPositivePrincipalUnit p a) (hb : IsPadicPositivePrincipalUnit p b)
    (hi : PadicRationalMulIndependent a b) (hm : 0 < m) (hn : 0 < n)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hS : 2 ≤ A * B)
    (haH : padicRationalHeight a ≤ A * log p) (hbH : padicRationalHeight b ≤ B * log p) :
    (padicValRat p (a ^ m - b ^ n) : ℝ) < (79 / 2) * unboundedD p m n A B ^ 2 * (A * B) :=
  principalGridConstantFromNative unboundedPrimitiveGrid
    p m n a b A B hp hp₅ ha hb hi hm hn hA hB hS haH hbH

end LiftedCongruence

#print axioms LiftedCongruence.principal_grid_constant
