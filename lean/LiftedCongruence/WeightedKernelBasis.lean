/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Unimodular
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace LiftedCongruence

open Module

set_option autoImplicit false

set_option maxHeartbeats 30000 in
/-- The multiplicative character on integral exponent pairs. -/
def exponentCharacter {G : Type*} [CommGroup G] (u v : G) :
    Multiplicative (ℤ × ℤ) →* G where
  toFun z := u ^ z.toAdd.1 * v ^ z.toAdd.2
  map_one' := by change u ^ (0 : ℤ) * v ^ (0 : ℤ) = 1; simp
  map_mul' x y := by
    change u ^ (x.toAdd.1 + y.toAdd.1) * v ^ (x.toAdd.2 + y.toAdd.2) = _
    rw [zpow_add, zpow_add, mul_mul_mul_comm]

set_option maxHeartbeats 40000 in
set_option profiler true in
theorem exponentCharacter_range {G : Type*} [CommGroup G] (u v : G) :
    (exponentCharacter u v).range = Subgroup.closure ({u, v} : Set G) := by
  apply le_antisymm
  · intro a ha
    obtain ⟨x, hx⟩ := MonoidHom.mem_range.mp ha
    rw [← hx]
    exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
  · apply (Subgroup.closure_le (exponentCharacter u v).range).2
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hv
    · exact ⟨Multiplicative.ofAdd (1, 0), by simp [exponentCharacter]⟩
    · obtain rfl := Set.mem_singleton_iff.mp hv
      exact ⟨Multiplicative.ofAdd (0, 1), by simp [exponentCharacter]⟩

set_option maxHeartbeats 20000 in
/-- The joint kernel of the residue character and the binary real-sign character. -/
def weightedCongruenceKernel {p : ℕ} (u v : (ZMod p)ˣ) (s t : ZMod 2) :
    AddSubgroup (ℤ × ℤ) :=
  (Subgroup.toAddSubgroup'
    ((exponentCharacter u v).prod
      (exponentCharacter (Multiplicative.ofAdd s) (Multiplicative.ofAdd t))).ker)

set_option maxHeartbeats 40000 in
set_option profiler true in
theorem mem_weightedCongruenceKernel {p : ℕ} (u v : (ZMod p)ˣ) (s t : ZMod 2)
    (z : ℤ × ℤ) :
    z ∈ weightedCongruenceKernel u v s t ↔
      u ^ z.1 * v ^ z.2 = 1 ∧ (z.1 : ZMod 2) * s + (z.2 : ZMod 2) * t = 0 := by
  rw [weightedCongruenceKernel, Subgroup.mem_toAddSubgroup', MonoidHom.mem_ker]
  change ((u ^ z.1 * v ^ z.2,
    Multiplicative.ofAdd s ^ z.1 * Multiplicative.ofAdd t ^ z.2) = (1, 1)) ↔ _
  rw [Prod.mk.injEq]
  change (_ ∧ z.1 • s + z.2 • t = 0) ↔ _
  rw [zsmul_eq_mul, zsmul_eq_mul]

set_option maxHeartbeats 60000 in
set_option profiler true in
/-- The sign character increases the residue kernel index by either one or two. -/
theorem weightedCongruenceKernel_index {p : ℕ} [NeZero p] (u v : (ZMod p)ˣ)
    (s t : ZMod 2) :
    let g := Nat.card (Subgroup.closure ({u, v} : Set (ZMod p)ˣ))
    let I := (weightedCongruenceKernel u v s t).index
    0 < I ∧ (I = g ∨ I = 2 * g) := by
  intro g I
  let f := exponentCharacter u v
  let e := exponentCharacter (Multiplicative.ofAdd s) (Multiplicative.ofAdd t)
  have hI : I = Nat.card (f.prod e).range := by
    change (f.prod e).ker.index = _
    exact Subgroup.index_ker _
  have hg : g = Nat.card f.range := by
    change Nat.card (Subgroup.closure ({u, v} : Set (ZMod p)ˣ)) = Nat.card f.range
    rw [exponentCharacter_range u v]
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  have hIpos : 0 < I := hI.symm ▸ Nat.card_pos
  have hle : (f.prod e).ker ≤ f.ker := by
    intro x hx
    exact congrArg Prod.fst (MonoidHom.mem_ker.mp hx)
  have hdvd : Nat.card f.range ∣ I := by
    rw [← Subgroup.index_ker f, hI, ← Subgroup.index_ker (f.prod e)]
    exact Subgroup.index_dvd_of_le hle
  have hImage : (f.prod e).range ≤ f.range.prod (⊤ : Subgroup (Multiplicative (ZMod 2))) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x, rfl⟩, Subgroup.mem_top _⟩
  have hcardSign : Nat.card (Multiplicative (ZMod 2)) = 2 := Nat.card_zmod 2
  have hIdvd : I ∣ Nat.card f.range * 2 := by
    rw [hI]
    simpa only [Nat.card_congr
      (Subgroup.prodEquiv f.range (⊤ : Subgroup (Multiplicative (ZMod 2)))).toEquiv,
      Nat.card_prod, Subgroup.card_top, hcardSign] using Subgroup.card_dvd_of_le hImage
  obtain ⟨k, hk⟩ := hdvd
  have hkDvd : k ∣ 2 := Nat.dvd_of_mul_dvd_mul_left hpos (hk ▸ hIdvd)
  refine ⟨hIpos, ?_⟩
  rcases (Nat.dvd_prime Nat.prime_two).mp hkDvd with rfl | rfl
  · exact Or.inl (by rw [hk, mul_one, hg])
  · exact Or.inr (by rw [hk, hg, mul_comm])

set_option maxHeartbeats 10000 in
/-- The squared length after scaling the two coordinates by the height weights. -/
def weightedNormSq (H₁ H₂ : ℝ) (v : ℤ × ℤ) : ℝ :=
  (H₁ * (v.1 : ℝ)) ^ 2 + (H₂ * (v.2 : ℝ)) ^ 2

set_option maxHeartbeats 10000 in
/-- The integral determinant of two column vectors. -/
def latticeDet (v w : ℤ × ℤ) : ℤ := v.1 * w.2 - v.2 * w.1

set_option maxHeartbeats 10000 in
/-- The scalar product after scaling the two coordinates by the height weights. -/
def weightedDot (H₁ H₂ : ℝ) (v w : ℤ × ℤ) : ℝ :=
  (H₁ * (v.1 : ℝ)) * (H₁ * (w.1 : ℝ)) + (H₂ * (v.2 : ℝ)) * (H₂ * (w.2 : ℝ))

set_option maxHeartbeats 50000 in
set_option profiler true in
theorem weightedNormSq_pos {H₁ H₂ : ℝ} (h₁ : 0 < H₁) (h₂ : 0 < H₂)
    {v : ℤ × ℤ} (hv : v ≠ 0) : 0 < weightedNormSq H₁ H₂ v := by
  unfold weightedNormSq
  by_cases hv₁ : v.1 = 0
  · have hv₂ : v.2 ≠ 0 := fun h ↦ hv (Prod.ext hv₁ h)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (mul_ne_zero h₂.ne' (Int.cast_ne_zero.mpr hv₂)))
  · exact add_pos_of_pos_of_nonneg
      (sq_pos_of_ne_zero (mul_ne_zero h₁.ne' (Int.cast_ne_zero.mpr hv₁))) (sq_nonneg _)

set_option maxHeartbeats 70000 in
set_option profiler true in
theorem weightedNormSq_sublevel_finite {H₁ H₂ : ℝ} (h₁ : 0 < H₁) (h₂ : 0 < H₂)
    (B : ℝ) : {v : ℤ × ℤ | weightedNormSq H₁ H₂ v ≤ B}.Finite := by
  let bound : ℝ → ℤ := fun H ↦ ⌈Real.sqrt B / H⌉
  refine ((Set.finite_Icc (-(bound H₁)) (bound H₁)).prod
    (Set.finite_Icc (-(bound H₂)) (bound H₂))).subset ?_
  have coord {H : ℝ} (hH : 0 < H) {a : ℤ} (ha : (H * (a : ℝ)) ^ 2 ≤ B) :
      a ∈ Set.Icc (-(bound H)) (bound H) := by
    have hB := (sq_nonneg _).trans ha
    have hAbs : |H * (a : ℝ)| ≤ Real.sqrt B := by
      apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
      rwa [sq_abs, Real.sq_sqrt hB]
    have hBound : |(a : ℝ)| ≤ (bound H : ℝ) := by
      apply le_trans _ (Int.le_ceil (Real.sqrt B / H))
      apply (le_div_iff₀ hH).mpr
      simpa only [abs_mul, abs_of_pos hH, mul_comm] using hAbs
    have hInt : |a| ≤ bound H := by exact_mod_cast hBound
    exact abs_le.mp hInt
  intro v hv
  change weightedNormSq H₁ H₂ v ≤ B at hv
  unfold weightedNormSq at hv
  exact ⟨coord h₁ ((le_add_of_nonneg_right (sq_nonneg _)).trans hv),
    coord h₂ ((le_add_of_nonneg_left (sq_nonneg _)).trans hv)⟩

set_option maxHeartbeats 70000 in
set_option profiler true in
theorem exists_weighted_shortest (L : AddSubgroup (ℤ × ℤ)) (hL : L.index ≠ 0)
    {H₁ H₂ : ℝ} (h₁ : 0 < H₁) (h₂ : 0 < H₂) :
    ∃ v : L, v ≠ 0 ∧
      ∀ w : L, w ≠ 0 → weightedNormSq H₁ H₂ v ≤ weightedNormSq H₁ H₂ w := by
  let u : L := ⟨L.index • ((1, 0) : ℤ × ℤ), L.nsmul_index_mem _⟩
  have hu : u ≠ 0 := by
    intro heq
    have heq₁ := congrArg (fun w : L ↦ (w : ℤ × ℤ).1) heq
    have : (L.index : ℤ) = 0 := by simpa [u] using heq₁
    exact hL (Int.ofNat_eq_zero.mp this)
  let s : Set (ℤ × ℤ) := {v | v ∈ L ∧ v ≠ 0 ∧
    weightedNormSq H₁ H₂ v ≤ weightedNormSq H₁ H₂ u}
  have hs : s.Finite := (weightedNormSq_sublevel_finite h₁ h₂ _).subset fun _ hv ↦ hv.2.2
  have hsu : (u : ℤ × ℤ) ∈ s := ⟨u.property, fun h ↦ hu (Subtype.ext h), le_rfl⟩
  obtain ⟨v, hv, hmin⟩ := s.exists_min_image (weightedNormSq H₁ H₂) hs ⟨u, hsu⟩
  refine ⟨⟨v, hv.1⟩, fun h ↦ hv.2.1 (congrArg Subtype.val h), ?_⟩
  intro w hw
  by_cases hwu : weightedNormSq H₁ H₂ w ≤ weightedNormSq H₁ H₂ u
  · exact hmin w ⟨w.property, fun h ↦ hw (Subtype.ext h), hwu⟩
  · exact (hmin u hsu).trans (le_of_not_ge hwu)

set_option maxHeartbeats 40000 in
set_option profiler true in
theorem weightedNormSq_zsmul (H₁ H₂ : ℝ) (n : ℤ) (v : ℤ × ℤ) :
    weightedNormSq H₁ H₂ (n • v) = (n : ℝ) ^ 2 * weightedNormSq H₁ H₂ v := by
  unfold weightedNormSq
  change (H₁ * ((n * v.1 : ℤ) : ℝ)) ^ 2 + (H₂ * ((n * v.2 : ℤ) : ℝ)) ^ 2 = _
  push_cast
  ring

set_option maxHeartbeats 100000 in
set_option profiler true in
theorem exists_weighted_shortest_basis (L : AddSubgroup (ℤ × ℤ)) (hL : L.index ≠ 0)
    {H₁ H₂ : ℝ} (h₁ : 0 < H₁) (h₂ : 0 < H₂) :
    ∃ b : Basis (Fin 2) ℤ L,
      ∀ w : L, w ≠ 0 → weightedNormSq H₁ H₂ (b 0) ≤ weightedNormSq H₁ H₂ w := by
  have : L.FiniteIndex := ⟨hL⟩
  have hRank : Module.finrank ℤ L = 2 := by
    have h := (Submodule.finiteQuotient_iff L.toIntSubmodule).mp (by
      change Finite ((ℤ × ℤ) ⧸ L)
      let fintype := L.fintypeQuotientOfFiniteIndex
      exact Finite.of_fintype (α := (ℤ × ℤ) ⧸ L))
    change Module.finrank ℤ L = Module.finrank ℤ (ℤ × ℤ) at h
    simpa only [Module.finrank_prod, Module.finrank_self] using h
  have : Module.Free ℤ L := inferInstanceAs (Module.Free ℤ L.toIntSubmodule)
  have : Module.Finite ℤ L := inferInstanceAs (Module.Finite ℤ L.toIntSubmodule)
  let b : Basis (Fin 2) ℤ L := Module.finBasisOfFinrankEq ℤ L hRank
  obtain ⟨v, hv, hmin⟩ := exists_weighted_shortest L hL h₁ h₂
  let a := b.repr v 0
  let c := b.repr v 1
  have hvEq : a • b 0 + c • b 1 = v := by
    simpa only [Fin.sum_univ_two] using b.sum_repr v
  have hGcd : 0 < a.gcd c := by
    apply Nat.pos_of_ne_zero
    intro he
    obtain ⟨ha, hc⟩ := Int.gcd_eq_zero_iff.mp he
    exact hv (by simpa only [ha, hc, zero_smul, add_zero] using hvEq.symm)
  obtain ⟨a', c', _, ha', hc'⟩ := Int.exists_gcd_one hGcd
  let v' := a' • b 0 + c' • b 1
  have hScale : (a.gcd c : ℤ) • v' = v := by
    dsimp only [v']
    rw [smul_add, smul_smul, smul_smul, mul_comm _ a', mul_comm _ c', ← ha', ← hc', hvEq]
  have hv' : v' ≠ 0 := fun hz ↦ hv (by simpa only [hz, smul_zero] using hScale.symm)
  have hv'Pos : 0 < weightedNormSq H₁ H₂ v' :=
    weightedNormSq_pos h₁ h₂ (fun hz ↦ hv' (Subtype.ext hz))
  have hWeighted := hmin v' hv'
  rw [← hScale] at hWeighted
  change weightedNormSq H₁ H₂ ((a.gcd c : ℤ) • (v' : ℤ × ℤ)) ≤ _ at hWeighted
  rw [weightedNormSq_zsmul, Int.cast_natCast] at hWeighted
  have hGcdOne : a.gcd c = 1 := by
    by_contra hne
    have hlt : 1 < a.gcd c := lt_of_le_of_ne hGcd (Ne.symm hne)
    have hReal : (1 : ℝ) < (a.gcd c : ℕ) := by exact_mod_cast hlt
    have hSquare : (1 : ℝ) < ((a.gcd c : ℕ) : ℝ) ^ 2 := by
      simpa only [one_pow] using pow_lt_pow_left₀ hReal zero_le_one (by decide : 2 ≠ 0)
    exact (not_lt_of_ge hWeighted) (by simpa only [one_mul] using
      (mul_lt_mul_of_pos_right hSquare hv'Pos))
  have hUnimodular : IsUnimodular ℤ v := by
    apply isUnimodular_iff.mpr
    refine ⟨a.gcdA c • b.coord 0 + a.gcdB c • b.coord 1, ?_⟩
    change a.gcdA c * a + a.gcdB c * c = 1
    rw [mul_comm (a.gcdA c), mul_comm (a.gcdB c), ← Int.gcd_eq_gcd_ab, hGcdOne]
    rfl
  obtain ⟨e, he⟩ := hUnimodular.exists_basis_zero_eq hRank
  exact ⟨e, by simpa only [he] using hmin⟩

set_option maxHeartbeats 60000 in
set_option profiler true in
theorem latticeDet_basis_natAbs (L : AddSubgroup (ℤ × ℤ)) (b : Basis (Fin 2) ℤ L) :
    (latticeDet (b 0) (b 1)).natAbs = L.index := by
  rw [L.index_eq_natAbs_det (Basis.finTwoProd ℤ) b]
  congr 1
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp [latticeDet, Basis.toMatrix_apply, Basis.coe_finTwoProd_repr, mul_comm]

set_option maxHeartbeats 70000 in
set_option profiler true in
theorem weighted_reduced_product (H₁ H₂ : ℝ) (h₁ : 0 < H₁) (h₂ : 0 < H₂)
    (v w : ℤ × ℤ)
    (hOrdered : weightedNormSq H₁ H₂ v ≤ weightedNormSq H₁ H₂ w)
    (hReduced : |weightedDot H₁ H₂ v w| ≤ weightedNormSq H₁ H₂ v / 2) :
    Real.sqrt (weightedNormSq H₁ H₂ v) * Real.sqrt (weightedNormSq H₁ H₂ w) ≤
      2 * (latticeDet v w).natAbs * H₁ * H₂ / Real.sqrt 3 := by
  let A := weightedNormSq H₁ H₂ v
  let B := weightedNormSq H₁ H₂ w
  let C := weightedDot H₁ H₂ v w
  let D := H₁ * H₂ * (latticeDet v w : ℝ)
  have hA : 0 ≤ A := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hB : 0 ≤ B := hA.trans hOrdered
  have hFour : 4 * C ^ 2 ≤ A * B := by
    have hSquare := (sq_le_sq₀ (abs_nonneg C) (div_nonneg hA (by norm_num))).mpr hReduced
    rw [sq_abs] at hSquare
    have hProduct := mul_le_mul_of_nonneg_left hOrdered hA
    nlinarith only [hSquare, hProduct]
  have hGram : D ^ 2 = A * B - C ^ 2 := by
    dsimp only [A, B, C, D, weightedNormSq, weightedDot, latticeDet]
    push_cast
    ring
  have hSqrtThree : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hProduct : Real.sqrt 3 * (Real.sqrt A * Real.sqrt B) ≤ 2 * |D| := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ)),
      Real.sq_sqrt hA, Real.sq_sqrt hB, sq_abs]
    nlinarith only [hFour, hGram]
  apply (le_div_iff₀ hSqrtThree).mpr
  rw [mul_comm _ (Real.sqrt 3)]
  have hAbs : |D| = (latticeDet v w).natAbs * H₁ * H₂ := by
    dsimp only [D]
    rw [abs_mul, abs_mul, abs_of_pos h₁, abs_of_pos h₂, ← Int.cast_abs, ← Nat.cast_natAbs]
    ring
  calc
    _ ≤ 2 * |D| := hProduct
    _ = _ := by rw [hAbs]; ring

set_option maxHeartbeats 80000 in
set_option profiler true in
theorem exists_weighted_reduced_basis (L : AddSubgroup (ℤ × ℤ)) (hL : L.index ≠ 0)
    {H₁ H₂ : ℝ} (h₁ : 0 < H₁) (h₂ : 0 < H₂) :
    ∃ v w : L,
      (∀ z : L, z ≠ 0 → weightedNormSq H₁ H₂ v ≤ weightedNormSq H₁ H₂ z) ∧
      (∀ z : L, ∃ a b : ℤ, z = a • v + b • w) ∧
      (latticeDet v w).natAbs = L.index ∧
      Real.sqrt (weightedNormSq H₁ H₂ v) * Real.sqrt (weightedNormSq H₁ H₂ w) ≤
        2 * L.index * H₁ * H₂ / Real.sqrt 3 := by
  obtain ⟨b, hMin⟩ := exists_weighted_shortest_basis L hL h₁ h₂
  let v := b 0
  let u := b 1
  have hv : v ≠ 0 := b.ne_zero 0
  have hA : 0 < weightedNormSq H₁ H₂ v :=
    weightedNormSq_pos h₁ h₂ (fun hz ↦ hv (Subtype.ext hz))
  let q := round (weightedDot H₁ H₂ v u / weightedNormSq H₁ H₂ v)
  let w := u - q • v
  have hDet : latticeDet v w = latticeDet v u := by
    change latticeDet (v : ℤ × ℤ) ((u : ℤ × ℤ) -
      (q * (v : ℤ × ℤ).1, q * (v : ℤ × ℤ).2)) = _
    simp only [latticeDet, Prod.fst_sub, Prod.snd_sub]
    ring
  have hDetAbs : (latticeDet v w).natAbs = L.index :=
    congrArg Int.natAbs hDet |>.trans (latticeDet_basis_natAbs L b)
  have hw : w ≠ 0 := by
    intro he
    apply hL
    rw [← hDetAbs, he]
    simp [latticeDet]
  have hProjection : weightedDot H₁ H₂ v w =
      weightedDot H₁ H₂ v u - (q : ℝ) * weightedNormSq H₁ H₂ v := by
    change weightedDot H₁ H₂ (v : ℤ × ℤ) ((u : ℤ × ℤ) -
      (q * (v : ℤ × ℤ).1, q * (v : ℤ × ℤ).2)) = _
    simp only [weightedDot, weightedNormSq, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Int.cast_mul]
    ring
  have hReduced : |weightedDot H₁ H₂ v w| ≤ weightedNormSq H₁ H₂ v / 2 := by
    have hRound : |weightedDot H₁ H₂ v u / weightedNormSq H₁ H₂ v - (q : ℝ)| ≤ 1 / 2 :=
      abs_sub_round _
    rw [hProjection, ← div_mul_cancel₀ (weightedDot H₁ H₂ v u) hA.ne', ← sub_mul,
      abs_mul, abs_of_pos hA]
    simpa only [div_eq_mul_inv, one_mul, mul_comm (2 : ℝ)⁻¹] using
      (mul_le_mul_of_nonneg_right hRound hA.le)
  refine ⟨v, w, hMin, ?_, hDetAbs, ?_⟩
  · intro z
    let a := b.repr z 0
    let c := b.repr z 1
    have hz : a • v + c • u = z := by
      simpa only [Fin.sum_univ_two] using b.sum_repr z
    refine ⟨a + c * q, c, ?_⟩
    rw [← hz]
    dsimp only [w]
    rw [add_smul, smul_sub, mul_smul, smul_smul]
    abel
  · simpa only [hDetAbs] using weighted_reduced_product H₁ H₂ h₁ h₂ v w (hMin w hw) hReduced

set_option maxHeartbeats 45000 in
set_option profiler true in
theorem weighted_length_ge_one {H₁ H₂ : ℝ} (h₁ : 1 ≤ H₁) (h₂ : 1 ≤ H₂)
    {v : ℤ × ℤ} (hv : v ≠ 0) : 1 ≤ Real.sqrt (weightedNormSq H₁ H₂ v) := by
  have hCoord {a : ℤ} (ha : a ≠ 0) {H : ℝ} (hH : 1 ≤ H) : 1 ≤ (H * (a : ℝ)) ^ 2 := by
    have haNat : 1 ≤ a.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr ha)
    have haReal : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast haNat
    rw [Nat.cast_natAbs, Int.cast_abs] at haReal
    have hAbs : 1 ≤ |H * (a : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (zero_le_one.trans hH)]
      simpa only [one_mul] using mul_le_mul hH haReal zero_le_one (zero_le_one.trans hH)
    simpa only [one_pow, sq_abs] using (sq_le_sq₀ zero_le_one (abs_nonneg _)).mpr hAbs
  apply (Real.le_sqrt (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))).mpr
  rw [one_pow]
  by_cases hv₁ : v.1 = 0
  · have hv₂ : v.2 ≠ 0 := fun h ↦ hv (Prod.ext hv₁ h)
    exact (hCoord hv₂ h₂).trans (le_add_of_nonneg_left (sq_nonneg _))
  · exact (hCoord hv₁ h₁).trans (le_add_of_nonneg_right (sq_nonneg _))

set_option maxHeartbeats 70000 in
set_option profiler true in
/-- The two lattice lengths give the heights used in the principal-unit grid. -/
theorem weightedCongruenceKernel_basis {p : ℕ} [NeZero p] (u v : (ZMod p)ˣ)
    (s t : ZMod 2) {H₁ H₂ : ℝ} (h₁ : 1 ≤ H₁) (h₂ : 1 ≤ H₂) :
    let L := weightedCongruenceKernel u v s t
    let g := Nat.card (Subgroup.closure ({u, v} : Set (ZMod p)ˣ))
    ∃ b₁ b₂ : L,
      (∀ z : L, ∃ c₁ c₂ : ℤ, z = c₁ • b₁ + c₂ • b₂) ∧
      (latticeDet b₁ b₂).natAbs = L.index ∧
      let A' := Real.sqrt 2 * Real.sqrt (weightedNormSq H₁ H₂ b₁)
      let B' := Real.sqrt 2 * Real.sqrt (weightedNormSq H₁ H₂ b₂)
      1 ≤ A' ∧ 1 ≤ B' ∧ 2 ≤ A' * B' ∧ A' * B' ≤ 8 * g * H₁ * H₂ / Real.sqrt 3 := by
  intro L g
  obtain ⟨hI, hIndex⟩ := weightedCongruenceKernel_index u v s t
  have h₁Pos : 0 < H₁ := zero_lt_one.trans_le h₁
  have h₂Pos : 0 < H₂ := zero_lt_one.trans_le h₂
  obtain ⟨b₁, b₂, _, hSpan, hDet, hProduct⟩ :=
    exists_weighted_reduced_basis L (Nat.ne_of_gt hI) h₁Pos h₂Pos
  have hb₁ : (b₁ : ℤ × ℤ) ≠ 0 := by
    intro he
    rw [he] at hDet
    exact (Nat.ne_of_gt hI) (by simpa [latticeDet] using hDet.symm)
  have hb₂ : (b₂ : ℤ × ℤ) ≠ 0 := by
    intro he
    rw [he] at hDet
    exact (Nat.ne_of_gt hI) (by simpa [latticeDet] using hDet.symm)
  have hl₁ := weighted_length_ge_one h₁ h₂ hb₁
  have hl₂ := weighted_length_ge_one h₁ h₂ hb₂
  have hSqrtTwo : 1 ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hScale : (Real.sqrt 2 * Real.sqrt (weightedNormSq H₁ H₂ b₁)) *
      (Real.sqrt 2 * Real.sqrt (weightedNormSq H₁ H₂ b₂)) =
        2 * (Real.sqrt (weightedNormSq H₁ H₂ b₁) * Real.sqrt (weightedNormSq H₁ H₂ b₂)) := by
    calc
      _ = Real.sqrt 2 ^ 2 *
          (Real.sqrt (weightedNormSq H₁ H₂ b₁) * Real.sqrt (weightedNormSq H₁ H₂ b₂)) := by ring
      _ = _ := by rw [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  refine ⟨b₁, b₂, hSpan, hDet, ?_, ?_, ?_, ?_⟩
  · simpa only [one_mul] using mul_le_mul hSqrtTwo hl₁ zero_le_one (Real.sqrt_nonneg 2)
  · simpa only [one_mul] using mul_le_mul hSqrtTwo hl₂ zero_le_one (Real.sqrt_nonneg 2)
  · have hLengthProduct := mul_le_mul hl₁ hl₂ zero_le_one
      (Real.sqrt_nonneg (weightedNormSq H₁ H₂ b₁))
    calc
      2 = 2 * (1 * 1) := by ring
      _ ≤ 2 * (Real.sqrt (weightedNormSq H₁ H₂ b₁) * Real.sqrt (weightedNormSq H₁ H₂ b₂)) :=
        mul_le_mul_of_nonneg_left hLengthProduct (by norm_num)
      _ = _ := hScale.symm
  · have hIUpper : (L.index : ℝ) ≤ 2 * g := by
      rcases hIndex with hi | hi
      · change L.index = g at hi
        rw [hi]
        linarith only [Nat.cast_nonneg (α := ℝ) g]
      · change L.index = 2 * g at hi
        exact_mod_cast hi.le
    calc
      _ = 2 * (Real.sqrt (weightedNormSq H₁ H₂ b₁) * Real.sqrt (weightedNormSq H₁ H₂ b₂)) :=
        hScale
      _ ≤ 2 * (2 * L.index * H₁ * H₂ / Real.sqrt 3) :=
        mul_le_mul_of_nonneg_left hProduct (by norm_num)
      _ ≤ 2 * (2 * (2 * g) * H₁ * H₂ / Real.sqrt 3) := by
        gcongr
      _ = _ := by ring

end LiftedCongruence

#print axioms LiftedCongruence.exponentCharacter_range
#print axioms LiftedCongruence.mem_weightedCongruenceKernel
#print axioms LiftedCongruence.weightedCongruenceKernel_index
#print axioms LiftedCongruence.weightedNormSq_pos
#print axioms LiftedCongruence.weightedNormSq_sublevel_finite
#print axioms LiftedCongruence.exists_weighted_shortest
#print axioms LiftedCongruence.weightedNormSq_zsmul
#print axioms LiftedCongruence.exists_weighted_shortest_basis
#print axioms LiftedCongruence.latticeDet_basis_natAbs
#print axioms LiftedCongruence.weighted_reduced_product
#print axioms LiftedCongruence.exists_weighted_reduced_basis
#print axioms LiftedCongruence.weighted_length_ge_one
#print axioms LiftedCongruence.weightedCongruenceKernel_basis
