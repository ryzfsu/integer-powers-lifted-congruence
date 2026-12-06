/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/

module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

namespace LiftedCongruence.TwoNormBound

def trace (D : ℕ) : ℕ :=
  if D % 4 = 3 then 1 else 0

def absDiscriminant (D : ℕ) : ℕ :=
  if D % 4 = 3 then D else 4 * D

def quadraticNorm (D t : ℕ) : ℕ :=
  if D % 4 = 3 then t * t + t + (D + 1) / 4 else t * t + D

/-- Each pair records a removed factor and its exact complementary factor in the base. -/
def SmoothWitness.valid (base : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | factor :: rest => factor.1 * factor.2 = base ∧ SmoothWitness.valid base rest

set_option maxHeartbeats 10000 in
def SmoothWitness.validDecidable (base : ℕ) :
    (factors : List (ℕ × ℕ)) → Decidable (SmoothWitness.valid base factors)
  | [] => isTrue trivial
  | factor :: rest =>
      @instDecidableAnd _ _ (inferInstance : Decidable (factor.1 * factor.2 = base))
        (SmoothWitness.validDecidable base rest)

instance (base : ℕ) (factors : List (ℕ × ℕ)) : Decidable (SmoothWitness.valid base factors) :=
  SmoothWitness.validDecidable base factors

def SmoothWitness.product (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map Prod.fst).prod

set_option maxHeartbeats 10000 in
theorem SmoothWitness.product_dvd_pow {base : ℕ} {factors : List (ℕ × ℕ)}
    (h : SmoothWitness.valid base factors) : SmoothWitness.product factors ∣ base ^ factors.length := by
  induction factors with
  | nil => exact one_dvd 1
  | cons factor rest ih =>
      rcases h with ⟨hfactor, hrest⟩
      change factor.1 * SmoothWitness.product rest ∣ base ^ (rest.length + 1)
      rw [pow_succ']
      exact Nat.mul_dvd_mul ⟨factor.2, hfactor.symm⟩ (ih hrest)

structure StripWitness where
  bezoutM : ℤ
  bezoutBase : ℤ
  factors₁ : List (ℕ × ℕ)
  factors₂ : List (ℕ × ℕ)

def StripWitness.Valid (w : StripWitness) (base M f₁ f₂ : ℕ) : Prop :=
  w.bezoutM * (M : ℤ) + w.bezoutBase * (base : ℤ) = 1 ∧
  f₁ = M * SmoothWitness.product w.factors₁ ∧ f₂ = M * SmoothWitness.product w.factors₂ ∧
  SmoothWitness.valid base w.factors₁ ∧ SmoothWitness.valid base w.factors₂

set_option maxHeartbeats 10000 in
instance (w : StripWitness) (base M f₁ f₂ : ℕ) : Decidable (w.Valid base M f₁ f₂) := by
  unfold StripWitness.Valid
  infer_instance

set_option maxHeartbeats 10000 in
/-- Every divisor of the norm coprime to the base divides the certified remainder. -/
theorem strip_greatest {base f M : ℕ} {factors : List (ℕ × ℕ)} (hcoprime : M.Coprime base)
    (hproduct : f = M * SmoothWitness.product factors) (hsmooth : SmoothWitness.valid base factors) :
    M ∣ f ∧ M.Coprime base ∧ ∀ d : ℕ, d ∣ f → d.Coprime base → d ∣ M := by
  refine ⟨⟨_, hproduct⟩, hcoprime, ?_⟩
  intro d hd hdbase
  have hcoproduct : d.Coprime (SmoothWitness.product factors) :=
    (hdbase.pow_right factors.length).of_dvd_right (SmoothWitness.product_dvd_pow hsmooth)
  exact hcoproduct.dvd_of_dvd_mul_right (hproduct ▸ hd)

set_option maxHeartbeats 10000 in
theorem StripWitness.coprime {w : StripWitness} {base M f₁ f₂ : ℕ} (h : w.Valid base M f₁ f₂) :
    M.Coprime base := by
  have hb : IsCoprime (M : ℤ) (base : ℤ) := ⟨w.bezoutM, w.bezoutBase, h.1⟩
  rw [Nat.Coprime, ← Int.gcd_natCast_natCast]
  exact Int.isCoprime_iff_gcd_eq_one.mp hb

def ExactValuation (p n a : ℕ) : Prop :=
  p ^ a ∣ n ∧ ¬ p ^ (a + 1) ∣ n

set_option maxHeartbeats 10000 in
instance (p n a : ℕ) : Decidable (ExactValuation p n a) := by
  unfold ExactValuation
  infer_instance

set_option maxHeartbeats 10000 in
theorem valuation_eq_factorization {p n a : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (h : ExactValuation p n a) : n.factorization p = a := by
  rcases h with ⟨hdiv, hnext⟩
  rw [hp.pow_dvd_iff_le_factorization hn] at hdiv hnext
  omega

structure Certificate where
  t₁ : ℕ
  t₂ : ℕ
  a₁ : ℕ
  a₂ : ℕ
  M : ℕ
  sameAtM : Bool
  stripWitness : StripWitness

def Certificate.sameAtP (c : Certificate) (p : ℕ) : Bool :=
  decide (c.t₁ % p = c.t₂ % p)

/-- The two signs multiply to +1 precisely when the branch choices agree. -/
def Certificate.signedIndex (c : Certificate) (p : ℕ) : ℤ :=
  (c.a₁ : ℤ) - (if c.sameAtM = c.sameAtP p then (c.a₂ : ℤ) else -(c.a₂ : ℤ))

def Certificate.index (c : Certificate) (p : ℕ) : ℕ :=
  (c.signedIndex p).natAbs

set_option maxHeartbeats 10000 in
theorem Certificate.index_le_add (c : Certificate) (p : ℕ) : c.index p ≤ c.a₁ + c.a₂ := by
  unfold Certificate.index Certificate.signedIndex
  split
  · simpa only [Int.natAbs_natCast] using Int.natAbs_sub_le (c.a₁ : ℤ) (c.a₂ : ℤ)
  · simpa only [Int.natAbs_neg, Int.natAbs_natCast] using Int.natAbs_sub_le (c.a₁ : ℤ) (-(c.a₂ : ℤ))

def Certificate.Valid (c : Certificate) (p D : ℕ) : Prop :=
  let base := p * absDiscriminant D
  let f₁ := quadraticNorm D c.t₁
  let f₂ := quadraticNorm D c.t₂
  c.t₁ ≠ c.t₂ ∧
  c.t₁ * c.t₁ ≤ 9 * D ∧ c.t₂ * c.t₂ ≤ 9 * D ∧
  0 < c.a₁ ∧ 0 < c.a₂ ∧ 1 < c.M ∧
  c.stripWitness.Valid base c.M f₁ f₂ ∧
  ExactValuation p f₁ c.a₁ ∧ ExactValuation p f₂ c.a₂ ∧
  ((c.M : ℤ) ∣ (if c.sameAtM then (c.t₁ : ℤ) - (c.t₂ : ℤ)
    else (c.t₁ : ℤ) + (c.t₂ : ℤ) + (trace D : ℤ))) ∧
  0 < c.index p

set_option maxHeartbeats 10000 in
instance (c : Certificate) (p D : ℕ) : Decidable (c.Valid p D) := by
  unfold Certificate.Valid
  dsimp only
  infer_instance

set_option maxHeartbeats 10000 in
theorem Certificate.stripped_parts {c : Certificate} {p D : ℕ} (h : c.Valid p D) :
    let base := p * absDiscriminant D
    c.M.Coprime base ∧
      ∀ t ∈ [c.t₁, c.t₂], c.M ∣ quadraticNorm D t ∧
        ∀ d : ℕ, d ∣ quadraticNorm D t → d.Coprime base → d ∣ c.M := by
  rcases h with ⟨_, _, _, _, _, _, hstrip, _, _, _, _⟩
  have hcoprime := StripWitness.coprime hstrip
  rcases hstrip with ⟨_, hf₁, hf₂, hs₁, hs₂⟩
  refine ⟨hcoprime, ?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · obtain ⟨hm, _, hmax⟩ := strip_greatest hcoprime hf₁ hs₁
    exact ⟨hm, hmax⟩
  · obtain ⟨hm, _, hmax⟩ := strip_greatest hcoprime hf₂ hs₂
    exact ⟨hm, hmax⟩

set_option maxHeartbeats 10000 in
theorem Certificate.endpoint_inputs {c : Certificate} {p D : ℕ} (h : c.Valid p D) :
    0 < c.index p ∧ c.index p ≤ c.a₁ + c.a₂ ∧
      p ^ c.a₁ ∣ quadraticNorm D c.t₁ ∧ p ^ c.a₂ ∣ quadraticNorm D c.t₂ := by
  rcases h with ⟨_, _, _, _, _, _, _, hfirst, hsecond, _, hindex⟩
  exact ⟨hindex, c.index_le_add p, hfirst.1, hsecond.1⟩

end LiftedCongruence.TwoNormBound
