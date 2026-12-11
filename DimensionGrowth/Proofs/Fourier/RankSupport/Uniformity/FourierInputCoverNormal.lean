/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierInputCoverLine
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityFrequencyRing
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.NormalFibre

/-! Normality and integrality on the two frequency charts of the reciprocal input cover. -/
public noncomputable section
open AlgebraicGeometry Polynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
variable (k : Type) [CommRing k] [IsDomain k] [IsIntegrallyClosed k] (q : ℕ) (hq : 2 ≤ q)
local notation "D" => (1-Polynomial.X^(q-1) : Polynomial k)
local notation "V" => Localization.Away (D)
local notation "P" => infinityFinitePolynomial q (Polynomial.X : Polynomial k) (-1 : (Polynomial k)ˣ)
local notation "B" => AdjoinRoot (P)
local notation "ξ" => AdjoinRoot.of (P) (Polynomial.X : Polynomial k)

omit [IsIntegrallyClosed k] in
include hq in
private theorem divisor_ne : (D) ≠ 0 := by
  intro h
  have val := congrArg (eval (0:k)) h
  simp [zero_pow (by omega : q-1 ≠ 0)] at val

/-- The actual compactified input ring on the standard line is a normal
domain, and its reciprocal input coordinate is nonzero. -/
theorem frequencyShift_inputLineNormal (two : 2 ≤ q) :
    IsDomain (B) ∧ IsIntegrallyClosed (B) ∧ (ξ) ≠ 0 := by
  let e := frequencyShift_inputLineIso k q two
  have nd := divisor_ne k q two
  have : IsDomain (V) := Localization.Away.isDomain nd
  have nz := powers_le_nonZeroDivisors_of_noZeroDivisors nd
  have : IsIntegrallyClosed (V) := isIntegrallyClosed_of_isLocalization (V) _ nz
  have : IsDomain (B) := Function.Injective.isDomain e e.injective
  refine ⟨inferInstance,IsIntegrallyClosed.of_equiv e.symm,?_⟩
  intro h
  have w := congrArg e h
  rw [map_zero] at w
  change frequencyShift_inputLineIso k q two (ξ) = 0 at w
  rw [frequencyShift_inputLineIso_coordinate] at w
  have hx := (map_ne_zero_iff _ (IsLocalization.injective (V) nz)).2
    (Polynomial.X_ne_zero : (Polynomial.X : Polynomial k) ≠ 0)
  have hi : IsLocalization.Away.invSelf (S := (V)) (D) ≠ 0 := by
    intro h₀
    have rel := IsLocalization.Away.mul_invSelf (S := (V)) (D)
    rw [h₀,mul_zero] at rel
    exact zero_ne_one rel
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hx)) hi w

section Charts
variable {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] {c : A} (hc : c ≠ 0)
variable {d : Polynomial A} (hd : d ≠ 0)
local notation "R" => Localization.Away d
local notation "U" => Localization.Away (algebraMap A (R) c)

include hd hc in
/-- On any principal open in the frequency line, puncturing at a nonzero
coordinate of a normal integral input preserves normality and integrality. -/
theorem frequencyShift_chartPunctureNormal :
    IsDomain (U) ∧ IsIntegral (Spec (.of (U))) ∧ IsNormal (Spec (.of (U))) := by
  have : IsDomain (R) := Localization.Away.isDomain hd
  have nz := powers_le_nonZeroDivisors_of_noZeroDivisors hd
  have : IsIntegrallyClosed (R) := isIntegrallyClosed_of_isLocalization (R) _ nz
  have hc' : algebraMap A (R) c ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply A (Polynomial A) (R)]
    apply (map_ne_zero_iff _ (IsLocalization.injective (R) nz)).2
    exact Polynomial.C_ne_zero.mpr hc
  have : IsDomain (U) := Localization.Away.isDomain hc'
  have : IsIntegrallyClosed (U) := isIntegrallyClosed_of_isLocalization (U) _
    (powers_le_nonZeroDivisors_of_noZeroDivisors hc')
  exact ⟨inferInstance,inferInstance,isNormal_spec_of_isIntegrallyClosed (U)⟩

end Charts
end DimensionGrowth.Fourier
