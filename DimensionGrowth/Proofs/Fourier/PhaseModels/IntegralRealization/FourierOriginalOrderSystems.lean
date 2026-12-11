/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierUniversalReduction
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientSystems

/-! Fourier equivalence on the original tower of finite character orders,
with its semilinear transition maps and universal coefficient reductions. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
variable (k : Type) [Field k] [Fintype k] (m : ℕ) (B : BigEtaleSite.{0})
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "A" n:arg => characterOrderLevel ι ψ (n+1)
local notation "F" => fun n ↦ boundedConstructibleVectorTransform k m (A n) (originalOrderCharacter ι ψ n) B (fourierOriginLift k) j
local notation "R" => fun n ↦ originalOrderBoundedRestrict k m ι ψ (Nat.le_succ n)
local notation "σ" => fun n ↦ originalOrderBoundedFourierRestrict k m B ι ψ j (Nat.le_succ n)

/-- Original systems of levelwise bounded constructible complexes. -/
abbrev OriginalOrderSystem := CoefficientSystem (R)

/-- Fourier on compatible families of complexes and morphisms. -/
@[expose] def originalOrderSystemTransform : OriginalOrderSystem k m ι ψ ⥤ OriginalOrderSystem k m ι ψ :=
  CoefficientSystem.transform (R) (F) (σ)

include odd nt in
/-- Every compatible system of morphisms has a unique Fourier preimage,
and every target system has a compatible preimage. -/
theorem originalOrderSystemTransform_isEquivalence : (originalOrderSystemTransform k m B ι ψ j).IsEquivalence := by
  have : ∀ n, ((F) n).IsEquivalence := originalOrderVectorTransform_isEquivalence k m B j ι ψ odd nt
  exact CoefficientSystem.transform_isEquivalence (R) (F) (σ)

/-- At all positive precisions simultaneously Fourier induces an equivalence
on systems whose transitions are universal for bounded constructible targets. -/
def originalOrderUniversalSystemEquivalence :
    (CoefficientSystem.hasUniversalReductions (R)).FullSubcategory ≌
      (CoefficientSystem.hasUniversalReductions (R)).FullSubcategory := by
  have : ∀ n, ((F) n).IsEquivalence := originalOrderVectorTransform_isEquivalence k m B j ι ψ odd nt
  exact CoefficientSystem.universalReductionEquivalence (R) (F) (σ)

end DimensionGrowth.Fourier
