/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrecisionRestriction
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-! The normalized transform preserves and reflects the universal property
of coefficient reduction inside the bounded constructible categories. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k] (m : ℕ) (B : BigEtaleSite.{0})
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "A" a:arg => characterOrderLevel ι ψ (a+1)
local notation "C" a:arg => (vectorBoundedConstructible k m (A a)).FullSubcategory
local notation "F" a:arg => boundedConstructibleVectorTransform k m (A a) (originalOrderCharacter ι ψ a) B (fourierOriginLift k) j
local notation "R" h:arg => originalOrderBoundedRestrict k m ι ψ h

/-- Fix the high-precision input. Fourier gives an equivalence of the
categories of arrows into restrictions of lower-precision complexes. -/
def originalOrderFourierReductionEquivalence {r t : ℕ} (h : r ≤ t) (X : C t) :
    StructuredArrow X (R h) ≌ StructuredArrow ((F t).obj X) (R h) := by
  have := originalOrderVectorTransform_isEquivalence k m B j ι ψ odd nt r
  have := originalOrderVectorTransform_isEquivalence k m B j ι ψ odd nt t
  exact (StructuredArrow.map₂ (𝟙 ((F t).obj X)) (originalOrderBoundedFourierRestrict k m B ι ψ j h).hom).asEquivalence

/-- A transition is universal for scalar restriction precisely when its
Fourier transform is. This tests the reduction against all bounded
constructible complexes at the lower precision. -/
def originalOrderFourierReduction_isInitial {r t : ℕ} (h : r ≤ t) (X : C t)
    (u : StructuredArrow X (R h)) :
    IsInitial u ≃ IsInitial ((originalOrderFourierReductionEquivalence k m B ι ψ j odd nt h X).functor.obj u) :=
  IsInitial.isInitialIffObj _ _

end DimensionGrowth.Fourier
