/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffinePhaseTwist
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVecLineCoefficients
public import TauCeti.AlgebraicGeometry.Pullback.SpecMap

/-! Integration in a single coordinate over an affine parameter algebra,
including the other phase terms pulled back from the input. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k] (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ)
    (B : BigEtaleSite.{0}) (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
variable (D : Type) [CommRing D] [Algebra k D]

/-- The first coordinate projection, contravariantly. -/
@[expose] def coordinateInputAlg : Polynomial D →ₐ[k] Polynomial (Polynomial D) :=
  Polynomial.mapAlgHom (Polynomial.CAlgHom : D →ₐ[k] Polynomial D)

/-- The product of the two distinguished variables over the parameter algebra. -/
@[expose] def coordinatePair (D : Type) [CommRing D] : Polynomial (Polynomial D) :=
  Polynomial.X * Polynomial.C Polynomial.X

local notation "sp" f:arg => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f))
local notation "pr" R:arg => Spec.map (CommRingCat.ofHom (Polynomial.C : Polynomial R →+* Polynomial (Polynomial R)))
local notation "input" R:arg => coordinateInputAlg k R
local notation "T" s:arg => affineFourierTwist k Λ ψ B o s
local notation "P" f:arg => etaleModuleDerivedInverseImagePlus.{0,0} Λ f
local notation "Dplus" R:arg => DerivedCategory.Plus (EtaleModules.{0,0} Λ (Spec (.of (Polynomial R))))

/-- Pullback and exact tensor for one coordinate of the unnormalized integral. -/
@[expose] def coordinateIntegrand := (P (sp (input D))) ⋙ T (coordinatePair D)

/-- The addition law allows an arbitrary phase on the input line to be applied
before its one-coordinate Fourier integral. -/
def coordinateIntegrand_inputTwist (s : Polynomial D) :
    T s ⋙ coordinateIntegrand k Λ ψ B o D ≅
      (P (sp (input D))) ⋙ T ((input D) s + coordinatePair D) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (affineFourierTwist_pullback k Λ ψ B o (input D) s) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
      (affineFourierTwist_add k Λ ψ B o ((input D) s) (coordinatePair D))

variable [IsDomain D] [IsIntegrallyClosed D] [Countable D]
variable (unit : IsUnit (Fintype.card k : Λ)) (sum : ∑ t : k, ψ t = 0)
include unit sum in
/-- In one coordinate, the canonical comparison is invertible for the sum of
xy and any input phase. All other coordinates may occur in the parameter ring. -/
theorem coordinateIntegral_compactToStar (cpt : CompactificationOf (Over.mk (pr D)))
    (K : Dplus D) (s : Polynomial D) : IsIso ((derivedLowerShriekToDirectImage.{0,0} Λ (pr D) cpt).app
      ((T ((input D) s + coordinatePair D)).obj ((P (sp (input D))).obj K))) := by
  apply (NatTrans.isIso_app_iff_of_iso _ ((coordinateIntegrand_inputTwist k Λ ψ B o D s).app K)).1
  exact vectorLine_polynomialComparison k Λ unit ψ sum B o cpt ((T s).obj K)

end DimensionGrowth.Fourier
