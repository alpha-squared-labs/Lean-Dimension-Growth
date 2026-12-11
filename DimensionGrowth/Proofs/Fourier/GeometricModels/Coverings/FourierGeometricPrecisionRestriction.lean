/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldScalarRestriction
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricFieldEquivalence
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierExtensionRationalSystems

/-! Finite restriction of coefficients, in particular adjacent integral precision,
for the geometric vector Fourier transform on the extension-field space. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

variable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [Fintype k] (m : ℕ)
    (B : BigEtaleSite.{0}) (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    {R S : Type} [CommRing R] [CommRing S] [Finite R] [Finite S]
    (ρ : R →+* S) (χ : AddChar k R) (τ : AddChar k S) (h : ∀ a, ρ (χ a) = τ a)
local notation "res" => boundedConstructibleFiniteRingRestrict ρ Ω m
local notation "F" A:arg u:arg => fieldBoundedVectorFourier k Ω m A u B o j
local notation "jΩ" => (IsCofiltered.nonempty.some : CompactificationOf (Over.mk (fourierVectorBase Ω m)))

/-- For arbitrary compatible finite-ring characters, restriction of scalars
commutes naturally with the geometric normalized transform. -/
def fieldBoundedVectorFourierRestrictScalars : (res) ⋙ (F R χ) ≅ (F S τ) ⋙ (res) :=
  Functor.isoWhiskerLeft (res) (fieldBoundedVectorFourier_coordinateIso k Ω m R χ B o j) ≪≫
    fieldBoundedCoordinateFourierRestrictScalars B Ω ρ χ τ h m o (jΩ) ≪≫
    Functor.isoWhiskerRight (fieldBoundedVectorFourier_coordinateIso k Ω m S τ B o j).symm (res)

variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (E : IntermediateField ℚ_[2] (PadicAlgCl 2))
    [FiniteDimensional ℚ_[2] E] (inc : characterCoefficientField ι ψ ≤ E)
    (jc : CompactificationOf (Over.mk (fourierVectorBase Ω m)))
local notation "A" n:arg => extensionIntegerLevel E n
local notation "α" n:arg => extensionIntegerCharacter ι ψ E inc n
local notation "G" n:arg => fieldBoundedCoordinateFourier k Ω m (α n) B (fourierOriginLift k) jc
local notation "G'" n:arg => fieldBoundedVectorFourier k Ω m (A n) (α n) B (fourierOriginLift k) j

/-- The Ω-coordinate Fourier equivalences commute with each integral quotient. -/
def extensionGeometricCoordinateFourierRestrict {s t : ℕ} (le : s ≤ t) :
    let U := boundedConstructibleRestrict (extensionIntegerReduce E le) (Ideal.Quotient.factor_surjective _) Ω m
    U ⋙ (G t) ≅ (G s) ⋙ U :=
  fieldBoundedCoordinateFourierRestrictScalars B Ω (extensionIntegerReduce E le) (α t) (α s)
    (extensionIntegerCharacter_reduce ι ψ E inc le) m (fourierOriginLift k) jc

/-- The base-changed Fourier equivalences commute with each integral quotient. -/
def extensionGeometricVectorFourierRestrict {s t : ℕ} (le : s ≤ t) :
    let U := boundedConstructibleRestrict (extensionIntegerReduce E le) (Ideal.Quotient.factor_surjective _) Ω m
    U ⋙ (G' t) ≅ (G' s) ⋙ U :=
  fieldBoundedVectorFourierRestrictScalars k Ω m B (fourierOriginLift k) j (extensionIntegerReduce E le)
    (α t) (α s) (extensionIntegerCharacter_reduce ι ψ E inc le)

end DimensionGrowth.Fourier
