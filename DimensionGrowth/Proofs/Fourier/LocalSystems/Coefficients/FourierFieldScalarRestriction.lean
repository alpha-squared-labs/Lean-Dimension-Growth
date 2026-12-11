/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteCoefficientRestriction
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierCharacterScalarExtension
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientFieldEnlargement
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldBoundedTransform
import all DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierTransformReduction

/-! Restriction of finite coefficients for the original character on an arbitrary
extension field, on all complexes including those without arithmetic descent. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.EtaleCohomology Stacks.DerivedFunctor
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] padicIntAlgebraOfRat HasDerivedCategory.standard Sheaf.monoidalCategory
  isMonoidal_W_etaleModules etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  Limits.comp_preservesFiniteLimits Limits.comp_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable (B : BigEtaleSite.{0}) {k : Type} [Field k] [Fintype k] (Ω : Type) [Field Ω] [Algebra k Ω] {R S : Type}
    [CommRing R] [CommRing S] [Finite R] [Finite S] (ρ : R →+* S)
    (χ : AddChar k R) (τ : AddChar k S) (comp : ∀ a, ρ (χ a) = τ a) (m : ℕ)
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase Ω m)))

/-- Extending the coefficients of the actual arithmetic vector pairing
kernel gives the kernel for the extended additive character. -/
def fieldVectorKernelExtendScalars :
    (etaleModuleExtendScalars ρ _).obj (fieldVectorPairingKernel k Ω m R χ B o) ≅
      fieldVectorPairingKernel k Ω m S τ B o := by
  let A := specObject (Polynomial k) B (schemeSizeBelow_spec_polynomial k B)
  let x := Stacks.EtaleCohomology.affineLineOrigin k
  let μ := artinSchreierCharacter k (Polynomial k) Polynomial.X χ x o
  let ν := artinSchreierCharacter k (Polynomial k) Polynomial.X τ x o
  let e := characterLineExtendScalars ρ B A x μ ν
    (isOpen_ker_artinSchreierCharacter k _ _ _ _ x o)
    (isOpen_ker_artinSchreierCharacter k _ _ _ _ x o)
    (fun g ↦ by exact comp _)
  let f := fourierVectorPairing Ω m ≫ Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k Ω)))
  let a := (etaleModuleInverseImageAdj.{0,0} R f).comp (etaleModuleExtendScalarsAdj ρ _)
  let b := (etaleModuleExtendScalarsAdj ρ _).comp (etaleModuleInverseImageAdj.{0,0} S f)
  exact (a.leftAdjointUniq (b.ofNatIsoRight (etaleModuleDirectImageRestrictScalars ρ f))).app _ ≪≫
    (etaleModuleInverseImage.{0,0} S f).mapIso e

/-- Restriction of scalars commutes naturally with the normalized vector
Fourier transform on the full bounded-below category whenever ρ carries
the first additive character to the second. -/
def fieldCoordinateFourierRestrictScalars :
    (etaleModuleRestrictScalars ρ _).mapDerivedCategoryPlus ⋙ fieldCoordinateFourier k Ω m R χ B o j ≅
      fieldCoordinateFourier k Ω m S τ B o j ⋙ (etaleModuleRestrictScalars ρ _).mapDerivedCategoryPlus := by
  let D := (etaleModuleRestrictScalars ρ (Spec (.of (MvPolynomial (Fin m) Ω)))).mapDerivedCategoryPlus
  let p := fourierVectorBase Ω m
  let fst := pullback.fst p p
  let snd := pullback.snd p p
  let jc := j.baseChange (IsPullback.of_hasPullback p p)
  let LR := fieldVectorPairingKernel k Ω m R χ B o
  let LS := fieldVectorPairingKernel k Ω m S τ B o
  let hR := fieldVectorPairingKernel_exact k Ω m R χ B o
  let hS := fieldVectorPairingKernel_exact k Ω m S τ B o
  let d₁ := inverseImageSquare ρ fst
  let d₂ := derivedTensorSquare ρ LR LS hR hS (fieldVectorKernelExtendScalars B Ω ρ χ τ comp m o)
  let d₃ := lowerShriekPlusRestrictScalars ρ snd jc
  let core : D ⋙ fieldCoordinateIntegral k Ω m R χ B o j ≅ fieldCoordinateIntegral k Ω m S τ B o j ⋙ D :=
    Functor.isoWhiskerRight d₁ (etaleModuleDerivedTensorRight R LR hR ⋙ derivedLowerShriek.{0,0} snd jc R) ≪≫
    Functor.isoWhiskerLeft (etaleModuleDerivedInverseImagePlus.{0,0} S fst)
      (Functor.isoWhiskerRight d₂ (derivedLowerShriek.{0,0} snd jc R) ≪≫
        Functor.isoWhiskerLeft (etaleModuleDerivedTensorRight S LS hS) d₃)
  exact Functor.isoWhiskerRight core _ ≪≫ Functor.isoWhiskerLeft _ (D.commShiftIso (m:ℤ)).symm

/-- The transform comparison restricts to the actual bounded constructible
categories for every map of finite coefficient rings. -/
def fieldBoundedCoordinateFourierRestrictScalars :
    let G := boundedConstructibleFiniteRingRestrict ρ Ω m
    G ⋙ fieldBoundedCoordinateFourier k Ω m χ B o j ≅
      fieldBoundedCoordinateFourier k Ω m τ B o j ⋙ G := by
  apply ((vectorBoundedConstructible Ω m R).fullyFaithfulι.whiskeringRight _).preimageIso
  exact Functor.isoWhiskerLeft (vectorBoundedConstructible Ω m S).ι
    (fieldCoordinateFourierRestrictScalars B Ω ρ χ τ comp m o j)

end DimensionGrowth.Fourier
