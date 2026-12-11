/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteFlatPhaseBoundary
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedIntegralStratumRanks
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedParameterFibres
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedAllPrecisionOpen
import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCoordinateComposition
import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedChartCodimension

/-! After projecting a signed cell to its phase value, compact integration
along the remaining line recovers the original cohomology. The quadratic
factor is the scalar reduction of the original integral sign. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.EtaleCohomology Stacks.ArtinSchreier Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier EtaleLinearHom EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory Sheaf.braidedCategory
  isMonoidal_W_etaleModules
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k R A : Type} [Field k] [Fintype k] [CommRing R] [Algebra k R]
  [CommRing A] [Nontrivial A] [Algebra k A]
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f))
local notation "up" Λ:arg => sheafCompose (Spec (.of A)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} Λ)
local notation "single" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)
local notation "shr" Λ:arg f:arg j:arg => derivedLowerShriek.{0,0} f j Λ
variable {D Λ : Type} [CommRing D] [CommRing Λ] [Finite Λ] (q : D →+* Λ)
    (u : A) (et : Algebra.Etale A (KummerSign.Cover u)) (χ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "sign" => (extendCoeff (Spec (.of A)) q).obj (KummerSign.signSheaf u et D)

/-- This comparison uses the scalar-reduced integral sign on an arbitrary
affine source, with no normality or flatness hypothesis on the source. -/
def finiteSigned_residualTwist (r : A) :
    (single).obj (finiteEtaleSignedCoefficient q u et r χ) ≅
      (affineFourierTwist k Λ χ B o r).obj ((single).obj ((up Λ).obj (sign))) := by
  let G := ArtinSchreierTwist.characterSheaf r (ArtinSchreierTwist.finiteEtale_fibre k A r).1 χ
  let L := affineFourierPhase k Λ χ B o r
  let e := (multiplierPhaseCharacterIso χ B o r (ArtinSchreierTwist.finiteEtale_fibre k A r).1).some
  let sh := presheafToSheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{0} Λ)
  let input : G ⊗ (sign) ≅ (tensorCoefficientRight (sign)).obj G :=
    (sheafificationIso G ⊗ᵢ sheafificationIso (sign)) ≪≫ Functor.Monoidal.μIso sh _ _
  let pair := (up Λ).mapIso input ≪≫ (liftedTensorCoefficientRight Λ (sign)).app G
  let twist := affineFourierPhase_exact k Λ χ B o r
  have := twist.1
  have := twist.2.1
  have := twist.2.2
  exact (single).mapIso (pair ≪≫ (e ⊗ᵢ Iso.refl _) ≪≫ β_ L _) ≪≫
    ((Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle (tensorRight L) 0).app _).symm

variable (h : R →ₐ[k] A) (s : R) {Y : Scheme.{0}} [CompactSpace Y] [QuasiSeparatedSpace Y]
    (g : Spec (.of R) ⟶ Y) [LocallyOfFiniteType (sp h)] [IsSeparated g] [LocallyOfFiniteType g]
    (jh : CompactificationOf (Over.mk (sp h))) (jg : CompactificationOf (Over.mk g))
    (j : CompactificationOf (Over.mk ((sp h) ≫ g)))

/-- Integrate the reduced sign up to the phase space, twist by the retained
phase there, and then integrate to the original parameter. The isomorphism is
on the full complexes and includes cohomology supported on the bad divisor. -/
def finiteSigned_residualPhaseIntegral :
    (shr Λ ((sp h) ≫ g) j).obj ((single).obj (finiteEtaleSignedCoefficient q u et (h s) χ)) ≅
      (shr Λ g jg).obj ((affineFourierTwist k Λ χ B o s).obj
        ((shr Λ (sp h) jh).obj ((single).obj ((up Λ).obj (sign))))) := by
  let K := (single).obj ((up Λ).obj (sign))
  let L := affineFourierPhase k Λ χ B o s
  have free : IsLocallyFreeEtaleModule Λ L := isLocallyFreeEtaleModule_inverseImage Λ _
    (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ χ B o)
  let hp := isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_inverseImage Λ (sp h) free)
  let pull := (etaleModuleDerivedTensorRightIsoOfIso Λ (affineFourierPhase_pullback k Λ χ B o h s) hp
    (affineFourierPhase_exact k Λ χ B o (h s))).app K
  let proj := (isoOfIsTorsionPlusι ((derivedLowerShriekProjectionFormula Λ) (sp h) jh L free
    (affineFourierPhase_exact k Λ χ B o s) hp).some).app K
  exact (shr Λ ((sp h) ≫ g) j).mapIso (finiteSigned_residualTwist q u et χ B o (h s)) ≪≫
    (isoOfIsTorsionPlusι (derivedLowerShriekCompIso Λ (sp h) g jh jg j)).app _ ≪≫
    (shr Λ g jg).mapIso ((shr Λ (sp h) jh).mapIso pull.symm ≪≫ proj)

end DimensionGrowth.Fourier
