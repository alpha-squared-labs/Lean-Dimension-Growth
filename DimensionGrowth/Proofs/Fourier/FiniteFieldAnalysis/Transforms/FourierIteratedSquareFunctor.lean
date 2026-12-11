/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Convolution.FourierIteratedConvolution
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Convolution.FourierConvolutionFibre
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierInversionKernel

/-! Functorial convolution and iterated integration for the normalized Fourier square. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.Blowup Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

private def compactComposition {Λ : Type} [CommRing Λ] [Finite Λ] {X W Z : Scheme.{0}}
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace W] [QuasiSeparatedSpace W]
    [CompactSpace Z] [QuasiSeparatedSpace Z] (p : X ⟶ W) (g : W ⟶ Z) (r : X ⟶ Z)
    [IsSeparated p] [LocallyOfFiniteType p] [IsSeparated g] [LocallyOfFiniteType g]
    (hr : r = p ≫ g) (jp : CompactificationOf (Over.mk p)) (jg : CompactificationOf (Over.mk g))
    (jr : CompactificationOf (Over.mk r)) :
    derivedLowerShriek.{0,0} r jr Λ ≅ derivedLowerShriek.{0,0} p jp Λ ⋙ derivedLowerShriek.{0,0} g jg Λ := by
  subst r
  exact isoOfIsTorsionPlusι (derivedLowerShriekCompIso Λ p g jp jg jr)

variable (k : Type) [Field k] [Fintype k] (m : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ]
    (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "π" => fourierVectorBase k m
local notation "out" => vectorOuterProjection k m
local notation "pair" => pullback (π) (π)
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "p₁" => pullback.fst (π) (π)
local notation "p₂" => pullback.snd (π) (π)
local notation "q₁" => tripleProduct₁₂ (π) (π) (π)
local notation "q₂" => tripleProduct₂₃ (π) (π) (π)
local notation "q₃" => vectorTripleProjection k m
local notation "s" => vectorConvolutionPhase k m
local notation "L" => affineLineArtinSchreierSheaf k Λ ψ B o
local notation "I" t => etaleModuleDerivedInverseImagePlus.{0,0} Λ t
local notation "T" => etaleModuleDerivedTensorRight Λ ((etaleModuleInverseImage.{0,0} Λ (s)).obj (L))
    (vectorConvolutionKernel_exact k m Λ ψ B o)

attribute [local instance] fourierVectorIntegralCommShift

/-- The two normalizing shifts commute with integration, naturally in the input. -/
def normalizedVectorSquareConvolutionFunctor (j : CompactificationOf (Over.mk (π)))
    (jq : CompactificationOf (Over.mk (q₃))) :
    let F := normalizedVectorTransform k m Λ ψ B o j
    F ⋙ F ≅ vectorTripleIntegral k m Λ ψ B o jq ⋙ shiftFunctor _ (2*(m:ℤ)) := by
  let G := fourierVectorIntegral k m Λ ψ B o j
  let S := shiftFunctor (DerivedCategory.Plus (EtaleModules.{0,0} Λ (V))) (m:ℤ)
  let twice := shiftFunctorAdd' (DerivedCategory.Plus (EtaleModules.{0,0} Λ (V))) (m:ℤ) m (2*m) (by omega)
  exact Functor.isoWhiskerLeft G (Functor.isoWhiskerRight (G.commShiftIso (m:ℤ)) S) ≪≫
    Functor.isoWhiskerLeft (G ⋙ G) twice.symm ≪≫
    Functor.isoWhiskerRight (vectorIntegralSquareIso k m Λ ψ B o j jq) (shiftFunctor _ (2*(m:ℤ)))

/-- The normalized Fourier square, as a natural isomorphism to iterated compact integration. -/
def normalizedVectorSquare_iteratedFunctor (j : CompactificationOf (Over.mk (π)))
    (jo : CompactificationOf (Over.mk (out))) (jp : CompactificationOf (Over.mk (p₂))) :
    let F := normalizedVectorTransform k m Λ ψ B o j
    F ⋙ F ≅ (I (p₁)) ⋙ vectorMiddleIntegral k m Λ ψ B o jo ⋙
      derivedLowerShriek.{0,0} (p₂) jp Λ ⋙ shiftFunctor _ (2*(m:ℤ)) := by
  have : CompactSpace ↥(pair) := QuasiCompact.compactSpace_of_compactSpace (p₂)
  have : QuasiSeparatedSpace ↥(pair) := quasiSeparatedSpace_of_quasiSeparated (p₂)
  have : CompactSpace ↥(tripleProduct (π) (π) (π)) := QuasiCompact.compactSpace_of_compactSpace (q₂)
  have : QuasiSeparatedSpace ↥(tripleProduct (π) (π) (π)) := quasiSeparatedSpace_of_quasiSeparated (q₂)
  have eq₁ : (out) ≫ (p₁) = (q₁) ≫ (p₁) := pullback.lift_fst ..
  have eq₂ : (out) ≫ (p₂) = (q₃) := pullback.lift_snd ..
  have : LocallyOfFiniteType (out) := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (vectorOuter_isPullback k m) inferInstance
  have : IsSeparated (out) := MorphismProperty.of_isPullback (P := @IsSeparated) (vectorOuter_isPullback k m) inferInstance
  have : LocallyOfFiniteType (q₃) := eq₂ ▸ (inferInstanceAs (LocallyOfFiniteType ((out) ≫ (p₂))))
  have : IsSeparated (q₃) := eq₂ ▸ (inferInstanceAs (IsSeparated ((out) ≫ (p₂))))
  have : QuasiCompact (q₃) := quasiCompact_of_compactSpace (q₃)
  let jq : CompactificationOf (Over.mk (q₃)) := IsCofiltered.nonempty.some
  let H := derivedLowerShriek.{0,0} (out) jo Λ ⋙ derivedLowerShriek.{0,0} (p₂) jp Λ
  let e : (I ((q₁) ≫ (p₁))) ≅ (I (p₁)) ⋙ (I (out)) :=
    eqToIso (by rw [eq₁]) ≪≫ etaleModuleDerivedInverseImagePlusCompIsoAny Λ (out) (p₁)
  let compact := compactComposition (Λ := Λ) (out) (p₂) (q₃) eq₂.symm jo jp jq
  exact normalizedVectorSquareConvolutionFunctor k m Λ ψ B o j jq ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft ((I ((q₁) ≫ (p₁))) ⋙ (T)) compact ≪≫
      Functor.isoWhiskerRight e ((T) ⋙ H)) (shiftFunctor _ (2*(m:ℤ)))

end DimensionGrowth.Fourier
