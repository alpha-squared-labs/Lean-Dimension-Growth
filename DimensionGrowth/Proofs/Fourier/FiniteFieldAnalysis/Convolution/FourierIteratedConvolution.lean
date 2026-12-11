/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Convolution.FourierSquareConvolution
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Convolution.FourierConvolutionFibre
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierInversionKernel

/-! Integrate the middle vector over the two outer vectors first in the
square of the normalized Fourier transform. -/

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

private def compactFactor {Λ : Type} [CommRing Λ] [Finite Λ] {X W Z : Scheme.{0}}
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

/-- The integral over the middle vector with given coefficients on the
outer pair. This functor computes the kernel through which the square factors. -/
@[expose] def vectorMiddleIntegral (j : CompactificationOf (Over.mk (vectorOuterProjection k m))) :
    DerivedCategory.Plus (EtaleModules.{0,0} Λ (pair)) ⥤ DerivedCategory.Plus (EtaleModules.{0,0} Λ (pair)) :=
  (I (out)) ⋙ (T) ⋙ derivedLowerShriek.{0,0} (out) j Λ

/-- The actual normalized square first integrates its sum phase over the
middle vector with the input pulled back from the first outer vector, then
pushes to the output and shifts by [2m]. -/
def normalizedVectorSquare_iterated (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (jo : CompactificationOf (Over.mk (vectorOuterProjection k m)))
    (jp : CompactificationOf (Over.mk (pullback.snd (fourierVectorBase k m) (fourierVectorBase k m))))
    (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ (V))) :
    (normalizedVectorTransform k m Λ ψ B o j).obj ((normalizedVectorTransform k m Λ ψ B o j).obj M) ≅
      ((derivedLowerShriek.{0,0} (p₂) jp Λ).obj
        ((vectorMiddleIntegral k m Λ ψ B o jo).obj ((I (p₁)).obj M)))⟦2*(m:ℤ)⟧ := by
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
  let e : ((I ((q₁) ≫ (p₁))).obj M) ≅ (I (out)).obj ((I (p₁)).obj M) :=
    eqToIso (by rw [eq₁]) ≪≫ (etaleModuleDerivedInverseImagePlusCompIsoAny Λ (out) (p₁)).app M
  exact normalizedVectorSquareConvolution k m Λ ψ B o j jq M ≪≫ (shiftFunctor _ (2*(m:ℤ))).mapIso
    ((compactFactor (out) (p₂) (q₃) eq₂.symm jo jp jq).app _ ≪≫ H.mapIso ((T).mapIso e))

end DimensionGrowth.Fourier
