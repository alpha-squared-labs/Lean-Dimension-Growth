/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldConvolutionPhase
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldKernelConvolution
import all DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierIteratedSquareFunctor
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Convolution.FourierConvolutionFibre
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierInversionKernel

/-! The square of the normalized Ω-coordinate transform on all bounded-below Ω-complexes, as an iterated sum-phase integral. -/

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

variable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [Fintype k] (m : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ]
    (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "π" => fourierVectorBase Ω m
local notation "out" => vectorOuterProjection Ω m
local notation "pair" => pullback (π) (π)
local notation "V" => Spec (.of (MvPolynomial (Fin m) Ω))
local notation "p₁" => pullback.fst (π) (π)
local notation "p₂" => pullback.snd (π) (π)
local notation "q₁" => tripleProduct₁₂ (π) (π) (π)
local notation "q₂" => tripleProduct₂₃ (π) (π) (π)
local notation "q₃" => vectorTripleProjection Ω m
local notation "s" => vectorConvolutionPhase Ω m ≫ Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k Ω)))
local notation "L" => affineLineArtinSchreierSheaf k Λ ψ B o
local notation "I" t => etaleModuleDerivedInverseImagePlus.{0,0} Λ t
local notation "T" => etaleModuleDerivedTensorRight Λ ((etaleModuleInverseImage.{0,0} Λ (s)).obj (L))
    (pivotExact ψ B o (s))


local notation "K" => fieldVectorPairingKernel k Ω m Λ ψ B o
local notation "ex" => fieldVectorPairingKernel_exact k Ω m Λ ψ B o
local notation "integ" j:arg => fieldCoordinateIntegral k Ω m Λ ψ B o j
local notation "Sh" => DerivedCategory.Plus (EtaleModules.{0,0} Λ (V))
local instance fieldCoordinateIntegralCommShift (j : CompactificationOf (Over.mk (π))) : (integ j).CommShift ℤ := by
  letI : (etaleModuleDerivedTensorRight Λ (K) (ex)).CommShift ℤ := by
    have h := (ex)
    have := h.1
    have := h.2.1
    have := h.2.2
    unfold etaleModuleDerivedTensorRight
    infer_instance
  unfold fieldCoordinateIntegral integralTransform
  infer_instance

/-- The two geometric coordinate integrals convolve to the arithmetic sum
phase on the Ω triple product. -/
def fieldCoordinateIntegralSquare (j : CompactificationOf (Over.mk (π))) (jq : CompactificationOf (Over.mk (q₃))) :
    (integ j) ⋙ (integ j) ≅ (I ((q₁) ≫ (p₁))) ⋙ (T) ⋙ derivedLowerShriek.{0,0} (q₃) jq Λ := by
  have : CompactSpace ↥(pair) := QuasiCompact.compactSpace_of_compactSpace (p₂)
  have : QuasiSeparatedSpace ↥(pair) := quasiSeparatedSpace_of_quasiSeparated (p₂)
  have : CompactSpace ↥(tripleProduct (π) (π) (π)) := QuasiCompact.compactSpace_of_compactSpace (q₂)
  have : QuasiSeparatedSpace ↥(tripleProduct (π) (π) (π)) := quasiSeparatedSpace_of_quasiSeparated (q₂)
  have : QuasiCompact (q₃) := quasiCompact_of_compactSpace (q₃)
  have free := fieldVectorPairingKernel_locallyFree k Ω m Λ ψ B o
  have l := isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_inverseImage Λ (q₁) free)
  have r := isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_inverseImage Λ (q₂) free)
  let square := integralTransformCompIso Λ (π) (π) (π) j j (K) (ex) (K) (ex) l r jq (derivedLowerShriekProjectionFormula Λ) free
  let c := etaleModuleDerivedTensorRightIsoOfIso Λ (fieldVectorConvolutionKernel k Ω m Λ ψ B o).some (l.tensor Λ r) (pivotExact ψ B o (s))
  exact square ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight c _)

/-- The two normalizing shifts commute with integration, naturally in the input. -/
def fieldCoordinateSquareConvolutionFunctor (j : CompactificationOf (Over.mk (π)))
    (jq : CompactificationOf (Over.mk (q₃))) :
    let F := fieldCoordinateFourier k Ω m Λ ψ B o j
    F ⋙ F ≅ ((I ((q₁) ≫ (p₁))) ⋙ (T) ⋙ derivedLowerShriek.{0,0} (q₃) jq Λ) ⋙ shiftFunctor _ (2*(m:ℤ)) := by
  let G := fieldCoordinateIntegral k Ω m Λ ψ B o j
  let S := shiftFunctor (DerivedCategory.Plus (EtaleModules.{0,0} Λ (V))) (m:ℤ)
  let twice := shiftFunctorAdd' (DerivedCategory.Plus (EtaleModules.{0,0} Λ (V))) (m:ℤ) m (2*m) (by omega)
  exact Functor.isoWhiskerLeft G (Functor.isoWhiskerRight (G.commShiftIso (m:ℤ)) S) ≪≫
    Functor.isoWhiskerLeft (G ⋙ G) twice.symm ≪≫
    Functor.isoWhiskerRight (fieldCoordinateIntegralSquare k Ω m Λ ψ B o j jq) (shiftFunctor _ (2*(m:ℤ)))

/-- The normalized Fourier square, as a natural isomorphism to iterated compact integration. -/
def fieldCoordinateSquare_iteratedFunctor (j : CompactificationOf (Over.mk (π)))
    (jo : CompactificationOf (Over.mk (out))) (jp : CompactificationOf (Over.mk (p₂))) :
    let F := fieldCoordinateFourier k Ω m Λ ψ B o j
    F ⋙ F ≅ (I (p₁)) ⋙ fieldVectorMiddleIntegral k Ω m Λ ψ B o jo ⋙
      derivedLowerShriek.{0,0} (p₂) jp Λ ⋙ shiftFunctor _ (2*(m:ℤ)) := by
  have : CompactSpace ↥(pair) := QuasiCompact.compactSpace_of_compactSpace (p₂)
  have : QuasiSeparatedSpace ↥(pair) := quasiSeparatedSpace_of_quasiSeparated (p₂)
  have : CompactSpace ↥(tripleProduct (π) (π) (π)) := QuasiCompact.compactSpace_of_compactSpace (q₂)
  have : QuasiSeparatedSpace ↥(tripleProduct (π) (π) (π)) := quasiSeparatedSpace_of_quasiSeparated (q₂)
  have eq₁ : (out) ≫ (p₁) = (q₁) ≫ (p₁) := pullback.lift_fst ..
  have eq₂ : (out) ≫ (p₂) = (q₃) := pullback.lift_snd ..
  have : LocallyOfFiniteType (out) := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (vectorOuter_isPullback Ω m) inferInstance
  have : IsSeparated (out) := MorphismProperty.of_isPullback (P := @IsSeparated) (vectorOuter_isPullback Ω m) inferInstance
  have : LocallyOfFiniteType (q₃) := eq₂ ▸ (inferInstanceAs (LocallyOfFiniteType ((out) ≫ (p₂))))
  have : IsSeparated (q₃) := eq₂ ▸ (inferInstanceAs (IsSeparated ((out) ≫ (p₂))))
  have : QuasiCompact (q₃) := quasiCompact_of_compactSpace (q₃)
  let jq : CompactificationOf (Over.mk (q₃)) := IsCofiltered.nonempty.some
  let H := derivedLowerShriek.{0,0} (out) jo Λ ⋙ derivedLowerShriek.{0,0} (p₂) jp Λ
  let e : (I ((q₁) ≫ (p₁))) ≅ (I (p₁)) ⋙ (I (out)) :=
    eqToIso (by rw [eq₁]) ≪≫ etaleModuleDerivedInverseImagePlusCompIsoAny Λ (out) (p₁)
  let compact := compactComposition (Λ := Λ) (out) (p₂) (q₃) eq₂.symm jo jp jq
  exact fieldCoordinateSquareConvolutionFunctor k Ω m Λ ψ B o j jq ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft ((I ((q₁) ≫ (p₁))) ⋙ (T)) compact ≪≫
      Functor.isoWhiskerRight e ((T) ⋙ H)) (shiftFunctor _ (2*(m:ℤ)))

end DimensionGrowth.Fourier
