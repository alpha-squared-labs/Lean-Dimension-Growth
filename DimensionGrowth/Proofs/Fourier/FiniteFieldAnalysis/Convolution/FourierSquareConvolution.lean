/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Convolution.FourierConvolutionKernel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierInversionKernel

/-! Composition of the two actual Fourier integrals and their normalization shift. -/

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
set_option maxHeartbeats 800000
variable (k : Type) [Field k] (m : ℕ)
local notation "π" => fourierVectorBase k m
local notation "p₁" => pullback.fst (π) (π)
local notation "p₂" => pullback.snd (π) (π)
local notation "q₁" => tripleProduct₁₂ (π) (π) (π)
local notation "q₂" => tripleProduct₂₃ (π) (π) (π)
local notation "Y" => tripleProduct (π) (π) (π)
local notation "μ" => fourierVectorPairing k m
variable (Λ : Type) [CommRing Λ] [Finite Λ] [Fintype k] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
  (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "q₃" => vectorTripleProjection k m
local notation "K" => fourierVectorKernel k m Λ ψ B o
local notation "L" => affineLineArtinSchreierSheaf k Λ ψ B o
local notation "K₃" => (etaleModuleInverseImage.{0,0} Λ (vectorConvolutionPhase k m)).obj (L)

variable (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
local notation "D₀" => DerivedCategory.Plus (EtaleModules.{0,0} Λ (Spec (.of (MvPolynomial (Fin m) k))))
local notation "F" => fourierVectorIntegral k m Λ ψ B o j
local notation "N" => normalizedVectorTransform k m Λ ψ B o j

local instance : CompactSpace ↥(pullback (π) (π)) := QuasiCompact.compactSpace_of_compactSpace (p₂)
local instance : QuasiSeparatedSpace ↥(pullback (π) (π)) := quasiSeparatedSpace_of_quasiSeparated (p₂)
local instance : CompactSpace ↥(Y) := QuasiCompact.compactSpace_of_compactSpace (q₂)
local instance : QuasiSeparatedSpace ↥(Y) := quasiSeparatedSpace_of_quasiSeparated (q₂)
local instance : QuasiCompact (q₃) := quasiCompact_of_compactSpace (q₃)

/-- The compact integral of the single sum phase through the triple product. -/
@[expose] def vectorTripleIntegral (jTriple : CompactificationOf (Over.mk (vectorTripleProjection k m))) :
    (D₀) ⥤ (D₀) :=
  etaleModuleDerivedInverseImagePlus.{0,0} Λ ((q₁) ≫ (p₁)) ⋙
    etaleModuleDerivedTensorRight Λ (K₃) (vectorConvolutionKernel_exact k m Λ ψ B o) ⋙
      derivedLowerShriek.{0,0} (vectorTripleProjection k m) jTriple Λ

/-- The composite unnormalized Fourier integral is naturally the single
triple-product integral with phase ⟨t,x+z⟩. -/
def vectorIntegralSquareIso (jTriple : CompactificationOf (Over.mk (vectorTripleProjection k m))) : (F) ⋙ (F) ≅ vectorTripleIntegral k m Λ ψ B o jTriple := by
  have free := isLocallyFreeEtaleModule_inverseImage Λ (μ) (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o)
  have a := isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_inverseImage Λ (q₁) free)
  have b := isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_inverseImage Λ (q₂) free)
  let e := integralTransformCompIso Λ (π) (π) (π) j j (K) (fourierVectorKernel_exact k m Λ ψ B o)
    (K) (fourierVectorKernel_exact k m Λ ψ B o) a b jTriple (derivedLowerShriekProjectionFormula Λ) free
  let f := etaleModuleDerivedTensorRightIsoOfIso Λ (vectorConvolutionKernel k m Λ ψ B o).some
    (a.tensor Λ b) (vectorConvolutionKernel_exact k m Λ ψ B o)
  exact e ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight f _)

attribute [local instance] fourierVectorIntegralCommShift

/-- With the dimension shift on both transforms, the triple integral
occurs with the single cohomological shift [2m]. -/
def normalizedVectorSquareConvolution (jTriple : CompactificationOf (Over.mk (vectorTripleProjection k m))) (X : D₀) :
    (N).obj ((N).obj X) ≅ ((vectorTripleIntegral k m Λ ψ B o jTriple).obj X)⟦2*(m:ℤ)⟧ :=
  (shiftFunctor (D₀) (m:ℤ)).mapIso (((F).commShiftIso (m:ℤ)).app ((F).obj X)) ≪≫
    ((shiftFunctorAdd' (D₀) (m:ℤ) m (2*m) (by omega)).app _).symm ≪≫
    (shiftFunctor (D₀) (2*(m:ℤ))).mapIso ((vectorIntegralSquareIso k m Λ ψ B o j jTriple).app X)

end DimensionGrowth.Fourier
