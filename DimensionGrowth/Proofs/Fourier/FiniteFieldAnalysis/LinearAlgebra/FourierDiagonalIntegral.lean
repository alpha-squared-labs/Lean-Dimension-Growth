/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Convolution.FourierConvolutionSupport
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Convolution.FourierIteratedConvolution
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierDiagonalKernel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.KernelSupport

/-! The antidiagonal restriction of the middle integral of the normalized
square, with arbitrary affine parameter algebra and bounded-below coefficients. -/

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
set_option maxHeartbeats 500000

local instance (Λ : Type) [CommRing Λ] (X : Scheme.{0}) : HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) := hasSheafifyEtale X Λ

variable (k : Type) [Field k] [Fintype k] (m : ℕ) {A : Type} [CommRing A] [Algebra k A]
    {Λ : Type} [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "π" => fourierVectorBase k m
local notation "pair" => pullback (π) (π)
local notation "r" => Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (Fin m) A))
local notation "s" => Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) (0 : MvPolynomial (Fin m) A)).toRingHom)
local notation "L" => affineLineArtinSchreierSheaf k Λ ψ B o
local notation "I" t => etaleModuleDerivedInverseImagePlus.{0,0} Λ t

/-- On an antidiagonal affine test scheme the middle convolution integral
is ordinary compact integration on the entire relative affine m-space. Both
compactifications can be fixed in advance, with no restrictions on the input. -/
def vectorMiddle_diagonalIso (j : CompactificationOf (Over.mk (vectorOuterProjection k m)))
    (jr : CompactificationOf (Over.mk (Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (Fin m) A)))))
    (x : Fin m → A) (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ (pair))) :
    (I (vectorOuterPair k m x (-x))).obj ((vectorMiddleIntegral k m Λ ψ B o j).obj M) ≅
      (derivedLowerShriek.{0,0} (r) jr Λ).obj ((I (r)).obj ((I (vectorOuterPair k m x (-x))).obj M)) := by
  let witness := vectorConvolution_affinePhase k m x (-x)
  let a := witness.choose
  have sq := witness.choose_spec.1
  have phase := witness.choose_spec.2
  have h : a ≫ vectorConvolutionPhase k m = (s) := phase.trans (by simp)
  have : LocallyOfFiniteType (r) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : QuasiCompact (r) := quasiCompact_of_compactSpace (r)
  let e := relativeKernel_baseChange sq (vectorConvolutionPhase k m) (s) h (L)
    (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o) j M
  let t := etaleModuleDerivedTensorRightUnitIso Λ (affinePhase_zeroSheaf k Λ ψ B o (MvPolynomial (Fin m) A)).some
    (pivotExact ψ B o (s))
  exact e ≪≫ (derivedLowerShriek.{0,0} (r) (j.baseChange sq) Λ).mapIso (t.app _) ≪≫
    (isoOfIsTorsionPlusι (derivedLowerShriekCompactificationIso (r) (j.baseChange sq) jr Λ)).app _

end DimensionGrowth.Fourier
