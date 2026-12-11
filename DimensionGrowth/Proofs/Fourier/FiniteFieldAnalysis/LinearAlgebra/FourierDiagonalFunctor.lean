/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Convolution.FourierConvolutionSupport
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierDiagonalIntegral
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Convolution.FourierIteratedConvolution
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierDiagonalKernel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.KernelSupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierInversionKernel

/-! Functorial base change and restriction of the convolution integral to the antidiagonal. -/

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

section BaseChange
variable {Λ : Type} [CommRing Λ] [Finite Λ] {X Z X' Z' S : Scheme.{0}}
    {p : X ⟶ Z} {p' : X' ⟶ Z'} {a : X' ⟶ X} {b : Z' ⟶ Z} (sq : IsPullback a p' p b)
    (f : X ⟶ S) (s : X' ⟶ S) (phase : a ≫ f = s) (L : EtaleModules.{0,0} Λ S)
    (free : IsLocallyFreeEtaleModule Λ L) (j : CompactificationOf (Over.mk p))
local notation "I" t => etaleModuleDerivedInverseImagePlus.{0,0} Λ t
local notation "K" t => (etaleModuleInverseImage.{0,0} Λ t).obj L
local notation "ex" t => isExactTensorRight_of_isLocallyFreeEtaleModule
  (isLocallyFreeEtaleModule_inverseImage Λ t free)

/-- Base change for the relative phase integral as a natural isomorphism in
the parameter complex. -/
def relativeKernel_baseChangeFunctor :
    (I p) ⋙ etaleModuleDerivedTensorRight Λ (K f) (ex f) ⋙ derivedLowerShriek.{0,0} p j Λ ⋙ (I b) ≅
    (I b) ⋙ (I p') ⋙ etaleModuleDerivedTensorRight Λ (K s) (ex s) ⋙
      derivedLowerShriek.{0,0} p' (j.baseChange sq) Λ := by
  let ha := isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_inverseImage Λ a
    (isLocallyFreeEtaleModule_inverseImage Λ f free))
  let e : (etaleModuleInverseImage.{0,0} Λ a).obj (K f) ≅ (K s) :=
    ((etaleModuleInverseImageCompIso Λ a f).app L).symm ≪≫ eqToIso (by rw [phase])
  let coeff : (I p) ⋙ (I a) ≅ (I b) ⋙ (I p') :=
    (etaleModuleDerivedInverseImagePlusCompIsoAny Λ a p).symm ≪≫
      eqToIso (by rw [sq.w]) ≪≫ etaleModuleDerivedInverseImagePlusCompIsoAny Λ p' b
  let T := etaleModuleDerivedTensorRight Λ (K s) (ex s)
  let C := derivedLowerShriek.{0,0} p' (j.baseChange sq) Λ
  let pb := isoOfIsTorsionPlusι (derivedLowerShriekBaseChangeIso Λ sq j)
  let tensor := etaleModuleDerivedInverseImageTensorRightIso Λ a (K f) (ex f) ha ≪≫
    Functor.isoWhiskerLeft (I a) (etaleModuleDerivedTensorRightIsoOfIso Λ e ha (ex s))
  exact Functor.isoWhiskerLeft ((I p) ⋙ etaleModuleDerivedTensorRight Λ (K f) (ex f)) pb ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (I p) tensor ≪≫ Functor.isoWhiskerRight coeff T) C
end BaseChange

variable (k : Type) [Field k] [Fintype k] (m : ℕ) {A : Type} [CommRing A] [Algebra k A]
    {Λ : Type} [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "π" => fourierVectorBase k m
local notation "pair" => pullback (π) (π)
local notation "r" => Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (Fin m) A))
local notation "s" => Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) (0 : MvPolynomial (Fin m) A)).toRingHom)
local notation "L" => affineLineArtinSchreierSheaf k Λ ψ B o
local notation "I" t => etaleModuleDerivedInverseImagePlus.{0,0} Λ t

/-- The diagonal identification of the middle integral with a constant-phase
compact integral, naturally in all bounded-below inputs on the outer pair. -/
def vectorMiddle_diagonalFunctor (j : CompactificationOf (Over.mk (vectorOuterProjection k m)))
    (jr : CompactificationOf (Over.mk (r))) (x : Fin m → A) :
    let b := vectorOuterPair k m x (-x)
    vectorMiddleIntegral k m Λ ψ B o j ⋙ (I b) ≅
      (I b) ⋙ (I (r)) ⋙ derivedLowerShriek.{0,0} (r) jr Λ := by
  let b := vectorOuterPair k m x (-x)
  let witness := vectorConvolution_affinePhase k m x (-x)
  let a := witness.choose
  have sq := witness.choose_spec.1
  have h : a ≫ vectorConvolutionPhase k m = (s) := witness.choose_spec.2.trans (by simp)
  have : LocallyOfFiniteType (r) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : QuasiCompact (r) := quasiCompact_of_compactSpace (r)
  let e := relativeKernel_baseChangeFunctor sq (vectorConvolutionPhase k m) (s) h (L)
    (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o) j
  let t := etaleModuleDerivedTensorRightUnitIso Λ (affinePhase_zeroSheaf k Λ ψ B o (MvPolynomial (Fin m) A)).some
    (pivotExact ψ B o (s))
  let G := derivedLowerShriek.{0,0} (r) (j.baseChange sq) Λ
  let c := isoOfIsTorsionPlusι (derivedLowerShriekCompactificationIso (r) (j.baseChange sq) jr Λ)
  exact e ≪≫ Functor.isoWhiskerLeft ((I b) ⋙ (I (r))) (Functor.isoWhiskerRight t G ≪≫ c)

end DimensionGrowth.Fourier
