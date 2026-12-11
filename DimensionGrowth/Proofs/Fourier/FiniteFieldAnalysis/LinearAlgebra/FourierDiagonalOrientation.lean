/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierDiagonalIntegral
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierSpaceOrientation
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierInversionKernel

/-! The diagonal compact kernel with locally free parameters in every
dimension, including its full arithmetic orientation and shift. -/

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
set_option maxHeartbeats 600000
variable (k : Type) [Field k] [Fintype k] (m : ℕ) {A : Type} [CommRing A] [Algebra k A]
    {Λ : Type} [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "π" => fourierVectorBase k m
local notation "pair" => pullback (π) (π)
local notation "r" => Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (Fin m) A))
local notation "S" q => DerivedCategory.Plus.singleFunctor _ q
local notation "I" b => etaleModuleInverseImage.{0,0} Λ b
local notation "D" b => etaleModuleDerivedInverseImagePlus.{0,0} Λ b

/-- The middle compact integral restricted to an affine antidiagonal pair
has a single cohomology sheaf in degree 2m, obtained by the m arithmetic
orientation twists of the original local system on that pair. -/
theorem vectorMiddle_diagonalOrientation (unit : IsUnit (Fintype.card k : Λ))
    (jl : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (j : CompactificationOf (Over.mk (vectorOuterProjection k m)))
    (x : Fin m → A) (M : EtaleModules.{0,0} Λ (pair)) (free : IsLocallyFreeEtaleModule Λ M) :
    let b := vectorOuterPair k m x (-x)
    Nonempty ((D b).obj ((vectorMiddleIntegral k m Λ ψ B o j).obj ((S 0).obj M)) ≅
      (S (2*(m:ℤ))).obj (orientationTwist k Λ A jl m ((I b).obj M))) := by
  let b := vectorOuterPair k m x (-x)
  have : LocallyOfFiniteType (r) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : QuasiCompact (r) := quasiCompact_of_compactSpace (r)
  let jr : CompactificationOf (Over.mk (r)) := IsCofiltered.nonempty.some
  let R := derivedLowerShriek.{0,0} (r) jr Λ
  let N := (I b).obj M
  let e := vectorMiddle_diagonalIso k m ψ B o j jr x ((S 0).obj M)
  let first := (D (r)).mapIso ((Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle (I b) 0).app M) ≪≫
    (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle (I (r)) 0).app N
  exact ⟨e ≪≫ R.mapIso first ≪≫ (vectorSpace_orientation k Λ A jl unit m jr N
    (isLocallyFreeEtaleModule_inverseImage Λ b free)).some⟩

end DimensionGrowth.Fourier
