/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldCoordinateInversion
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldBoundedTransform
import all DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorEssentialImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.KernelSupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ThickeningInvariance

/-! The geometric Fourier equivalence on all bounded constructible Ω-complexes with finite coefficients. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.Blowup Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory Sheaf.braidedCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option Elab.async false
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local instance (Λ : Type) [CommRing Λ] (X : Scheme.{0}) :
    HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) := hasSheafifyEtale X Λ
variable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (m : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "A" => MvPolynomial (Fin m) Ω
local notation "V" => Spec (.of (A))
local notation "Sh" => EtaleModules.{0,0} Λ (V)
local notation "v" => vectorNegation Ω m
local notation "P" => vectorBoundedConstructible Ω m Λ
local notation "push" => etaleModuleDerivedDirectImage.{0,0} Λ (v)
variable [Fintype k] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase Ω m))) (jl : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (sum : ∑ x : k, ψ x = 0) (unit : IsUnit (Fintype.card k : Λ))
local notation "L" => orientationTwist k Λ (A) jl m (𝟙_ (Sh))
local notation "ex" => isExactTensorRight_of_isLocallyFreeEtaleModule
  (orientationTwist_locallyFree k Λ (A) jl unit m _ (isLocallyFreeEtaleModule_tensorUnit Λ (V)))
local notation "twist" => etaleModuleDerivedTensorRight Λ (L) (ex)
local notation "F" => fieldBoundedCoordinateFourier k Ω m ψ B o j

local notation "pull" => etaleModuleDerivedInverseImagePlus.{0,0} Λ (v)

include jl sum unit in
private theorem fieldFourier_essSurj : (F).EssSurj := by
  constructor
  intro Y
  obtain ⟨D,fd,⟨inv⟩⟩ := orientation_inverse k Λ (A) jl unit m
  let ed := isExactTensorRight_of_isLocallyFreeEtaleModule fd
  let M := (etaleModuleDerivedTensorRight Λ D ed).obj ((pull).obj Y.obj)
  let X : (P).FullSubcategory := ⟨M, inverseOrientationInput Ω m Λ Y.obj Y.property D fd⟩
  let square := (fieldCoordinateSquare_orientationNatIso k Ω m ψ B o j jl sum unit).app X
  let cancel := etaleModuleDerivedTensorRightTensorIso Λ ed (ex) ≪≫
    etaleModuleDerivedTensorRightUnitIso Λ ((β_ _ _) ≪≫ inv) _
  exact ⟨(F).obj X,⟨(P).isoMk (square ≪≫ (push).mapIso (cancel.app ((pull).obj Y.obj)) ≪≫
    (negationPullPushIso Ω m Λ).app Y.obj)⟩⟩

include jl sum unit in
/-- The normalized finite-coefficient Fourier transform on the bounded
constructible derived category is fully faithful and essentially surjective. -/
theorem fieldBoundedCoordinateFourier_isEquivalence : (F).IsEquivalence := by
  have : (twist).IsEquivalence := orientationTensor_isEquivalence k Λ (A) jl unit m
  have : (push).IsEquivalence := negationPush_isEquivalence Ω m Λ
  let e : (F) ⋙ (F) ⋙ (P).ι ≅ (P).ι ⋙ (twist) ⋙ (push) := fieldCoordinateSquare_orientationNatIso k Ω m ψ B o j jl sum unit
  have : ((F) ⋙ (F) ⋙ (P).ι).Faithful := Functor.Faithful.of_iso e.symm
  have : (F).Faithful := Functor.Faithful.of_comp (F) ((F) ⋙ (P).ι)
  have : (F).Full := Functor.Full.of_comp_faithful_iso e
  exact ⟨inferInstance,inferInstance,fieldFourier_essSurj k Ω m Λ ψ B o j jl sum unit⟩

end DimensionGrowth.Fourier
