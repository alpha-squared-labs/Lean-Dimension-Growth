/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Convolution.FourierConvolutionSupport
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Convolution.FourierIteratedConvolution
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierOuterCoordinates

/-! Geometric support of the convolution in the square of the normalized
finite-coefficient Fourier transform. -/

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
variable (k : Type) [Field k] [Fintype k] (m : ℕ) {Λ : Type} [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ)
    (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "π" => fourierVectorBase k m
local notation "pair" => pullback (π) (π)
local notation "p₁" => pullback.fst (π) (π)
local notation "p₂" => pullback.snd (π) (π)
local notation "Sh" => EtaleModules.{0,0} Λ (pair)

omit [Finite Λ] in
/-- Vanishing after inverse image to the geometric residue field gives
vanishing of the actual derived étale stalk, with the same coefficients. -/
theorem derivedStalk_zero_of_inverseImage {Y : Scheme.{0}} (y : GeometricPoint Y)
    (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ Y))
    (z : IsZero ((etaleModuleDerivedInverseImagePlus.{0,0} Λ y.hom).obj M)) :
    IsZero ((etaleModuleDerivedStalk.{0,0} Λ y).obj M.obj) := by
  have d : IsZero ((etaleModuleRingDerivedInverseImage.{0,0} Λ y.hom).obj M.obj) :=
    DerivedCategory.Plus.ι.map_isZero z
  have := isEquivalence_etaleModuleGlobalSections_of_isSepClosed.{0,0} Λ y.residueField
  let G := (etaleModuleGlobalSections.{0,0} Λ (Spec (.of y.residueField))).mapDerivedCategory
  exact (G.map_isZero d).of_iso
    (((etaleModuleDerivedInverseImageGlobalSectionsIsoDerivedStalk Λ y.residueField y.hom).app M.obj).symm ≪≫
      (etaleModuleDerivedGlobalSectionsUnboundedIsoOfIsSepClosed.{0,0} Λ y.residueField).app _)

/-- The middle integration in the normalized square restricts to the zero
complex at every geometric point off the antidiagonal. -/
theorem vectorMiddle_geometricOff (j : CompactificationOf (Over.mk (vectorOuterProjection k m)))
    (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ))
    (M : DerivedCategory.Plus (Sh)) (lo : ℤ) (n : ℕ) (lower : M.IsGE lo) (upper : M.IsLE (lo+n))
    (co : ∀ d, lo ≤ d → d ≤ lo+n → IsConstructibleEtaleModule Λ ((DerivedCategory.Plus.homologyFunctor (Sh) d).obj M))
    (y : GeometricPoint (pair))
    (off : vectorTestCoordinates k m (y.hom ≫ (p₁)) ≠ - vectorTestCoordinates k m (y.hom ≫ (p₂))) :
    IsZero ((etaleModuleDerivedInverseImagePlus.{0,0} Λ y.hom).obj ((vectorMiddleIntegral k m Λ ψ B o j).obj M)) := by
  let x := vectorTestCoordinates k m (y.hom ≫ (p₁))
  let z := vectorTestCoordinates k m (y.hom ≫ (p₂))
  let φ := (Spec.preimage (y.hom ≫ (p₁) ≫ (π))).hom
  let : Algebra k y.residueField := φ.toAlgebra
  have base : y.hom ≫ (p₁) ≫ (π) = Spec.algebraMap k y.residueField := (Spec.map_preimage _).symm
  have eq : vectorOuterPair k m x z = y.hom := vectorOuterPair_recover k m _ base
  obtain ⟨i,hi⟩ : ∃ i, x i + z i ≠ 0 := by
    by_contra! h
    exact off (funext fun i ↦ eq_neg_of_add_eq_zero_left (h i))
  have zero := vectorConvolution_chartZero k m ψ B o x z i hi.isUnit sum unit j M lo n lower upper co
  rw [eq] at zero
  exact zero

/-- The geometric derived stalk of the middle integral vanishes at all outer pairs off the antidiagonal. -/
theorem vectorMiddle_stalkOff (j : CompactificationOf (Over.mk (vectorOuterProjection k m)))
    (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ))
    (M : DerivedCategory.Plus (Sh)) (lo : ℤ) (n : ℕ) (lower : M.IsGE lo) (upper : M.IsLE (lo+n))
    (co : ∀ d, lo ≤ d → d ≤ lo+n → IsConstructibleEtaleModule Λ ((DerivedCategory.Plus.homologyFunctor (Sh) d).obj M))
    (y : GeometricPoint (pair))
    (off : vectorTestCoordinates k m (y.hom ≫ (p₁)) ≠ - vectorTestCoordinates k m (y.hom ≫ (p₂))) :
    IsZero ((etaleModuleDerivedStalk.{0,0} Λ y).obj ((vectorMiddleIntegral k m Λ ψ B o j).obj M).obj) :=
  derivedStalk_zero_of_inverseImage y _ (vectorMiddle_geometricOff k m ψ B o j sum unit M lo n lower upper co y off)

end DimensionGrowth.Fourier
