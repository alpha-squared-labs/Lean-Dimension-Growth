/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldIteratedSquare
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldConvolutionSupport
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorEquivalence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ThickeningInvariance

/-! Geometric inversion over Ω, naturally on arbitrary bounded constructible input complexes, with the orientation line of the original finite field. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.Blowup Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
local instance (Λ : Type) [CommRing Λ] (X : Scheme.{0}) : HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) :=
  hasSheafifyEtale X Λ
set_option Elab.async false
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
variable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [Fintype k] (m : ℕ) {Λ : Type} [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ)
    (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "π" => fourierVectorBase Ω m
local notation "pair" => pullback (π) (π)
local notation "p₁" => pullback.fst (π) (π)
local notation "p₂" => pullback.snd (π) (π)
local notation "iΔ" => vectorAntidiagonal Ω m
local notation "P" => MvPolynomial (Fin m) Ω
local notation "V" => Spec (.of (P))
local notation "var" => (MvPolynomial.X : Fin m → (P))
local notation "r" => Spec.map (CommRingCat.ofHom (MvPolynomial.C : (P) →+* MvPolynomial (Fin m) (P)))
local notation "D" b => etaleModuleDerivedInverseImagePlus.{0,0} Λ b

local notation "P₀" => vectorBoundedConstructible Ω m Λ

/-- The normalized square on bounded constructible complexes factors
naturally as compact affine-space integration, shifted and pushed by negation. -/
def fieldCoordinateSquare_graphFunctor
    (j : CompactificationOf (Over.mk (π)))
    (jo : CompactificationOf (Over.mk (vectorOuterProjection Ω m)))
    (jp : CompactificationOf (Over.mk (p₂))) (jr : CompactificationOf (Over.mk (r)))
    (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ)) :
    let F := fieldCoordinateFourier k Ω m Λ ψ B o j
    (P₀).ι ⋙ F ⋙ F ≅ (P₀).ι ⋙ (D (r)) ⋙ derivedLowerShriek.{0,0} (r) jr Λ ⋙
      derivedLowerShriek.{0,0} ((iΔ) ≫ (p₂)) (jp.restrictClosed (iΔ)) Λ ⋙ shiftFunctor _ (2*(m:ℤ)) := by
  let S := shiftFunctor (DerivedCategory.Plus (EtaleModules.{0,0} Λ (V))) (2*(m:ℤ))
  let G := derivedLowerShriek.{0,0} ((iΔ) ≫ (p₂)) (jp.restrictClosed (iΔ)) Λ
  let R := derivedLowerShriek.{0,0} (r) jr Λ
  let idPull : (D (𝟙 (V))) ≅ 𝟭 _ := Stacks.DerivedFunctor.mapDerivedCategoryPlusNatIso
    (etaleModuleInverseImageIdIso.{0,0} Λ (V)) ≪≫ Functor.mapDerivedCategoryPlusIdIso
  let cancel : (D (p₁)) ⋙ (D (iΔ)) ≅ 𝟭 _ :=
    (etaleModuleDerivedInverseImagePlusCompIsoAny Λ (iΔ) (p₁)).symm ≪≫
      eqToIso (by rw [vectorAntidiagonal_first]) ≪≫ idPull
  let diag := fieldVectorMiddle_diagonalFunctor k Ω m Λ ψ B o jo jr (var)
  exact Functor.isoWhiskerLeft (P₀).ι (fieldCoordinateSquare_iteratedFunctor k Ω m Λ ψ B o j jo jp) ≪≫
    Functor.isoWhiskerRight (fieldVectorMiddle_pushGraphFunctor k Ω m ψ B o jo jp sum unit) S ≪≫
    Functor.isoWhiskerLeft (P₀).ι
      (Functor.isoWhiskerLeft (D (p₁)) (Functor.isoWhiskerRight diag (G ⋙ S)) ≪≫
        Functor.isoWhiskerRight cancel ((D (r)) ⋙ R ⋙ G ⋙ S))


variable (j : CompactificationOf (Over.mk (fourierVectorBase Ω m))) (jl : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (sum : ∑ x : k, ψ x = 0) (unit : IsUnit (Fintype.card k : Λ))
local notation "Sh" => EtaleModules.{0,0} Λ (V)
local notation "L" => orientationTwist k Λ (P) jl m (𝟙_ (Sh))
local notation "ex" => isExactTensorRight_of_isLocallyFreeEtaleModule
  (orientationTwist_locallyFree k Λ (P) jl unit m _ (isLocallyFreeEtaleModule_tensorUnit Λ (V)))
local notation "twist" => etaleModuleDerivedTensorRight Λ (L) (ex)
local notation "push" => etaleModuleDerivedDirectImage.{0,0} Λ (vectorNegation Ω m)
include j sum in
/-- Natural inversion on every bounded constructible complex on the Ω-vector space,
with the arithmetic orientation twist and geometric vector negation. -/
def fieldCoordinateSquare_orientationNatIso :
    (P₀).ι ⋙ fieldCoordinateFourier k Ω m Λ ψ B o j ⋙ fieldCoordinateFourier k Ω m Λ ψ B o j ≅ (P₀).ι ⋙ (twist) ⋙ (push) := by
  let g := vectorAntidiagonal Ω m ≫ (p₂)
  let jp := j.baseChange (IsPullback.of_hasPullback (π) (π))
  let jo := j.baseChange (vectorOuter_isPullback Ω m)
  have : LocallyOfFiniteType (r) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : QuasiCompact (r) := quasiCompact_of_compactSpace (r)
  let jr : CompactificationOf (Over.mk (r)) := IsCofiltered.nonempty.some
  let d : ℤ := 2*(m:ℤ)
  let G := derivedLowerShriek.{0,0} g (jp.restrictClosed (vectorAntidiagonal Ω m)) Λ
  let graph := fieldCoordinateSquare_graphFunctor k Ω m ψ B o j jo jp jr sum unit
  let orient := vectorSpace_compactOrientationFunctor k Λ (P) jl unit m jr
  let c := isoOfIsTorsionPlusι (derivedLowerShriekCompactificationIso g (jp.restrictClosed (vectorAntidiagonal Ω m)) (CompactificationOf.ofProper g) Λ)
  let ng : G ≅ (push) := c ≪≫ derivedLowerShriekOfProperIso Λ g ≪≫ eqToIso (by dsimp [g]; rw [vectorAntidiagonal_second])
  let plus := shiftFunctor (DerivedCategory.Plus (Sh)) d
  let cancel : shiftFunctor _ (-d) ⋙ G ⋙ plus ≅ (push) :=
    Functor.isoWhiskerRight (G.commShiftIso (-d)) plus ≪≫
    Functor.isoWhiskerLeft G (shiftFunctorCompIsoId _ (-d) d (neg_add_cancel d)) ≪≫ ng
  exact graph ≪≫ Functor.isoWhiskerLeft (P₀).ι
    (Functor.isoWhiskerRight orient (G ⋙ plus) ≪≫ Functor.isoWhiskerLeft (twist) cancel)

end DimensionGrowth.Fourier
