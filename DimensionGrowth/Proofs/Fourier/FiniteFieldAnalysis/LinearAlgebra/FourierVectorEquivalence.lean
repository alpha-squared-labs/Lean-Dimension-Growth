/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierGraphFunctor
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOrientationFunctor
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorEssentialImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ThickeningInvariance

/-! Fourier inversion as a natural isomorphism, and the resulting equivalence
on bounded constructible complexes with finite coefficients. -/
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
local instance (Λ : Type) [CommRing Λ] (X : Scheme.{0}) :
    HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) := hasSheafifyEtale X Λ
variable (k : Type) [Field k] (m : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "A" => MvPolynomial (Fin m) k
local notation "V" => Spec (.of (A))
local notation "Sh" => EtaleModules.{0,0} Λ (V)
local notation "v" => vectorNegation k m
local notation "P" => vectorBoundedConstructible k m Λ
local notation "push" => etaleModuleDerivedDirectImage.{0,0} Λ (v)
local notation "π" => fourierVectorBase k m
local notation "p₂" => pullback.snd (π) (π)
local notation "r" => Spec.map (CommRingCat.ofHom (MvPolynomial.C : (A) →+* MvPolynomial (Fin m) (A)))

omit [Finite Λ] in
/-- Derived direct image along vector negation is an equivalence on D⁺. -/
theorem negationPush_isEquivalence : (push).IsEquivalence := by
  let I := etaleModuleInverseImage.{0,0} Λ (v)
  let D := etaleModuleDirectImage.{0,0} Λ (v)
  have : UniversalHomeomorphism (v) :=
    (universalHomeomorphism_iff_integral_universallyInjective_surjective (v)).mpr
      ⟨inferInstance,inferInstance,⟨(Scheme.homeoOfIso (asIso (v))).surjective⟩⟩
  have := isEquivalence_etaleModuleDirectImage_of_universalHomeomorphism.{0,0} Λ (v)
  let adj := etaleModuleInverseImageAdj.{0,0} Λ (v)
  have := adj.isEquivalence_left_of_isEquivalence_right
  let e : (push) ⋙ I.mapDerivedCategoryPlus ≅ 𝟭 _ :=
    Functor.isoWhiskerRight D.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus I.mapDerivedCategoryPlus ≪≫
    Stacks.DerivedFunctor.mapDerivedCategoryPlusCompIso D I ≪≫
    Stacks.DerivedFunctor.mapDerivedCategoryPlusNatIso (asIso adj.counit) ≪≫ Functor.mapDerivedCategoryPlusIdIso
  exact Functor.IsEquivalence.mk' I.mapDerivedCategoryPlus e.symm (negationPullPushIso k m Λ)

variable [Fintype k] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase k m))) (jl : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (sum : ∑ x : k, ψ x = 0) (unit : IsUnit (Fintype.card k : Λ))
local notation "L" => orientationTwist k Λ (A) jl m (𝟙_ (Sh))
local notation "ex" => isExactTensorRight_of_isLocallyFreeEtaleModule
  (orientationTwist_locallyFree k Λ (A) jl unit m _ (isLocallyFreeEtaleModule_tensorUnit Λ (V)))
local notation "twist" => etaleModuleDerivedTensorRight Λ (L) (ex)
local notation "F" => boundedConstructibleVectorTransform k m Λ ψ B o j

include sum in
/-- Natural arithmetic inversion of the normalized transform on bounded
constructible complexes, including all morphisms on the original field. -/
def normalizedVectorSquare_orientationNatIso :
    (F) ⋙ (F) ⋙ (P).ι ≅ (P).ι ⋙ (twist) ⋙ (push) := by
  let g := vectorAntidiagonal k m ≫ (p₂)
  let jp := j.baseChange (IsPullback.of_hasPullback (π) (π))
  let jo := j.baseChange (vectorOuter_isPullback k m)
  have : LocallyOfFiniteType (r) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : QuasiCompact (r) := quasiCompact_of_compactSpace (r)
  let jr : CompactificationOf (Over.mk (r)) := IsCofiltered.nonempty.some
  let d : ℤ := 2*(m:ℤ)
  let G := derivedLowerShriek.{0,0} g (jp.restrictClosed (vectorAntidiagonal k m)) Λ
  let graph := normalizedVectorSquare_graphFunctor k m ψ B o j jo jp jr sum unit
  let orient := vectorSpace_compactOrientationFunctor k Λ (A) jl unit m jr
  let c := isoOfIsTorsionPlusι (derivedLowerShriekCompactificationIso g (jp.restrictClosed (vectorAntidiagonal k m)) (CompactificationOf.ofProper g) Λ)
  let ng : G ≅ (push) := c ≪≫ derivedLowerShriekOfProperIso Λ g ≪≫ eqToIso (by dsimp [g]; rw [vectorAntidiagonal_second])
  let plus := shiftFunctor (DerivedCategory.Plus (Sh)) d
  let cancel : shiftFunctor _ (-d) ⋙ G ⋙ plus ≅ (push) :=
    Functor.isoWhiskerRight (G.commShiftIso (-d)) plus ≪≫
    Functor.isoWhiskerLeft G (shiftFunctorCompIsoId _ (-d) d (neg_add_cancel d)) ≪≫ ng
  exact graph ≪≫ Functor.isoWhiskerLeft (P).ι
    (Functor.isoWhiskerRight orient (G ⋙ plus) ≪≫ Functor.isoWhiskerLeft (twist) cancel)

include jl sum unit in
/-- The normalized finite-coefficient Fourier transform on the bounded
constructible derived category is fully faithful and essentially surjective. -/
theorem boundedConstructibleVectorTransform_isEquivalence : (F).IsEquivalence := by
  have : (twist).IsEquivalence := orientationTensor_isEquivalence k Λ (A) jl unit m
  have : (push).IsEquivalence := negationPush_isEquivalence k m Λ
  let e := normalizedVectorSquare_orientationNatIso k m Λ ψ B o j jl sum unit
  have : ((F) ⋙ (F) ⋙ (P).ι).Faithful := Functor.Faithful.of_iso e.symm
  have : (F).Faithful := Functor.Faithful.of_comp (F) ((F) ⋙ (P).ι)
  have : (F).Full := Functor.Full.of_comp_faithful_iso e
  exact ⟨inferInstance,inferInstance,boundedConstructibleVectorTransform_essSurj k m Λ ψ B o j jl sum unit⟩

end DimensionGrowth.Fourier
