/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityExactSingleNaturality
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactImageComposition
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineHigherUniverse
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleStacksDerivedExtension
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleCohomologyFilteredColimits
public import StacksFrontier.CategoryTheory.Sites.SheafComposeColimits

/-! Change of coefficient universe for the module-valued higher direct
images on the common small étale site. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.EndpointOrthogonality
open EtaleSiteComparison EtaleBaseChange EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R]
local notation "M₀" => ModuleCat.{0} R
local notation "M₁" => ModuleCat.{1} R
local notation "L" => ModuleCat.uliftFunctor.{1,0} R
local notation "liftM" S:arg => sheafCompose (Scheme.smallEtaleTopology S) (L)

local instance universeLiftSmallLimits : HasLimitsOfSize.{0,0} (M₁) := hasLimitsOfSizeOfUnivLE _
local instance universeLiftLargeLimits : HasLimitsOfSize.{1,1} (M₁) := ModuleCat.hasLimitsOfSize.{1,1,1,0}

/-- Injective module sheaves stay injective when their section modules
are lifted. Restriction to the affine étale subsite reduces to a small site. -/
theorem moduleLift_preservesInjectives (S : Scheme.{0}) : (liftM S).PreservesInjectiveObjects := by
  let J := Scheme.AffineEtale.topology S
  let e := equivSmallModel.{0} S.AffineEtale
  let J₀ := e.inverse.inducedTopology J
  let K := S.smallEtaleTopology
  let a := Scheme.AffineEtale.Spec S
  have : HasSheafify J₀ (M₁) := hasSheafifyEssentiallySmallSite.{0,1,0,2,1} J₀ _
  have : (sheafCompose J₀ (L)).PreservesInjectiveObjects :=
    AlgebraicGeometry.Space.sheafCompose_preservesInjectiveObjects J₀ (L)
  have : (e.inverse.sheafPushforwardContinuous (M₀) J₀ J).IsEquivalence :=
    (e.sheafCongr J J₀ (M₀)).isEquivalence_functor
  have : (e.inverse.sheafPushforwardContinuous (M₁) J₀ J).IsEquivalence :=
    (e.sheafCongr J J₀ (M₁)).isEquivalence_functor
  have : (a.sheafPushforwardContinuous (M₀) J K).IsEquivalence :=
    Functor.isEquivalence_of_isOneHypercoverDense.{0} _ _ _ _
  have : (a.sheafPushforwardContinuous (M₁) J K).IsEquivalence :=
    Functor.isEquivalence_of_isOneHypercoverDense.{0} _ _ _ _
  have : (sheafCompose J (L)).PreservesInjectiveObjects :=
    Stacks.Cohomology.CoefficientLift.sheafCompose_preservesInjectives_of_restriction J₀ J e.inverse (L)
  exact Stacks.Cohomology.CoefficientLift.sheafCompose_preservesInjectives_of_restriction J K a (L)

local instance liftModuleFiniteLimits (S : Scheme.{0}) : PreservesFiniteLimits (liftM S) := by
  refine ⟨fun I _ _ ↦ ?_⟩
  have : PreservesLimitsOfShape I ((liftM S) ⋙ sheafToPresheaf S.smallEtaleTopology (M₁)) :=
    inferInstanceAs (PreservesLimitsOfShape I (sheafToPresheaf S.smallEtaleTopology (M₀) ⋙
      (Functor.whiskeringRight S.Etaleᵒᵖ (M₀) (M₁)).obj (L)))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf S.smallEtaleTopology (M₁))

local instance liftModuleFiniteColimits (S : Scheme.{0}) : PreservesFiniteColimits (liftM S) := by
  have := smallEtaleModuleLiftPreservesSheafification R S
  exact ⟨fun J _ _ ↦ preservesColimitsOfShape_sheafCompose S.smallEtaleTopology (L) J⟩

local instance liftModuleAdditive (S : Scheme.{0}) : (liftM S).Additive := ⟨by intros; rfl⟩

/-- Every higher direct image, as a module sheaf and with all coefficient
maps, agrees across the two coefficient universes. -/
@[no_expose] def moduleHigherCoefficientLift {X Y : Scheme.{0}} (p : X ⟶ Y) (q : ℕ) :
    (push p R).rightDerived q ⋙ (liftM Y) ≅
      (liftM X) ⋙ (Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} R p).rightDerived q := by
  have := moduleLift_preservesInjectives R X
  let P := Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} R p
  exact exactPostcomp (push p R) (liftM Y) ((liftM X) ⋙ P) (Iso.refl _) q ≪≫
    Stacks.Cohomology.CompositeRightDerived.compRightDerivedNatIso (liftM X) P q

attribute [local instance] HasDerivedCategory.standard

abbrev derivedModuleLift (S : Scheme.{0}) := (liftM S).rightDerivedFunctorPlus

/-- The lifted derived module of a single sheaf in degree `d` is again single. -/
@[no_expose] def moduleLiftSingle (S : Scheme.{0}) (d : ℤ) :
    DerivedCategory.Plus.singleFunctor (EtaleLinearHom.ModSheaf S R) d ⋙ derivedModuleLift R S ≅
      (liftM S) ⋙ DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} R S) d :=
  exactDerivedSingleAt (liftM S) d

/-- Derived direct image commutes with the module coefficient lift on all
bounded below complexes, naturally in their maps. -/
@[no_expose] def moduleLiftDerivedPush {X Y : Scheme.{0}} (p : X ⟶ Y) :
    (push p R).rightDerivedFunctorPlus ⋙ derivedModuleLift R Y ≅
      derivedModuleLift R X ⋙ (Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} R p).rightDerivedFunctorPlus := by
  let P := push p R
  let Q := Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} R p
  have := EtaleNearbyCycles.pullback_finiteLimits (R := R) p
  have : P.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      ((etaleBaseChange p).sheafAdjunctionContinuous (M₀) Y.smallEtaleTopology X.smallEtaleTopology)
  have := moduleLift_preservesInjectives R X
  exact (Functor.rightDerivedFunctorPlusCompIso P (liftM Y)).symm ≪≫
    Functor.rightDerivedFunctorPlusCompIso (liftM X) Q

end DimensionGrowth.EndpointOrthogonality
