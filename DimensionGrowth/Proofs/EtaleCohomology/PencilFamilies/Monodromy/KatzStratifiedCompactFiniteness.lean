/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteCutCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzCyclicProperBaseChange

/-! Compact finiteness by testing the given small coefficient on the
same strata that trivialize a constructible reference sheaf. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ConstantSheaf Stacks.EtaleCohomology
namespace DimensionGrowth.Katz
open EtaleCompactSections EtaleLinearHom EtaleSiteComparison
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local instance (Z : Scheme.{0}) (W : Z.Etale) (R : Type) [Ring R] :
    HasWeakSheafify (Z.smallEtaleTopology.over W) (ModuleCat.{1} R) :=
  letI := hasSheafify_over_moduleCat.{1,0,0,1} Z.smallEtaleTopology R W
  inferInstance

variable (B : BigEtaleSite.{0}) (X : B.Scheme) {R S : Type} [CommRing R] [CommRing S]
local notation "pb" h:arg => etaleModuleInverseImage.{0,0} R h
local notation "liftZ" Z:arg => sheafCompose (Scheme.smallEtaleTopology Z) (ModuleCat.uliftFunctor.{1,0} ℤ)
local notation "res" Z:arg => restrictCoeff Z (Int.castRingHom S)

/-- The same stratification works after changing the small coefficient,
provided every trivializing piece has finite local models after the change. -/
theorem constructible_of_lisseStrata (G : EtaleModules.{0,0} R X.obj) (hc : IsBigSiteConstructibleEtaleModule B X R G)
    (F : ModSheaf X.obj ℤ) (model : ∀ {V : Scheme.{0}} (h : V ⟶ X.obj),
      IsFiniteTypeLocallyConstant.{1,0,1,0} R V.smallEtaleTopology ((pb h).obj G) →
      ((arithmeticPullback h (ModuleCat.{0} ℤ)).obj F).IsLocallyConstantIn _ (ModuleCat.isFG ℤ)) :
    IsBigSiteConstructibleEtaleModule B X ℤ ((liftZ X.obj).obj F) := by
  intro U
  obtain ⟨s,hs⟩ := hc U
  refine ⟨s,fun i ↦ ?_⟩
  let T := s.piece i
  let h := s.inclusion i
  let v := B.inclusion.map h
  have lisse := (SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_inverse_iff B T R _).mp
    (isFiniteTypeLocallyConstant_congr _ _ (etaleModulesToSmallEtalePullbackIso B R h G).symm (hs i))
  have small := Deligne.liftedModule_finiteTypeLocallyConstant T.obj ℤ _ (model v lisse)
  let e := (BettiPhaseGraph.liftedModuleInverseImage ℤ v).app F
  have large := isFiniteTypeLocallyConstant_congr _ _ e.symm small
  exact isFiniteTypeLocallyConstant_congr _ _ (etaleModulesToSmallEtalePullbackIso B ℤ h _)
    ((SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_inverse_iff B T ℤ _).mpr large)

end DimensionGrowth.Katz
