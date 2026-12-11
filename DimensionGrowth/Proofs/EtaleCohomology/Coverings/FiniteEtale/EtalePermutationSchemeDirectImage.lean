/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteCoverModuleTransfer
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperExtensionByZero
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleComponentPermutationCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleComponentFiniteFreeCharts
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilProductSheets

/-! The represented permutation module is the small étale direct image
of the constant rank-one module on the actual covering scheme. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
open ArtinSchreierTwist
attribute [local instance] sliceDense sliceSheafify
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{0}} (A : Type*) [Category.{0} A]
  [HasLimitsOfSize.{0,0} A] [HasColimitsOfSize.{0,0} A] [∀ Y : Scheme.{0}, HasWeakSheafify Y.smallEtaleTopology A]
  (V : S.Etale)

section
local instance : MorphismProperty.IsStableUnderComposition (@Etale.{0}) :=
  MorphismProperty.IsMultiplicative.toIsStableUnderComposition
local instance {X Y : Scheme.{0}} (g : X ⟶ Y) : MorphismProperty.HasPullbacksAlong (@Etale) g where
  hasPullback _ _ := inferInstance
local instance {X Y : Scheme.{0}} (g : X ⟶ Y) : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale) g where
  of_isPullback := MorphismProperty.IsStableUnderBaseChange.of_isPullback

/-- The slice comparison for étale inverse image, natural in the coefficient sheaf. -/
def arithmeticPullbackOverIso : arithmeticPullback V.hom A ≅
    S.smallEtaleTopology.overPullback A V ⋙ (sliceSheafEquiv A V).functor := by
  let u : V.left.Etale ⥤ S.Etale := MorphismProperty.Over.map ⊤ V.prop
  let e : (sliceEquiv V).inverse ⋙ Over.forget V ≅ u := MorphismProperty.Over.iteratedSliceBackwardCompForgetIso V
  have : u.IsContinuous V.left.smallEtaleTopology S.smallEtaleTopology := by
    have := Functor.isContinuous_comp (sliceEquiv V).inverse (Over.forget V) V.left.smallEtaleTopology
      (S.smallEtaleTopology.over V) S.smallEtaleTopology
    exact Functor.isContinuous_of_iso e _ _
  let adj : u ⊣ etaleBaseChange V.hom := MorphismProperty.Over.mapPullbackAdj (@Etale) ⊤ V.hom V.prop trivial
  exact adj.sheafPullbackIso A V.left.smallEtaleTopology S.smallEtaleTopology ≪≫
    (Functor.sheafPushforwardContinuousComp' e A V.left.smallEtaleTopology
      (S.smallEtaleTopology.over V) S.smallEtaleTopology).symm

end

local instance : (etaleBaseChange V.hom).IsContinuous S.smallEtaleTopology V.left.smallEtaleTopology :=
  instIsContinuousEtaleEtaleBaseChangeSmallEtaleTopology V.hom

local instance : ((etaleBaseChange V.hom).sheafPushforwardContinuous A S.smallEtaleTopology V.left.smallEtaleTopology).IsRightAdjoint :=
  etaleDirectImage_rightAdjoint V.hom A

/-- The mate gives the comparison of actual right adjoints on the small étale sites. -/
def arithmeticDirectImageOverIso : (sliceSheafEquiv A V).inverse ⋙ coverDirectImage A V ≅
    (etaleBaseChange V.hom).sheafPushforwardContinuous A S.smallEtaleTopology V.left.smallEtaleTopology :=
  conjugateIsoEquiv ((coverRestrictionAdjunction A V).comp (sliceSheafEquiv A V).toAdjunction)
    ((etaleBaseChange V.hom).sheafAdjunctionContinuous A _ _) (arithmeticPullbackOverIso A V)

variable (R : Type) [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "L" => (constantSheaf S.smallEtaleTopology M).obj (ModuleCat.of R R)
local notation "LC" => (constantSheaf V.left.smallEtaleTopology M).obj (ModuleCat.of R R)
local notation "DP" => etaleModuleDirectImage V.hom R
local notation "D" => coverDirectImage M V

/-- On constant coefficients the slice direct image is the actual scheme direct image. -/
def constantCoverDirectImageIso : (D).obj ((L).over V) ≅ (DP).obj LC := by
  let e := sliceSheafEquiv M V
  let c := (arithmeticPullbackOver M V (L)).symm ≪≫ arithmeticPullbackConstant M V.hom (ModuleCat.of R R)
  exact (D).mapIso (e.unitIso.app ((L).over V) ≪≫ e.inverse.mapIso c) ≪≫ (arithmeticDirectImageOverIso M V).app LC

variable [IsFinite V.hom] {T : S.Etale} {I : Type} [Fintype I]
  (surj : Function.Surjective T.hom) (sheet : I → (T ⟶ V)) (enum : enumeratesCoverSheets V sheet)

/-- Free permutation coefficients as constant coefficients pushed forward from the scheme. -/
def permutationSchemeDirectImageIso : coverPermutationSheaf R V ≅ (DP).obj LC :=
  permutationDirectImageIso R V surj sheet enum ≪≫ constantCoverDirectImageIso V R

/-- The sum of the geometric sheets as a functional on the actual scheme direct image. -/
def schemeDirectImageModuleTrace : (DP).obj LC ⟶ L :=
  (constantCoverDirectImageIso V R).inv ≫ finiteCoverModuleTrace V sheet surj enum (L)

/-- On the actual scheme pushforward the unweighted finite-cover transfer is the sheet-sum map. -/
theorem permutationSchemeDirectImageIso_trace :
    (permutationSchemeDirectImageIso V R surj sheet enum).hom ≫ schemeDirectImageModuleTrace V R surj sheet enum =
      weightedCoverTransfer V sheet surj enum (𝟙 ((L).over V)) := by
  simp [permutationSchemeDirectImageIso,schemeDirectImageModuleTrace,weightedCoverTransfer]

end DimensionGrowth.EtaleCompactSections
