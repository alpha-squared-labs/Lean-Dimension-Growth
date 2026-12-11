/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictLocalNeighbourhoodLimit
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StrictHenselizationConeBase
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.GeometricPointFiber

/-! Stacks 03PS. Comparison over X of the two strict localizations, before
taking the geometric generic fibre in SGA 7 I. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (B : BigEtaleSite.{0}) (X : Scheme.{0}) (hX : B.Contains X) (x : GeometricPoint X)

private abbrev fullOverDiagram :=
  Functor.Elements.π (Scheme.pointSmallEtale x.hom).fiber ⋙ Scheme.Etale.forget X
private abbrev boundedProjection :
    etaleNeighborhoodDiagram B X hX x ⟶ (Functor.const _).obj X where
  app V := B.inclusion.map V.obj.obj.hom
  naturality _ _ a := (SmallEtale.toScheme_map_comp B X hX a.hom).trans (Category.comp_id _).symm

/-- The scheme used for the geometric stalk of nearby cycles is the Stacks
strict henselization, with the same structure morphism to the total space. -/
def strictLocalizationOverIso :
    (chartOverCone x.hom).pt ≅ Over.mk (strictHenselizationToBase B X hX x) := by
  have : Nonempty (geometricPointFiber B X hX x).Elements := ⟨geometricPointBaseNeighborhood B X hX x⟩
  let D := fullOverDiagram X x
  let I := neighborhoodInclusion B X hX x
  have : I.Initial := Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful I fun U ↦ by
    obtain ⟨V,_,h⟩ := exists_neighborhood_refinement B X hX x U
    exact ⟨V,h⟩
  let p := strictHenselizationToBase B X hX x
  let t := strictHenselizationCone B X hX x
  let w := strictHenselizationCone_π_comp_hom_eq B X hX x
  let S := boundedProjection B X hX x
  let b : Cone (I ⋙ D) := Over.liftCone _ S t p w
  have hb : IsLimit b := Over.isLimitLiftCone _ S t p w (strictHenselizationConeIsLimit B X hX x)
  let A := chartInclusion x.hom
  let c : Cone (A ⋙ D) := chartOverCone x.hom
  have hc : IsLimit c := chartOverIsLimit x.hom
  let l := Functor.Initial.limitConeOfComp A (⟨c,hc⟩ : LimitCone (A ⋙ D))
  let h := (Functor.Initial.isLimitWhiskerEquiv I l.cone).symm l.isLimit
  exact (IsLimit.conePointUniqueUpToIso hc
    ((Functor.Initial.isLimitWhiskerEquiv A l.cone).symm l.isLimit)) ≪≫ (IsLimit.conePointUniqueUpToIso h hb)

variable {U : Scheme.{0}} (j : U ⟶ X)

/-- The strict-local fibre entering the nearby stalk comparison is the
ordinary base change of the Stacks strict henselization along j, over U. -/
def strictFibreOverIso :
    ((Over.pullback j).mapCone (chartOverCone x.hom)).pt ≅
      (Over.pullback j).obj (Over.mk (strictHenselizationToBase B X hX x)) :=
  (Over.pullback j).mapIso (strictLocalizationOverIso B X hX x)

end DimensionGrowth.EtaleBaseChange
