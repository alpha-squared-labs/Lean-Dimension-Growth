/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictStageCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleBaseChangeStalkCoherence

/-! Restriction of module sheaves to a square of étale charts and its action on sections. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleField
open EtaleCompactSections EtaleBaseChange EtaleCech
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {R : Type} [CommRing R] {X Y Z : Scheme.{0}}
local notation "M" => ModuleCat.{0} R
variable (a : Z ⟶ Y) (p : Y ⟶ X) (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
local notation "siteComp" => MorphismProperty.Over.pullbackComp («P» := @Etale) (Q := ⊤) a p
local notation "G" => (arithmeticPullback p M).obj F
theorem chartSection_composite {U : X.Etale} {W : Z.Etale} (k : W ⟶ (etaleBaseChange (a ≫ p)).obj U) :
    chartSection (a ≫ p) F k ≫ ((arithmeticPullbackComp M a p).hom.app F).hom.app (op W) =
      ((smallEtaleModuleAdjunction p R).unit.app F).hom.app (op U) ≫
        chartSection a (G) (k ≫ (siteComp).hom.app U) := by
  have unit := pullbackComp_unit_section a p F U
  let t := (arithmeticPullbackComp M a p).hom.app F
  unfold chartSection
  rw [Category.assoc,t.hom.naturality k.op,← Category.assoc,unit]
  simp only [Category.assoc,op_comp,Functor.map_comp]
  rfl

theorem chartSection_restricted (V : Y.Etale) (H : Sheaf Y.smallEtaleTopology (ModuleCat.{0} R))
    {N : V.left.Etale} {U : Y.Etale} (k : N ⟶ (etaleBaseChange V.hom).obj U) :
    chartSection V.hom H k ≫ ((chartRestrictionIso R V).hom.app H).hom.app (op N) =
      H.obj.map ((stageSite V).map k ≫ stageCounit V U).op := by
  let t := (chartRestrictionIso R V).hom.app H
  let adj₀ : stageSite V ⊣ etaleBaseChange V.hom := MorphismProperty.Over.mapPullbackAdj (@Etale) ⊤ V.hom V.prop trivial
  have unit := congrArg (fun m : H ⟶ _ ↦ m.hom.app (op U))
    (adj₀.unit_sheafPullbackIso_hom_app M V.left.smallEtaleTopology Y.smallEtaleTopology H)
  change ((smallEtaleModuleAdjunction V.hom R).unit.app H).hom.app (op U) ≫ t.hom.app _ = H.obj.map (stageCounit V U).op at unit
  unfold chartSection
  rw [Category.assoc,t.hom.naturality k.op,← Category.assoc]
  exact (congrArg (· ≫ ((chartRestriction R V).obj H).obj.map k.op) unit).trans
    (H.obj.map_comp (stageCounit V U).op ((stageSite V).map k).op).symm

section Square
variable (V : X.Etale) (W : Y.Etale) (q : W.left ⟶ V.left) (h : q ≫ V.hom = W.hom ≫ p)
local notation "T" => W.hom ≫ p
local notation "P" => (chartRestriction R V).obj F
local notation "S₁" => MorphismProperty.Over.pullbackComp («P» := @Etale) (Q := ⊤) W.hom p

/-- Comparison of coefficient sheaves on a commuting square of étale test charts. -/
def chartRestrictionSquareIso : (arithmeticPullback q M).obj (P) ≅ (chartRestriction R W).obj (G) := by
  have := stageSectionTranspose_isIso (T) V q h F
  exact asIso (stageSectionTranspose (T) V q h F) ≪≫ (arithmeticPullbackComp M W.hom p).app F ≪≫
    (chartRestrictionIso R W).app (G)

def chartRestrictionSquareMap {N : V.left.Etale} {A : W.left.Etale} (k : A ⟶ (etaleBaseChange q).obj N) :
    (stageSite W).obj A ⟶ (etaleBaseChange p).obj ((stageSite V).obj N) :=
  (stageSite W).map ((k ≫ stageChartMap (T) V q h N) ≫ (S₁).hom.app _) ≫ stageCounit W _

theorem chartRestrictionSquare_section {N : V.left.Etale} {A : W.left.Etale} (k : A ⟶ (etaleBaseChange q).obj N) :
    chartSection q (P) k ≫ (chartRestrictionSquareIso p F V W q h).hom.hom.app (op A) =
      chartSection p F (chartRestrictionSquareMap p V W q h k) := by
  let N₀ := (stageSite V).obj N
  let k₁ := k ≫ stageChartMap (T) V q h N
  let k₂ := k₁ ≫ (S₁).hom.app N₀
  let τ := stageSectionTranspose (T) V q h F
  let e := (arithmeticPullbackComp M W.hom p).hom.app F
  let d := (chartRestrictionIso R W).hom.app (G)
  have e₁ := stageSectionTranspose_restrict (T) V q h F N k
  have e₂ := chartSection_composite W.hom p F k₁
  have e₃ := chartSection_restricted W (G) k₂
  change chartSection q (P) k ≫ τ.hom.app _ ≫ e.hom.app _ ≫ d.hom.app _ = _
  rw [← Category.assoc,← Category.assoc,e₁]
  exact (congrArg (· ≫ d.hom.app _) e₂).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e₃))
/-- The preceding coefficient comparison uses the given morphism of underlying charts. -/
theorem chartRestrictionSquareMap_left {N : V.left.Etale} {A : W.left.Etale} (k : A ⟶ (etaleBaseChange q).obj N) :
    (chartMap p ((stageSite W).obj A) (chartRestrictionSquareMap p V W q h k)).left =
      (chartMap q A k).left := by
  let U := (stageSite V).obj N
  let m := stageChartMap (T) V q h N
  let u := (S₁).hom.app U
  have hu : u.left ≫ pullback.fst (pullback.snd U.hom p) W.hom ≫ pullback.fst U.hom p =
      pullback.fst U.hom (T) := MorphismProperty.Over.pullbackComp_left_fst_fst W.hom p U
  have hm : m.left ≫ pullback.fst U.hom (T) = pullback.fst N.hom q := pullback.lift_fst ..
  change (((k.left ≫ m.left) ≫ u.left) ≫ pullback.fst (pullback.snd U.hom p) W.hom) ≫ pullback.fst U.hom p =
    k.left ≫ pullback.fst N.hom q
  simp only [Category.assoc,hu,hm]
end Square
end DimensionGrowth.EtaleField
