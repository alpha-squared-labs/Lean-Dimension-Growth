/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneSheetFunctionComparison

/-! A positive permutation acts on coefficient functions by inverse
pullback, naturally at every coefficient level. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.Deligne
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {S : Scheme.{0}} (V : S.Etale) (d : V ≅ V)
local notation "bc" => etaleBaseChange V.hom

def coverDeckPullback (U : S.Etale) : pullback U.hom V.hom ⟶ pullback U.hom V.hom :=
  pullback.map U.hom V.hom U.hom V.hom (𝟙 _) d.inv.left (𝟙 _) (by simp)
    (by rw [MorphismProperty.Over.w,Category.comp_id])

theorem sheetChart_deck (U : S.Etale) :
    coverDeckPullback V d U ≫ sheetChart U V = sheetChart U V ≫ (prod.map (𝟙 U) d.inv).left := by
  let a := coverProduct_isPullback U V
  apply a.hom_ext
  · have e : (prod.map (𝟙 U) d.inv).left ≫ (prod.fst : U ⨯ V ⟶ U).left = (prod.fst : U ⨯ V ⟶ U).left :=
      congrArg (fun q : U ⨯ V ⟶ U ↦ q.left) ((prod.map_fst (𝟙 U) d.inv).trans (Category.comp_id _))
    simp only [sheetChart,Category.assoc,a.isoPullback_inv_fst,e,coverDeckPullback,pullback.map_fst,Category.comp_id]
  · have e : (prod.map (𝟙 U) d.inv).left ≫ (prod.snd : U ⨯ V ⟶ V).left = (prod.snd : U ⨯ V ⟶ V).left ≫ d.inv.left :=
      congrArg (fun q : U ⨯ V ⟶ V ↦ q.left) (prod.map_snd (𝟙 U) d.inv)
    simp only [sheetChart,Category.assoc,a.isoPullback_inv_snd,e,a.isoPullback_inv_snd_assoc,coverDeckPullback,pullback.map_snd]

theorem coverDeckPullback_natural {U W : S.Etale} (h : W ⟶ U) :
    ((bc).map h).left ≫ coverDeckPullback V d U = coverDeckPullback V d W ≫ ((bc).map h).left := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ pullback.fst _ _ = (_ ≫ pullback.lift _ _ _) ≫ _
    simp only [Category.assoc,coverDeckPullback,Category.comp_id,pullback.lift_fst,pullback.map_fst_assoc,Category.id_comp]
    exact pullback.lift_fst _ _ _
  · change (pullback.lift _ _ _ ≫ _) ≫ pullback.snd _ _ = (_ ≫ pullback.lift _ _ _) ≫ _
    simp only [Category.assoc,coverDeckPullback,pullback.lift_snd,pullback.lift_snd_assoc]

variable [IsFinite V.hom] {R : Type} [CommRing R] (M : ModuleCat.{0} R)

def sheetFunctionDeck : smallCoverFunctions V M ⟶ smallCoverFunctions V M where
  hom := {
    app := fun U ↦ ModuleCat.ofHom (LocallyConstant.comapₗ R (coverDeckPullback V d U.unop).base.hom)
    naturality := fun {U W} h ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      change LocallyConstant ↥(pullback U.unop.hom V.hom : Scheme) M at f
      apply LocallyConstant.ext
      intro z
      exact congrArg (fun t ↦ f t)
        (congrArg (fun a : pullback W.unop.hom V.hom ⟶ pullback U.unop.hom V.hom ↦ a z)
          (coverDeckPullback_natural V d h.unop).symm) }

theorem sheetFunctionsPresheaf_deck :
    Functor.whiskerRight (shrinkYoneda.{0}.map d.hom) (sheetsWithValues M) ≫ sheetFunctionsPresheaf V M =
      sheetFunctionsPresheaf V M ≫ (sheetFunctionDeck V d M).hom := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro j m
  apply LocallyConstant.ext
  intro z
  change sheetFunctionsAt V M U.unop (Finsupp.lmapDomain M R ((shrinkYoneda.{0}.map d.hom).app U) (Finsupp.single j m)) z =
    sheetFunctionsAt V M U.unop (Finsupp.single j m) (coverDeckPullback V d U.unop z)
  rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,sheetFunctionsAt_single,sheetFunctionsAt_single,shrinkYonedaObjObjEquiv_map_app]
  have e := congrArg (fun q : pullback U.unop.hom V.hom ⟶ (U.unop ⨯ V).left ↦ q z) (sheetChart_deck V d U.unop)
  exact (sheetIndicator_deck (shrinkYonedaObjObjEquiv j) M d m _).symm.trans
    (congrArg (sheetIndicator (shrinkYonedaObjObjEquiv j) M m) e.symm)

theorem permutationToCoverFunctions_deck :
    (permutationValueDeck (Λ := R) V d.hom).app M ≫ permutationToCoverFunctions V M =
      permutationToCoverFunctions V M ≫ sheetFunctionDeck V d M := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext S.smallEtaleTopology _ _ (smallCoverFunctions V M).property
  let a := Functor.whiskerRight (shrinkYoneda.{0}.map d.hom) (sheetsWithValues M)
  change toSheafify _ _ ≫ (sheafifyMap _ a ≫ _) = toSheafify _ _ ≫ (permutationToCoverFunctions V M).hom ≫ _
  rw [← Category.assoc,← toSheafify_naturality,Category.assoc]
  have u := permutationToCoverFunctions_unit V M
  exact (congrArg (a ≫ ·) u).trans ((sheetFunctionsPresheaf_deck V d M).trans
    ((congrArg (· ≫ (sheetFunctionDeck V d M).hom) u.symm).trans (Category.assoc _ _ _)))


end DimensionGrowth.Deligne
