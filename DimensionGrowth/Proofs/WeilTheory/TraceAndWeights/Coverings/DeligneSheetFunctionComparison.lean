/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneSheetIndicators
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DelignePositivePermutationCoefficients
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneGeometricCoverFunctions

/-! On each test, the graph map lands in functions on the scheme pullback
used by the actual étale direct image. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {S : Scheme.{0}} {T U V : S.Etale}
/-- Identify the scheme pullback used by direct image with the product on the small site. -/
def sheetChart (U V : S.Etale) : pullback U.hom V.hom ⟶ (U ⨯ V).left :=
  (coverProduct_isPullback U V).isoPullback.inv

theorem sheetChart_restrict (h : T ⟶ U) :
    ((etaleBaseChange V.hom).map h).left ≫ sheetChart U V =
      sheetChart T V ≫ (prod.map h (𝟙 V)).left := by
  let a := coverProduct_isPullback U V
  let b := coverProduct_isPullback T V
  apply a.hom_ext
  · have e : (prod.map h (𝟙 V)).left ≫ (prod.fst : U ⨯ V ⟶ U).left = (prod.fst : T ⨯ V ⟶ T).left ≫ h.left :=
      congrArg (fun q : T ⨯ V ⟶ U ↦ q.left) (prod.map_fst h (𝟙 V))
    simp only [Category.assoc,sheetChart,a.isoPullback_inv_fst,e,b.isoPullback_inv_fst_assoc]
    exact pullback.lift_fst _ _ _
  · have e : (prod.map h (𝟙 V)).left ≫ (prod.snd : U ⨯ V ⟶ V).left = (prod.snd : T ⨯ V ⟶ V).left :=
      congrArg (fun q : T ⨯ V ⟶ V ↦ q.left) ((prod.map_snd h (𝟙 V)).trans (Category.comp_id _))
    simp only [Category.assoc,sheetChart,a.isoPullback_inv_snd,e,b.isoPullback_inv_snd]
    exact pullback.lift_snd _ _ _

variable (V) [IsFinite V.hom] {R : Type} [CommRing R] (M : ModuleCat.{0} R)
local notation "Y" => shrinkYoneda.{0}.obj V
local notation "P" => (permutationValuePresheaf V).obj M
local notation "F" => (etaleBaseChange V.hom).op ⋙ smallEtaleLocallyConstantMapsModule.{0,0} R V.left M

def sheetFunctionsAt (U : S.Etale) : ModuleCat.of R ((Y).obj (op U) →₀ M) ⟶ ModuleCat.of R (LocallyConstant ↥(pullback U.hom V.hom : Scheme) M) :=
  ModuleCat.ofHom ((LocallyConstant.comapₗ R (sheetChart U V).base.hom).comp (sheetFunctions M U V))

theorem sheetFunctionsAt_single (j : (Y).obj (op U)) (m : M) (z : ↥(pullback U.hom V.hom : Scheme)) :
    sheetFunctionsAt V M U (Finsupp.single j m) z = sheetIndicator (shrinkYonedaObjObjEquiv j) M m (sheetChart U V z) :=
  congrArg (fun f : LocallyConstant (U ⨯ V).left M ↦ f (sheetChart U V z)) (sheetFunctions_single M j m)

def sheetFunctionsPresheaf : P ⟶ F where
  app U := sheetFunctionsAt V M U.unop
  naturality {U T} h := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro j m
    apply LocallyConstant.ext
    intro z
    change sheetFunctionsAt V M T.unop (Finsupp.lmapDomain M R ((Y).map h) (Finsupp.single j m)) z =
      sheetFunctionsAt V M U.unop (Finsupp.single j m) (((etaleBaseChange V.hom).map h.unop).left z)
    rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,sheetFunctionsAt_single,sheetFunctionsAt_single,
      shrinkYonedaObjObjEquiv_obj_map]
    have e := congrArg (fun q : pullback T.unop.hom V.hom ⟶ (U.unop ⨯ V).left ↦ q z)
      (sheetChart_restrict (V := V) h.unop)
    exact (sheetIndicator_restrict (shrinkYonedaObjObjEquiv j) M h.unop m _).symm.trans
      (congrArg (sheetIndicator (shrinkYonedaObjObjEquiv j) M m) e.symm)

local notation "up" => ModuleCat.uliftFunctor.{1,0} R
local notation "J" => S.smallEtaleTopology
local notation "largeF" => ((locallyConstantCoefficient R V.left ⋙ Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} R V.hom).obj ((up).obj M))

/-- Raising the universe of sections is the same as raising the universe of
their coefficient values, including on all pullbacks of the cover. -/
def coverFunctionLift : (F) ⋙ (up) ≅ (largeF).obj :=
  NatIso.ofComponents (fun W ↦
    (ULift.moduleEquiv.trans (LocallyConstant.congrRightₗ R (X := ↥(pullback W.unop.hom V.hom : Scheme))
      (ULift.moduleEquiv.symm : M ≃ₗ[R] ULift.{1} M))).toModuleIso) (fun _ ↦ rfl)

def smallCoverFunctions : EtaleLinearHom.ModSheaf S R :=
  ⟨F,Presheaf.isSheaf_of_isSheaf_comp (J) (F) (up)
    ((Presheaf.isSheaf_of_iso_iff (coverFunctionLift V M)).mpr (largeF).property)⟩

/-- The coefficient comparison on the actual étale sheaves. -/
def permutationToCoverFunctions : (permutationValueSheaf V).obj M ⟶ smallCoverFunctions V M :=
  ((sheafificationAdjunction (J) (ModuleCat.{0} R)).homEquiv (P) (smallCoverFunctions V M)).symm
    (sheetFunctionsPresheaf V M)

theorem permutationToCoverFunctions_unit :
    toSheafify (J) (P) ≫ (permutationToCoverFunctions V M).hom = sheetFunctionsPresheaf V M :=
  toSheafify_sheafifyLift (J) _ _

variable {N : ModuleCat.{0} R} (u : M ⟶ N)

def coverFunctionsChange : smallCoverFunctions V M ⟶ smallCoverFunctions V N where
  hom := {
    app := fun _ ↦ ModuleCat.ofHom (LocallyConstant.mapₗ R u.hom)
    naturality := fun _ _ _ ↦ rfl }

theorem sheetFunctionsPresheaf_changeValues :
    (permutationValuePresheaf V).map u ≫ sheetFunctionsPresheaf V N =
      sheetFunctionsPresheaf V M ≫ (coverFunctionsChange V M u).hom := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro j m
  apply LocallyConstant.ext
  intro z
  change sheetFunctionsAt V N U.unop (Finsupp.mapRange u u.hom.map_zero (Finsupp.single j m)) z =
    u (sheetFunctionsAt V M U.unop (Finsupp.single j m) z)
  rw [Finsupp.mapRange_single,sheetFunctionsAt_single,sheetFunctionsAt_single]
  exact (sheetIndicator_changeValues _ M u _ _).symm

theorem permutationToCoverFunctions_changeValues :
    (permutationValueSheaf V).map u ≫ permutationToCoverFunctions V N =
      permutationToCoverFunctions V M ≫ coverFunctionsChange V M u := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext (J) _ _ (smallCoverFunctions V N).property
  change toSheafify (J) (P) ≫ (sheafifyMap (J) ((permutationValuePresheaf V).map u) ≫ _) =
    toSheafify (J) (P) ≫ (permutationToCoverFunctions V M).hom ≫ _
  rw [← Category.assoc,← toSheafify_naturality,Category.assoc,permutationToCoverFunctions_unit,
    ← Category.assoc,permutationToCoverFunctions_unit,sheetFunctionsPresheaf_changeValues]

end DimensionGrowth.Deligne
