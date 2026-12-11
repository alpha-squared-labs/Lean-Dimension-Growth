/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleGaloisChartStages
/-! The natural comparison from finite Galois sections to geometric
sections evaluated on arithmetic charts. On an affine scheme it is
an isomorphism on every affine chart. Naturality applies to all chart maps. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleField
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K))
local notation "sg" => (etaleGaloisCone K f).pt.hom
local notation "Bg" => etaleBaseChange (sg)
local notation "Dg" => etaleGaloisTower K f
local notation "Idx" => FiniteGaloisIntermediateField K (SeparableClosure K)
variable {Λ : Type} [CommRing Λ] (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ))
local notation "GY" => (arithmeticPullback (sg) (ModuleCat.{0} Λ)).obj F

def sectionsOnChartStages (V : X.Etale) : (Idxᵒᵖ)ᵒᵖ ⥤ ModuleCat.{0} Λ :=
  ((Dg) ⋙ pairedRight V).op ⋙ F.obj

def restrictChartStages {U V : X.Etale} (a : U ⟶ V) :
    sectionsOnChartStages K f F V ⟶ sectionsOnChartStages K f F U where
  app j := F.obj.map (pairedMap a (𝟙 ((Dg).obj j.unop))).op
  naturality {i j} g := by
    change F.obj.map (pairedMap (𝟙 V) ((Dg).map g.unop)).op ≫ F.obj.map _ =
      F.obj.map _ ≫ F.obj.map (pairedMap (𝟙 U) ((Dg).map g.unop)).op
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, pairedMap_comp, pairedMap_comp]
    simp only [Category.comp_id,Category.id_comp]

/-- Before taking a colimit, restrictions commute with changing the field stage. -/
def chartStagePresheaf : X.Etaleᵒᵖ ⥤ (Idxᵒᵖ)ᵒᵖ ⥤ ModuleCat.{0} Λ where
  obj U := sectionsOnChartStages K f F U.unop
  map a := restrictChartStages K f F a.unop
  map_id U := by apply NatTrans.ext; funext j; change F.obj.map (pairedMap (𝟙 U.unop) (𝟙 _)).op = 𝟙 _; simp
  map_comp {U V W} a b := by
    apply NatTrans.ext; funext j
    change F.obj.map (pairedMap (b.unop ≫ a.unop) (𝟙 _)).op =
      F.obj.map (pairedMap a.unop (𝟙 _)).op ≫ F.obj.map (pairedMap b.unop (𝟙 _)).op
    rw [← Functor.map_comp, ← op_comp, pairedMap_comp, Category.id_comp]

def chartStagesCocone (V : X.Etale) : Cocone (sectionsOnChartStages K f F V) where
  pt := (GY).obj.obj (op ((Bg).obj V))
  ι.app i := chartSection (sg) F (chartInStagePair K f V i.unop)
  ι.naturality {i j} a := by
    change F.obj.map (pairedMap (𝟙 V) ((Dg).map a.unop)).op ≫ _ = _ ≫ 𝟙 _
    rw [Category.comp_id,chartSection_comp_original]
    have he := chartInStagePair_w K f (𝟙 V) a.unop
    rw [(Bg).map_id, Category.id_comp] at he
    rw [he]

/-- Canonical pullback of sections, natural in the arithmetic chart. -/
def chartStagesComparison : chartStagePresheaf K f F ⋙ colim ⟶ (Bg).op ⋙ (GY).obj where
  app V := colimit.desc _ (chartStagesCocone K f F V.unop)
  naturality {U V} a := by
    apply colimit.hom_ext
    intro j
    change colimit.ι _ j ≫ colim.map (restrictChartStages K f F a.unop) ≫ colimit.desc _ (chartStagesCocone K f F V.unop) =
      colimit.ι _ j ≫ colimit.desc _ (chartStagesCocone K f F U.unop) ≫ (GY).obj.map ((Bg).map a.unop).op
    rw [colimit.ι_map_assoc, colimit.ι_desc, colimit.ι_desc_assoc]
    change F.obj.map (pairedMap a.unop (𝟙 _)).op ≫ chartSection (sg) F _ =
      chartSection (sg) F _ ≫ (GY).obj.map ((Bg).map a.unop).op
    rw [chartSection_comp_original, chartSection_comp_chart]
    have he := chartInStagePair_w K f a.unop (𝟙 j.unop)
    rw [(Dg).map_id] at he
    exact congrArg (chartSection (sg) F) he

theorem stageChartMap_second (V : X.Etale) (i : Idxᵒᵖ) :
    let T := (Dg).obj i
    let q := stageProjection K f i
    let N := (etaleBaseChange T.hom).obj V
    stageChartMap (sg) T q (stageProjection_over K f i) N ≫ (Bg).map (pairedSecond V T) =
      toBase ((etaleBaseChange q).obj N) ≫ terminalStageChart K f i := by
  dsimp only
  let T := (Dg).obj i
  let q := stageProjection K f i
  let N := (etaleBaseChange T.hom).obj V
  let m := stageChartMap (sg) T q (stageProjection_over K f i) N
  let t := toBase ((etaleBaseChange q).obj N)
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · change (m.left ≫ ((Bg).map (pairedSecond V T)).left) ≫ pullback.fst T.hom (sg) =
        (t.left ≫ (terminalStageChart K f i).left) ≫ pullback.fst T.hom (sg)
    have hm : m.left ≫ pullback.fst ((stageSite T).obj N).hom (sg) = pullback.fst N.hom q := pullback.lift_fst ..
    have hp : ((Bg).map (pairedSecond V T)).left ≫ pullback.fst T.hom (sg) =
        pullback.fst ((stageSite T).obj N).hom (sg) ≫ N.hom := pullback.lift_fst ..
    rw [Category.assoc, hp, ← Category.assoc, hm, Category.assoc, terminalStageChart_fst]
    exact pullback.condition
  · exact (MorphismProperty.Over.w (m ≫ (Bg).map (pairedSecond V T))).trans
      (MorphismProperty.Over.w (t ≫ terminalStageChart K f i)).symm
theorem chartInStagePair_eq (V : X.Etale) (i : Idxᵒᵖ) :
    let T := (Dg).obj i
    let q := stageProjection K f i
    let w := stageProjection_over K f i
    chartInStagePair K f V i = (modelChartIso (sg) T q w V).inv ≫
      stageChartMap (sg) T q w ((etaleBaseChange T.hom).obj V) := by
  dsimp only
  let T := (Dg).obj i
  let q := stageProjection K f i
  let w := stageProjection_over K f i
  let e := modelChartIso (sg) T q w V
  let N := (etaleBaseChange T.hom).obj V
  let m := stageChartMap (sg) T q w N
  change _ = e.inv ≫ m
  apply pulledPair_ext (sg)
  · rw [chartInStagePair_first, Category.assoc]
    exact e.inv_hom_id.symm
  · rw [chartInStagePair_second, Category.assoc, show m ≫ _ = _ from stageChartMap_second K f V i,
      ← Category.assoc, show e.inv ≫ toBase ((etaleBaseChange q).obj N) = toBase ((Bg).obj V) from eq_toBase _]

theorem chartStagesComparison_injective (V : X.Etale) :
    Function.Injective ((chartStagesComparison K f F).app (op V)) := by
  let P := sectionsOnChartStages K f F V
  intro a b eq
  obtain ⟨j,r,t,hr,ht⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂
    (isColimitOfPreserves (forget (ModuleCat.{0} Λ)) (colimit.isColimit P)) a b
  change colimit.ι P j r = a at hr
  change colimit.ι P j t = b at ht
  rw [← hr,← ht] at eq ⊢
  let T := (Dg).obj j.unop
  let q := stageProjection K f j.unop
  let w := stageProjection_over K f j.unop
  let N := (etaleBaseChange T.hom).obj V
  let e := modelChartIso (sg) T q w V
  have hc := colimit.ι_desc (chartStagesCocone K f F V) j
  have same := (ConcreteCategory.congr_hom hc r).symm.trans (eq.trans (ConcreteCategory.congr_hom hc t))
  change chartSection (sg) F (chartInStagePair K f V j.unop) r =
    chartSection (sg) F (chartInStagePair K f V j.unop) t at same
  rw [chartInStagePair_eq,← chartSection_comp_chart] at same
  have inj := stageSectionMap_injective (sg) T q w F (geometricFibreCone_surjective K f j.unop) N
  apply congrArg (colimit.ι P j)
  apply inj
  exact (ConcreteCategory.bijective_of_isIso ((GY).obj.mapIso e.op).inv).1 same

theorem chartStagesComparison_surjective [IsAffine X] (V : X.Etale) [IsAffine V.left] :
    Function.Surjective ((chartStagesComparison K f F).app (op V)) := by
  intro z
  obtain ⟨i,b,hb⟩ := geometricChart_stage_lift K f F V z
  refine ⟨colimit.ι (sectionsOnChartStages K f F V) (op i) b,?_⟩
  have h := ConcreteCategory.congr_hom (colimit.ι_desc (chartStagesCocone K f F V) (op i)) b
  refine h.trans ?_
  change chartSection (sg) F (chartInStagePair K f V i) b = z
  rw [chartInStagePair_eq]
  exact hb

instance chartStagesComparison_isIso [IsAffine X] (V : X.Etale) [IsAffine V.left] :
    IsIso ((chartStagesComparison K f F).app (op V)) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨chartStagesComparison_injective K f F V,chartStagesComparison_surjective K f F V⟩
end DimensionGrowth.EtaleField
