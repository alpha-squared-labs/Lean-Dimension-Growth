/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleGaloisSectionDescent

/-! Restricting sections to chart models at a finite étale stage.
A family of local representatives that descends together with both its maps
can be glued on the stage, using injectivity of geometric pullback there. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleField
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (s : Y ⟶ X) (T : X.Etale) (q : Y ⟶ T.left) (wq : q ≫ T.hom = s)
local notation "B" => etaleBaseChange s
local notation "A" => etaleBaseChange T.hom
local notation "C" => etaleBaseChange q
local notation "S" => stageSite T
def stageCounit (U : X.Etale) : (S).obj ((A).obj U) ⟶ U :=
  MorphismProperty.Over.homMk (pullback.fst U.hom T.hom) (pullback.condition)
def toModel {N : T.left.Etale} {U : X.Etale} (v : (S).obj N ⟶ U) : N ⟶ (A).obj U :=
  MorphismProperty.Over.homMk (pullback.lift v.left N.hom (MorphismProperty.Over.w v)) (pullback.lift_snd ..)
theorem toModel_counit {N : T.left.Etale} {U : X.Etale} (v : (S).obj N ⟶ U) :
    (S).map (toModel T v) ≫ stageCounit T U = v :=
  MorphismProperty.Over.Hom.ext (pullback.lift_fst ..)

def modelToGeometric (U : X.Etale) : (C).obj ((A).obj U) ⟶ (B).obj U :=
  stageChartMap s T q wq ((A).obj U) ≫ (B).map (stageCounit T U)

theorem toModel_geometric {N : T.left.Etale} {U : X.Etale} (v : (S).obj N ⟶ U) :
    (C).map (toModel T v) ≫ modelToGeometric s T q wq U =
      stageChartMap s T q wq N ≫ (B).map v := by
  rw [modelToGeometric, ← Category.assoc, stageChartMap_natural, Category.assoc,
      ← Functor.map_comp, toModel_counit]

theorem modelToGeometric_fst (U : X.Etale) : (modelToGeometric s T q wq U).left ≫ pullback.fst U.hom s =
    pullback.fst ((A).obj U).hom q ≫ pullback.fst U.hom T.hom := by
  change ((stageChartMap s T q wq ((A).obj U)).left ≫ _) ≫ pullback.fst U.hom s = _
  have hv : ((B).map (stageCounit T U)).left ≫ pullback.fst U.hom s =
      pullback.fst ((S).obj ((A).obj U)).hom s ≫ pullback.fst U.hom T.hom := pullback.lift_fst ..
  have hm : (stageChartMap s T q wq ((A).obj U)).left ≫ pullback.fst ((S).obj ((A).obj U)).hom s =
      pullback.fst ((A).obj U).hom q := pullback.lift_fst ..
  rw [Category.assoc, hv, ← Category.assoc, hm]
/-- Pasting the two cartesian squares identifies the iterated base change. -/
instance modelToGeometric_isIso (U : X.Etale) : IsIso (modelToGeometric s T q wq U) := by
  subst s
  let h := modelToGeometric (q ≫ T.hom) T q rfl U
  let e : (C).obj ((A).obj U) ≅ (etaleBaseChange (q ≫ T.hom)).obj U :=
    MorphismProperty.Over.isoMk (pullbackLeftPullbackSndIso U.hom T.hom q)
      (pullbackLeftPullbackSndIso_hom_snd ..)
  have eq : h = e.hom := by
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext
    · exact (modelToGeometric_fst _ T q rfl U).trans (pullbackLeftPullbackSndIso_hom_fst ..).symm
    · exact (MorphismProperty.Over.w h).trans (MorphismProperty.Over.w e.hom).symm
  change IsIso h
  rw [eq]
  infer_instance

def modelChartIso (U : X.Etale) : (C).obj ((A).obj U) ≅ (B).obj U :=
  asIso (modelToGeometric s T q wq U)

section Pair
variable (U V : X.Etale)
abbrev pairedChart := (stageSite V).obj ((etaleBaseChange V.hom).obj U)
abbrev pairedFirst : pairedChart U V ⟶ U := stageCounit V U
def pairedSecond : pairedChart U V ⟶ V :=
  MorphismProperty.Over.homMk (pullback.snd U.hom V.hom) rfl
instance pairedChart_affine [IsAffine X] [IsAffine U.left] [IsAffine V.left] :
    IsAffine (pairedChart U V).left := by
  change IsAffine (pullback (show U.left ⟶ X from U.hom) (show V.left ⟶ X from V.hom))
  infer_instance

variable {U V} {W : Y.Etale}
def pairChartMap (k : W ⟶ (etaleBaseChange s).obj U) (h : W ⟶ (etaleBaseChange s).obj V) :
    Over.mk (W.hom ≫ s) ⟶ (Scheme.Etale.forget X).obj (pairedChart U V) :=
  let a := chartMap s W k
  let b := chartMap s W h
  let l := pullback.lift (f := U.hom) (g := V.hom) a.left b.left ((Over.w a).trans (Over.w b).symm)
  Over.homMk l (by
    change l ≫ pullback.snd U.hom V.hom ≫ V.hom = _
    rw [← Category.assoc, show l ≫ pullback.snd U.hom V.hom = b.left from pullback.lift_snd ..]
    exact Over.w b)
def pairChartLift (k : W ⟶ (etaleBaseChange s).obj U) (h : W ⟶ (etaleBaseChange s).obj V) : W ⟶ (etaleBaseChange s).obj (pairedChart U V) := chartLift s W (pairChartMap s k h)
theorem pairChartLift_first (k : W ⟶ (etaleBaseChange s).obj U) (h : W ⟶ (etaleBaseChange s).obj V) : pairChartLift s k h ≫ (etaleBaseChange s).map (pairedFirst U V) = k := by
  rw [← chartLift_map s W (pairChartLift _ _ _ ≫ _), chartMap_comp, pairChartLift, chartMap_lift, ← chartLift_map s W k]
  apply congrArg (chartLift s W)
  rw [chartLift_map]
  exact Over.OverMorphism.ext (pullback.lift_fst ..)
theorem pairChartLift_second (k : W ⟶ (etaleBaseChange s).obj U) (h : W ⟶ (etaleBaseChange s).obj V) : pairChartLift s k h ≫ (etaleBaseChange s).map (pairedSecond U V) = h := by
  rw [← chartLift_map s W (pairChartLift _ _ _ ≫ _), chartMap_comp, pairChartLift, chartMap_lift, ← chartLift_map s W h]
  apply congrArg (chartLift s W)
  rw [chartLift_map]
  exact Over.OverMorphism.ext (pullback.lift_snd ..)
end Pair

/-- A surjective base change detects covers of every étale test object. -/
theorem pulledCover_descends (qs : Surjective q) {α : Type} {V : T.left.Etale} {N : α → T.left.Etale}
    (g : ∀ i, N i ⟶ V) (cov : ∀ y : ((etaleBaseChange q).obj V).left, ∃ i, y ∈ Set.range ((etaleBaseChange q).map (g i)).left) :
    Sieve.ofArrows N g ∈ T.left.smallEtaleTopology V := by
  apply (covering_iff _).mpr
  intro x
  have sur : Surjective (pullback.fst V.hom q) := MorphismProperty.pullback_fst _ _ qs
  obtain ⟨y,hy⟩ := (pullback.fst V.hom q).surjective x
  obtain ⟨i,w,hw⟩ := cov y
  have nat : ((etaleBaseChange q).map (g i)).left ≫ pullback.fst V.hom q = pullback.fst (N i).hom q ≫ (g i).left :=
    pullback.lift_fst ..
  refine ⟨N i,g i,pullback.fst (N i).hom q w,Sieve.ofArrows_mk _ _ i,?_⟩
  exact (congrArg (fun l : ((etaleBaseChange q).obj (N i)).left ⟶ V.left ↦ l w) nat).symm.trans
    ((congrArg (pullback.fst V.hom q) hw).trans hy)

variable {R : Type} [CommRing R] (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
local notation "G" => (arithmeticPullback s (ModuleCat.{0} R)).obj F

set_option maxHeartbeats 600000 in
/-- Descent of one section from local chart models. Both the chart carrying
the coefficient and the chart carrying the cover descend at the same stage. -/
theorem glueChartModels (qs : Surjective q) {α : Type} {Z : Y.Etale}
    (V : T.left.Etale) (e : (etaleBaseChange q).obj V ≅ Z) (z : (G).obj.obj (op Z))
    (W : α → Y.Etale) (h : ∀ i, W i ⟶ Z) (cov : ∀ y : Z.left, ∃ i, y ∈ Set.range (h i).left)
    (U : α → X.Etale) (k : ∀ i, W i ⟶ (etaleBaseChange s).obj (U i)) (a : ∀ i, F.obj.obj (op (U i)))
    (loc : ∀ i, (G).obj.map (h i).op z = chartSection s F (k i) (a i))
    (N : α → T.left.Etale) (u : ∀ i, (stageSite T).obj (N i) ⟶ U i) (g : ∀ i, N i ⟶ V)
    (d : ∀ i, W i ≅ (etaleBaseChange q).obj (N i))
    (hk : ∀ i, k i = (d i).hom ≫ stageChartMap s T q wq (N i) ≫ (etaleBaseChange s).map (u i))
    (hh : ∀ i, h i = (d i).hom ≫ (etaleBaseChange q).map (g i) ≫ e.hom) :
    ∃ b, chartSection s F (e.inv ≫ stageChartMap s T q wq V) b = z := by
  let m := stageSectionMap s T q F wq
  have cover := pulledCover_descends T q qs g (fun y ↦ by
    obtain ⟨i,w,hw⟩ := cov (e.hom.left y)
    let iso := (Scheme.Etale.forget Y ⋙ Over.forget Y ⋙ Scheme.forget).mapIso e
    refine ⟨i,(d i).hom.left w,iso.toEquiv.injective ?_⟩
    exact (congrArg (fun l : W i ⟶ Z ↦ l.left w) (hh i)).symm.trans hw)
  let a' (i : α) := F.obj.map (u i).op (a i)
  let z' := (G).obj.map e.hom.op z
  obtain ⟨b,hb⟩ := glue_injective_sections m (stageSectionMap_injective s T q wq F qs) g cover z' a' (fun i ↦ by
    let mN := stageChartMap s T q wq (N i)
    have eq : (d i).inv ≫ k i = mN ≫ (etaleBaseChange s).map (u i) := by rw [hk i, Iso.inv_hom_id_assoc]
    have hl := ConcreteCategory.congr_hom (chartSection_comp_original s F mN (u i)) (a i)
    have hr := ConcreteCategory.congr_hom (chartSection_comp_chart s F (k i) (d i).inv) (a i)
    have eh : (d i).inv ≫ h i = (etaleBaseChange q).map (g i) ≫ e.hom := by rw [hh i,Iso.inv_hom_id_assoc]
    change chartSection s F mN (a' i) = (G).obj.map ((etaleBaseChange q).map (g i)).op z'
    refine hl.trans ((congrArg (fun t ↦ chartSection s F t (a i)) eq.symm).trans
      (hr.symm.trans ((congrArg ((G).obj.map (d i).inv.op) (loc i).symm).trans ?_)))
    exact ((G).obj.map_comp_apply (h i).op (d i).inv.op z).symm.trans
      ((congrArg (fun t ↦ (G).obj.map t.op z) eh).trans ((G).obj.map_comp_apply e.hom.op ((etaleBaseChange q).map (g i)).op z)))
  have hc := ConcreteCategory.congr_hom (chartSection_comp_chart s F (stageChartMap s T q wq V) e.inv) b
  change chartSection s F (stageChartMap s T q wq V) b = z' at hb
  refine ⟨b,hc.symm.trans ((congrArg ((G).obj.map e.inv.op) hb).trans ?_)⟩
  change (G).obj.map e.inv.op ((G).obj.map e.hom.op z) = z
  rw [← Functor.map_comp_apply, ← op_comp, Iso.inv_hom_id, op_id, Functor.map_id_apply]

end DimensionGrowth.EtaleField
