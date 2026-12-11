/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleChartRestrictionSections
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictSectionContinuity
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleAffineCechAcyclic

/-! Sections on affine étale test charts of a cofiltered limit. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleField
open EtaleCompactSections EtaleBaseChange EtaleCech
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {R : Type} [CommRing R] {X : Scheme.{0}} (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
local notation "M" => ModuleCat.{0} R

section System
variable {J : Type} [SmallCategory J] [IsCofiltered J] (D : J ⥤ X.Etale) (c : Cone (D ⋙ Scheme.Etale.forget X))
    (V : X.Etale)
local notation "S₀" => c.pt.hom
local notation "W₀" => (etaleBaseChange (S₀)).obj V
local notation "q₀" => pullback.fst V.hom (S₀)
local notation "D₀" => D ⋙ etaleBaseChange V.hom

def limitChartVertexIso : Over.mk (q₀) ≅ ((Over.pullback V.hom).mapCone c).pt :=
  Over.isoMk (pullbackSymmetry V.hom (S₀)) (pullbackSymmetry_hom_comp_snd ..)

def limitChartSectionCone : Cone ((D₀) ⋙ Scheme.Etale.forget _) :=
  ((Over.pullback V.hom).mapCone c).extend (limitChartVertexIso D c V).hom
local notation "C₀" => limitChartSectionCone D c V

def limitChartSectionConeIsLimit (lim : IsLimit c) : IsLimit (C₀) :=
  IsLimit.extendIso (limitChartVertexIso D c V).hom (isLimitOfPreserves (Over.pullback V.hom) lim)

local notation "F₀" => (chartRestriction R V).obj F
local notation "G₀" => (arithmeticPullback (S₀) M).obj F
local notation "H₀" => kanStages (D₀) (C₀) (q₀) (baseObject (W₀).left) (etaleLimitTerminalPresentation (D₀) (C₀))

def limitChartTerminalIso : (stageSite (W₀)).obj (baseObject (W₀).left) ≅ W₀ :=
  MorphismProperty.Over.isoMk (Iso.refl _) (by change 𝟙 _ ≫ _ = 𝟙 _ ≫ _; rfl)

/-- Sections on the base-changed chart receive the compatible sections at all stages. -/
def limitChartSectionMap : colimit (chartSectionDiagram (q₀) (F₀) (H₀)) ⟶ (G₀).obj.obj (op (W₀)) :=
  chartSectionComparison (q₀) (F₀) (H₀) ≫
    (chartRestrictionSquareIso (S₀) F V (W₀) (q₀) pullback.condition).hom.hom.app _ ≫
    (G₀).obj.map (limitChartTerminalIso D c V).inv.op

theorem limitChartSectionMap_isIso [IsAffine X] [IsAffine V.left] [aff : ∀ j, IsAffine (D.obj j).left] (lim : IsLimit c) :
    IsIso (limitChartSectionMap F D c V) := by
  have : IsAffine ((𝟭 Scheme).obj V.left) := inferInstanceAs (IsAffine V.left)
  have ha (j : J) : IsAffine (((D₀).obj j).left) := by
    change IsAffine (pullback (show (D.obj j).left ⟶ X from (D.obj j).hom) (show V.left ⟶ X from V.hom))
    have := aff j
    infer_instance
  have : IsIso (chartSectionComparison (q₀) (F₀) (H₀)) := (ConcreteCategory.isIso_iff_bijective _).mpr
    (etaleLimit_sectionComparison_bijective (D₀) (C₀) (limitChartSectionConeIsLimit D c V lim) (F₀))
  unfold limitChartSectionMap
  infer_instance

def limitChartSectionLeg (i : J) : W₀ ⟶ (etaleBaseChange (S₀)).obj ((stageSite V).obj ((D₀).obj i)) :=
  (limitChartTerminalIso D c V).inv ≫ chartRestrictionSquareMap (S₀) V (W₀) (q₀) pullback.condition (etaleStageLeg (D₀) (C₀) i)

omit [IsCofiltered J] in
theorem limitChartSectionMap_ι (i : J) :
    colimit.ι (chartSectionDiagram (q₀) (F₀) (H₀)) (op i) ≫ limitChartSectionMap F D c V =
      chartSection (S₀) F (limitChartSectionLeg D c V i) := by
  let k := etaleStageLeg (D₀) (C₀) i
  let t := chartRestrictionSquareMap (S₀) V (W₀) (q₀) pullback.condition k
  let e := chartRestrictionSquareIso (S₀) F V (W₀) (q₀) pullback.condition
  let b := (limitChartTerminalIso D c V).inv
  have h := colimit.ι_desc (chartSectionCocone (q₀) (F₀) (H₀)) (op i)
  change _ ≫ chartSectionComparison (q₀) (F₀) (H₀) ≫ e.hom.hom.app _ ≫ (G₀).obj.map b.op = _
  rw [← Category.assoc,← Category.assoc]
  exact (congrArg (fun m ↦ (m ≫ e.hom.hom.app _) ≫ (G₀).obj.map b.op) h).trans
    ((congrArg (· ≫ (G₀).obj.map b.op) (chartRestrictionSquare_section (S₀) F V (W₀) (q₀) pullback.condition k)).trans
      (chartSection_comp_chart (S₀) F t b))
omit [IsCofiltered J] in
theorem limitChartSectionLeg_left (i : J) :
    (chartMap (S₀) (W₀) (limitChartSectionLeg D c V i)).left = ((C₀).π.app i).left := by
  let k := etaleStageLeg (D₀) (C₀) i
  let t := chartRestrictionSquareMap (S₀) V (W₀) (q₀) pullback.condition k
  change (𝟙 _ ≫ t.left) ≫ pullback.fst _ _ = _
  rw [Category.id_comp]
  have e := chartRestrictionSquareMap_left (S₀) V (W₀) (q₀) pullback.condition k
  apply e.trans
  change pullback.lift _ _ _ ≫ pullback.fst _ _ = _
  exact (pullback.lift_fst ..).trans (Category.id_comp _)

omit [IsCofiltered J] in
theorem limitChartSectionLeg_first (i : J) :
    (chartMap (S₀) (W₀) (limitChartSectionLeg D c V i)).left ≫ pullback.fst (D.obj i).hom V.hom =
      (W₀).hom ≫ (c.π.app i).left := by
  rw [limitChartSectionLeg_left]
  change ((pullbackSymmetry V.hom (S₀)).hom ≫ ((Over.pullback V.hom).map (c.π.app i)).left) ≫ _ = _
  have h : ((Over.pullback V.hom).map (c.π.app i)).left ≫ pullback.fst (D.obj i).hom V.hom =
      pullback.fst (S₀) V.hom ≫ (c.π.app i).left := pullback.lift_fst ..
  rw [Category.assoc,h,← Category.assoc,pullbackSymmetry_hom_comp_fst]
  rfl

omit [IsCofiltered J] in
theorem limitChartSectionLeg_second (i : J) :
    (chartMap (S₀) (W₀) (limitChartSectionLeg D c V i)).left ≫ pullback.snd (D.obj i).hom V.hom = q₀ := by
  rw [limitChartSectionLeg_left]
  exact Over.w ((C₀).π.app i)
end System
section ChartDiagram
variable {J : Type} [SmallCategory J] [IsCofiltered J] (D : J ⥤ X.Etale) (c : Cone (D ⋙ Scheme.Etale.forget X))
local notation "s₀" => c.pt.hom
local notation "B₀" => etaleBaseChange (s₀)
local notation "G₀" => (arithmeticPullback (s₀) M).obj F

private theorem pullback_stageMap {A B : X.Etale} (m : A ⟶ B) (U : X.Etale) :
    (stageSite U).map ((etaleBaseChange U.hom).map m) = pairedMap m (𝟙 U) := by
  apply paired_ext
  · rw [pairedMap_first]
    exact MorphismProperty.Over.Hom.ext (pullback.lift_fst ..)
  · rw [pairedMap_second,Category.comp_id]
    exact MorphismProperty.Over.Hom.ext (pullback.lift_snd ..)

def limitChartPresheaf : X.Etaleᵒᵖ ⥤ Jᵒᵖ ⥤ M where
  obj V := (D ⋙ etaleBaseChange V.unop.hom ⋙ stageSite V.unop).op ⋙ F.obj
  map {V U} x :=
    { app := fun j ↦ F.obj.map (pairedMap (𝟙 (D.obj j.unop)) x.unop).op
      naturality := fun {i j} a ↦ by
        change F.obj.map ((stageSite V.unop).map ((etaleBaseChange V.unop.hom).map (D.map a.unop))).op ≫ F.obj.map _ =
          F.obj.map _ ≫ F.obj.map ((stageSite U.unop).map ((etaleBaseChange U.unop.hom).map (D.map a.unop))).op
        rw [pullback_stageMap,pullback_stageMap,← Functor.map_comp,← Functor.map_comp,← op_comp,← op_comp,pairedMap_comp,pairedMap_comp]
        simp }
  map_id U := by apply NatTrans.ext; funext j; change F.obj.map (pairedMap (𝟙 _) (𝟙 U.unop)).op = 𝟙 _; simp
  map_comp {V U W} a b := by
    apply NatTrans.ext; funext j
    change F.obj.map (pairedMap (𝟙 _) (b.unop ≫ a.unop)).op = F.obj.map (pairedMap (𝟙 _) a.unop).op ≫ F.obj.map (pairedMap (𝟙 _) b.unop).op
    rw [← Functor.map_comp,← op_comp,pairedMap_comp,Category.id_comp]

omit [IsCofiltered J] in
theorem limitChartSectionLeg_natural {U V : X.Etale} (m : U ⟶ V) (i : J) :
    (B₀).map m ≫ limitChartSectionLeg D c V i =
      limitChartSectionLeg D c U i ≫ (B₀).map (pairedMap (𝟙 (D.obj i)) m) := by
  let W := (B₀).obj U
  let N := D.obj i
  let left := limitChartSectionLeg D c V i
  let right := limitChartSectionLeg D c U i
  let b := (B₀).map m
  let g := pairedMap (𝟙 N) m
  have w : chartMap (s₀) W (b ≫ left) = chartMap (s₀) W (right ≫ (B₀).map g) := by
    rw [chartMap_comp]
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · have h₁ := limitChartSectionLeg_first D c V i
      have h₂ := limitChartSectionLeg_first D c U i
      have hg : g.left ≫ pullback.fst N.hom V.hom = pullback.fst N.hom U.hom := by
        exact (congrArg (fun k : pairedChart N U ⟶ N ↦ k.left) (pairedMap_first (𝟙 N) m)).trans (Category.comp_id _)
      change ((b.left ≫ left.left) ≫ pullback.fst _ _) ≫ pullback.fst N.hom V.hom =
        ((chartMap (s₀) W right).left ≫ g.left) ≫ pullback.fst N.hom V.hom
      simp only [Category.assoc,hg]
      rw [← Category.assoc left.left]
      change b.left ≫ (chartMap (s₀) ((B₀).obj V) left).left ≫ _ = _
      rw [h₁,h₂,← Category.assoc,MorphismProperty.Over.w]
    · have h₁ := limitChartSectionLeg_second D c V i
      have h₂ := limitChartSectionLeg_second D c U i
      have hg : g.left ≫ pullback.snd N.hom V.hom = pullback.snd N.hom U.hom ≫ m.left :=
        congrArg (fun k : pairedChart N U ⟶ V ↦ k.left) (pairedMap_second (𝟙 N) m)
      change ((b.left ≫ left.left) ≫ pullback.fst _ _) ≫ pullback.snd N.hom V.hom =
        ((chartMap (s₀) W right).left ≫ g.left) ≫ pullback.snd N.hom V.hom
      simp only [Category.assoc,hg]
      rw [← Category.assoc left.left]
      change b.left ≫ (chartMap (s₀) ((B₀).obj V) left).left ≫ _ = _
      rw [h₁,← Category.assoc (chartMap (s₀) W right).left,h₂]
      exact pullback.lift_fst ..
  exact (chartLift_map (s₀) W _).symm.trans ((congrArg (chartLift (s₀) W) w).trans (chartLift_map (s₀) W _))

/-- The comparison of sections is natural in the test chart, including its restriction maps. -/
def limitChartPresheafComparison : limitChartPresheaf F D ⋙ colim ⟶ (B₀).op ⋙ (G₀).obj where
  app V := limitChartSectionMap F D c V.unop
  naturality {V U} x := by
    apply colimit.hom_ext
    intro i
    change colimit.ι _ i ≫ colim.map ((limitChartPresheaf F D).map x) ≫ limitChartSectionMap F D c U.unop =
      colimit.ι _ i ≫ limitChartSectionMap F D c V.unop ≫ (G₀).obj.map ((B₀).map x.unop).op
    rw [colimit.ι_map_assoc]
    have hl := limitChartSectionMap_ι F D c U.unop i.unop
    have hr := limitChartSectionMap_ι F D c V.unop i.unop
    change F.obj.map (pairedMap (𝟙 _) x.unop).op ≫ _ ≫ _ = _
    exact (congrArg (_ ≫ ·) hl).trans ((chartSection_comp_original (s₀) F _ _).trans
      ((congrArg (chartSection (s₀) F) (limitChartSectionLeg_natural D c x.unop i.unop).symm).trans
        ((chartSection_comp_chart (s₀) F _ _).symm.trans ((congrArg (· ≫ _) hr.symm).trans (Category.assoc _ _ _)))))

end ChartDiagram
end DimensionGrowth.EtaleField
