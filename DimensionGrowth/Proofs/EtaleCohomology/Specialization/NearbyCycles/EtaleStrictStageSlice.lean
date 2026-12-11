/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictLocalChartModels
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictSectionDetection
import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-! Restriction of a cofiltered system of étale charts to the stages over one fixed chart. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleField
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {J : Type} [SmallCategory J] [IsCofiltered J] {X : Scheme.{0}} (D : J ⥤ X.Etale)
    (c : Cone (D ⋙ Scheme.Etale.forget X)) (i : J)

def etaleStageSlice : Over i ⥤ (D.obj i).left.Etale where
  obj j := Scheme.Etale.mk (D.map j.hom).left
  map {j k} f := MorphismProperty.Over.homMk (D.map f.left).left (by
    change (D.map f.left ≫ D.map k.hom).left = (D.map j.hom).left
    rw [← D.map_comp, Over.w f])

def etaleStageSliceCone : Cone (etaleStageSlice D i ⋙ Scheme.Etale.forget _) where
  pt := Over.mk (c.π.app i).left
  π.app j := Over.homMk (c.π.app j.left).left (by
    exact congrArg Over.Hom.left (c.w j.hom))
  π.naturality j k f := by
    apply Over.OverMorphism.ext
    change (𝟙 _ ≫ (c.π.app k.left).left) = _
    rw [Category.id_comp]
    exact (congrArg Over.Hom.left (c.w f.left)).symm

attribute [local instance] IsCofiltered.isConnected
/-- The same scheme is the inverse limit over stages mapping to the chosen chart. -/
def etaleStageSliceIsLimit (lim : IsLimit c) : IsLimit (etaleStageSliceCone D c i) := by
  apply isLimitOfReflects (Over.forget (D.obj i).left)
  exact (Functor.Initial.isLimitWhiskerEquiv (Over.forget i) ((Over.forget X).mapCone c)).symm
    (isLimitOfPreserves (Over.forget X) lim)

open EtaleCompactSections
set_option quotPrecheck false
def etaleStageLeg (i : J) : baseObject c.pt.left ⟶ (etaleBaseChange c.pt.hom).obj (D.obj i) :=
  ((kanStages D c c.pt.hom (baseObject c.pt.left) (etaleLimitTerminalPresentation D c)).obj (op i)).hom.unop
def etaleSliceStageIso (i : J) (j : Over i) :
    (stageSite (D.obj i)).obj ((etaleStageSlice D i).obj j) ≅ D.obj j.left :=
  MorphismProperty.Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ (D.obj j.left).hom = (D.map j.hom).left ≫ (D.obj i).hom
    rw [Category.id_comp,MorphismProperty.Over.w])
omit [IsCofiltered J] in
/-- The inverse-limit leg agrees before and after restricting to a stage. -/
theorem etaleSliceStage_leg (i : J) (j : Over i) :
    (etaleStageLeg (etaleStageSlice D i) (etaleStageSliceCone D c i) j ≫
      stageChartMap c.pt.hom (D.obj i) (c.π.app i).left (Over.w (c.π.app i)) ((etaleStageSlice D i).obj j)) =
      etaleStageLeg D c j.left ≫ (etaleBaseChange c.pt.hom).map (etaleSliceStageIso D i j).inv := by
  let u := etaleStageLeg (etaleStageSlice D i) (etaleStageSliceCone D c i) j
  let m := stageChartMap c.pt.hom (D.obj i) (c.π.app i).left (Over.w (c.π.app i)) ((etaleStageSlice D i).obj j)
  let v := etaleStageLeg D c j.left
  let a := (etaleBaseChange c.pt.hom).map (etaleSliceStageIso D i j).inv
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ pullback.fst _ _ = (_ ≫ _) ≫ pullback.fst _ _
    simp only [Category.assoc]
    have right : ((etaleBaseChange c.pt.hom).map (etaleSliceStageIso D i j).inv).left ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ (etaleSliceStageIso D i j).inv.left := pullback.lift_fst ..
    rw [right,← Category.assoc]
    change _ = (pullback.lift _ _ _ ≫ pullback.fst _ _) ≫ 𝟙 _
    rw [pullback.lift_fst,Category.comp_id]
    have left : m.left ≫ pullback.fst _ _ = pullback.fst ((etaleStageSlice D i).obj j).hom (c.π.app i).left := pullback.lift_fst ..
    rw [Category.assoc,left]
    exact pullback.lift_fst ..
  · exact (MorphismProperty.Over.w (u ≫ m)).trans (MorphismProperty.Over.w (v ≫ a)).symm
end DimensionGrowth.EtaleField
