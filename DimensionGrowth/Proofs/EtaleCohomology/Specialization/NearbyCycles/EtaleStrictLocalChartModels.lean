/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleGaloisSectionDescent

/-! A single pointed affine stage models the charts carrying a section of an
étale inverse image, together with the morphisms carrying its original local representatives. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleField
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {J : Type} [SmallCategory J] [IsCofiltered J] {X : Scheme.{0}} [IsAffine X]
    (D : J ⥤ X.Etale) (c : Cone (D ⋙ Scheme.Etale.forget X)) (lim : IsLimit c)
    [aff : ∀ i : J, IsAffine (D.obj i).left]
attribute [local instance] IsCofiltered.isConnected
local notation "S" => c.pt.hom
variable {α : Type} [Finite α] (U : α → X.Etale) [∀ a, IsAffine (U a).left]
    (W : α → c.pt.left.Etale) [∀ a, IsAffine (W a).left]
    (k : ∀ a, W a ⟶ (etaleBaseChange c.pt.hom).obj (U a))
include D c U W k lim aff in
/-- Finite families of affine charts with given maps to original charts
spread to a common stage with the same maps after restriction to the limit. -/
theorem etaleLimit_common_chartModels : ∃ i : J, ∀ a, ∃ (N : (D.obj i).left.Etale)
    (u : (stageSite (D.obj i)).obj N ⟶ U a)
    (d : W a ≅ (etaleBaseChange (c.π.app i).left).obj N),
    IsAffine N.left ∧ k a = d.hom ≫ stageChartMap (S) (D.obj i) (c.π.app i).left (Over.w (c.π.app i)) N ≫
      (etaleBaseChange (S)).map u := by
  let B (a : α) := (D ⋙ Scheme.Etale.forget X) ⋙ Over.pullback (U a).hom ⋙ Over.forget (U a).left
  let C₀ (a : α) := (Over.pullback (U a).hom ⋙ Over.forget (U a).left).mapCone c
  have l (a : α) : IsLimit (C₀ a) := isLimitOfPreserves _ lim
  have ha (a : α) (i : J) : IsAffine ((B a).obj i) := by
    change IsAffine (pullback (show (D.obj i).left ⟶ X from (D.obj i).hom) (show (U a).left ⟶ X from (U a).hom))
    have := aff i
    infer_instance
  have hm (a : α) {i j : J} (v : i ⟶ j) : IsAffineHom ((B a).map v) := isAffineHom_of_isAffine _
  let obj (a : α) : (C₀ a).pt.Etale := Scheme.Etale.mk ((k a).left ≫ (pullbackSymmetry (U a).hom (S)).hom)
  have (a : α) : IsAffine (obj a).left := inferInstanceAs (IsAffine (W a).left)
  obtain ⟨i,models⟩ := affineLimit_etaleFamily_descends B C₀ l obj
  refine ⟨i,fun a ↦ ?_⟩
  obtain ⟨A,affA,⟨e⟩⟩ := models a
  let T := D.obj i
  let q := (c.π.app i).left
  let δ := (((Over.pullback (U a).hom ⋙ Over.forget (U a).left).mapCone c).π.app i)
  let B := obj a
  let N : T.left.Etale := Scheme.Etale.mk (A.hom ≫ pullback.fst T.hom (U a).hom)
  let u : (stageSite T).obj N ⟶ U a := MorphismProperty.Over.homMk (A.hom ≫ pullback.snd T.hom (U a).hom) (by
    change (A.hom ≫ pullback.snd T.hom (U a).hom) ≫ (U a).hom = (A.hom ≫ pullback.fst T.hom (U a).hom) ≫ T.hom
    rw [Category.assoc,Category.assoc,pullback.condition])
  let sq : IsPullback (pullback.fst A.hom δ) (pullback.snd A.hom δ ≫ pullback.fst (S) (U a).hom) N.hom q :=
    (IsPullback.of_hasPullback A.hom δ).paste_vert
      (Over.isPullback_pullback_map_left (U a).hom (c.π.app i))
  let iso := (Scheme.Etale.forget _ ⋙ Over.forget _).mapIso e.symm ≪≫ sq.isoPullback
  have pf : iso.hom ≫ pullback.fst N.hom q = e.inv.left ≫ pullback.fst A.hom δ := by
    change (e.inv.left ≫ sq.isoPullback.hom) ≫ _ = _
    rw [Category.assoc,sq.isoPullback_hom_fst]
  have ps : iso.hom ≫ pullback.snd N.hom q = (W a).hom := by
    change (e.inv.left ≫ sq.isoPullback.hom) ≫ _ = _
    rw [Category.assoc,sq.isoPullback_hom_snd,← Category.assoc]
    have w : e.inv.left ≫ pullback.snd A.hom δ = B.hom := MorphismProperty.Over.w e.inv
    rw [w]
    change ((k a).left ≫ (pullbackSymmetry _ _).hom) ≫ _ = _
    rw [Category.assoc,pullbackSymmetry_hom_comp_fst]
    exact MorphismProperty.Over.w (k a)
  let d : W a ≅ (etaleBaseChange q).obj N := MorphismProperty.Over.isoMk iso ps
  refine ⟨N,u,d,affA,?_⟩
  let m := stageChartMap (S) T q ((Over.w (c.π.app i))) N
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · change (k a).left ≫ pullback.fst _ _ =
      (d.hom.left ≫ m.left ≫ ((etaleBaseChange (S)).map u).left) ≫ pullback.fst _ _
    have mapfst : ((etaleBaseChange (S)).map u).left ≫ pullback.fst _ _ =
        pullback.fst ((stageSite T).obj N).hom (S) ≫ u.left := pullback.lift_fst ..
    have mfst : m.left ≫ pullback.fst _ _ = pullback.fst N.hom q := pullback.lift_fst ..
    simp only [Category.assoc,mapfst]
    rw [← Category.assoc m.left,mfst,← Category.assoc,show d.hom.left ≫ pullback.fst N.hom q = _ from pf]
    change (k a).left ≫ pullback.fst _ _ = (e.inv.left ≫ pullback.fst A.hom δ) ≫ A.hom ≫ pullback.snd _ _
    rw [Category.assoc,← Category.assoc (pullback.fst A.hom δ),pullback.condition,Category.assoc]
    have wδ : δ ≫ pullback.snd T.hom (U a).hom = pullback.snd (S) (U a).hom := Over.w _
    change (k a).left ≫ pullback.fst _ _ = e.inv.left ≫ pullback.snd A.hom δ ≫ δ ≫ pullback.snd T.hom (U a).hom
    rw [wδ,← Category.assoc,show e.inv.left ≫ pullback.snd A.hom δ = B.hom from MorphismProperty.Over.w e.inv]
    change _ = ((k a).left ≫ (pullbackSymmetry _ _).hom) ≫ _
    rw [Category.assoc,pullbackSymmetry_hom_comp_snd]
  · exact (MorphismProperty.Over.w (k a)).trans (MorphismProperty.Over.w (d.hom ≫ m ≫ (etaleBaseChange (S)).map u)).symm

end DimensionGrowth.EtaleField
