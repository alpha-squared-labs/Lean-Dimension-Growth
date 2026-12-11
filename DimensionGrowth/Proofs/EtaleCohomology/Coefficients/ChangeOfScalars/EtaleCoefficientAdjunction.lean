/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import TauCeti.CategoryTheory.Sites.ComposeAndSheafify

/-! Pullback and a sectionwise change of coefficient category that has a
right adjoint. The comparison constructed by composing adjunctions is
characterized by its effect on the original inverse-image unit. -/
open CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EtaleSiteComparison
public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type*} [Category* C] (J : GrothendieckTopology C)
  {A B : Type*} [Category* A] [Category* B] {U : A ⥤ B} {V : B ⥤ A} (adj : U ⊣ V)
  [HasWeakSheafify J B] [J.HasSheafCompose U] [J.HasSheafCompose V]
/-- After the sheafification counit identifies the coefficient change with
sectionwise application of the functor, the sheaf adjunction unit is the
ordinary coefficient adjunction unit on each neighbourhood. -/
theorem sheafComposeAdjunction_unit_section (F : Sheaf J A) (W : Cᵒᵖ) :
    (((Sheaf.adjunction J adj).unit.app F ≫ (sheafCompose J V).map
      ((Sheaf.composeAndSheafifyIsoSheafCompose J U).hom.app F)).hom.app W) =
    adj.unit.app (F.obj.obj W) := by
  let Q := (sheafCompose J U).obj F
  have h := NatTrans.congr_app ((sheafificationAdjunction J B).right_triangle_components Q) W
  change (toSheafify J Q.obj).app W ≫ ((sheafificationAdjunction J B).counit.app Q).hom.app W = 𝟙 _ at h
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Sheaf.adjunction_unit_app_hom,
    Adjunction.whiskerRight_unit_app_app, Functor.whiskerRight_app, Sheaf.composeAndSheafifyIsoSheafCompose_hom_app]
  change (adj.unit.app _ ≫ V.map ((toSheafify J Q.obj).app W)) ≫
    V.map (((sheafificationAdjunction J B).counit.app Q).hom.app W) = _
  rw [Category.assoc, ← V.map_comp, h]
  exact (congrArg (adj.unit.app (F.obj.obj W) ≫ ·) (V.map_id (Q.obj.obj W))).trans (Category.comp_id _)
variable {D : Type*} [Category* D] (K : GrothendieckTopology D) (g : C ⥤ D)
  [g.IsContinuous J K] [HasWeakSheafify K B] [K.HasSheafCompose U] [K.HasSheafCompose V]
  [(g.sheafPushforwardContinuous A J K).IsRightAdjoint] [(g.sheafPushforwardContinuous B J K).IsRightAdjoint]
local notation "pa" => g.sheafAdjunctionContinuous A J K
local notation "pb" => g.sheafAdjunctionContinuous B J K
local notation "ra" => g.sheafPushforwardContinuous A J K
local notation "rb" => g.sheafPushforwardContinuous B J K
local notation "jU" => sheafCompose J U
local notation "jV" => sheafCompose J V
local notation "kU" => sheafCompose K U
local notation "kV" => sheafCompose K V
local notation "y" => Sheaf.composeAndSheafifyIsoSheafCompose J U
local notation "x" => Sheaf.composeAndSheafifyIsoSheafCompose K U
local notation "vY" => Sheaf.adjunction J adj
local notation "vX" => Sheaf.adjunction K adj
local notation "s" => g.composeAndSheafifyCompSheafPullbackIso adj

/-- The pullback unit commutes with the comparison obtained from the
two composites of adjunctions after identifying both sheafified
coefficient functors with their sectionwise descriptions. -/
theorem pullbackCoefficientAdjunction_unit (F : Sheaf J A) :
    (pb).unit.app ((jU).obj F) ≫ (rb).map ((g.sheafPullback B J K).map ((y).inv.app F) ≫
      (s).hom.app F ≫ (x).hom.app ((g.sheafPullback A J K).obj F)) =
    (jU).map ((pa).unit.app F) := by
  let W := (g.sheafPullback A J K).obj F
  let tX := (vX).unit.app W ≫ (kV).map ((x).hom.app W)
  have ht : (ra).map tX =
      (vY).unit.app ((ra).obj W) ≫ (jV).map ((y).hom.app ((ra).obj W)) := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext Z
    exact (sheafComposeAdjunction_unit_section K adj W (g.op.obj Z)).trans
      (sheafComposeAdjunction_unit_section J adj ((ra).obj W) Z).symm
  have hcomb := g.unit_composeAndSheafifyCompSheafPullbackIso_hom_app (J := J) (K := K) adj F
  simp only [Adjunction.comp_unit_app, Functor.comp_map] at hcomb
  change ((vY).unit.app F ≫ (jV).map ((pb).unit.app _)) ≫ (jV).map ((rb).map ((s).hom.app F)) =
    (pa).unit.app F ≫ (ra).map ((vX).unit.app W) at hcomb
  let u := (pa).unit.app F
  let G := (g.sheafPullback B J K)
  apply (cancel_epi ((y).hom.app F)).mp
  apply ((vY).homEquiv F _).injective
  let z := (s).hom.app F ≫ (x).hom.app W
  have hn := (pb).unit.naturality ((y).inv.app F)
  change (y).inv.app F ≫ (pb).unit.app _ =
    (pb).unit.app ((jU).obj F) ≫ (rb).map (G.map ((y).inv.app F)) at hn
  have left : (y).hom.app F ≫ (pb).unit.app ((jU).obj F) ≫ (rb).map (G.map ((y).inv.app F) ≫ z) =
      (pb).unit.app _ ≫ (rb).map z := by
    rw [(rb).map_comp, ← Category.assoc ((pb).unit.app _), ← hn, Category.assoc, Iso.hom_inv_id_app_assoc]
    rfl
  refine (congrArg ((vY).homEquiv F _) left).trans ?_
  have hy := (y).hom.naturality u
  change _ ≫ (y).hom.app _ = (y).hom.app F ≫ (jU).map u at hy
  erw [← hy, Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  dsimp only [z]
  simp only [Functor.map_comp, ← Category.assoc]
  erw [hcomb]
  change (u ≫ (ra).map ((vX).unit.app W)) ≫ (ra).map ((kV).map ((x).hom.app W)) = _
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (u ≫ ·) ((ra).map_comp ((vX).unit.app W) ((kV).map ((x).hom.app W))).symm).trans ?_
  exact (congrArg (u ≫ ·) ht).trans (Category.assoc u _ _).symm

end
end DimensionGrowth.EtaleSiteComparison
