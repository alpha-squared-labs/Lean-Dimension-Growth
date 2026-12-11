/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.SmallEtaleFrobeniusTwist

/-! Section formula for the Stacks base change of an étale descent isomorphism. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.EtaleCohomology
namespace DimensionGrowth.EtaleSiteComparison

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Y T : Scheme.{0}} (π : T ⟶ Y) (g : T ⟶ T) (b : Y ⟶ Y)
  (w : g ≫ π = π ≫ b) (i : 𝟭 Y.Etale ≅ smallEtaleBaseChange b)
local notation "B" f:arg => smallEtaleBaseChange f

/-- The restriction map on a neighbourhood of the arithmetic scheme:
identify the two iterated pullbacks using the square, then restrict
along descent on the arithmetic site. -/
def baseChangeTwistSiteMap (V : Y.Etale) : (B g).obj ((B π).obj V) ⟶ (B π).obj V :=
  (smallEtaleBaseChangeComp' g π (g ≫ π) rfl).inv.app V ≫
    (smallEtaleBaseChangeComp' π b (g ≫ π) w).hom.app V ≫ (B π).map (i.inv.app V)

variable (R : Type) [CommRing R]
local notation "M" => ModuleCat.{1} R
local notation "U" => (etaleModuleInverseImageAdj.{0,0} R π).unit
local notation "ψ" => (etaleSheafPushforwardComparison Y b i (M)).hom

/-- The transpose of the Stacks twist sends a section to its pullback
along the arithmetic unit and the indicated map of neighbourhoods. -/
theorem baseChangeTwistAdj_section (F : EtaleModules.{0,0} R Y) (V : Y.Etale) :
    ((etaleModuleBaseChangeTwistAdj R π g b w (ψ)).app F).hom.app (op V) =
      ((U).app F).hom.app (op V) ≫
        ((etaleModuleInverseImage R π).obj F).obj.map (baseChangeTwistSiteMap π g b w i V).op := by
  let W := (etaleModuleInverseImage R π).obj F
  let t := (smallEtaleBaseChangeComp' π b (g ≫ π) w).hom.app V
  let s := (smallEtaleBaseChangeComp' g π (g ≫ π) rfl).inv.app V
  have h := ((U).app F).hom.naturality (i.inv.app V).op
  change F.obj.map (i.inv.app V).op ≫ ((U).app F).hom.app _ =
    ((U).app F).hom.app (op V) ≫ W.obj.map ((B π).map (i.inv.app V)).op at h
  simp only [etaleModuleBaseChangeTwistAdj, NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom,
    Functor.leftUnitor_inv_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Category.comp_id, Category.id_comp, etaleSheafPushforwardComparison_hom_app_hom_app]
  change F.obj.map (i.inv.app V).op ≫ ((U).app F).hom.app _ ≫
    (𝟙 _ ≫ W.obj.map t.op) ≫ W.obj.map s.op ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id, ← Category.assoc (F.obj.map _), h, Category.assoc,
    ← W.obj.map_comp, ← W.obj.map_comp]
  rfl

end DimensionGrowth.EtaleSiteComparison
