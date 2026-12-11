/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.CategoryTheory.Sites.Point.UniverseChange

/-! Comparison of presheaf fibres after raising the universe of a site point. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe w' w v' u' v u

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Raising the universe of a point does not change the fibre of a presheaf: the two fibres
are colimits over equivalent categories of neighbourhoods, along the same projection. -/
noncomputable def uliftPresheafFiberIso {A : Type u'} [Category.{v'} A]
    [HasColimitsOfSize.{w, w} A] [HasColimitsOfSize.{max w w', max w w'} A]
    (Φ : J.Point.{w}) :
    (Φ.ulift.{w'}).presheafFiber (A := A) ≅ Φ.presheafFiber (A := A) := by
  let e : (Φ.ulift.{w'}).fiber.Elements ≌ Φ.fiber.Elements :=
    (Functor.Elements.uliftEquiv.{w'} Φ.fiber).symm
  let E := e.op.functor
  let π₁ : (Φ.fiber.Elements)ᵒᵖ ⥤ Cᵒᵖ := (Functor.Elements.π Φ.fiber).op
  let π₂ : ((Φ.ulift.{w'}).fiber.Elements)ᵒᵖ ⥤ Cᵒᵖ :=
    (Functor.Elements.π (Φ.ulift.{w'}).fiber).op
  have hπ : E ⋙ π₁ = π₂ := rfl
  let L : (((Φ.ulift.{w'}).fiber.Elements)ᵒᵖ ⥤ A) ⥤ A := Limits.colim
  let W : (Cᵒᵖ ⥤ A) ⥤ ((Φ.fiber.Elements)ᵒᵖ ⥤ A) :=
    (Functor.whiskeringLeft _ _ A).obj π₁
  let H : (((Φ.fiber.Elements)ᵒᵖ) ⥤ A) ⥤ (((Φ.ulift.{w'}).fiber.Elements)ᵒᵖ ⥤ A) :=
    (Functor.whiskeringLeft _ _ A).obj E
  let W' : (Cᵒᵖ ⥤ A) ⥤ (((Φ.ulift.{w'}).fiber.Elements)ᵒᵖ ⥤ A) :=
    (Functor.whiskeringLeft _ _ A).obj π₂
  have hW : W' = W ⋙ H := by
    dsimp only [W', W, H]
    rw [← hπ]
    exact Functor.whiskeringLeft_obj_comp E π₁
  change W' ⋙ L ≅ W ⋙ Limits.colim
  exact Functor.isoWhiskerRight (eqToIso hW) L ≪≫
    Functor.associator W H L ≪≫
    Functor.isoWhiskerLeft W (Functor.Final.colimIso E)

end CategoryTheory.GrothendieckTopology.Point
