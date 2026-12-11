/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierPicard
public import Mathlib.CategoryTheory.Filtered.Final

/-! Computation of the Cartier quotient stalk on pointed affine étale neighbourhoods.
The comparison is natural in the sheaf, so the same neighbourhoods and restriction
maps compute the regular and the generic units. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EtaleCompactSections

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
local notation "P" => Scheme.pointSmallEtale s
local notation "Ab" => AddCommGrpCat.{0}

/-- Affine étale neighbourhoods equipped with a fixed lift of the given geometric point. -/
abbrev affinePointedEtale : ObjectProperty (P).fiber.Elements := fun U ↦ IsAffine U.obj.left

theorem affinePointedEtale_refines (U : (P).fiber.Elements) :
    ∃ (V : (P).fiber.Elements) (_ : affinePointedEtale s V), Nonempty (V ⟶ U) := by
  let q : Spec (.of Ω) ⟶ U.obj.left := U.val.left
  obtain ⟨R,j,_,hj,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := q default) (U := ⊤) (by simp)
  have range : Set.range q ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    rwa [Subsingleton.elim x default]
  let lift := IsOpenImmersion.lift j q range
  have fac : lift ≫ j = q := IsOpenImmersion.lift_fac j q range
  let V := Scheme.Etale.mk (j ≫ U.obj.hom)
  let t : (P).fiber.obj V := Over.homMk lift (by
    change lift ≫ j ≫ U.obj.hom = s
    rw [← Category.assoc,fac]
    exact Over.w U.val)
  refine ⟨Functor.elementsMk _ V t,inferInstanceAs (IsAffine (Spec R)),⟨?_⟩⟩
  exact Functor.Elements.homMk (MorphismProperty.Over.homMk j rfl) (Over.OverMorphism.ext fac)

instance affinePointedEtale_initial : (affinePointedEtale s).ι.Initial :=
  ((affinePointedEtale s).initial_ι_iff_of_isCofilteredOrEmpty).mpr (affinePointedEtale_refines s)

instance affinePointedEtale_cofiltered : IsCofiltered (affinePointedEtale s).FullSubcategory :=
  IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful (affinePointedEtale s).ι fun U ↦ by
    obtain ⟨V,hV,h⟩ := affinePointedEtale_refines s U
    exact ⟨⟨V,hV⟩,h⟩

/-- The stalk diagram on pointed affine neighbourhoods, with the original transition maps. -/
abbrev affinePointedDiagram (F : X.Etaleᵒᵖ ⥤ Ab) :=
  (affinePointedEtale s).ι.op ⋙ (Functor.Elements.π (P).fiber).op ⋙ F

/-- The affine diagram computes the ordinary geometric stalk of any abelian presheaf. -/
def affinePointedStalkIso (F : X.Etaleᵒᵖ ⥤ Ab) :
    colimit (affinePointedDiagram s F) ≅ (P).presheafFiber.obj F :=
  Functor.Final.colimitIso (affinePointedEtale s).ι.op _

@[reassoc] theorem affinePointedStalkIso_germ (F : X.Etaleᵒᵖ ⥤ Ab)
    (U : (affinePointedEtale s).FullSubcategory) :
    colimit.ι (affinePointedDiagram s F) (op U) ≫ (affinePointedStalkIso s F).hom =
      (P).toPresheafFiber U.obj.obj U.obj.val F :=
  Functor.Final.ι_colimitIso_hom (affinePointedEtale s).ι.op _ _

end DimensionGrowth.EtaleCompactSections
