/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleSkyscraperCech
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Exact
import TauCeti.Algebra.Homology.ShortComplex.Limit
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products

/-! Restricting a point sheaf to a slice separates its sections according to
the lift of the point to the base of the slice. This is a product even when
the set of lifts is infinite. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite TauCeti.CategoryTheory HomologicalComplex
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type*} [Category.{0} C] {J : GrothendieckTopology C}
  (P : GrothendieckTopology.Point.{0} J) (A : AddCommGrpCat.{0}) (V : C)
local notation "D" => fun z : P.fiber.obj V ↦ (P.over z).skyscraperPresheaf A
local notation "F" => (Over.forget V).op ⋙ P.skyscraperPresheaf A
/-- Project to the factors with the specified lift of the point. -/
def slicePointProjection (z : P.fiber.obj V) : F ⟶ (D) z where
  app T := Pi.lift (fun t : (P.over z).fiber.obj T.unop ↦ Pi.π (fun _ : P.fiber.obj T.unop.left ↦ A) t.val)
  naturality T S f := by
    apply Pi.hom_ext
    intro t
    dsimp
    simp
    rfl

/-- Group the sections over a test object by their image in the base fibre. -/
def pointSplitAt (T : Over V) :
    (F).obj (op T) ≅ ∏ᶜ fun z ↦ ((D) z).obj (op T) where
  hom := Pi.lift (fun z ↦ (slicePointProjection P A V z).app _)
  inv := Pi.lift (fun t : P.fiber.obj T.left ↦
    Pi.π (fun z ↦ ((D) z).obj (op T)) (P.fiber.map T.hom t) ≫
    Pi.π (fun _ : (P.over (P.fiber.map T.hom t)).fiber.obj T ↦ A) ⟨t,by rw [FunctorToTypes.mem_fromOverSubfunctor_iff]⟩)
  hom_inv_id := by
    apply Pi.hom_ext
    intro t
    simp [slicePointProjection]
  inv_hom_id := by
    apply Pi.hom_ext
    intro z
    apply Pi.hom_ext
    rintro ⟨t,ht⟩
    rw [FunctorToTypes.mem_fromOverSubfunctor_iff] at ht
    subst z
    simp [slicePointProjection]

/-- The restriction of a skyscraper to the slice is the product of the
skyscrapers at its lifts, with the original group as each coefficient. -/
def pointSkyscraperOverProduct : F ≅ ∏ᶜ (D) := by
  let g := Pi.lift (fun z ↦ slicePointProjection P A V z)
  have eq (T : (Over V)ᵒᵖ) : g.app T ≫ (piObjIso (D) T).hom = (pointSplitAt P A V T.unop).hom := by
    apply Pi.hom_ext
    intro z
    rw [Category.assoc,piObjIso_hom_comp_π, ← NatTrans.comp_app]
    simp [g,pointSplitAt]
  have (T : (Over V)ᵒᵖ) : IsIso (g.app T) := by
    have : IsIso (g.app T ≫ (piObjIso (D) T).hom) := by rw [eq]; infer_instance
    exact IsIso.of_isIso_comp_right (g.app T) (piObjIso (D) T).hom
  have : IsIso g := NatIso.isIso_of_isIso_app g
  exact asIso g

/-- For a family in the slice, it suffices that every lift of the point to
the base is hit by a member. This includes all covering families. -/
theorem pointSkyscraperOver_cechExact [HasFiniteProducts (Over V)]
    {α : Type} (U : α → Over V)
    (hits : ∀ z : P.fiber.obj V, ∃ i, Nonempty ((P.over z).fiber.obj (U i))) (n : ℕ) :
    ((cechComplexFunctor U).obj (F)).ExactAt (n+1) := by
  let H := cechComplexFunctor U ⋙ homologyFunctor AddCommGrpCat.{0} (.up ℕ) (n+1)
  have coord (z : P.fiber.obj V) : IsZero (H.obj ((D) z)) :=
    (pointSkyscraper_cechExact U (P.over z) A (hits z) n).isZero_homology
  let e := H.mapIso (pointSkyscraperOverProduct P A V) ≪≫ PreservesProduct.iso H (D)
  apply (exactAt_iff_isZero_homology _ _).2
  apply IsZero.of_iso _ e
  exact (IsZero.iff_id_eq_zero _).2 (Pi.hom_ext _ _ (fun z ↦ (coord z).eq_of_tgt _ _))

end DimensionGrowth.EtaleCompactSections
