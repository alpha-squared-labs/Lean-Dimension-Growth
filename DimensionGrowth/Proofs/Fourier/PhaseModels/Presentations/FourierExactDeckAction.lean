/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomologyCompIso

/-! An action on an exact finite direct image, read on cohomology sheaves
and on sheaves placed in one degree through the same derived functor. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] (P : C ⥤ C) (F : C ⥤ D)
    [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (e : F ≅ P ⋙ F) {G : DerivedCategory C ⥤ DerivedCategory D} (c : G ≅ F.mapDerivedCategory)
local notation "lift₀" => Stacks.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso F (P ⋙ F) e
local notation "comp₀" => Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso P F
local notation "h" W:arg n:arg => DerivedCategory.homologyFunctor W n
local notation "s" W:arg n:arg => DerivedCategory.singleFunctor W n

/-- The induced action on the ambient derived direct image, with the
specified exact direct-image comparison at both ends. -/
def derivedDirectImageDeckAction (A : DerivedCategory C) (u : P.mapDerivedCategory.obj A ⟶ A) : G.obj A ⟶ G.obj A :=
  c.hom.app A ≫ (lift₀).hom.app A ≫ (comp₀).hom.app A ≫ F.mapDerivedCategory.map u ≫ c.inv.app A

/-- An action formed before taking cohomology induces the original
ordinary deck transformation followed by the cohomology of its descent. -/
theorem derivedDirectImageDeckAction_cohomology (A : DerivedCategory C) (u : P.mapDerivedCategory.obj A ⟶ A) (n : ℤ) :
    let cmp := (h D n).mapIso (c.app A) ≪≫ (F.mapDerivedCategoryHomologyFunctorIso n).app A
    (h D n).map (derivedDirectImageDeckAction P F e c A u) ≫ cmp.hom =
      cmp.hom ≫ e.hom.app ((h C n).obj A) ≫ F.map ((P.mapDerivedCategoryHomologyFunctorIso n).inv.app A ≫ (h C n).map u) := by
  let H := h D n
  let B := (P.mapDerivedCategoryHomologyFunctorIso n).app A
  let J := H.mapIso ((comp₀).app A)
  let p := H.map ((lift₀).hom.app A)
  let t := (F.mapDerivedCategoryHomologyFunctorIso n).app A
  let t' := (F.mapDerivedCategoryHomologyFunctorIso n).app (P.mapDerivedCategory.obj A)
  let a := ((P ⋙ F).mapDerivedCategoryHomologyFunctorIso n).hom.app A
  let d := e.hom.app ((h C n).obj A)
  have v : J.inv ≫ a = t'.hom ≫ F.map B.hom := Functor.mapDerivedCategoryHomologyFunctorIso_comp_app P F n A
  have w : p ≫ a = t.hom ≫ d := Functor.mapDerivedCategoryHomologyFunctorIso_isoOfNatIso_app F (P ⋙ F) e n A
  have paste : (p ≫ J.hom) ≫ t'.hom = t.hom ≫ d ≫ F.map B.inv := by
    apply (cancel_mono (F.mapIso B).hom).mp
    change ((p ≫ J.hom) ≫ t'.hom) ≫ F.map B.hom = (t.hom ≫ d ≫ (F.mapIso B).inv) ≫ (F.mapIso B).hom
    rw [Category.assoc,← v,Category.assoc,J.hom_inv_id_assoc,w]
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have nat : H.map (F.mapDerivedCategory.map u) ≫ t.hom = t'.hom ≫ F.map ((h C n).map u) :=
    (F.mapDerivedCategoryHomologyFunctorIso n).hom.naturality u
  let z := H.mapIso (c.app A)
  change H.map (c.hom.app A ≫ (lift₀).hom.app A ≫ (comp₀).hom.app A ≫ F.mapDerivedCategory.map u ≫ c.inv.app A) ≫ _ = _
  simp only [H.map_comp,Iso.trans_hom,F.map_comp]
  change (z.hom ≫ p ≫ J.hom ≫ H.map (F.mapDerivedCategory.map u) ≫ z.inv) ≫ z.hom ≫ t.hom =
    (z.hom ≫ t.hom) ≫ d ≫ F.map B.inv ≫ F.map ((h C n).map u)
  simp only [Category.assoc,z.inv_hom_id_assoc,nat]
  rw [← Category.assoc p,← Category.assoc (p ≫ J.hom),paste]
  simp only [Category.assoc]

/-- On a one-term complex the same derived action is the one-term complex
of the geometric action on the finite direct image. -/
theorem derivedDirectImageDeckAction_single (A : C) (u : P.obj A ⟶ A) (n : ℤ) :
    let single := s C n
    let descent := (P.mapDerivedCategorySingleFunctor n).hom.app A ≫ single.map u
    let cmp := c.app (single.obj A) ≪≫ (F.mapDerivedCategorySingleFunctor n).app A
    derivedDirectImageDeckAction P F e c (single.obj A) descent ≫ cmp.hom =
      cmp.hom ≫ (s D n).map (e.hom.app A ≫ F.map u) := by
  let A' := (s C n).obj A
  let B := (P.mapDerivedCategorySingleFunctor n).app A
  let J := (comp₀).app A'
  let p := (lift₀).hom.app A'
  let t := (F.mapDerivedCategorySingleFunctor n).app A
  let t' := (F.mapDerivedCategorySingleFunctor n).app (P.obj A)
  let a := ((P ⋙ F).mapDerivedCategorySingleFunctor n).hom.app A
  let d := (s D n).map (e.hom.app A)
  have v : J.inv ≫ a = F.mapDerivedCategory.map B.hom ≫ t'.hom := Functor.mapDerivedCategorySingleFunctor_comp_app P F n A
  have w : p ≫ a = t.hom ≫ d := Functor.mapDerivedCategorySingleFunctor_isoOfNatIso_app F (P ⋙ F) e n A
  have nat : F.mapDerivedCategory.map ((s C n).map u) ≫ t.hom = t'.hom ≫ (s D n).map (F.map u) :=
    (F.mapDerivedCategorySingleFunctor n).hom.naturality u
  let z := c.app A'
  change (z.hom ≫ p ≫ J.hom ≫ F.mapDerivedCategory.map (B.hom ≫ (s C n).map u) ≫ z.inv) ≫ z.hom ≫ t.hom =
    (z.hom ≫ t.hom) ≫ (s D n).map (e.hom.app A ≫ F.map u)
  simp only [F.mapDerivedCategory.map_comp,(s D n).map_comp,Category.assoc,z.inv_hom_id_assoc,nat]
  rw [← Category.assoc (F.mapDerivedCategory.map B.hom),← v,Category.assoc J.inv,J.hom_inv_id_assoc,← Category.assoc p,w]
  simp only [Category.assoc,d]

end DimensionGrowth.Fourier
