/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactCoverTopTrace
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.ModTwoTorsionPermutation
public import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-! The three-sheet incidence correspondence before and after
sheafification. The map is made from a single section on the covering
object, so its compatibility with restriction is built into the construction. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Classical
namespace DimensionGrowth.EtaleCompactSections
open ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{0}} {R : Type} [CommRing R] (V : S.Etale)
  (Q : S.Etaleᵒᵖ ⥤ ModuleCat.{0} R) (z : Q.obj (op V))
local notation "P" => (freeSections R S).obj V

def freeCoverSectionMap : P ⟶ Q where
  app U := ModuleCat.freeDesc (↾(fun a ↦ Q.map (shrinkYonedaObjObjEquiv.{0} a).op z))
  naturality {U W} f := by
    apply ModuleCat.free_hom_ext
    intro a
    change ModuleCat.freeDesc _ ((ModuleCat.free R).map ((shrinkYoneda.{0}.obj V).map f) (ModuleCat.freeMk a)) =
      Q.map f (ModuleCat.freeDesc _ (ModuleCat.freeMk a))
    rw [ModuleCat.free_map_apply,ModuleCat.freeDesc_apply,ModuleCat.freeDesc_apply]
    change Q.map (shrinkYonedaObjObjEquiv.{0} ((shrinkYoneda.{0}.obj V).map f a)).op z = Q.map f (Q.map (shrinkYonedaObjObjEquiv.{0} a).op z)
    rw [shrinkYoneda_obj_map,Equiv.apply_symm_apply,op_comp,Functor.map_comp_apply]
    rfl

theorem freeCoverSectionMap_germ (Φ : S.smallEtaleTopology.Point.{0}) (x : Φ.fiber.obj V) :
    Φ.presheafFiber.map (freeCoverSectionMap V Q z) (basisGerm R Φ V x) = Φ.toPresheafFiber V x Q z := by
  let idV := shrinkYonedaObjObjEquiv.{0}.symm (𝟙 V)
  have e := ConcreteCategory.congr_hom (Φ.toPresheafFiber_naturality (freeCoverSectionMap V Q z) V x)
    (ModuleCat.freeMk idV)
  change Φ.presheafFiber.map (freeCoverSectionMap V Q z) (basisGerm R Φ V x) =
    Φ.toPresheafFiber V x Q (ModuleCat.freeDesc _ (ModuleCat.freeMk idV)) at e
  refine e.trans (congrArg (Φ.toPresheafFiber V x Q) ?_)
  rw [ModuleCat.freeDesc_apply]
  change Q.map (shrinkYonedaObjObjEquiv idV).op z = z
  rw [show shrinkYonedaObjObjEquiv.{0} idV = 𝟙 V from shrinkYonedaObjObjEquiv.{0}.apply_symm_apply _]
  exact ConcreteCategory.congr_hom (Q.map_id (op V)) z

/-- A binary biproduct-valued arrow is invertible when its two genuine
fibre components give a bijection onto the product of fibre modules. -/
theorem mapLift_isIso_of_pair {C : Type*} [Category* C] [Preadditive C] (F : C ⥤ ModuleCat.{0} R)
    [F.PreservesZeroMorphisms] {A B D : C} [HasBinaryBiproduct A B] [PreservesBinaryBiproduct A B F]
    (u : D ⟶ A) (v : D ⟶ B) (pair : Function.Bijective (fun x : F.obj D ↦ (F.map u x,F.map v x))) :
    IsIso (F.map (biprod.lift u v)) := by
  let i := F.mapBiprod A B
  let p := ModuleCat.biprodIsoProd (F.obj A) (F.obj B)
  let f := F.map (biprod.lift u v)
  let t := f ≫ i.hom ≫ p.hom
  have first : p.hom ≫ ModuleCat.ofHom (LinearMap.fst R (F.obj A) (F.obj B)) = biprod.fst := by
    rw [← ModuleCat.biprodIsoProd_inv_comp_fst]
    exact Iso.hom_inv_id_assoc p _
  have second : p.hom ≫ ModuleCat.ofHom (LinearMap.snd R (F.obj A) (F.obj B)) = biprod.snd := by
    rw [← ModuleCat.biprodIsoProd_inv_comp_snd]
    exact Iso.hom_inv_id_assoc p _
  have lift : f ≫ i.hom = biprod.lift (F.map u) (F.map v) := biprod.map_lift_mapBiprod F A B u v
  have h₁ : t ≫ ModuleCat.ofHom (LinearMap.fst R (F.obj A) (F.obj B)) = F.map u := by
    change (f ≫ i.hom ≫ p.hom) ≫ _ = _
    rw [Category.assoc,Category.assoc,first,← Category.assoc,lift,biprod.lift_fst]
  have h₂ : t ≫ ModuleCat.ofHom (LinearMap.snd R (F.obj A) (F.obj B)) = F.map v := by
    change (f ≫ i.hom ≫ p.hom) ≫ _ = _
    rw [Category.assoc,Category.assoc,second,← Category.assoc,lift,biprod.lift_snd]
  have eq (x : F.obj D) : t x = (F.map u x,F.map v x) :=
    Prod.ext (ConcreteCategory.congr_hom h₁ x) (ConcreteCategory.congr_hom h₂ x)
  have : IsIso t := (ConcreteCategory.isIso_iff_bijective t).mpr ((funext eq).symm ▸ pair)
  exact IsIso.of_isIso_comp_right f (i.hom ≫ p.hom)

section Binary
local notation "F₂" => ZMod 2
variable (Q₂ : S.Etaleᵒᵖ ⥤ ModuleCat.{0} (ZMod 2)) (z₂ : Q₂.obj (op V))
local notation "L" => (Functor.const S.Etaleᵒᵖ).obj (ModuleCat.of F₂ F₂)

def binaryCoverIncidence : (freeSections F₂ S).obj V ⟶ L ⊞ Q₂ :=
  biprod.lift (freeCoverSectionMap V L (1:F₂)) (freeCoverSectionMap V Q₂ z₂)

theorem binaryCoverIncidence_fibre (Φ : S.smallEtaleTopology.Point.{0}) [Fintype (Φ.fiber.obj V)]
    (three : Fintype.card (Φ.fiber.obj V) = 3) (b : Module.Basis (Fin 2) F₂ ↑((Φ.presheafFiber (A := ModuleCat F₂)).obj Q₂))
    (nonzero : ∀ x : ↑((Φ.presheafFiber (A := ModuleCat F₂)).obj Q₂), x ≠ 0 → ∃ y, Φ.toPresheafFiber V y Q₂ z₂ = x) :
    IsIso (Φ.presheafFiber.map (binaryCoverIncidence V Q₂ z₂)) := by
  let δ := freeCoverSectionMap V L (1:F₂)
  let β := freeCoverSectionMap V Q₂ z₂
  let e := (freeFibre F₂ S Φ).app V
  let c := Φ.presheafFiberConstIso (ModuleCat.of F₂ F₂)
  let val := fun y ↦ Φ.toPresheafFiber V y Q₂ z₂
  let pair := (Φ.presheafFiber.map δ).hom.prod (Φ.presheafFiber.map β).hom
  let coord := c.toLinearEquiv.prodCongr (LinearEquiv.refl F₂ ↑(Φ.presheafFiber.obj Q₂))
  have generators (y : Φ.fiber.obj V) : e.inv (ModuleCat.freeMk y) = basisGerm F₂ Φ V y := by
    rw [← freeFibre_basisGerm F₂ Φ V y]
    exact e.toLinearEquiv.symm_apply_apply _
  have eq : coord.toLinearMap.comp (pair.comp e.inv.hom) = ModTwoTorsionPermutation.incidence val := by
    apply Finsupp.lhom_ext'
    intro y
    apply LinearMap.ext_ring
    change (c.hom (Φ.presheafFiber.map δ (e.inv (ModuleCat.freeMk y))),Φ.presheafFiber.map β (e.inv (ModuleCat.freeMk y))) =
      ModTwoTorsionPermutation.incidence val (Finsupp.single y 1)
    rw [generators,freeCoverSectionMap_germ,freeCoverSectionMap_germ,ModTwoTorsionPermutation.incidence_basis]
    exact Prod.ext (ConcreteCategory.congr_hom (Φ.toPresheafFiber_presheafFiberConstIso_hom (ModuleCat.of F₂ F₂) V y) (1:F₂)) rfl
  have all := ModTwoTorsionPermutation.incidence_bijective val three b nonzero
  rw [← eq] at all
  have hpair : Function.Bijective pair := (Function.Bijective.of_comp_iff _ e.symm.toLinearEquiv.bijective).mp
    ((Function.Bijective.of_comp_iff' coord.toEquiv.bijective _).mp all)
  let : PreservesBinaryBiproduct L Q₂ Φ.presheafFiber := preservesBinaryBiproduct_of_preservesBinaryProduct _
  exact mapLift_isIso_of_pair Φ.presheafFiber δ β hpair

/-- The actual torsion sheaf is a direct summand on the entire site once
the cover enumerates its three nonzero points on every geometric fibre. -/
def binaryCoverIncidence_retract
    (points : ∀ x : S, IsIso ((Scheme.pointSmallEtale (geometricPoint x)).presheafFiber.map (binaryCoverIncidence V Q₂ z₂))) :
    Retract ((presheafToSheaf _ _).obj Q₂) (coverPermutationSheaf F₂ V) := by
  have w : S.smallEtaleTopology.W (binaryCoverIncidence V Q₂ z₂) := by
    apply ((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' S).W_iff _).mpr
    rintro ⟨_,⟨x⟩⟩
    exact points x
  letI := (GrothendieckTopology.W_iff _ _).mp w
  let s : Retract Q₂ (L ⊞ Q₂) := ⟨biprod.inr,biprod.snd,biprod.inr_snd⟩
  let e := asIso ((presheafToSheaf S.smallEtaleTopology (ModuleCat.{0} F₂)).map (binaryCoverIncidence V Q₂ z₂))
  exact (s.map (presheafToSheaf _ _)).trans ⟨e.inv,e.hom,e.inv_hom_id⟩

end Binary
end DimensionGrowth.EtaleCompactSections
