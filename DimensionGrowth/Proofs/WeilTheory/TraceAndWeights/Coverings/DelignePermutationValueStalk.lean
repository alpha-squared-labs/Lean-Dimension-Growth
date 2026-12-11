/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneSheetFunctionComparison

/-! Stalks of a module-valued permutation presheaf are finite formal
sums of geometric lifts, with their original coefficient values. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.Deligne
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {S : Scheme.{0}} (p : S.smallEtaleTopology.Point.{0}) (V : S.Etale)
variable {R : Type} [CommRing R] (M : ModuleCat.{0} R)
local notation "source" => (permutationValuePresheaf V).obj M
local notation "Y" => shrinkYoneda.{0}.obj V
local notation "D" => ModuleCat.of R (p.fiber.obj V →₀ M)
local notation "unitId" => shrinkYonedaObjObjEquiv.{0}.symm (𝟙 V)

def sheetGermAt (v : p.fiber.obj V) : M →ₗ[R] ↑((p.presheafFiber (A := ModuleCat.{0} R)).obj (source)) :=
  (p.toPresheafFiber V v (source)).hom.comp (Finsupp.lsingle unitId)

theorem singleSheetGerm (U : S.Etale) (x : p.fiber.obj U) (j : (Y).obj (op U)) (m : M) :
    p.toPresheafFiber U x (source) (Finsupp.single j m) = sheetGermAt p V M (p.fiber.map (shrinkYonedaObjObjEquiv j) x) m := by
  let h := shrinkYonedaObjObjEquiv j
  have w := ConcreteCategory.congr_hom (p.toPresheafFiber_w h x (source)) (Finsupp.single unitId m)
  change p.toPresheafFiber U x (source) (Finsupp.lmapDomain M R ((Y).map h.op) (Finsupp.single unitId m)) = _ at w
  rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,shrinkYoneda_obj_map_shrinkYonedaObjObjEquiv_symm,
    Category.comp_id,show shrinkYonedaObjObjEquiv.{0}.symm h.op.unop = j from shrinkYonedaObjObjEquiv.{0}.symm_apply_apply j] at w
  exact w

def sheetFibreCoordinates : p.presheafFiber.obj (source) ⟶ D :=
  p.presheafFiberDesc (P := source) (fun U x ↦ ModuleCat.ofHom
    (Finsupp.lmapDomain M R (fun j : (Y).obj (op U) ↦ p.fiber.map (shrinkYonedaObjObjEquiv j) x))) (by
    intro U W h x
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro j m
    change Finsupp.lmapDomain M R _ (Finsupp.lmapDomain M R ((Y).map h.op) (Finsupp.single j m)) =
      Finsupp.lmapDomain M R _ (Finsupp.single j m)
    simp only [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    exact congrArg (fun y ↦ Finsupp.single y m) ((congrArg (fun t ↦ p.fiber.map t x)
      (shrinkYonedaObjObjEquiv_obj_map.{0} h.op j)).trans (p.fiber.map_comp_apply h _ x)))

theorem sheetFibreCoordinates_single (U : S.Etale) (x : p.fiber.obj U) (j : (Y).obj (op U)) (m : M) :
    sheetFibreCoordinates p V M (p.toPresheafFiber U x (source) (Finsupp.single j m)) =
      Finsupp.single (p.fiber.map (shrinkYonedaObjObjEquiv j) x) m := by
  change (p.toPresheafFiber U x (source) ≫ sheetFibreCoordinates p V M) (Finsupp.single j m) = _
  unfold sheetFibreCoordinates
  rw [p.toPresheafFiber_presheafFiberDesc _ _ U x]
  exact Finsupp.mapDomain_single

def permutationValueStalkIso : p.presheafFiber.obj (source) ≅ D where
  hom := sheetFibreCoordinates p V M
  inv := ModuleCat.ofHom (Finsupp.lsum R (sheetGermAt p V M))
  hom_inv_id := by
    apply p.presheafFiber_hom_ext
    intro U x
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro j m
    change (Finsupp.lsum R (sheetGermAt p V M)) (sheetFibreCoordinates p V M (p.toPresheafFiber U x (source) (Finsupp.single j m))) =
      p.toPresheafFiber U x (source) (Finsupp.single j m)
    rw [sheetFibreCoordinates_single,Finsupp.lsum_single,singleSheetGerm]
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro v m
    change sheetFibreCoordinates p V M ((Finsupp.lsum R (sheetGermAt p V M)) (Finsupp.single v m)) = Finsupp.single v m
    rw [Finsupp.lsum_single]
    change sheetFibreCoordinates p V M (p.toPresheafFiber V v (source) (Finsupp.single unitId m)) = _
    rw [sheetFibreCoordinates_single,Equiv.apply_symm_apply,Functor.map_id_apply]

end DimensionGrowth.Deligne
