/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverHomSections
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiTensorDiagramPullback
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions

/-! Free coefficient sheaves on a product of two étale covers identify
with the tensor product of the two permutation sheaves. The identification
preserves the named sheet of each cover. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S : Scheme.{0}} (U V : S.Etale) (Λ : Type) [CommRing Λ]
local notation "Y" => shrinkYoneda.{0}
local notation "freeS" => freeSections Λ S
local notation "J" => S.smallEtaleTopology

def productSheets (W : S.Etaleᵒᵖ) :
    ((Y).obj (U ⨯ V)).obj W ≃ ((Y).obj U).obj W × ((Y).obj V).obj W where
  toFun h := (((Y).map prod.fst).app W h, ((Y).map prod.snd).app W h)
  invFun h := shrinkYonedaObjObjEquiv.symm
    (prod.lift (shrinkYonedaObjObjEquiv h.1) (shrinkYonedaObjObjEquiv h.2))
  left_inv x := by
    apply shrinkYonedaObjObjEquiv.injective
    simp only [Equiv.apply_symm_apply,shrinkYonedaObjObjEquiv_map_app]
    exact prod.hom_ext (prod.lift_fst ..) (prod.lift_snd ..)
  right_inv x := by
    apply Prod.ext <;> apply shrinkYonedaObjObjEquiv.injective <;>
      simp only [shrinkYonedaObjObjEquiv_map_app,Equiv.apply_symm_apply,prod.lift_fst,prod.lift_snd]

private def freeProductAt (W : S.Etaleᵒᵖ) :
    ((freeS).obj (U ⨯ V)).obj W ≅ ((freeS).obj U).obj W ⊗ ((freeS).obj V).obj W :=
  (ModuleCat.free Λ).mapIso (productSheets U V W).toIso ≪≫
    (ModuleCat.FreeMonoidal.μIso Λ _ _).symm

private theorem freeProductAt_basis (W : S.Etaleᵒᵖ) (a : ((Y).obj (U ⨯ V)).obj W) :
    (freeProductAt U V Λ W).hom (ModuleCat.freeMk a) =
      ModuleCat.freeMk (((Y).map prod.fst).app W a) ⊗ₜ[Λ] ModuleCat.freeMk (((Y).map prod.snd).app W a) := by
  change (ModuleCat.FreeMonoidal.μIso Λ _ _).inv
    ((ModuleCat.free Λ).map (productSheets U V W).toIso.hom (ModuleCat.freeMk a)) = _
  rw [ModuleCat.free_map_apply,ModuleCat.FreeMonoidal.μIso_inv_freeMk]
  rfl

private theorem sheetProjection_map {B D : S.Etale} (p : B ⟶ D)
    {W T : S.Etaleᵒᵖ} (g : W ⟶ T) (a : ((Y).obj B).obj W) :
    ((Y).map p).app T (((Y).obj B).map g a) = ((Y).obj D).map g (((Y).map p).app W a) := by
  apply shrinkYonedaObjObjEquiv.injective
  simp only [shrinkYonedaObjObjEquiv_map_app,shrinkYonedaObjObjEquiv_obj_map,Category.assoc]

private theorem freeProductAt_naturality {W T : S.Etaleᵒᵖ} (g : W ⟶ T) :
    ((freeS).obj (U ⨯ V)).map g ≫ (freeProductAt U V Λ T).hom =
      (freeProductAt U V Λ W).hom ≫ (((freeS).obj U).map g ⊗ₘ ((freeS).obj V).map g) := by
  apply ModuleCat.free_hom_ext
  intro a
  change (freeProductAt U V Λ T).hom ((ModuleCat.free Λ).map (((Y).obj (U ⨯ V)).map g) (ModuleCat.freeMk a)) =
    ((ModuleCat.free Λ).map (((Y).obj U).map g) ⊗ₘ (ModuleCat.free Λ).map (((Y).obj V).map g)) ((freeProductAt U V Λ W).hom (ModuleCat.freeMk a))
  rw [ModuleCat.free_map_apply,freeProductAt_basis,freeProductAt_basis,ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.free_map_apply,ModuleCat.free_map_apply,sheetProjection_map prod.fst,sheetProjection_map prod.snd]

@[no_expose] def freeProductPresheaf :
    (freeS).obj (U ⨯ V) ≅ (freeS).obj U ⊗ (freeS).obj V :=
  NatIso.ofComponents (F := (freeS).obj (U ⨯ V)) (G := (freeS).obj U ⊗ (freeS).obj V)
    (freeProductAt U V Λ) (fun g ↦ freeProductAt_naturality U V Λ g)

private theorem sheetMap_fst (a : U ⟶ U) (b : V ⟶ V) (W : S.Etaleᵒᵖ)
    (x : ((Y).obj (U ⨯ V)).obj W) :
    ((Y).map (prod.fst : U ⨯ V ⟶ U)).app W (((Y).map (prod.map a b)).app W x) =
      ((Y).map a).app W (((Y).map (prod.fst : U ⨯ V ⟶ U)).app W x) := by
  apply shrinkYonedaObjObjEquiv.injective
  simp only [shrinkYonedaObjObjEquiv_map_app,Category.assoc,prod.map_fst]

private theorem sheetMap_snd (a : U ⟶ U) (b : V ⟶ V) (W : S.Etaleᵒᵖ)
    (x : ((Y).obj (U ⨯ V)).obj W) :
    ((Y).map (prod.snd : U ⨯ V ⟶ V)).app W (((Y).map (prod.map a b)).app W x) =
      ((Y).map b).app W (((Y).map (prod.snd : U ⨯ V ⟶ V)).app W x) := by
  apply shrinkYonedaObjObjEquiv.injective
  simp only [shrinkYonedaObjObjEquiv_map_app,Category.assoc,prod.map_snd]

private theorem freeProductPresheaf_map (a : U ⟶ U) (b : V ⟶ V) :
    (freeS).map (prod.map a b) ≫ (freeProductPresheaf U V Λ).hom =
      (freeProductPresheaf U V Λ).hom ≫ ((freeS).map a ⊗ₘ (freeS).map b) := by
  apply NatTrans.ext
  funext W
  apply ModuleCat.free_hom_ext
  intro x
  change (freeProductAt U V Λ W).hom ((ModuleCat.free Λ).map (((Y).map (prod.map a b)).app W) (ModuleCat.freeMk x)) =
    ((ModuleCat.free Λ).map (((Y).map a).app W) ⊗ₘ (ModuleCat.free Λ).map (((Y).map b).app W))
      ((freeProductAt U V Λ W).hom (ModuleCat.freeMk x))
  rw [ModuleCat.free_map_apply,freeProductAt_basis,freeProductAt_basis,ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.free_map_apply,ModuleCat.free_map_apply,sheetMap_fst,sheetMap_snd]

attribute [local instance] Sheaf.monoidalCategory

/-- Tensor product of the permutation sheaves of the two finite covers,
identified through the actual product object of the small étale site. -/
def productPermutationSheaf :
    coverPermutationSheaf Λ (U ⨯ V) ≅ coverPermutationSheaf Λ U ⊗ coverPermutationSheaf Λ V :=
  (presheafToSheaf (J) (ModuleCat.{0} Λ)).mapIso (freeProductPresheaf U V Λ) ≪≫
    (Functor.Monoidal.μIso (presheafToSheaf (J) (ModuleCat.{0} Λ)) ((freeS).obj U) ((freeS).obj V)).symm

/-- The tensor comparison respects independent endomorphisms of the
two covers, in particular translations and the quadratic involution. -/
theorem productPermutationSheaf_map (a : U ⟶ U) (b : V ⟶ V) :
    let p := (freeS) ⋙ presheafToSheaf (J) (ModuleCat.{0} Λ)
    p.map (prod.map a b) ≫ (productPermutationSheaf U V Λ).hom =
      (productPermutationSheaf U V Λ).hom ≫ (p.map a ⊗ₘ p.map b) := by
  let sh := presheafToSheaf (J) (ModuleCat.{0} Λ)
  let e := (freeProductPresheaf U V Λ).hom
  let δ := Functor.OplaxMonoidal.δ sh ((freeS).obj U) ((freeS).obj V)
  change sh.map ((freeS).map (prod.map a b)) ≫ sh.map e ≫ δ =
    (sh.map e ≫ δ) ≫ (sh.map ((freeS).map a) ⊗ₘ sh.map ((freeS).map b))
  have sq := sh.congr_map (freeProductPresheaf_map U V Λ a b)
  rw [sh.map_comp,sh.map_comp] at sq
  rw [← Category.assoc,sq,Category.assoc,Category.assoc,Functor.OplaxMonoidal.δ_natural]

end DimensionGrowth.Deligne
