/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilModTwoProductCover
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLinearHomCoefficientStalk
import all DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilModTwoCoverReduction

/-! Naturality of the finite-cover matrix units at geometric stalks. A map
of the second cover acts by postcomposition on each column. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace DimensionGrowth.EtaleCompactSections
open EtaleLinearHom ArtinSchreierTwist
variable {S : Scheme.{0}} (R : Type) [CommRing R]
local notation "J" => S.smallEtaleTopology
local notation "P" => freeSections R S ⋙ presheafToSheaf J (ModuleCat.{0} R)

theorem permutationCoverMap_germ (Φ : GrothendieckTopology.Point.{0} S.smallEtaleTopology) {U V : S.Etale} (f : U ⟶ V) (v : Φ.fiber.obj U) :
    Φ.sheafFiber.map ((P).map f) (coverBasisGerm R Φ U v) = coverBasisGerm R Φ V (Φ.fiber.map f v) := by
  let c := Functor.isoWhiskerLeft (freeSections R S) (Φ.presheafToSheafCompSheafFiberIso _) ≪≫ freeFibre R S Φ
  apply (permutationFibre R Φ V).toLinearEquiv.injective
  have n := ConcreteCategory.congr_hom (c.hom.naturality f) (coverBasisGerm R Φ U v)
  change (permutationFibre R Φ V).hom (Φ.sheafFiber.map ((P).map f) (coverBasisGerm R Φ U v)) =
    (ModuleCat.free R).map (Φ.fiber.map f) ((permutationFibre R Φ U).hom (coverBasisGerm R Φ U v)) at n
  exact n.trans (by rw [permutationFibre_basis, ModuleCat.free_map_apply]; exact (permutationFibre_basis R Φ _).symm)

theorem fibreHomMap_postcomp (Φ : GrothendieckTopology.Point.{0} S.smallEtaleTopology) {F G G' : ModSheaf S R} (f : G ⟶ G')
    (l : fibre Φ (linearHomSheaf F G)) (s : fibre Φ F) :
    fibreHomMap F G' Φ (Φ.sheafFiber.map (linearHomArrow (𝟙 F) f) l) s =
      Φ.sheafFiber.map f (fibreHomMap F G Φ l s) := by
  obtain ⟨U,y,x,t,rfl,rfl⟩ := commonGermRepresentatives Φ F (linearHomSheaf F G) s l
  change fibreHomMap F G' Φ (Φ.presheafFiber.map (linearHomArrow (𝟙 F) f).hom _) _ =
    Φ.presheafFiber.map f.hom _
  rw [Φ.toPresheafFiber_naturality_apply,fibreHomMap_apply_germs,fibreHomMap_apply_germs,
    Φ.toPresheafFiber_naturality_apply]
  congr 1
  change ((sectionsEquiv F G' U) ((linearHomArrow (𝟙 F) f).hom.app (op U) t)).hom.app (op (Over.mk (𝟙 U))) x = _
  rw [linearHomArrow_apply]
  rfl

/-- The product-cover matrix map intertwines the actual map of the second
cover with postcomposition on the sheaf of local linear maps. -/
theorem coverMatrixMap_postcomp {V Z Z' : S.Etale} [IsFinite V.hom] (f : Z ⟶ Z')
    {T : S.Etale} {I : Type} [Finite I]
    (surj : Function.Surjective T.hom) (sheet : I → (T ⟶ V))
    (enum : ∀ (x : S) (y : (Scheme.pointSmallEtale (geometricPoint x)).fiber.obj T),
      Function.Surjective (fun i ↦ (Scheme.pointSmallEtale (geometricPoint x)).fiber.map (sheet i) y)) :
    (P).map (prod.map (𝟙 V) f) ≫ coverMatrixMap R V Z' =
      coverMatrixMap R V Z ≫ linearHomArrow (𝟙 _) ((P).map f) := by
  apply ((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' S).jointlyFaithful (ModuleCat.{0} R)).map_injective
  rintro ⟨_,⟨x⟩⟩
  let Ψ := Scheme.pointSmallEtale (geometricPoint x)
  obtain ⟨t,ht⟩ := surj x
  obtain ⟨y,_⟩ := Scheme.pointSmallEtaleFiberObjToPreimage_surjective (geometricPoint x) (geometricPoint_image x) T ⟨t,ht⟩
  let u := permutationFibre R Ψ (V ⨯ Z)
  change Ψ.sheafFiber.map _ = Ψ.sheafFiber.map _
  rw [Functor.map_comp,Functor.map_comp]
  apply (cancel_epi u.inv).mp
  apply ModuleCat.free_hom_ext
  intro v
  have basis : u.inv (ModuleCat.freeMk v) = coverBasisGerm R Ψ (V ⨯ Z) v := by
    apply u.toLinearEquiv.injective
    exact (u.toLinearEquiv.apply_symm_apply _).trans (permutationFibre_basis R Ψ _).symm
  apply coverColumn_injective R V Z' (geometricPoint x) (coverHomFibre_injective ((P).obj Z') Ψ y sheet enum)
  funext i
  change (permutationFibre R Ψ Z').hom (fibreHomMap _ _ Ψ (Ψ.sheafFiber.map (coverMatrixMap R V Z')
    (Ψ.sheafFiber.map ((P).map (prod.map (𝟙 V) f)) (u.inv (ModuleCat.freeMk v)))) _) =
    (permutationFibre R Ψ Z').hom (fibreHomMap _ _ Ψ (Ψ.sheafFiber.map (linearHomArrow _ _)
      (Ψ.sheafFiber.map (coverMatrixMap R V Z) (u.inv (ModuleCat.freeMk v)))) _)
  rw [basis,permutationCoverMap_germ,coverMatrixMap_entry,fibreHomMap_postcomp,coverMatrixMap_entry]
  congr 1
  have fst : Ψ.fiber.map prod.fst (Ψ.fiber.map (prod.map (𝟙 V) f) v) = Ψ.fiber.map prod.fst v := by
    rw [←Functor.map_comp_apply,prod.map_fst,Category.comp_id]
  have snd : Ψ.fiber.map prod.snd (Ψ.fiber.map (prod.map (𝟙 V) f) v) = Ψ.fiber.map f (Ψ.fiber.map prod.snd v) := by
    rw [←Functor.map_comp_apply,prod.map_snd,Functor.map_comp_apply]
  rw [fst,snd]
  split_ifs
  · exact (permutationCoverMap_germ R Ψ f _).symm
  · exact (map_zero _).symm
end DimensionGrowth.EtaleCompactSections
