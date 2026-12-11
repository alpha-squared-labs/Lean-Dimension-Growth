/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverMatrixNaturality
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtalePermutationDirectImage
import all DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilModTwoCoverReduction

/-! A positive permutation of the sheets acts on the corresponding
coordinate functions by precomposition with its inverse. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Classical
namespace DimensionGrowth.EtaleCompactSections
open EtaleLinearHom ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S : Scheme.{0}} (R : Type) [CommRing R]
local notation "J" => S.smallEtaleTopology
local notation "P" => freeSections R S ⋙ presheafToSheaf J (ModuleCat.{0} R)

theorem fibreHomMap_precomp (Φ : GrothendieckTopology.Point.{0} S.smallEtaleTopology)
    {F F' G : ModSheaf S R} (f : F' ⟶ F) (l : fibre Φ (linearHomSheaf F G)) (s : fibre Φ F') :
    fibreHomMap F' G Φ (Φ.sheafFiber.map (linearHomArrow f (𝟙 G)) l) s =
      fibreHomMap F G Φ l (Φ.sheafFiber.map f s) := by
  obtain ⟨U,y,x,t,rfl,rfl⟩ := commonGermRepresentatives Φ F' (linearHomSheaf F G) s l
  change fibreHomMap F' G Φ (Φ.presheafFiber.map (linearHomArrow f (𝟙 G)).hom _) _ =
    fibreHomMap F G Φ _ (Φ.presheafFiber.map f.hom _)
  rw [Φ.toPresheafFiber_naturality_apply,Φ.toPresheafFiber_naturality_apply,
    fibreHomMap_apply_germs,fibreHomMap_apply_germs]
  congr 1
  change ((sectionsEquiv F' G U) ((linearHomArrow f (𝟙 G)).hom.app (op U) t)).hom.app (op (Over.mk (𝟙 U))) x = _
  rw [linearHomArrow_apply]
  rfl

/-- Pushing a represented generator through a map of covers composes the
corresponding section on the right. -/
theorem coverBasisSection_map {U V W : S.Etale} (d : V ⟶ W) (h : U ⟶ V) :
    ((P).map d).hom.app (op U) (coverBasisSection R h) = coverBasisSection R (h ≫ d) := by
  have nat := NatTrans.congr_app (toSheafify_naturality J ((freeSections R S).map d)) (op U)
  have entry := ConcreteCategory.congr_hom nat (ModuleCat.freeMk (shrinkYonedaObjObjEquiv.{0}.symm h))
  refine entry.symm.trans ?_
  change (toSheafify J ((freeSections R S).obj W)).app (op U)
    ((ModuleCat.free R).map ((shrinkYoneda.{0}.map d).app (op U)) (ModuleCat.freeMk _)) = _
  rw [ModuleCat.free_map_apply,shrinkYoneda_map_app_shrinkYonedaObjObjEquiv_symm]
  rfl

/-- The source action on the internal Hom is geometric pullback of sections
along the actual map of products, on every test object of the small site. -/
theorem coverHomSection_precomp (U : S.Etale) {V W : S.Etale} (d : V ⟶ W) (G : ModSheaf S R)
    (x : smallSection ((P).obj W) G U) :
    coverHomSectionEquiv U V G ((linearHomArrow ((P).map d) (𝟙 G)).hom.app (op U) x) =
      G.obj.map (prod.map (𝟙 U) d).op (coverHomSectionEquiv U W G x) := by
  let m := sectionsEquiv ((P).obj W) G U x
  let h := prod.map (𝟙 U) d
  let f : Over.mk (prod.fst (X := U) (Y := V)) ⟶ Over.mk (prod.fst (X := U) (Y := W)) :=
    Over.homMk h (by simp [h])
  let TV := op (Over.mk (prod.fst : U ⨯ V ⟶ U))
  let TW := op (Over.mk (prod.fst : U ⨯ W ⟶ U))
  change ((sectionsEquiv ((P).obj V) G U) ((linearHomArrow ((P).map d) (𝟙 G)).hom.app (op U) x)).hom.app TV
    (coverBasisSection R prod.snd) = G.obj.map h.op (m.hom.app TW (coverBasisSection R prod.snd))
  rw [linearHomArrow_apply]
  change m.hom.app TV (((P).map d).hom.app (op (U ⨯ V)) (coverBasisSection R prod.snd)) = _
  rw [coverBasisSection_map]
  have eq := m.hom.naturality_apply f.op (coverBasisSection R (prod.snd : U ⨯ W ⟶ W))
  change m.hom.app TV (((P).obj W).obj.map h.op (coverBasisSection R prod.snd)) = _ at eq
  erw [coverBasisSection_restrict R (prod.snd : U ⨯ W ⟶ W) h] at eq
  simpa only [h,prod.map_snd] using! eq

/-- For the represented finite cover, moving the first sheet of a matrix
unit by an isomorphism is pullback of the corresponding function on that
sheet variable by the inverse isomorphism. -/
theorem coverMatrixMap_precompIso {V Z : S.Etale} [IsFinite V.hom] (d : V ≅ V)
    {T : S.Etale} {I : Type} [Finite I] (surj : Function.Surjective T.hom) (sheet : I → (T ⟶ V))
    (enum : enumeratesCoverSheets V sheet) :
    (P).map (prod.map d.hom (𝟙 Z)) ≫ coverMatrixMap R V Z =
      coverMatrixMap R V Z ≫ linearHomArrow ((P).map d.inv) (𝟙 _) := by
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
  apply coverColumn_injective R V Z (geometricPoint x)
    (coverHomFibre_injective ((P).obj Z) Ψ y sheet (fun w z ↦ (enum w z).surjective))
  funext i
  change (permutationFibre R Ψ Z).hom (fibreHomMap _ _ Ψ (Ψ.sheafFiber.map (coverMatrixMap R V Z)
    (Ψ.sheafFiber.map ((P).map (prod.map d.hom (𝟙 Z))) (u.inv (ModuleCat.freeMk v)))) _) =
    (permutationFibre R Ψ Z).hom (fibreHomMap _ _ Ψ (Ψ.sheafFiber.map (linearHomArrow _ _)
      (Ψ.sheafFiber.map (coverMatrixMap R V Z) (u.inv (ModuleCat.freeMk v)))) _)
  rw [basis,permutationCoverMap_germ,fibreHomMap_precomp]
  erw [permutationCoverMap_germ R Ψ d.inv i,coverMatrixMap_entry,coverMatrixMap_entry]
  congr 1
  have fst : Ψ.fiber.map prod.fst (Ψ.fiber.map (prod.map d.hom (𝟙 Z)) v) =
      Ψ.fiber.map d.hom (Ψ.fiber.map prod.fst v) := by
    rw [← Functor.map_comp_apply,prod.map_fst,Functor.map_comp_apply]
  have snd : Ψ.fiber.map prod.snd (Ψ.fiber.map (prod.map d.hom (𝟙 Z)) v) = Ψ.fiber.map prod.snd v := by
    rw [← Functor.map_comp_apply,prod.map_snd,Category.comp_id]
  rw [fst,snd]
  let coord := (Ψ.fiber.mapIso d).toEquiv
  simp only [show ∀ j, Ψ.fiber.map d.hom j = coord j from fun _ ↦ rfl,
    show Ψ.fiber.map d.inv i = coord.symm i from rfl, coord.symm_apply_eq]
  rfl

/-- On an arbitrary test object the deck action is pullback of the actual
section on its product with the first cover. This also applies to the
constant coefficient represented by the terminal second cover. -/
theorem coverMatrixSection_deck {V Z : S.Etale} [IsFinite V.hom] (d : V ≅ V)
    {T : S.Etale} {I : Type} [Finite I] (surj : Function.Surjective T.hom) (sheet : I → (T ⟶ V))
    (enum : enumeratesCoverSheets V sheet) (U : S.Etale) (x : ((P).obj (V ⨯ Z)).obj.obj (op U)) :
    coverHomSectionEquiv U V ((P).obj Z) ((coverMatrixMap R V Z).hom.app (op U)
      (((P).map (prod.map d.hom (𝟙 Z))).hom.app (op U) x)) =
    ((P).obj Z).obj.map (prod.map (𝟙 U) d.inv).op (coverHomSectionEquiv U V ((P).obj Z)
      ((coverMatrixMap R V Z).hom.app (op U) x)) := by
  have square := coverMatrixMap_precompIso R (Z := Z) d surj sheet enum
  have atU := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun g ↦ g.hom) square) (op U)) x
  exact (congrArg (coverHomSectionEquiv U V ((P).obj Z)) atU).trans
    (coverHomSection_precomp R U d.inv ((P).obj Z) _)

/-- In the actual slice direct image, the positive permutation of the
represented cover pulls the constant section back along the inverse deck
map of the product with the test object. -/
theorem permutationDirectImageIso_deck {V : S.Etale} [IsFinite V.hom] (d : V ≅ V)
    {T : S.Etale} {I : Type} [Finite I] (surj : Function.Surjective T.hom) (sheet : I → (T ⟶ V))
    (enum : enumeratesCoverSheets V sheet) (U : S.Etale) (x : ((P).obj V).obj.obj (op U)) :
    let cmp := (permutationDirectImageIso R V surj sheet enum).hom.hom.app (op U)
    let L := (constantSheaf J (ModuleCat.{0} R)).obj (ModuleCat.of R R)
    cmp (((P).map d.hom).hom.app (op U) x) =
      L.obj.map (prod.map d.inv (𝟙 U)).op (cmp x) := by
  let B := baseObject S
  let G := (P).obj B
  let lift := prod.lift (𝟙 V) (toBase V)
  let C := terminalCoverPermutationIso (S := S) R
  let src := ((P).map lift).hom.app (op U)
  let entry (y : ((P).obj (V ⨯ B)).obj.obj (op U)) := coverHomSectionEquiv U V G
    ((coverMatrixMap R V B).hom.app (op U) y)
  let swap := (prod.braiding V U).hom
  let read (y : G.obj.obj (op (U ⨯ V))) := C.hom.hom.app (op (V ⨯ U)) (G.obj.map swap.op y)
  change read (entry (src (((P).map d.hom).hom.app (op U) x))) =
    ((constantSheaf J (ModuleCat.{0} R)).obj (ModuleCat.of R R)).obj.map (prod.map d.inv (𝟙 U)).op (read (entry (src x)))
  have lifted : d.hom ≫ lift = lift ≫ prod.map d.hom (𝟙 B) := by
    apply prod.hom_ext
    · simp [B,lift]
    · exact (eq_toBase _).trans (eq_toBase _).symm
  have sq := (P).congr_map lifted
  simp only [Functor.map_comp] at sq
  have eq := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun g ↦ g.hom) sq) (op U)) x
  change src (((P).map d.hom).hom.app (op U) x) = ((P).map (prod.map d.hom (𝟙 B))).hom.app (op U) (src x) at eq
  rw [eq]
  have pull := coverMatrixSection_deck R (Z := B) d surj sheet enum U (src x)
  change entry _ = _ at pull
  rw [pull]
  let y := entry (src x)
  change C.hom.hom.app (op (V ⨯ U)) (G.obj.map swap.op (G.obj.map (prod.map (𝟙 U) d.inv).op y)) = _
  rw [← Functor.map_comp_apply, ← op_comp]
  have flip : swap ≫ prod.map (𝟙 U) d.inv = prod.map d.inv (𝟙 U) ≫ swap := by
    apply prod.hom_ext <;> simp [swap]
  rw [flip,op_comp,Functor.map_comp_apply]
  exact C.hom.hom.naturality_apply _ _

end DimensionGrowth.EtaleCompactSections
