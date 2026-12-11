/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleSplitSections

/-! A labelling of an étale object's geometric fibres by scheme sections
trivializes its represented sheaf on the whole covering object. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical TensorProduct
namespace DimensionGrowth.AffineEtaleStalk

attribute [local instance] ArtinSchreierTwist.sliceDense ArtinSchreierTwist.sliceSheafify

variable {S : Scheme.{0}} {U Y : S.Etale} {I : Type} (s : I → (U ⟶ Y))
local notation "J" => S.smallEtaleTopology
local notation "P" => (Functor.obj shrinkYoneda Y : S.Etaleᵒᵖ ⥤ Type)
local notation "F" => Functor.obj (representedSheaf S) Y

/-- Restrict each of the given sections over all objects of the slice. -/
def labelledSections : (Functor.const (Over U)ᵒᵖ).obj I ⟶ ((F).over U).obj where
  app V := ↾(fun i ↦ (toSheafify J P).app (op V.unop.left)
    (shrinkYonedaObjObjEquiv.symm (V.unop.hom ≫ s i)))
  naturality {V W} j := by
    ext i
    change (toSheafify J P).app _ (shrinkYonedaObjObjEquiv.symm (W.unop.hom ≫ s i)) =
      (sheafify J P).map j.unop.left.op ((toSheafify J P).app _ (shrinkYonedaObjObjEquiv.symm (V.unop.hom ≫ s i)))
    rw [← (toSheafify J P).naturality_apply]
    apply congrArg ((toSheafify J P).app _)
    exact (congrArg shrinkYonedaObjObjEquiv.symm (by rw [← Category.assoc, Over.w] : W.unop.hom ≫ s i = j.unop.left ≫ (V.unop.hom ≫ s i))).trans
      (shrinkYoneda_obj_map_shrinkYonedaObjObjEquiv_symm.{0} j.unop.left.op (V.unop.hom ≫ s i)).symm

variable (Φ : GrothendieckTopology.Point.{0} S.smallEtaleTopology) (x : Φ.fiber.obj U)

/-- On the stalk, the section map is exactly the enumeration of the
fibres by evaluation at the chosen point of the covering object. -/
theorem labelledSections_stalk (b : Function.Bijective (fun i ↦ Φ.fiber.map (s i) x)) :
    IsIso ((Φ.over x).presheafFiber.map (labelledSections s)) := by
  let Ψ := Φ.over x
  let c := Ψ.presheafFiberConstIso I
  let o : Ψ.presheafFiber.obj ((F).over U).obj ≅ Φ.presheafFiber.obj (F).obj := Φ.presheafFiberOverIso x (F).obj
  let η := toSheafify J P
  let v : Φ.fiber.obj Y ≅ Φ.presheafFiber.obj (F).obj :=
    (Φ.shrinkYonedaCompPresheafFiberIso.app Y).symm ≪≫ ((Φ.presheafToSheafCompSheafFiberIso Type).app P).symm
  let h : I ≅ Φ.fiber.obj Y := (Equiv.ofBijective (fun i ↦ Φ.fiber.map (s i) x) b).toIso
  let T := Over.mk (𝟙 U)
  let y : Ψ.fiber.obj T := ⟨x, (FunctorToTypes.mem_fromOverSubfunctor_iff _ _ _).mpr (by simp [T])⟩
  have eq : c.inv ≫ Ψ.presheafFiber.map (labelledSections s) ≫ o.hom = h.hom ≫ v.hom := by
    have germ : Ψ.toPresheafFiber T y ((F).over U).obj ≫ o.hom = Φ.toPresheafFiber U x (F).obj :=
      Φ.toPresheafFiber_presheafFiberOverIso_hom x (F).obj T y
    rw [show c.inv = _ from Ψ.presheafFiberConstIso_inv I T y, Ψ.toPresheafFiber_naturality_assoc, germ]
    ext i
    change Φ.toPresheafFiber U x (sheafify J P) (η.app (op U) (shrinkYonedaObjObjEquiv.symm (𝟙 U ≫ s i))) =
      Φ.presheafFiber.map η (Φ.shrinkYonedaCompPresheafFiberIso.inv.app Y (Φ.fiber.map (s i) x))
    rw [Category.id_comp]
    refine (Φ.toPresheafFiber_naturality_apply η U x _).symm.trans (congrArg (Φ.presheafFiber.map η) ?_)
    exact (Φ.presheafFiber_map_shrinkYoneda_map_shrinkYonedaCompPresheafFiberIso_inv_app (s i) x).symm.trans
      (Φ.shrinkYonedaCompPresheafFiberIso.inv.naturality_apply (s i) x).symm
  have e : Ψ.presheafFiber.map (labelledSections s) = c.hom ≫ h.hom ≫ v.hom ≫ o.inv := by
    apply (cancel_epi c.inv).mp
    apply (cancel_mono o.hom).mp
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using eq
  change IsIso (Ψ.presheafFiber.map (labelledSections s))
  rw [e]
  infer_instance

/-- Inverting the section map on every lifted geometric point gives an
isomorphism on the slice itself. -/
def labelledTrivialization
    (b : ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ S)
      (x : (Scheme.pointSmallEtale p).fiber.obj U),
      Function.Bijective (fun i ↦ (Scheme.pointSmallEtale p).fiber.map (s i) x)) :
    (constantSheaf ((J).over U) Type).obj I ≅ (F).over U := by
  have w : ((J).over U).W (labelledSections s) := by
    apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' S).over U).W_iff _).mpr
    rintro ⟨_,⟨⟨⟨_,⟨_⟩⟩,x⟩⟩⟩
    exact labelledSections_stalk s _ x (b _ x)
  letI := (GrothendieckTopology.W_iff _ _).mp w
  exact asIso ((presheafToSheaf _ _).map (labelledSections s)) ≪≫
    asIso ((sheafificationAdjunction _ _).counit.app ((F).over U))

variable {R B D : Type} [CommRing R] [CommRing B] [Algebra R B] [CommRing D] [Algebra R D]
  [Fintype I] (e : D ⊗[R] B ≃ₐ[D] (I → D)) (etB : Algebra.Etale R B) (etD : Algebra.Etale R D)

open scoped TensorProduct in
/-- The actual sheaf of a finite chart split by the given algebra
isomorphism is constant on the chosen covering scheme. -/
def splitSheafIso :
    (constantSheaf ((Spec (.of R)).smallEtaleTopology.over (siteObject R D etD)) Type).obj I ≅
      (sheaf R B etB).over (siteObject R D etD) :=
  labelledTrivialization (fun i ↦ siteMap etB etD (sheetSection e i))
    (fun p x ↦ sheetSection_geometricPoints e etB etD p x)

end DimensionGrowth.AffineEtaleStalk
