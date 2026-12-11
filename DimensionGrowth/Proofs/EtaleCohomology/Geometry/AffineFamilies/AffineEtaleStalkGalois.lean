/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleStalk
public import Mathlib.CategoryTheory.Sites.Point.Category

/-! Galois acts on an affine étale stalk by composition on its ordinary
ring-valued points. The action comes from the associated map of geometric
points of the small étale site. -/

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite

namespace DimensionGrowth.AffineEtaleStalk

variable {S : Scheme.{0}} {Φ Ψ : S.smallEtaleTopology.Point} (u : Φ ⟶ Ψ)

theorem pointMap_germ {D : Type*} [Category* D] [HasColimitsOfSize.{0,0} D]
    (P : S.Etaleᵒᵖ ⥤ D) (X : S.Etale) (x : Ψ.fiber.obj X) :
    Ψ.toPresheafFiber X x P ≫ u.presheafFiber.app P = Φ.toPresheafFiber X (u.hom.app X x) P := by
  simp [GrothendieckTopology.Point.Hom.presheafFiber]

/-- Sheafification commutes with change of the site point. -/
theorem sheafifyFibre_pointMap {D : Type*} [Category* D] [HasColimitsOfSize.{0,0} D]
    [HasProducts.{0} D] [HasWeakSheafify S.smallEtaleTopology D] (P : S.Etaleᵒᵖ ⥤ D) :
    u.sheafFiber.app ((presheafToSheaf _ _).obj P) ≫ (Φ.presheafToSheafCompSheafFiberIso _).hom.app P =
      (Ψ.presheafToSheafCompSheafFiberIso _).hom.app P ≫ u.presheafFiber.app P := by
  apply (cancel_epi ((Ψ.presheafToSheafCompSheafFiberIso _).inv.app P)).mp
  apply (cancel_mono ((Φ.presheafToSheafCompSheafFiberIso _).inv.app P)).mp
  simp only [Category.assoc, Iso.hom_inv_id_app, Iso.inv_hom_id_app_assoc]
  change Ψ.presheafFiber.map (toSheafify S.smallEtaleTopology P) ≫ u.presheafFiber.app (sheafify S.smallEtaleTopology P) ≫
      𝟙 (Φ.presheafFiber.obj (sheafify S.smallEtaleTopology P)) = _
  rw [Category.comp_id]
  exact u.presheafFiber.naturality (toSheafify S.smallEtaleTopology P)

/-- The Yoneda stalk comparison is natural in the point as well as in
the represented étale object. -/
theorem representedStalk_pointMap (X : S.Etale) :
    u.sheafFiber.app ((representedSheaf S).obj X) ≫ (representedStalkIso Φ).hom.app X =
      (representedStalkIso Ψ).hom.app X ≫ u.hom.app X := by
  let P := shrinkYoneda.{0}.obj X
  have hy : u.presheafFiber.app P ≫ Φ.shrinkYonedaCompPresheafFiberIso.hom.app X =
      Ψ.shrinkYonedaCompPresheafFiberIso.hom.app X ≫ u.hom.app X := by
    apply (cancel_epi (Ψ.shrinkYonedaCompPresheafFiberIso.inv.app X)).mp
    apply (cancel_mono (Φ.shrinkYonedaCompPresheafFiberIso.inv.app X)).mp
    simp only [Category.assoc, Iso.hom_inv_id_app, Iso.inv_hom_id_app_assoc]
    ext x
    change u.presheafFiber.app P (Ψ.shrinkYonedaCompPresheafFiberIso.inv.app X x) =
      Φ.shrinkYonedaCompPresheafFiberIso.inv.app X (u.hom.app X x)
    rw [Ψ.shrinkYonedaCompPresheafFiberIso_inv_app_toPresheafFiber,
      Φ.shrinkYonedaCompPresheafFiberIso_inv_app_toPresheafFiber]
    exact congrArg (fun h : P.obj (op X) ⟶ Φ.presheafFiber.obj P ↦ h (shrinkYonedaObjObjEquiv.symm (𝟙 X)))
      (pointMap_germ u P X x)
  change u.sheafFiber.app _ ≫ (Φ.presheafToSheafCompSheafFiberIso Type).hom.app P ≫
    Φ.shrinkYonedaCompPresheafFiberIso.hom.app X = ((Ψ.presheafToSheafCompSheafFiberIso Type).hom.app P ≫
    Ψ.shrinkYonedaCompPresheafFiberIso.hom.app X) ≫ u.hom.app X
  rw [← Category.assoc, sheafifyFibre_pointMap, Category.assoc, hy, Category.assoc]

variable {A F Ω : Type} [CommRing A] [Field F] [Field Ω] [IsSepClosed Ω] [Algebra F Ω]
  (f : A →+* F) (g : Ω ≃ₐ[F] Ω)

abbrev geometricPoint := Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom ((algebraMap F Ω).comp f)))

/-- Precomposition by `Spec g` on geometric lifts, viewed as a morphism
of the small-étale site point. -/
def pointMap : geometricPoint (Ω := Ω) f ⟶ geometricPoint (Ω := Ω) f := by
  let s := Spec.map (CommRingCat.ofHom ((algebraMap F Ω).comp f))
  let h := Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom)
  have eq : h ≫ s = s := by
    rw [show h ≫ s = _ from (Spec.map_comp _ _).symm]
    apply congrArg (fun j : A →+* Ω ↦ Spec.map (CommRingCat.ofHom j))
    ext a
    exact g.commutes (f a)
  exact ⟨Functor.whiskerLeft (Scheme.Etale.forget _) (coyoneda.map (Over.homMk h eq : Over.mk s ⟶ Over.mk s).op)⟩

variable (B : Type) [CommRing B] [Algebra A B] (et : Algebra.Etale A B)

theorem geometricPointsEquiv_galois (x : (geometricPoint (Ω := Ω) f).fiber.obj (siteObject A B et)) :
    (geometricPointsEquiv A B et _ ((pointMap f g).hom.app (siteObject A B et) x)).val =
      g.toRingEquiv.toRingHom.comp (geometricPointsEquiv A B et _ x).val := by
  let l : Spec (.of Ω) ⟶ Spec (.of B) := x.left
  change (Spec.preimage (Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom) ≫ l)).hom =
    g.toRingEquiv.toRingHom.comp (Spec.preimage l).hom
  rw [Spec.preimage_comp, Spec.preimage_map]
  rfl

/-- On the actual stalk of every affine étale algebra, a Galois
automorphism of the geometric coefficient field acts by applying it
after the ring-valued point. -/
theorem stalkOver_galois (x : (geometricPoint (Ω := Ω) f).sheafFiber.obj (sheaf A B et)) :
    (stalkOver A B et _ ((pointMap f g).sheafFiber.app (sheaf A B et) x)).val =
      g.toRingEquiv.toRingHom.comp (stalkOver A B et _ x).val := by
  let Φ := geometricPoint (Ω := Ω) f
  have h := congrArg (fun h : Φ.sheafFiber.obj (sheaf A B et) ⟶ Φ.fiber.obj (siteObject A B et) ↦ h x)
    (representedStalk_pointMap (pointMap f g) (siteObject A B et))
  exact (congrArg (fun y ↦ (geometricPointsEquiv A B et _ y).val) h).trans (geometricPointsEquiv_galois f g B et _)

end DimensionGrowth.AffineEtaleStalk
