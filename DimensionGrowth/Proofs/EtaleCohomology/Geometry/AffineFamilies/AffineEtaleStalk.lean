/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-! An affine étale algebra on the small étale site and the identification
of its sheaf's geometric stalk with ring homomorphisms over the base point. -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DimensionGrowth.AffineEtaleStalk

/-- Sheafification of the Yoneda functor on the small étale site. -/
def representedSheaf (S : Scheme.{0}) : S.Etale ⥤ Sheaf S.smallEtaleTopology Type :=
  shrinkYoneda.{0} ⋙ presheafToSheaf _ Type

/-- This comparison is natural in every morphism between étale objects. -/
def representedStalkIso {S : Scheme.{0}} (Φ : S.smallEtaleTopology.Point) :
    representedSheaf S ⋙ Φ.sheafFiber ≅ Φ.fiber :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Φ.presheafToSheafCompSheafFiberIso Type) ≪≫
    Φ.shrinkYonedaCompPresheafFiberIso

variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (et : Algebra.Etale A B)

def siteObject : (Spec (.of A)).Etale :=
  let h := CommRingCat.ofHom (algebraMap A B)
  have : Etale (Spec.map h) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).2 (RingHom.etale_algebraMap.mpr et)
  Scheme.Etale.mk (Spec.map h)

/-- The sheaf on the small étale site associated to the affine étale
object represented by the algebra. -/
def sheaf : Sheaf (Scheme.smallEtaleTopology (Spec (.of A))) Type :=
  (representedSheaf _).obj (siteObject A B et)

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (f : A →+* Ω)

/-- The site-point fibre of the represented étale object is given by
affine points over the specified base point. -/
def geometricPointsEquiv :
    (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom f))).fiber.obj (siteObject A B et) ≃
      {g : B →+* Ω // g.comp (algebraMap A B) = f} where
  toFun x := ⟨(Spec.preimage x.left).hom, by
    have eq : CommRingCat.ofHom (algebraMap A B) ≫ Spec.preimage x.left = CommRingCat.ofHom f := by
      apply Spec.map_injective
      rw [Spec.map_comp]
      exact (congrArg (fun h : Spec (.of Ω) ⟶ Spec (.of B) ↦
        h ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))) (Spec.map_preimage x.left)).trans (Over.w x)
    exact congrArg CommRingCat.Hom.hom eq⟩
  invFun g := Over.homMk (Spec.map (CommRingCat.ofHom g.val)) (by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) = _
    rw [← Spec.map_comp]
    exact congrArg (fun h : A →+* Ω ↦ Spec.map (CommRingCat.ofHom h)) g.property)
  left_inv x := by
    apply Over.OverMorphism.ext
    exact Spec.map_preimage _
  right_inv g := by
    apply Subtype.ext
    change (Spec.preimage (Spec.map (CommRingCat.ofHom g.val))).hom = g.val
    rw [Spec.preimage_map]
    rfl

/-- Sheafification does not change geometric stalks. For this represented
presheaf Yoneda identifies each stalk with its affine geometric points. -/
def stalkOver :
    (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom f))).sheafFiber.obj (sheaf A B et) ≃
      {g : B →+* Ω // g.comp (algebraMap A B) = f} :=
  let Φ := Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom f))
  ((representedStalkIso Φ).app (siteObject A B et)).toEquiv.trans (geometricPointsEquiv A B et f)

variable {A B} {C : Type} [CommRing C] [Algebra A C] (etC : Algebra.Etale A C) (j : B →ₐ[A] C)

/-- An algebra homomorphism induces the contravariant map of étale objects. -/
def siteMap : siteObject A C etC ⟶ siteObject A B et :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom j.toRingHom)) (by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) = _
    rw [← Spec.map_comp]
    exact congrArg (fun h : A →+* C ↦ Spec.map (CommRingCat.ofHom h)) j.comp_algebraMap)

def sheafMap : sheaf A C etC ⟶ sheaf A B et :=
  (representedSheaf _).map (siteMap et etC j)

theorem geometricPointsEquiv_map
    (x : (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom f))).fiber.obj (siteObject A C etC)) :
    (geometricPointsEquiv A B et f ((Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom f))).fiber.map
      (siteMap et etC j) x)).val = (geometricPointsEquiv A C etC f x).val.comp j.toRingHom := by
  let l : Spec (.of Ω) ⟶ Spec (.of C) := x.left
  change (Spec.preimage (l ≫ Spec.map (CommRingCat.ofHom j.toRingHom))).hom =
    (Spec.preimage l).hom.comp j.toRingHom
  rw [Spec.preimage_comp, Spec.preimage_map]
  rfl

/-- The transition map on genuine geometric stalks is composition with
the original algebra map. -/
theorem stalkOver_map
    (x : (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom f))).sheafFiber.obj (sheaf A C etC)) :
    (stalkOver A B et f ((Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom f))).sheafFiber.map
      (sheafMap et etC j) x)).val = (stalkOver A C etC f x).val.comp j.toRingHom := by
  let Φ := Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom f))
  let u := siteMap et etC j
  have h := (representedStalkIso Φ).hom.naturality_apply u x
  exact (congrArg (fun y ↦ (geometricPointsEquiv A B et f y).val) h).trans
    (geometricPointsEquiv_map et f etC j _)

end DimensionGrowth.AffineEtaleStalk
