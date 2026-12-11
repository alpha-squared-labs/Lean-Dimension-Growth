/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierPointedAffine
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.RingTheory.Localization.BaseChange

/-! Localization on the pointed affine basis passes to the geometric ring
stalk with the same denominators. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
local notation "Φ" => Scheme.pointSmallEtale s
local notation "germ" => (Φ).toPresheafFiber

private theorem affineRefinement (U : X.Etale) (x : (Φ).fiber.obj U) :
    ∃ (V : X.Etale) (_ : IsAffine V.left) (f : V ⟶ U) (y : (Φ).fiber.obj V), (Φ).fiber.map f y = x := by
  obtain ⟨V,hV,⟨a⟩⟩ := affinePointedEtale_refines s (Functor.elementsMk _ U x)
  exact ⟨V.obj,hV,a.hom,V.val,a.map_val⟩

theorem affineRingGermRepresentative (O : X.Etaleᵒᵖ ⥤ CommRingCat.{0})
    (z : ((Φ).presheafFiber (A := CommRingCat.{0})).obj O) :
    ∃ (V : X.Etale) (_ : IsAffine V.left) (y : (Φ).fiber.obj V) (b : O.obj (op V)),
      germ V y O b = z := by
  obtain ⟨U,x,a,rfl⟩ := (Φ).toPresheafFiber_jointly_surjective (P := O) z
  obtain ⟨V,aff,f,y,hy⟩ := affineRefinement s U x
  exact ⟨V,aff,y,O.map f.op a,by rw [(Φ).toPresheafFiber_w_apply,hy]⟩

theorem affineRingGerm_eq_iff (O : X.Etaleᵒᵖ ⥤ CommRingCat.{0}) (U : X.Etale)
    (x : (Φ).fiber.obj U) (a b : O.obj (op U)) :
    germ U x O a = germ U x O b ↔ ∃ (V : X.Etale) (_ : IsAffine V.left) (f : V ⟶ U)
      (y : (Φ).fiber.obj V), (Φ).fiber.map f y = x ∧ O.map f.op a = O.map f.op b := by
  rw [(Φ).toPresheafFiber_eq_iff']
  constructor
  · rintro ⟨W,g,w,hw,h⟩
    obtain ⟨V,aff,f,y,hy⟩ := affineRefinement s W w
    exact ⟨V,aff,f ≫ g,y,by rw [Functor.map_comp_apply,hy,hw],by
      rw [op_comp,Functor.map_comp_apply,Functor.map_comp_apply,h]⟩
  · rintro ⟨V,_,f,y,h⟩
    exact ⟨V,f,y,h⟩

/-- On the small étale site a localization on the affine neighbourhoods
induces localization at the images of the base denominators on every geometric stalk. -/
theorem etaleGerm_isLocalizationMap {O Q : X.Etaleᵒᵖ ⥤ CommRingCat.{0}} (t : O ⟶ Q)
    {R : Type} [CommRing R] (M : Submonoid R)
    (sectionMap : ∀ U : X.Etale, R →+* O.obj (op U))
    (base : R →+* ((Scheme.pointSmallEtale s).presheafFiber (A := CommRingCat.{0})).obj O)
    (comp : ∀ (U : X.Etale) (x : (Scheme.pointSmallEtale s).fiber.obj U) r,
      (Scheme.pointSmallEtale s).toPresheafFiber U x O (sectionMap U r) = base r)
    (loc : ∀ (U : X.Etale), IsAffine U.left →
      (M.map (sectionMap U).toMonoidHom).IsLocalizationMap (t.app (op U)).hom) :
    (M.map base.toMonoidHom).IsLocalizationMap (((Φ).presheafFiber (A := CommRingCat.{0})).map t).hom := by
  have natural (U : X.Etale) (x : (Φ).fiber.obj U) (v : O.obj (op U)) :
      ((Φ).presheafFiber (A := CommRingCat.{0})).map t (germ U x O v) = germ U x Q (t.app (op U) v) :=
    (Φ).toPresheafFiber_naturality_apply t U x v
  constructor
  · rintro ⟨_,r,hr,rfl⟩
    obtain ⟨V,aff,y,_,_⟩ := affineRingGermRepresentative s O 0
    change IsUnit (((Φ).presheafFiber (A := CommRingCat.{0})).map t (base r))
    rw [← comp V y r,natural]
    exact ((loc V aff).map_units ⟨sectionMap V r,r,hr,rfl⟩).map (germ V y Q).hom
  · intro z
    obtain ⟨U,aff,x,a,rfl⟩ := affineRingGermRepresentative s Q z
    obtain ⟨⟨b,d⟩,h⟩ := (loc U aff).surj a
    obtain ⟨r,hr,he⟩ := d.property
    refine ⟨⟨germ U x O b,⟨base r,r,hr,rfl⟩⟩,?_⟩
    change germ U x Q a * ((Φ).presheafFiber (A := CommRingCat.{0})).map t (base r) =
      ((Φ).presheafFiber (A := CommRingCat.{0})).map t (germ U x O b)
    rw [← comp U x r,natural,natural,← map_mul]
    exact congrArg (germ U x Q) (he ▸ h)
  · intro a b h
    obtain ⟨U,x,v,w,rfl,rfl⟩ := (Φ).toPresheafFiber_jointly_surjective₂ (P := O) a b
    change ((Φ).presheafFiber (A := CommRingCat.{0})).map t (germ U x O v) = ((Φ).presheafFiber (A := CommRingCat.{0})).map t (germ U x O w) at h
    rw [natural,natural] at h
    obtain ⟨V,aff,f,y,hy,eq⟩ := (affineRingGerm_eq_iff s Q U x _ _).mp h
    have eqV : t.app (op V) (O.map f.op v) = t.app (op V) (O.map f.op w) := by
      simpa only [t.naturality_apply] using eq
    obtain ⟨d,hd⟩ := (loc V aff).exists_of_eq eqV
    obtain ⟨r,hr,he⟩ := d.property
    refine ⟨⟨base r,r,hr,rfl⟩,?_⟩
    change base r * germ U x O v = base r * germ U x O w
    rw [← comp V y r,← hy,← (Φ).toPresheafFiber_w_apply f y O v,
      ← (Φ).toPresheafFiber_w_apply f y O w,← map_mul,← map_mul]
    exact congrArg (germ V y O) (he ▸ hd)

end DimensionGrowth.EtaleCompactSections
