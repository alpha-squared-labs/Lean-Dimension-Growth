/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleStalk
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Sites.PreservesSheafification

/-! Module-valued points of an affine étale algebra on the full small site.
Sections on an arbitrary étale scheme are evaluated in its global functions. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical
namespace DimensionGrowth.AffineEtaleStalk

variable {A B Λ : Type} [CommRing A] [CommRing B] [Algebra A B] [CommRing Λ]

/-- A module structure on the functor of algebra-valued points, expressed
with a bundled module at each algebra. The point coordinates record the
underlying set and ensure the linear transition maps are ordinary composition. -/
structure PointModules (A B Λ : Type) [CommRing A] [CommRing B] [Algebra A B] [CommRing Λ] where
  obj : CommAlgCat.{0} A → ModuleCat.{0} Λ
  coord : ∀ C, obj C ≃ (B →ₐ[A] C)
  post : ∀ {C D : CommAlgCat A}, (C ⟶ D) → (obj C ⟶ obj D)
  natural : ∀ {C D : CommAlgCat A} (g : C ⟶ D) (x : obj C), coord D (post g x)=g.hom.comp (coord C x)

variable (P : PointModules A B Λ)

def PointModules.functor : CommAlgCat.{0} A ⥤ ModuleCat.{0} Λ where
  obj := P.obj
  map := P.post
  map_id C := by ext x;apply (P.coord C).injective;rw [P.natural];rfl
  map_comp {C D E} f g := by
    ext x;apply (P.coord E).injective
    change P.coord E (P.post (f ≫ g) x)=P.coord E (P.post g (P.post f x))
    rw [P.natural,P.natural,P.natural];rfl

/-- The ring map corresponding to a morphism into an affine scheme. -/
def functionsOfMap {X : Scheme.{0}} {R : Type} [CommRing R] (f : X ⟶ Spec (.of R)) :
    R →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom

def affineTarget (X : Scheme.{0}) (R : Type) [CommRing R] :
    (X ⟶ Spec (.of R)) ≃ (R →+* Γ(X, ⊤)) where
  toFun := functionsOfMap
  invFun g := ΓSpec.adjunction.homEquiv X (op (.of R)) (CommRingCat.ofHom g).op
  right_inv g := congrArg CommRingCat.Hom.hom (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (X:=X) (CommRingCat.ofHom g))
  left_inv f := by
    obtain ⟨g,rfl⟩ := (ΓSpec.adjunction.homEquiv X (op (.of R))).surjective f
    apply congrArg (ΓSpec.adjunction.homEquiv X (op (.of R)))
    apply Quiver.Hom.unop_inj
    exact ΓSpecIso_inv_ΓSpec_adjunction_homEquiv g.unop

theorem functionsOfMap_pre {R : Type} [CommRing R] {X Y : Scheme.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Spec (.of R)) :
    functionsOfMap (f ≫ g)=f.appTop.hom.comp (functionsOfMap g) := by
  change ((Scheme.ΓSpecIso (.of R)).inv ≫ (f ≫ g).appTop).hom=((Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop ≫ f.appTop).hom
  rw [Scheme.Hom.comp_appTop]

theorem functionsOfMap_spec {R T : Type} [CommRing R] [CommRing T] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of T)) (g : R →+* T) :
    functionsOfMap (f ≫ Spec.map (CommRingCat.ofHom g))=(functionsOfMap f).comp g := by
  change ((Scheme.ΓSpecIso (.of R)).inv ≫ (f ≫ Spec.map (CommRingCat.ofHom g)).appTop).hom=
    (CommRingCat.ofHom g ≫ (Scheme.ΓSpecIso (.of T)).inv ≫ f.appTop).hom
  rw [Scheme.Hom.comp_appTop,←Category.assoc,←Scheme.ΓSpecIso_inv_naturality,Category.assoc]

variable (A)
def sectionRing (X : (Spec (.of A)).Etale) := Γ(X.left,⊤)
instance (X : (Spec (.of A)).Etale) : CommRing (sectionRing A X) := inferInstanceAs (CommRing Γ(X.left,⊤))
instance (X : (Spec (.of A)).Etale) : Algebra A (sectionRing A X) := (functionsOfMap X.hom).toAlgebra

/-- Global functions with the algebra structure induced by the structural
map to the affine base. -/
def sectionAlgebra (X : (Spec (.of A)).Etale) := CommAlgCat.of A (sectionRing A X)

variable {A}
def sectionRestriction {X Y : (Spec (.of A)).Etale} (f : X ⟶ Y) : sectionAlgebra A Y ⟶ sectionAlgebra A X :=
  CommAlgCat.ofHom { __ := f.left.appTop.hom, commutes' := fun a ↦
    DFunLike.congr_fun ((functionsOfMap_pre f.left Y.hom).symm.trans (congrArg functionsOfMap (MorphismProperty.Over.w f))) a }

def sectionAlgebraFunctor (A : Type) [CommRing A] : (Spec (.of A)).Etaleᵒᵖ ⥤ CommAlgCat.{0} A where
  obj X := sectionAlgebra A X.unop
  map f := sectionRestriction f.unop
  map_id X := by
    ext x
    change Scheme.Hom.appTop (𝟙 X.unop.left) x = x
    simp only [Scheme.Hom.id_appTop]
    rfl
  map_comp f g := by
    ext x
    change (g.unop.left ≫ f.unop.left).appTop x = g.unop.left.appTop (f.unop.left.appTop x)
    rw [Scheme.Hom.comp_appTop]
    rfl

variable (et : Algebra.Etale A B)
/-- The affine target adjunction on the whole small site, including tests
whose source is not affine. -/
def sectionPoints (X : (Spec (.of A)).Etale) :
    (X ⟶ siteObject A B et) ≃ (B →ₐ[A] sectionAlgebra A X) where
  toFun f := { toRingHom := functionsOfMap f.left, commutes' := fun a ↦
    DFunLike.congr_fun ((functionsOfMap_spec f.left (algebraMap A B)).symm.trans
      (congrArg functionsOfMap (MorphismProperty.Over.w f))) a }
  invFun z := MorphismProperty.Over.homMk ((affineTarget X.left B).symm z.toRingHom) (by
    apply (affineTarget X.left A).injective
    change functionsOfMap (_ ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)))=functionsOfMap X.hom
    rw [functionsOfMap_spec,show functionsOfMap ((affineTarget X.left B).symm z.toRingHom)=z.toRingHom from (affineTarget ..).apply_symm_apply _]
    exact z.comp_algebraMap)
  left_inv f := MorphismProperty.Over.Hom.ext ((affineTarget X.left B).symm_apply_apply f.left)
  right_inv z := AlgHom.ext fun b ↦ DFunLike.congr_fun ((affineTarget X.left B).apply_symm_apply z.toRingHom) b

theorem sectionPoints_restrict {X Y : (Spec (.of A)).Etale} (f : X ⟶ Y) (g : Y ⟶ siteObject A B et) :
    sectionPoints et X (f ≫ g)=(sectionRestriction f).hom.comp (sectionPoints et Y g) :=
  AlgHom.ext fun b ↦ DFunLike.congr_fun (functionsOfMap_pre f.left g.left) b

def PointModules.presheaf := sectionAlgebraFunctor A ⋙ P.functor

/-- Before sheafification the underlying presheaf is already equivalent to
the small-universe Yoneda presheaf of the original affine étale object. -/
def PointModules.underlyingPresheafIso :
    P.presheaf ⋙ forget (ModuleCat Λ) ≅ shrinkYoneda.{0}.obj (siteObject A B et) :=
  NatIso.ofComponents (fun U ↦ ((P.coord (sectionAlgebra A U.unop)).trans
    ((sectionPoints et U.unop).symm.trans shrinkYonedaObjObjEquiv.symm)).toIso) (fun {U V} g ↦ by
      ext x
      change shrinkYonedaObjObjEquiv.{0}.symm ((sectionPoints et V.unop).symm
        (P.coord _ (P.post (sectionRestriction g.unop) x))) =
        (shrinkYoneda.{0}.obj (siteObject A B et)).map g
          (shrinkYonedaObjObjEquiv.{0}.symm ((sectionPoints et U.unop).symm (P.coord _ x)))
      rw [shrinkYoneda_obj_map_shrinkYonedaObjObjEquiv_symm]
      apply congrArg shrinkYonedaObjObjEquiv.{0}.symm
      apply (sectionPoints et V.unop).injective
      rw [Equiv.apply_symm_apply,sectionPoints_restrict,Equiv.apply_symm_apply]
      exact P.natural (sectionRestriction g.unop) x)

local notation "J" => Scheme.smallEtaleTopology (Spec (CommRingCat.of A))

/-- Sheafification of the section modules on the small étale site. -/
def PointModules.moduleSheaf : Sheaf J (ModuleCat.{0} Λ) :=
  (presheafToSheaf _ _).obj P.presheaf

/-- Forgetting the module structure recovers the represented sheaf. -/
def PointModules.underlyingSheafIso :
    (sheafCompose J (forget (ModuleCat.{0} Λ))).obj P.moduleSheaf ≅ sheaf A B et := by
  letI : (J).PreservesSheafification (forget (ModuleCat.{0} Λ)) := ⟨fun _ _ f h ↦ by
    obtain ⟨hi,hs⟩ := ((J).W_iff_isLocallyBijective f).1 h
    exact ((J).W_iff_isLocallyBijective _).2
      ⟨(Presheaf.isLocallyInjective_forget_iff J f).2 hi,
        (Presheaf.isLocallySurjective_iff_whisker_forget J f).1 hs⟩⟩
  exact ((sheafComposeNatIso J (forget (ModuleCat.{0} Λ))
    (sheafificationAdjunction _ _) (sheafificationAdjunction _ _)).app P.presheaf).symm ≪≫
    (presheafToSheaf J (Type 0)).mapIso (P.underlyingPresheafIso et)

end DimensionGrowth.AffineEtaleStalk
