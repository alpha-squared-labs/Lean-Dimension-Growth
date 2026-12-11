/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierEtaleCharacterStalk
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleStalkGalois

/-! Functoriality of the character stalk in the geometric point. -/

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped Classical

namespace DimensionGrowth.ArtinSchreierTwist

variable (Λ : Type) [CommRing Λ] {S : Scheme.{0}}

/-- The germ of the tautological basis section at a chosen lift. -/
def basisGerm (Φ : (Scheme.smallEtaleTopology S).Point) (X : S.Etale) (x : Φ.fiber.obj X) :
    ((Φ.presheafFiber (A := ModuleCat Λ)).obj ((freeSections Λ S).obj X)) :=
  Φ.toPresheafFiber X x ((freeSections Λ S).obj X) (ModuleCat.freeMk (shrinkYonedaObjObjEquiv.{0}.symm (𝟙 X)))

theorem freeFibre_basisGerm (Φ : (Scheme.smallEtaleTopology S).Point) (X : S.Etale) (x : Φ.fiber.obj X) :
    ((freeFibre Λ S Φ).hom.app X) (basisGerm Λ Φ X x) = ModuleCat.freeMk x := by
  let _ : (ModuleCat.free Λ).IsLeftAdjoint := (ModuleCat.adj Λ).isLeftAdjoint
  let P := shrinkYoneda.{0}.obj X
  let w := shrinkYonedaObjObjEquiv.{0}.symm (𝟙 X)
  let v := ModuleCat.freeMk (R := Λ) w
  have h := congrArg (fun z ↦ (z : (ModuleCat.free Λ).obj (P.obj (op X)) ⟶ _) v)
    (Φ.toPresheafFiber_presheafFiberCompIso_hom_app (ModuleCat.free Λ) X x P)
  change ((Φ.presheafFiberCompIso (ModuleCat.free Λ)).hom.app P) (Φ.toPresheafFiber X x (P ⋙ ModuleCat.free Λ) v) =
    (ModuleCat.free Λ).map (Φ.toPresheafFiber X x P) v at h
  change (ModuleCat.free Λ).map (Φ.shrinkYonedaCompPresheafFiberIso.hom.app X)
    (((Φ.presheafFiberCompIso (ModuleCat.free Λ)).hom.app P) (Φ.toPresheafFiber X x (P ⋙ ModuleCat.free Λ) v)) = _
  rw [h]
  change (ModuleCat.free Λ).map _ ((ModuleCat.free Λ).map _ (ModuleCat.freeMk w)) = _
  rw [ModuleCat.free_map_apply, ModuleCat.free_map_apply]
  apply congrArg ModuleCat.freeMk
  rw [← Φ.shrinkYonedaCompPresheafFiberIso_inv_app_toPresheafFiber x]
  exact (Φ.shrinkYonedaCompPresheafFiberIso.app X).toEquiv.apply_symm_apply x

variable {Φ Ψ : (Scheme.smallEtaleTopology S).Point} (u : Φ ⟶ Ψ)

theorem pointMap_basisGerm (X : S.Etale) (x : Ψ.fiber.obj X) :
    u.presheafFiber.app ((freeSections Λ S).obj X) (basisGerm Λ Ψ X x) = basisGerm Λ Φ X (u.hom.app X x) := by
  let P := (freeSections Λ S).obj X
  exact congrArg (fun z : P.obj (op X) ⟶ Φ.presheafFiber.obj P ↦
    z (ModuleCat.freeMk (shrinkYonedaObjObjEquiv.{0}.symm (𝟙 X)))) (AffineEtaleStalk.pointMap_germ u P X x)

/-- A morphism of site points acts by the ordinary permutation of the
geometric lifts on the free module. -/
theorem freeFibre_pointMap (X : S.Etale) :
    u.presheafFiber.app ((freeSections Λ S).obj X) ≫ (freeFibre Λ S Φ).hom.app X =
      (freeFibre Λ S Ψ).hom.app X ≫ (ModuleCat.free Λ).map (u.hom.app X) := by
  apply (cancel_epi ((freeFibre Λ S Ψ).inv.app X)).mp
  apply ModuleCat.free_hom_ext
  intro x
  have hx : (freeFibre Λ S Ψ).inv.app X (ModuleCat.freeMk x) = basisGerm Λ Ψ X x := by
    rw [← freeFibre_basisGerm Λ Ψ X x]
    exact ((freeFibre Λ S Ψ).app X).toLinearEquiv.symm_apply_apply _
  change (freeFibre Λ S Φ).hom.app X (u.presheafFiber.app ((freeSections Λ S).obj X)
    ((freeFibre Λ S Ψ).inv.app X (ModuleCat.freeMk x))) =
    (ModuleCat.free Λ).map _ ((freeFibre Λ S Ψ).hom.app X ((freeFibre Λ S Ψ).inv.app X (ModuleCat.freeMk x)))
  rw [hx, pointMap_basisGerm, freeFibre_basisGerm, freeFibre_basisGerm, ModuleCat.free_map_apply]

variable {Λ} {k A : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A]
  (r : A) (et : Algebra.Etale A (Cover k r)) (ψ : AddChar k Λ)

section Character
variable (Φ : (Spec (.of A)).smallEtaleTopology.Point)

/-- Forget equivariance and record the vector of coefficients on the
geometric lifts. -/
def stalkToFree : Φ.sheafFiber.obj (characterSheaf r et ψ) ⟶ (ModuleCat.free Λ).obj (Φ.fiber.obj (siteObject k r et)) :=
  (Φ.presheafToSheafCompSheafFiberIso (ModuleCat Λ)).hom.app _ ≫
    Φ.presheafFiber.map (image.ι (normEnd r et ψ)) ≫ (freeFibre Λ _ Φ).hom.app _

theorem characterSheafStalk_subtype :
    (characterSheafStalk r et ψ Φ).hom ≫ ModuleCat.ofHom (normAtPoint r et ψ Φ).hom.range.subtype =
      stalkToFree r et ψ Φ := by
  let N := normEnd r et ψ
  let W := normAtPoint r et ψ Φ
  let e := (freeFibre Λ _ Φ).app (siteObject k r et)
  let q := Arrow.isoMk' (Φ.presheafFiber.map N) W e e (normEnd_naturality r et ψ Φ)
  have hv : image.map q.hom ≫ image.ι W = image.ι (Φ.presheafFiber.map N) ≫ e.hom := image.map_ι q.hom
  change ((Φ.presheafToSheafCompSheafFiberIso _).hom.app (image N) ≫ (PreservesImage.iso Φ.presheafFiber N).inv ≫
    image.map q.hom ≫ (ModuleCat.imageIsoRange W).hom) ≫ _ =
    (Φ.presheafToSheafCompSheafFiberIso _).hom.app (image N) ≫ Φ.presheafFiber.map (image.ι N) ≫ e.hom
  rw [Category.assoc, Category.assoc, Category.assoc, ModuleCat.imageIsoRange_hom_subtype, hv,
    PreservesImage.inv_comp_image_ι_map_assoc]

variable {Φ} {Ψ : (Spec (.of A)).smallEtaleTopology.Point} (h : Φ ⟶ Ψ)

theorem stalkToFree_pointMap :
    h.sheafFiber.app (characterSheaf r et ψ) ≫ stalkToFree r et ψ Φ =
      stalkToFree r et ψ Ψ ≫ (ModuleCat.free Λ).map (h.hom.app (siteObject k r et)) := by
  let N := normEnd r et ψ
  let X := siteObject k r et
  let z := image.ι N
  have h₁ := AffineEtaleStalk.sheafifyFibre_pointMap h (image N)
  have h₂ := h.presheafFiber.naturality z
  have h₃ := freeFibre_pointMap Λ h X
  change h.sheafFiber.app ((presheafToSheaf _ _).obj (image N)) ≫
    (Φ.presheafToSheafCompSheafFiberIso _).hom.app (image N) ≫ Φ.presheafFiber.map z ≫
    (freeFibre Λ _ Φ).hom.app X = ((Ψ.presheafToSheafCompSheafFiberIso _).hom.app (image N) ≫ Ψ.presheafFiber.map z ≫
    (freeFibre Λ _ Ψ).hom.app X) ≫ _
  simp only [Category.assoc]
  rw [reassoc_of% h₁, ← reassoc_of% h₂, h₃]

end Character

end DimensionGrowth.ArtinSchreierTwist
