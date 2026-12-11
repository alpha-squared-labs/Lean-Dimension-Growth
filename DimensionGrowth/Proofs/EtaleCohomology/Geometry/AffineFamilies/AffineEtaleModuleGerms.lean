/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleModuleStalk

/-! Functoriality of actual geometric module stalks for field embeddings.
In particular the action of a geometric Galois automorphism on the stalk
is its usual action on the field-valued points of the representing algebra. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace DimensionGrowth.AffineEtaleStalk

variable {A B Λ Ω Ω' : Type} [CommRing A] [CommRing B] [Algebra A B] [CommRing Λ]
  [Field Ω] [IsSepClosed Ω] [Algebra A Ω] [Field Ω'] [IsSepClosed Ω'] [Algebra A Ω']
  (P : PointModules A B Λ) (et : Algebra.Etale A B)
local notation "J" => Scheme.smallEtaleTopology (Spec (CommRingCat.of A))
local notation "Φ" => modulePoint A Ω
local notation "Ψ" => modulePoint A Ω'

/-- The genuine sheaf germ of an algebra-valued section on a pointed neighbourhood. -/
def PointModules.sectionGerm {U : (Spec (.of A)).Etale} (x : (Φ).fiber.obj U) :
    P.presheaf.obj (op U) ⟶ (Φ).sheafFiber.obj P.moduleSheaf :=
  (toSheafify J P.presheaf).app (op U) ≫ (Φ).toPresheafFiber U x P.moduleSheaf.obj

theorem PointModules.sectionGerm_eq {U : (Spec (.of A)).Etale} (x : (Φ).fiber.obj U) :
    P.sectionGerm x = (Φ).toPresheafFiber U x P.presheaf ≫
      ((Φ).presheafToSheafCompSheafFiberIso (ModuleCat Λ)).inv.app P.presheaf :=
  ((Φ).toPresheafFiber_naturality (toSheafify J P.presheaf) U x).symm

/-- Evaluating a genuine (sheafified) section germ in the geometric field. -/
theorem PointModules.stalkLinearEquiv_germ {U : (Spec (.of A)).Etale} (x : (Φ).fiber.obj U)
    (s : P.presheaf.obj (op U)) :
    P.stalkLinearEquiv et (P.sectionGerm x s) = P.post (evaluateSection x) s := by
  rw [P.sectionGerm_eq x]
  let c := ((Φ).presheafToSheafCompSheafFiberIso (ModuleCat Λ)).app P.presheaf
  let z := (Φ).toPresheafFiber U x P.presheaf s
  change P.presheafStalkEquiv et (c.hom (c.inv z)) = _
  exact (congrArg (P.presheafStalkEquiv et) (c.toLinearEquiv.apply_symm_apply z)).trans
    (P.presheafStalkEquiv_germ et U x s)

/-- Every element of the module stalk is a sheafified section germ. -/
theorem PointModules.exists_sectionGerm (v : ((Φ).sheafFiber (A := ModuleCat Λ)).obj P.moduleSheaf) :
    ∃ (U : (Spec (.of A)).Etale) (x : (Φ).fiber.obj U) (s : P.presheaf.obj (op U)),
      P.sectionGerm x s = v := by
  let c := ((Φ).presheafToSheafCompSheafFiberIso (ModuleCat Λ)).app P.presheaf
  obtain ⟨U,x,s,h⟩ := (Φ).toPresheafFiber_jointly_surjective (c.hom v)
  refine ⟨U,x,s,?_⟩
  rw [P.sectionGerm_eq x]
  exact (congrArg (fun t ↦ c.inv t) h).trans (c.toLinearEquiv.symm_apply_apply v)

/-- A morphism of geometric points induced by extending the value field. -/
def modulePointMap (g : Ω →ₐ[A] Ω') : Ψ ⟶ Φ := by
  let u := Spec.map (CommRingCat.ofHom g.toRingHom)
  let s := Spec.map (CommRingCat.ofHom (algebraMap A Ω))
  have w : u ≫ s = Spec.map (CommRingCat.ofHom (algebraMap A Ω')) :=
    (Spec.map_comp _ _).symm.trans (congrArg (fun f : A →+* Ω' ↦ Spec.map (CommRingCat.ofHom f))
      g.comp_algebraMap)
  exact ⟨Functor.whiskerLeft (Scheme.Etale.forget _) (coyoneda.map (Over.homMk u w).op)⟩

theorem evaluateSection_map (g : Ω →ₐ[A] Ω') {U : (Spec (.of A)).Etale} (x : (Φ).fiber.obj U) :
    evaluateSection ((modulePointMap g).hom.app U x) = evaluateSection x ≫ CommAlgCat.ofHom g := by
  ext s
  change ((Spec.map (CommRingCat.ofHom g.toRingHom) ≫ x.left).appTop ≫ (Scheme.ΓSpecIso (.of Ω')).hom) s =
    (x.left.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom ≫ CommRingCat.ofHom g.toRingHom) s
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]

/-- The finite module comparison intertwines the map of small-site stalks with the
field map on the algebraic point modules. -/
theorem PointModules.stalkLinearEquiv_fieldMap (g : Ω →ₐ[A] Ω')
    (v : ((Φ).sheafFiber (A := ModuleCat Λ)).obj P.moduleSheaf) :
    P.stalkLinearEquiv et ((modulePointMap g).sheafFiber.app P.moduleSheaf v) =
      P.post (CommAlgCat.ofHom g) (P.stalkLinearEquiv et v) := by
  obtain ⟨U,x,s,rfl⟩ := P.exists_sectionGerm v
  let q := modulePointMap g
  let y := q.hom.app U x
  have germs : q.sheafFiber.app P.moduleSheaf (P.sectionGerm x s) = P.sectionGerm y s :=
    ConcreteCategory.congr_hom (pointMap_germ q P.moduleSheaf.obj U x)
      ((toSheafify J P.presheaf).app (op U) s)
  change P.stalkLinearEquiv et (q.sheafFiber.app P.moduleSheaf (P.sectionGerm x s)) = _
  rw [germs, P.stalkLinearEquiv_germ et y, P.stalkLinearEquiv_germ et x]
  have h := P.functor.map_comp (evaluateSection x) (CommAlgCat.ofHom g)
  exact (congrArg (fun f ↦ P.post f s) (evaluateSection_map g x)).trans (ConcreteCategory.congr_hom h s)

variable {F L : Type} [Field F] [Field L] [IsSepClosed L] [Algebra F L]

/-- On the geometric fibre over a field point, an automorphism over its residue
field induces an algebra endomorphism over the original affine base. -/
def fieldPointAutomorphism (f : A →+* F) (g : L ≃ₐ[F] L) :
    letI := ((algebraMap F L).comp f).toAlgebra
    L →ₐ[A] L :=
  letI := ((algebraMap F L).comp f).toAlgebra
  { toRingHom := g.toRingEquiv.toRingHom, commutes' := fun a ↦ g.commutes (f a) }

/-- Equivariance for the same geometric Galois action that is used on the finite
torsion, its Tate module, and the character line. -/
theorem PointModules.stalkLinearEquiv_galois (f : A →+* F) (g : L ≃ₐ[F] L)
    (v : ((geometricPoint (Ω := L) f).sheafFiber (A := ModuleCat Λ)).obj P.moduleSheaf) :
    letI := ((algebraMap F L).comp f).toAlgebra
    P.stalkLinearEquiv et ((pointMap f g).sheafFiber.app P.moduleSheaf v) =
      P.post (CommAlgCat.ofHom (fieldPointAutomorphism f g)) (P.stalkLinearEquiv et v) := by
  let := ((algebraMap F L).comp f).toAlgebra
  exact P.stalkLinearEquiv_fieldMap et (fieldPointAutomorphism f g) v

end DimensionGrowth.AffineEtaleStalk
