/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleModuleSections
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleStalkGalois

/-! Evaluation of the module stalk of an affine étale algebra at a geometric
point. A section on a pointed étale neighbourhood is evaluated by the given
linear map on algebra-valued points. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace DimensionGrowth.AffineEtaleStalk

variable {A B Λ Ω : Type} [CommRing A] [CommRing B] [Algebra A B] [CommRing Λ]
  [Field Ω] [IsSepClosed Ω] [Algebra A Ω] (P : PointModules A B Λ) (et : Algebra.Etale A B)

abbrev modulePoint (A Ω : Type) [CommRing A] [Field Ω] [IsSepClosed Ω] [Algebra A Ω] :=
  Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap A Ω)))

local notation "Φ" => modulePoint A Ω
local notation "Y" => siteObject A B et
local notation "K" => CommAlgCat.of A Ω

/-- Evaluation of global functions along a field-valued point. -/
def evaluateFunctions {U : Scheme.{0}} (x : Spec (.of Ω) ⟶ U) : Γ(U, ⊤) →+* Ω :=
  (x.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom

omit [IsSepClosed Ω] in
theorem evaluateFunctions_affine {C : Type} [CommRing C] {U : Scheme.{0}}
    (x : Spec (.of Ω) ⟶ U) (g : U ⟶ Spec (.of C)) :
    (evaluateFunctions x).comp (functionsOfMap g) = (Spec.preimage (x ≫ g)).hom := by
  change ((Scheme.ΓSpecIso (.of C)).inv ≫ g.appTop ≫ x.appTop ≫
    (Scheme.ΓSpecIso (.of Ω)).hom).hom = _
  rw [← Category.assoc g.appTop, ← Scheme.Hom.comp_appTop]
  conv_lhs => rw [← Spec.map_preimage (x ≫ g)]
  rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

/-- The algebra map associated to a pointed neighbourhood. -/
def evaluateSection {U : (Spec (.of A)).Etale} (x : (Φ).fiber.obj U) :
    sectionAlgebra A U ⟶ K :=
  CommAlgCat.ofHom
    { toRingHom := evaluateFunctions x.left
      commutes' := fun a ↦ by
        change ((evaluateFunctions x.left).comp (functionsOfMap U.hom)) a = algebraMap A Ω a
        apply DFunLike.congr_fun _ a
        refine (evaluateFunctions_affine x.left U.hom).trans ?_
        have eq : x.left ≫ U.hom = Spec.map (CommRingCat.ofHom (algebraMap A Ω)) := Over.w x
        exact (congrArg (fun z : Spec (.of Ω) ⟶ Spec (.of A) ↦ (Spec.preimage z).hom) eq).trans
          (congrArg CommRingCat.Hom.hom (Spec.preimage_map _)) }

/-- Ordinary algebra-valued points in the specified geometric fibre. -/
def fibreAlgPoints : (Φ).fiber.obj Y ≃ (B →ₐ[A] Ω) :=
  (geometricPointsEquiv A B et (algebraMap A Ω)).trans
    { toFun x := { toRingHom := x.val, commutes' := DFunLike.congr_fun x.property }
      invFun f := ⟨f.toRingHom, f.comp_algebraMap⟩
      left_inv _ := rfl
      right_inv _ := rfl }

theorem fibreAlgPoints_section {U : (Spec (.of A)).Etale} (x : (Φ).fiber.obj U) (g : U ⟶ Y) :
    fibreAlgPoints et ((Φ).fiber.map g x) =
      (evaluateSection x).hom.comp (sectionPoints et U g) := by
  apply AlgHom.ext
  intro b
  exact DFunLike.congr_fun (evaluateFunctions_affine x.left g.left).symm b

def PointModules.presheafStalkEquiv :
    ↑(((Φ).presheafFiber (A := ModuleCat.{0} Λ)).obj P.presheaf) ≃ ↑(P.obj K) :=
  (((Φ).presheafFiberCompIso (forget (ModuleCat Λ))).app P.presheaf).symm.toEquiv.trans
    (((Φ).presheafFiber.mapIso (P.underlyingPresheafIso et)).toEquiv.trans
      (((Φ).shrinkYonedaCompPresheafFiberIso.app Y).toEquiv.trans
        ((fibreAlgPoints et).trans (P.coord K).symm)))

/-- A representative gives the ordinary algebraic specialization of its section. -/
theorem PointModules.presheafStalkEquiv_germ (U : (Spec (.of A)).Etale) (x : (Φ).fiber.obj U)
    (s : P.presheaf.obj (op U)) :
    P.presheafStalkEquiv (Ω := Ω) et ((Φ).toPresheafFiber U x P.presheaf s) =
      P.post (evaluateSection x) s := by
  let u := P.underlyingPresheafIso et
  let c := ((Φ).presheafFiberCompIso (forget (ModuleCat Λ))).app P.presheaf
  let g := (sectionPoints et U).symm (P.coord _ s)
  have h₁ : c.inv ((Φ).toPresheafFiber U x P.presheaf s) =
      (Φ).toPresheafFiber U x (P.presheaf ⋙ forget (ModuleCat Λ)) s :=
    c.toEquiv.symm_apply_eq.mpr <| (ConcreteCategory.congr_hom
      ((Φ).toPresheafFiber_presheafFiberCompIso_hom_app (forget (ModuleCat Λ)) U x P.presheaf) s).symm
  have h₂ : ((Φ).presheafFiber.map u.hom)
      ((Φ).toPresheafFiber U x (P.presheaf ⋙ forget (ModuleCat Λ)) s) =
      (Φ).toPresheafFiber U x (shrinkYoneda.{0}.obj Y) (shrinkYonedaObjObjEquiv.{0}.symm g) :=
    (Φ).toPresheafFiber_naturality_apply u.hom U x s
  have h₃ : (Φ).shrinkYonedaCompPresheafFiberIso.hom.app Y
      ((Φ).toPresheafFiber U x (shrinkYoneda.{0}.obj Y) (shrinkYonedaObjObjEquiv.{0}.symm g)) =
      (Φ).fiber.map g x := by
    apply ((Φ).shrinkYonedaCompPresheafFiberIso.app Y).toEquiv.eq_symm_apply.mp
    exact ((Φ).presheafFiber_map_shrinkYoneda_map_shrinkYonedaCompPresheafFiberIso_inv_app g x).symm.trans
      ((Φ).shrinkYonedaCompPresheafFiberIso.inv.naturality_apply g x).symm
  change (P.coord K).symm (fibreAlgPoints et ((Φ).shrinkYonedaCompPresheafFiberIso.hom.app Y
    ((Φ).presheafFiber.map u.hom (c.inv ((Φ).toPresheafFiber U x P.presheaf s))))) = _
  rw [h₁,h₂,h₃,fibreAlgPoints_section,show sectionPoints et U g = P.coord _ s from
    (sectionPoints et U).apply_symm_apply _]
  exact (P.coord K).symm_apply_eq.mpr (P.natural (evaluateSection x) s).symm

/-- The comparison is linear because a finite tuple of germs has representatives on a
common pointed neighbourhood, where evaluation is a linear map. -/
def PointModules.presheafStalkLinear :
    ↑(((Φ).presheafFiber (A := ModuleCat.{0} Λ)).obj P.presheaf) ≃ₗ[Λ] ↑(P.obj K) where
  __ := P.presheafStalkEquiv (Ω := Ω) et
  map_add' v w := by
    obtain ⟨U,x,s,t,rfl,rfl⟩ := (Φ).toPresheafFiber_jointly_surjective₂ v w
    rw [← map_add]
    exact (P.presheafStalkEquiv_germ et U x (s+t)).trans
      (((P.post (evaluateSection x)).hom.map_add s t).trans
        (congrArg₂ (·+·) (P.presheafStalkEquiv_germ et U x s).symm
          (P.presheafStalkEquiv_germ et U x t).symm))
  map_smul' r v := by
    obtain ⟨U,x,s,rfl⟩ := (Φ).toPresheafFiber_jointly_surjective v
    rw [← map_smul]
    exact (P.presheafStalkEquiv_germ et U x (r • s)).trans
      (((P.post (evaluateSection x)).hom.map_smul r s).trans
        (congrArg (r • ·) (P.presheafStalkEquiv_germ et U x s).symm))

/-- The stalk of the module sheaf at the given geometric point is the module of
points in the separably closed field, including its full coefficient action. -/
def PointModules.stalkLinearEquiv :
    ↑(((Φ).sheafFiber (A := ModuleCat.{0} Λ)).obj P.moduleSheaf) ≃ₗ[Λ] ↑(P.obj K) :=
  (((Φ).presheafToSheafCompSheafFiberIso (ModuleCat Λ)).app P.presheaf).toLinearEquiv.trans
    (P.presheafStalkLinear (Ω := Ω) et)

end DimensionGrowth.AffineEtaleStalk
