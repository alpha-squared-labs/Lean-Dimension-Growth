/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientExtensionStalk

/-! A semilinear sheaf morphism gives a morphism out of extension of
scalars. On every stalk its adjoint is the original stalk map, with
the canonical restriction-of-scalars comparison. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped ChangeOfRings TensorProduct
namespace DimensionGrowth.EtaleLinearHom

variable {X : Scheme.{0}} {R L : Type} [CommRing R] [CommRing L] (h : R →+* L)
local notation "J" => Scheme.smallEtaleTopology X
set_option quotPrecheck false in
local notation "D" => ModuleCat.restrictScalars.{0} h
set_option quotPrecheck false in
local notation "E" => ModuleCat.extendScalars.{0,0,0} h
set_option quotPrecheck false in
local notation "adj" => ModuleCat.extendRestrictScalarsAdj.{0,0,0} h

def extendModuleMap {M : ModuleCat.{0} R} {N : ModuleCat.{0} L} (v : M ⟶ (D).obj N) :
    (E).obj M ⟶ N := ((adj).homEquiv M N).symm v

theorem extendModuleMap_one {M : ModuleCat.{0} R} {N : ModuleCat.{0} L}
    (v : M ⟶ (D).obj N) (x : M) : extendModuleMap h v ((1:L) ⊗ₜ[R,h] x) = v x :=
  ConcreteCategory.congr_hom (((adj).homEquiv M N).apply_symm_apply v) x

/-- A semilinear map carrying one basis to the other gives a base
change isomorphism, also when the coefficient ring map is a quotient. -/
theorem extendModuleMap_isIso_of_bases {M : ModuleCat.{0} R} {N : ModuleCat.{0} L}
    (v : M ⟶ (D).obj N) {ι : Type} (b : Module.Basis ι R M) (c : Module.Basis ι L N)
    (basis : ∀ j, v (b j) = c j) : IsIso (extendModuleMap h v) := by
  let := h.toAlgebra
  let e := extendScalarsTensor R L M
  let b' : Module.Basis ι L ((E).obj M) := (b.baseChange L).map e.symm
  have unit (j) : b' j = (1:L) ⊗ₜ[R,h] b j := by
    apply e.injective
    exact (e.apply_symm_apply _).trans ((b.baseChange_apply L j).trans (extendScalarsTensor_tmul R L M 1 (b j)).symm)
  let f := b'.equiv c (Equiv.refl _)
  have agree : (extendModuleMap h v).hom = f.toLinearMap := b'.ext fun j ↦ by
    change extendModuleMap h v (b' j) = f (b' j)
    exact (congrArg (fun z ↦ extendModuleMap h v z) (unit j)).trans
      ((extendModuleMap_one h v (b j)).trans ((basis j).trans (b'.equiv_apply j c (Equiv.refl _)).symm))
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (extendModuleMap h v).hom
  rw [agree]
  exact f.bijective

variable {F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)}
  {G : Sheaf X.smallEtaleTopology (ModuleCat.{0} L)}
  (v : F ⟶ (sheafCompose X.smallEtaleTopology (ModuleCat.restrictScalars.{0} h)).obj G)

def extendSectionMap : F.obj ⋙ E ⟶ G.obj where
  app U := extendModuleMap (N := G.obj.obj U) h (v.hom.app U)
  naturality {U V} f := (adj).homEquiv_naturality_right_square (F.obj.map f)
    (v.hom.app V) (v.hom.app U) (G.obj.map f) (v.hom.naturality f)

def extendSheafMap : (Sheaf.composeAndSheafify J E).obj F ⟶ G :=
  ⟨sheafifyLift J (extendSectionMap h v) G.property⟩

theorem extendSheafMap_unit :
    toSheafify J (F.obj ⋙ E) ≫ (extendSheafMap h v).hom = extendSectionMap h v :=
  toSheafify_sheafifyLift _ _ _

variable (Φ : GrothendieckTopology.Point.{0} X.smallEtaleTopology)

def semilinearStalkMap : Φ.sheafFiber.obj F ⟶ (D).obj (Φ.sheafFiber.obj G) :=
  Φ.sheafFiber.map v ≫ (Φ.sheafFiberCompIso D).hom.app G

theorem semilinearStalkMap_germ {U : X.Etale} (y : Φ.fiber.obj U) (x : F.obj.obj (op U)) :
    semilinearStalkMap h v Φ (Φ.toPresheafFiber U y F.obj x) =
      Φ.toPresheafFiber U y G.obj (v.hom.app (op U) x) := by
  let c := (Φ.presheafFiberCompIso D).hom.app G.obj
  exact (congrArg (fun z ↦ c z) (ConcreteCategory.congr_hom (Φ.toPresheafFiber_naturality v.hom U y) x)).trans
    (ConcreteCategory.congr_hom (Φ.toPresheafFiber_presheafFiberCompIso_hom_app D U y G.obj)
      (v.hom.app (op U) x))

set_option backward.isDefEq.respectTransparency false in
/-- This identifies the map itself, including its effect on every
elementary tensor in the stalk of the scalar-extended sheaf. -/
theorem extendSheafMap_stalk :
    (extendScalarsStalk h F Φ).hom ≫ extendModuleMap h (semilinearStalkMap h v Φ) =
      Φ.sheafFiber.map (extendSheafMap h v) := by
  let η := toSheafify X.smallEtaleTopology (F.obj ⋙ ModuleCat.extendScalars.{0,0,0} h)
  apply (cancel_epi (Φ.presheafFiber.map η)).mp
  change Φ.presheafFiber.map η ≫ (Φ.composeAndSheafifyCompSheafFiberIso E).hom.app F ≫ _ =
    Φ.presheafFiber.map η ≫ Φ.presheafFiber.map (extendSheafMap h v).hom
  rw [← Category.assoc, Φ.presheafFiber_map_toSheafify_composeAndSheafifyCompSheafFiberIso_hom_app E F,
    ← Φ.presheafFiber.map_comp, extendSheafMap_unit]
  apply Φ.presheafFiber_hom_ext
  intro U y
  rw [← Category.assoc, Φ.toPresheafFiber_presheafFiberCompIso_hom_app E U y F.obj,
    Φ.toPresheafFiber_naturality]
  exact (adj).homEquiv_naturality_right_square (Φ.toPresheafFiber U y F.obj)
    (semilinearStalkMap h v Φ) (v.hom.app (op U)) (Φ.toPresheafFiber U y G.obj)
    (ModuleCat.hom_ext (LinearMap.ext fun x ↦ semilinearStalkMap_germ h v Φ y x))

end DimensionGrowth.EtaleLinearHom
