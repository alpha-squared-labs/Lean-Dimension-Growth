/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleStalkGalois
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import TauCeti.CategoryTheory.Sites.Point.ComposeAndSheafify

/-! Extension of scalars on étale module sheaves commutes with every geometric
specialization, including the action of a closed-point or generic-point
automorphism. The tensor product in the comparison uses the original stalk. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleLinearHom

variable {S : Scheme.{0}} {R L : Type} [CommRing R] [CommRing L]
variable {Φ Ψ : GrothendieckTopology.Point.{0} S.smallEtaleTopology}

/-- Changing the point commutes with applying a functor preserving filtered
colimits of modules. On a representative this follows from functoriality. -/
theorem moduleFibreComp_pointMap (E : ModuleCat.{0} R ⥤ ModuleCat.{0} L)
    [PreservesFilteredColimitsOfSize.{0,0} E] (P : S.Etaleᵒᵖ ⥤ ModuleCat.{0} R) (u : Φ ⟶ Ψ) :
    u.presheafFiber.app (P ⋙ E) ≫ (Φ.presheafFiberCompIso E).hom.app P =
      (Ψ.presheafFiberCompIso E).hom.app P ≫ E.map (u.presheafFiber.app P) := by
  apply Ψ.presheafFiber_hom_ext
  intro X x
  rw [← Category.assoc, AffineEtaleStalk.pointMap_germ, Φ.toPresheafFiber_presheafFiberCompIso_hom_app,
    ← Category.assoc, Ψ.toPresheafFiber_presheafFiberCompIso_hom_app, ← E.map_comp,
    AffineEtaleStalk.pointMap_germ]

variable (h : R →+* L) (F : Sheaf S.smallEtaleTopology (ModuleCat.{0} R))
local notation "E" => (ModuleCat.extendScalars h : ModuleCat R ⥤ ModuleCat L)
local notation "J" => Scheme.smallEtaleTopology S
local notation "T" => Functor.obj (Sheaf.composeAndSheafify J E) F

/-- The stalk of the scalar-extended sheaf, as a module over the target ring. -/
def extendScalarsStalk (Φ : GrothendieckTopology.Point.{0} S.smallEtaleTopology) :
    (Φ.sheafFiber (A := ModuleCat.{0} L)).obj T ≅ (E).obj (Φ.sheafFiber.obj F) :=
  (Φ.composeAndSheafifyCompSheafFiberIso E).app F

set_option backward.isDefEq.respectTransparency false in
theorem extendScalarsStalk_pointMap (u : Φ ⟶ Ψ) :
    u.sheafFiber.app T ≫ (extendScalarsStalk h F Φ).hom =
      (extendScalarsStalk h F Ψ).hom ≫ (E).map (u.sheafFiber.app F) := by
  let P := F.obj ⋙ E
  let η := toSheafify J P
  apply (cancel_epi (Ψ.presheafFiber.map η)).mp
  change Ψ.presheafFiber.map η ≫ u.presheafFiber.app (sheafify J P) ≫
    (Φ.composeAndSheafifyCompSheafFiberIso E).hom.app F = Ψ.presheafFiber.map η ≫
    (Ψ.composeAndSheafifyCompSheafFiberIso E).hom.app F ≫
    (E).map (u.presheafFiber.app F.obj)
  rw [← Category.assoc, u.presheafFiber.naturality η, Category.assoc]
  rw [Φ.presheafFiber_map_toSheafify_composeAndSheafifyCompSheafFiberIso_hom_app E F,
    ← Category.assoc, Ψ.presheafFiber_map_toSheafify_composeAndSheafifyCompSheafFiberIso_hom_app E F]
  exact moduleFibreComp_pointMap E F.obj u

open scoped TensorProduct ChangeOfRings

variable (R L) [Algebra R L]

/-- The concrete scalar-extended module uses the specified algebra structure
on the coefficient ring. -/
def extendScalarsTensor (M : ModuleCat.{0} R) :
    ↑((ModuleCat.extendScalars.{0,0,0} (algebraMap R L)).obj M) ≃ₗ[L] L ⊗[R] M := by
  let C := (ModuleCat.restrictScalars (algebraMap R L)).obj (ModuleCat.of L L)
  have : IsScalarTower R L C := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let c : C ≃ₗ[L] L := LinearEquiv.refl L L
  exact TensorProduct.AlgebraTensorModule.congr c (LinearEquiv.refl R M)

theorem extendScalarsTensor_tmul (M : ModuleCat.{0} R) (a : L) (v : M) :
    extendScalarsTensor R L M (a ⊗ₜ[R,algebraMap R L] v) = a ⊗ₜ[R] v := rfl

theorem extendScalarsTensor_map {M N : ModuleCat.{0} R} (f : M ⟶ N)
    (x : (ModuleCat.extendScalars.{0,0,0} (algebraMap R L)).obj M) :
    extendScalarsTensor R L N ((ModuleCat.extendScalars (algebraMap R L)).map f x) =
      f.hom.baseChange L (extendScalarsTensor R L M x) := by
  let extension := ModuleCat.extendScalars.{0,0,0} (algebraMap R L)
  let p : extension.obj M ⟶ ModuleCat.of L (L ⊗[R] N) :=
    extension.map f ≫ ModuleCat.homEquiv.symm (extendScalarsTensor R L N).toLinearMap
  let q : extension.obj M ⟶ ModuleCat.of L (L ⊗[R] N) :=
    ModuleCat.homEquiv.symm ((f.hom.baseChange L).comp (extendScalarsTensor R L M).toLinearMap)
  have eq : p = q := ModuleCat.ExtendScalars.hom_ext (fun _ ↦ rfl)
  exact ConcreteCategory.congr_hom eq x

/-- The geometric stalk written as the usual tensor product of its original
module with the coefficient ring. -/
def tensorStalk (Φ : GrothendieckTopology.Point.{0} S.smallEtaleTopology) :
    ↑(Φ.sheafFiber.obj ((Sheaf.composeAndSheafify J
      (ModuleCat.extendScalars.{0,0,0} (algebraMap R L))).obj F)) ≃ₗ[L]
      L ⊗[R] ↑((Φ.sheafFiber (A := ModuleCat R)).obj F) :=
  (extendScalarsStalk (algebraMap R L) F Φ).toLinearEquiv.trans (extendScalarsTensor R L _)

theorem tensorStalk_pointMap (u : Φ ⟶ Ψ)
    (v : (Ψ.sheafFiber (A := ModuleCat L)).obj ((Sheaf.composeAndSheafify J
      (ModuleCat.extendScalars.{0,0,0} (algebraMap R L))).obj F)) :
    tensorStalk R L F Φ ((u.sheafFiber (A := ModuleCat L)).app _ v) =
      (u.sheafFiber.app F).hom.baseChange L (tensorStalk R L F Ψ v) :=
  (congrArg (extendScalarsTensor R L _) (ConcreteCategory.congr_hom
    (extendScalarsStalk_pointMap (algebraMap R L) F u) v)).trans
    (extendScalarsTensor_map R L (u.sheafFiber.app F) _)

end DimensionGrowth.EtaleLinearHom
