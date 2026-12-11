/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleModuleTensorPullback
import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleStalkGalois

/-! The tensor comparison on actual small étale stalks is natural in
the site point, including the actions of geometric Galois elements. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory Functor.OplaxMonoidal
open scoped TensorProduct
namespace DimensionGrowth.EtaleLinearHom
open EtaleCompactSections
attribute [local instance] Sheaf.monoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Y : Scheme.{0}} {R : Type} [CommRing R] {Φ Ψ : Y.smallEtaleTopology.Point.{0}}
  (u : Φ ⟶ Ψ) (F G : ModSheaf Y R)

/-- One point morphism acts on a tensor stalk by the two original
point morphisms on its individual coefficient sheaves. -/
theorem sheafTensor_pointMap :
    u.sheafFiber.app (F ⊗ G) ≫ δ Φ.sheafFiber F G =
      δ Ψ.sheafFiber F G ≫ (u.sheafFiber.app F ⊗ₘ u.sheafFiber.app G) := by
  let a := Sheaf.toTensorObj F G
  apply (cancel_epi (Ψ.presheafFiber.map a)).mp
  change Ψ.presheafFiber.map a ≫ u.presheafFiber.app (F ⊗ G).obj ≫ _ = _
  rw [← Category.assoc,u.presheafFiber.naturality a,Category.assoc,Φ.presheafFiber_map_toTensorObj_comp_δ,
    ← Category.assoc,Ψ.presheafFiber_map_toTensorObj_comp_δ]
  apply Ψ.presheafFiber_hom_ext
  intro U x
  rw [← Category.assoc,AffineEtaleStalk.pointMap_germ,Φ.toPresheafFiber_δ,
    ← Category.assoc,Ψ.toPresheafFiber_δ,tensorHom_comp_tensorHom]
  exact congrArg₂ (· ⊗ₘ ·) (AffineEtaleStalk.pointMap_germ u F.obj U x).symm
    (AffineEtaleStalk.pointMap_germ u G.obj U x).symm

/-- A point automorphism acting trivially on the first sheaf and as a
scalar on the second acts by that scalar on the actual tensor stalk. -/
theorem sheafTensor_pointMap_smul (v : Φ ⟶ Φ) (c : R)
    (first : v.sheafFiber.app F = 𝟙 _) (second : ∀ y, v.sheafFiber.app G y = c • y)
    (z : (Φ.sheafFiber (A := ModuleCat.{0} R)).obj (F ⊗ G)) :
    v.sheafFiber.app (F ⊗ G) z = c • z := by
  let e := (Functor.Monoidal.μIso Φ.sheafFiber F G).symm.toLinearEquiv
  apply e.injective
  rw [map_smul]
  have eq := ConcreteCategory.congr_hom (sheafTensor_pointMap v F G) z
  change e (v.sheafFiber.app (F ⊗ G) z) = (v.sheafFiber.app F ⊗ₘ v.sheafFiber.app G) (e z) at eq
  rw [eq,first]
  generalize e z = x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,smul_add,hx,hy]
  | tmul x y =>
    change x ⊗ₜ[R] (v.sheafFiber.app G y) = _
    rw [second,TensorProduct.tmul_smul]

end DimensionGrowth.EtaleLinearHom
