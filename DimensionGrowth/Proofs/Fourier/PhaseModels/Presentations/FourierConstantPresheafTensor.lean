/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.CategoryTheory.Sites.Modules.ModuleSheavesAsConstantRingModules
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-! Tensor products over a constant presheaf of rings, in the two coefficient
presentations used by the finite Fourier integral. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open scoped MonoidalCategory TensorProduct CategoryTheory.Prod
namespace DimensionGrowth.Fourier
universe u
variable {C : Type u} [SmallCategory C] (R : Type u) [CommRing R]
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "O₀" => (Functor.const Cᵒᵖ).obj (CommRingCat.of R)
local notation "M" => Stacks.PresheafOfModules.ofFunctor (C := C) R
local notation "T" => Functor.uncurry.obj (PresheafOfModules.tensorBifunctor (O₀))

/-- A pointwise tensor over the constant ring is unchanged when the
presheaves are read as modules over the constant presheaf of rings. -/
def constantPresheaf_tensorIso (F G : Cᵒᵖ ⥤ ModuleCat.{u} R) :
    (M).obj (F ⊗ G) ≅ (T).obj ((M).obj F, (M).obj G) := by
  apply PresheafOfModules.isoMk (fun _ => Iso.refl _)

/-- The comparison commutes with both presheaf morphisms. -/
theorem constantPresheaf_tensorIso_natural {F F' G G' : Cᵒᵖ ⥤ ModuleCat.{u} R} (f : F ⟶ F') (g : G ⟶ G') :
    (M).map (f ⊗ₘ g) ≫ (constantPresheaf_tensorIso R F' G').hom =
      (constantPresheaf_tensorIso R F G).hom ≫ (T).map ((M).map f ×ₘ (M).map g) := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  change (TensorProduct.map (f.app U).hom (g.app U).hom : F.obj U ⊗[R] G.obj U →ₗ[R] _) = _
  apply TensorProduct.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rfl

end DimensionGrowth.Fourier
