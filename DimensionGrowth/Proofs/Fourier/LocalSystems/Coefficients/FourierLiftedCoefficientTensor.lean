/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.ConstantRingedSite
public import StacksFrontier.Algebra.Category.ModuleCat.Monoidal.LargeUniverse
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-! Changing to the lifted coefficient ring preserves the pointwise tensor
of the actual large modules on the étale site. -/
public noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory Stacks.EtaleCohomology
open scoped MonoidalCategory TensorProduct CategoryTheory.Prod
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] RingHomInvPair.of_ringEquiv
variable (Λ : Type) [CommRing Λ]
local notation "F" => (uliftScalars.{0,0} Λ).functor
local notation "e" => (ULift.ringEquiv : ULift.{1} Λ ≃+* Λ)

local instance : RingHomInvPair (e).toRingHom (e).symm.toRingHom := RingHomInvPair.of_ringEquiv (e)
local instance : RingHomInvPair (e).symm.toRingHom (e).toRingHom := RingHomInvPair.of_ringEquiv_symm (e)

private def forgetLift (M : ModuleCat.{1} Λ) : LinearEquiv (e).toRingHom (σ' := (e).symm.toRingHom) ((F).obj M) M where
  toEquiv := Equiv.refl _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The two coefficient rings have the same balanced tensors, via the map
which is the identity on each pure tensor. -/
def coefficient_tensorIso (M N : ModuleCat.{1} Λ) :
    (F).obj M ⊗ (F).obj N ≅ (F).obj (M ⊗ N) :=
  ((TensorProduct.congr (forgetLift Λ M) (forgetLift Λ N)).trans
    (forgetLift Λ (M ⊗ N)).symm).toModuleIso

/-- The coefficient change intertwines both arguments of the tensor bifunctor. -/
def coefficient_tensorPairIso :
    (F).prod (F) ⋙ tensor _ ≅ tensor (ModuleCat.{1} Λ) ⋙ (F) :=
  NatIso.ofComponents (fun X => coefficient_tensorIso Λ X.1 X.2) (fun {X Y} f => by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext' (R := ULift.{1} Λ)
    intro x y
    rfl)

end DimensionGrowth.Fourier
