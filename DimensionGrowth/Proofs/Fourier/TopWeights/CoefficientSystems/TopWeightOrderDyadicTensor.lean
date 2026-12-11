/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiCharacterOrderRationalization
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightCharacterMonodromyMatrices

/-! The natural dyadic rationalization of every character-order module,
including its torsion, commutes with all morphisms of the original module. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "E" => ↥(characterCoefficientField ι ψ)
local notation "res" => ModuleCat.restrictScalars.{1} (algebraMap ℤ_[2] (O))
local notation "fieldRes" => ModuleCat.restrictScalars.{1} (algebraMap ℚ_[2] (E))
local notation "rat" => ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[2] ℚ_[2])
local notation "frac" => ModuleCat.extendScalars.{0,0,1} (orderToCharacterField ι ψ)
local instance : Algebra (O) (E) := (orderToCharacterField ι ψ).toAlgebra
local instance : IsScalarTower ℤ_[2] (O) (E) := IsScalarTower.of_algebraMap_eq' rfl
local instance : Algebra.IsPushout ℤ_[2] ℚ_[2] (O) (E) := ⟨characterOrder_isBaseChange ι ψ⟩
local instance (M : ModuleCat.{1} (O)) : Module ℤ_[2] M := Module.compHom _ (algebraMap ℤ_[2] (O))
local instance (M : ModuleCat.{1} (O)) : IsScalarTower ℤ_[2] (O) M := IsScalarTower.of_compHom _ _ _

/-- Rationalization after restriction from the order equals restriction
after extension to its fraction field, naturally in the order module. -/
@[expose] def characterOrderDyadicTensorIso : (res) ⋙ (rat) ≅ (frac) ⋙ (fieldRes) := by
  let e (M : ModuleCat.{1} (O)) := (Algebra.IsPushout.cancelBaseChange ℤ_[2] ℚ_[2] (O) (E) M).symm
  let v (M : ModuleCat.{1} (O)) : ((res) ⋙ (rat)).obj M ≃ₗ[ℚ_[2]] ((frac) ⋙ (fieldRes)).obj M := {
    toFun := e M
    invFun := (e M).symm
    left_inv := (e M).left_inv
    right_inv := (e M).right_inv
    map_add' := (e M).map_add
    map_smul' a z := by
      change (e M) (a • z) = algebraMap ℚ_[2] (E) a • (e M) z
      rw [map_smul,algebraMap_smul] }
  refine NatIso.ofComponents (fun M ↦ (v M).toModuleIso) ?_
  intro M N f
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  change e N (1 ⊗ₜ[ℤ_[2]] f.hom m) = (f.hom.baseChange (E)) (e M (1 ⊗ₜ[ℤ_[2]] m))
  simp only [e,Algebra.IsPushout.cancelBaseChange_symm_tmul,LinearMap.baseChange_tmul]

end DimensionGrowth.Deligne
