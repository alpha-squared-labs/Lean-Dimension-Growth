/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightPadicStalkMatrices
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiCharacterOrderRationalization
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyFractionAction

/-! Matrices of the arithmetic action in the finite character field. The
integral orbit maps control restriction of scalars to the dyadic field. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Matrix
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 440000

/-- The given action, written in a basis of its coefficient-field module. -/
@[expose] def monodromyMatrixRepresentation {L Γ : Type*} [Field L] [Group Γ]
    (A : Action (ModuleCat.{1} L) Γ) {r : ℕ} (v : Module.Basis (Fin r) L A.V) :
    Γ →* GL (Fin r) L :=
  ((LinearMap.toMatrixAlgEquiv v).toMonoidHom.comp ((ModuleCat.endRingEquiv A.V).toMonoidHom.comp A.ρ)).toHomUnits

theorem monodromyMatrixRepresentation_charpoly {L Γ : Type*} [Field L] [Group Γ]
    (A : Action (ModuleCat.{1} L) Γ) [Module.Finite L A.V] {r : ℕ} (v : Module.Basis (Fin r) L A.V) (g : Γ) :
    ((monodromyMatrixRepresentation A v g).val).charpoly = ((A.ρ g).asHom.hom).charpoly :=
  LinearMap.charpoly_toMatrix _ v

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (A : Action (ModuleCat.{1} (characterOrder ι ψ)) Γ)
    [TopologicalSpace A.V] [CompactSpace A.V] [T2Space A.V] [IsTopologicalAddGroup A.V]
local notation "O" => ↥(characterOrder ι ψ)
local notation "Kχ" => ↥(characterCoefficientField ι ψ)
local notation "Q" => orderToCharacterField ι ψ
local notation "B" => ((ModuleCat.extendScalars.{0,0,1} (Q)).mapAction Γ).obj A
local instance : Algebra (O) (Kχ) := (Q).toAlgebra
local instance : IsScalarTower ℤ_[2] (O) (Kχ) := IsScalarTower.of_algebraMap_eq' rfl
local instance : Module ℤ_[2] A.V := Module.compHom _ (algebraMap ℤ_[2] (O))
local instance : IsScalarTower ℤ_[2] (O) A.V := IsScalarTower.of_compHom _ _ _

/-- Continuity of the rationalized matrices for the original order
action. The integral module may have torsion. -/
theorem characterMonodromyMatrices_continuous
    [ContinuousSMul ℤ_[2] A.V] (orbit : ∀ m : A.V, Continuous fun g ↦ (A.ρ g).asHom.hom m)
    {d r : ℕ} (b : Module.Basis (Fin d) ℚ_[2] (Kχ)) (v : Module.Basis (Fin r) (Kχ) (B).V) :
    Continuous (restrictScalarsRep b (monodromyMatrixRepresentation (B) v)) := by
  let : IsLocalization (Algebra.algebraMapSubmonoid (O) (nonZeroDivisors ℤ_[2])) (Kχ) :=
    characterField_isLocalization ι ψ
  let V := TensorProduct (O) (Kχ) A.V
  let f := (TensorProduct.mk (O) (Kχ) A.V 1).restrictScalars ℤ_[2]
  have : IsLocalizedModule (nonZeroDivisors ℤ_[2]) f :=
    IsLocalizedModule.restrictScalars _ _
  let u (g : Γ) := ((A.ρ g).asHom.hom).restrictScalars ℤ_[2]
  let ρ : Γ →* Module.End (Kχ) V := (ModuleCat.endRingEquiv (B).V).toMonoidHom.comp (B).ρ
  exact rationalStalk_continuousRestriction f u orbit b v ρ (fun _ _ ↦ rfl)

end DimensionGrowth.Deligne
