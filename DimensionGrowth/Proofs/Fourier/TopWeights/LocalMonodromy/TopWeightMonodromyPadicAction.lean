/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyLimitTopology
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightPadicPrecisionSMul

/-! Joint continuity of the p-adic scalar action on the integral stalk
over the original coefficient order. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] ModuleCat.hasLimitsOfSize

variable {ℓ : ℕ} [Fact ℓ.Prime] {R : Type} [CommRing R] [Algebra ℤ_[ℓ] R]
    (D : ℕᵒᵖ ⥤ ModuleCat.{1} R)

/-- For finite precision modules, restriction of the integral stalk along
the given map from the p-adic integers gives a topological p-adic module. -/
theorem towerLimitTopology_continuousSMul [∀ j, Finite (D.obj j)] :
    letI : TopologicalSpace (limit D : ModuleCat.{1} R) := towerLimitTopology D
    letI := Module.compHom (limit D : ModuleCat.{1} R) (algebraMap ℤ_[ℓ] R)
    ContinuousSMul ℤ_[ℓ] (limit D : ModuleCat.{1} R) := by
  let : TopologicalSpace (limit D : ModuleCat.{1} R) := towerLimitTopology D
  let := Module.compHom (limit D : ModuleCat.{1} R) (algebraMap ℤ_[ℓ] R)
  refine ⟨(towerLimitTopology_continuous_iff D _).mpr fun j ↦ ?_⟩
  let : TopologicalSpace (D.obj j) := ⊥
  have : DiscreteTopology (D.obj j) := ⟨rfl⟩
  let := Module.compHom (D.obj j) (algebraMap ℤ_[ℓ] R)
  have := continuousSMul_finitePadicModule (ℓ := ℓ) (D.obj j)
  have proj : Continuous fun v : (limit D : ModuleCat.{1} R) ↦ (limit.π D j).hom v :=
    (towerLimitTopology_continuous_iff D _).mp continuous_id j
  exact (continuous_fst.smul (proj.comp continuous_snd)).congr
    fun z ↦ ((limit.π D j).hom.map_smul (algebraMap ℤ_[ℓ] R z.1) z.2).symm

end DimensionGrowth.Deligne
