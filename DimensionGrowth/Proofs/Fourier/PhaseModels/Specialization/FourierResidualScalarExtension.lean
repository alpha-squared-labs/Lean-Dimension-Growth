/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierInducedPermutationClass
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveScalarRanks
public import TauCeti.RepresentationTheory.BaseChange

/-! Extending the residual coefficient field and then forgetting it gives
the original representation with multiplicity the field degree. -/

public noncomputable section
open CategoryTheory MonoidalCategory Module TauCeti
open scoped MonoidAlgebra TensorProduct Classical
namespace DimensionGrowth.Fourier

variable {R G : Type} [Field R] [Group G] [Finite G]

omit [Finite G] in
/-- Equivalent actions on different models of the fibre have the same exact class. -/
theorem residualClass_of_equiv (A B : FDRep R G) (e : Representation.Equiv A.ρ B.ρ) :
    residualClass A = residualClass B := by
  let := Module.Finite.of_restrictScalars_finite R R[G] (Representation.asModule A.ρ)
  let := Module.Finite.of_restrictScalars_finite R R[G] (Representation.asModule B.ρ)
  exact ExactK0.of_congr (Representation.asModuleLinearEquivOfEquiv e).toFGModuleCatIso

/-- The class of a trivial action on a finite vector space is its dimension times the unit. -/
theorem residualClass_trivial (V : Type) [AddCommGroup V] [Module R V] [Module.Finite R V] :
    residualClass (FDRep.of (Representation.trivial R G V)) =
      (finrank R V : ExactK0 (finiteModulesExactStructure R[G])) := by
  let X := Σ _ : Fin (finrank R V), PUnit.{1}
  let b := (Module.finBasis R V).reindex (Equiv.sigmaPUnit _).symm
  let e : (Representation.ofMulAction R G X).Equiv (Representation.trivial R G V) :=
    .mk ((MonoidAlgebra.coeffLinearEquiv R).trans b.repr.symm) fun g ↦ by
      ext x
      simp [Representation.ofMulAction_single, show g • x = x by rcases x with ⟨i,⟨⟩⟩; rfl]
  rw [show residualClass (FDRep.of (Representation.trivial R G V)) = permK0 R G X from
    (permK0_eq_of_equiv R X _ e).symm, permK0_sigma_fin, permK0_of_subsingleton,
    ← exactK0_one_eq_of_trivial]
  simp

/-- Forgetting a coefficient extension identifies the action on the tensor product
with the diagonal action whose coefficient factor is trivial. -/
theorem residualClass_restrict_baseChange (S : Type) [Field S] [Algebra R S]
    [Module.Finite R S] (A : FDRep R G) :
    residualClass (FDRep.of (residualRestrictScalars R (Representation.baseChange S A.ρ))) =
      finrank R S • residualClass A := by
  let B := FDRep.of (Representation.trivial R G S)
  have e : (residualRestrictScalars R (Representation.baseChange S A.ρ)).Equiv (B ⊗ A : FDRep R G).ρ :=
    .mk (LinearEquiv.refl R _) fun g ↦ by
      apply TensorProduct.ext'
      intro s v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.refl_apply, FDRep.tensor_ρ]
      change (Representation.baseChange S A.ρ g) (s ⊗ₜ[R] v) = s ⊗ₜ[R] A.ρ g v
      rw [Representation.baseChange_apply, LinearMap.baseChange_tmul]
  rw [residualClass_of_equiv (FDRep.of (residualRestrictScalars R (Representation.baseChange S A.ρ))) (B ⊗ A : FDRep R G) e,
    show residualClass (B ⊗ A : FDRep R G) = residualClass B * residualClass A from
      (of_asModule_mul_of_asModule B A).symm, residualClass_trivial]
  simp [nsmul_eq_mul]

end DimensionGrowth.Fourier
