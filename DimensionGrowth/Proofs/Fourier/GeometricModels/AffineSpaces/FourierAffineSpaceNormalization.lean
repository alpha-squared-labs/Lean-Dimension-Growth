/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyCohomologyBound
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteProjectionDimension

/-! Noether normalization reduces the affine input of `Claim.fourierSupport` to the ordinary
étale dimension of positive-dimensional standard affine spaces. -/

@[expose] public noncomputable section
open AlgebraicGeometry
namespace DimensionGrowth
open scoped EtaleCompactSections.BoundaryCoefficients

/-- The affine-space bounds through degree d imply the affine bound on
every finite-type chart of dimension at most d over a separably closed field. -/
theorem fourierAffineSchemeDimension_of_affineSpace {K : Type} [Field K] [IsSepClosed K] (d : ℕ)
    (spaces : ∀ i, 0 < i → i ≤ d →
      (Spec (.of (MvPolynomial (Fin i) K))).etaleCohomologicalDimension ≤ i) 
    (Y : Scheme.{0}) [IsAffine Y] (f : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (dim : topologicalKrullDim Y ≤ d) : Y.etaleCohomologicalDimension ≤ d := by
  obtain ⟨i,le,π,fin,_⟩ := EtaleNearbyCycles.finiteProjection_to_affineSpace f d dim
  have bound : (Spec (.of (MvPolynomial (Fin i) K))).etaleCohomologicalDimension ≤ i := by
    cases i with
    | zero => exact (EtaleNearbyCycles.affineZeroSpace_cohomologicalDimension K).le
    | succ j => exact spaces _ (Nat.succ_pos _) le
  exact (fourierFiniteProjection_cohomologicalDimension π).trans (bound.trans (by exact_mod_cast le))

end DimensionGrowth
