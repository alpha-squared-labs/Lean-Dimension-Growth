/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricCompactRanks
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointReducedDimension
import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactAmplitude

/-! Cohomological dimension on the scalar incidence used in `Claim.fourNormalSingle`. -/

@[expose] public noncomputable section
open CategoryTheory Module
namespace DimensionGrowth
open EllipticArtinSchreier

theorem geometricPolynomialCompactModule_above_dimension {k : Type} [Field k] [Fintype k] {n d i : ℕ}
    (S : Set (Vec (Alg k) n)) (P : Poly (Alg k) n) (size : ∃ b, complexity S b)
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (dim : dimAtMost S d)
    (high : 2*d < i) : Limits.IsZero (geometricPolynomialCompactModule S P size odd ι ψ i) := by
  classical
  unfold geometricPolynomialCompactModule
  split
  · split
    · exact OpenPhaseModel.compactModule_above_dimension _ odd ι ψ (affineDim_le_of_dimAtMost dim) high
    · exact ConstructiblePhaseModel.compactModule_above_dimension _ odd ι ψ (affineDim_le_of_dimAtMost dim) high
  · exact Limits.isZero_zero _

theorem Endpoint.geometricRanks_reduced_above_dimension {k : Type} [Field k] [Fintype k]
    {n f t d i : ℕ} (E : Endpoint k n f t) (h l : Vec k n) (pair : Bool)
    (mask : ∃ b, complexity E.openSet b) (base : EtaleData) (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (dim : dimAtMost ((E.reduced h l pair).domain 0) d)
    (high : 2*d < i) : (base.withGeometricRanks ι).rank (E.reduced h l pair) ψ 0 i = 0 := by
  rw [E.geometricRanks_reducedScalar h l pair mask base odd ι ψ i]
  have zero : Limits.IsZero (E.reducedScalarCompactModule h l pair mask odd ι ψ i) :=
    geometricPolynomialCompactModule_above_dimension _ _ _ odd ι ψ dim high
  have := ModuleCat.isZero_iff_subsingleton.mp zero
  exact finrank_zero_of_subsingleton

end DimensionGrowth
