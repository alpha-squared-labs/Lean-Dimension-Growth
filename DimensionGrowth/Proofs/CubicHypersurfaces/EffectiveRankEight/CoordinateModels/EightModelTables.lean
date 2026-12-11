/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointRows
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointPairTrace
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryNonoppositeRows
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreNonoppositeRows
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryReduction

/-! The two eight-variable tables of the eight-variable endpoint estimates for one common
realization of geometric compactly supported cohomology. -/

public noncomputable section
namespace DimensionGrowth

theorem eightModel_rows_of_fourierSupport (E : EtaleData) (fourier : Claim.fourierSupport E)
    (trace : Claim.traceAndWeights E) (betti : Claim.uniformBetti E) : EightModelNonoppositeRows :=
  eightModelRows_of_tables segreNonopposite_quarter fiveTernaryNonopposite_quarter
    (trilinear_nonoppositeRows E fourier trace betti) (fiveTernary_nonoppositeRows E fourier trace betti)

/-- The `Claim.ternaryQuadricsOrRankOneSection` projective bound in every vertex dimension. The Fourier
supports, traces and uniform Betti bounds refer to the same families. -/
theorem ternaryQuadricsOrRankOneSection_of_fourierSupport (E : EtaleData)
    (fourier : Claim.fourierSupport E) (trace : Claim.traceAndWeights E) (betti : Claim.uniformBetti E)
    (six : Claim.sixIndependentTernaryQuadrics) (good : Claim.goodReduction)
    (budget : Claim.arithmeticDisplacementBudget) (diff : Claim.twoPrimeDifference) :
    Claim.ternaryQuadricsOrRankOneSection :=
  ternaryQuadricsOrRankOneSection_of_fiveAndRankOne six
    (eightModel_sharp_of_nonopposite good budget diff (eightModel_rows_of_fourierSupport E fourier trace betti))

end DimensionGrowth
