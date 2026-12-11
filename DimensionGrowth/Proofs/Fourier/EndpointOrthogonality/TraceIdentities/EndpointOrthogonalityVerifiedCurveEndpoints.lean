/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProperCurveInput
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityManuscriptOrthogonality
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOpenOrthogonality
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointCoverAmplitude

/-! The numerical open-endpoint and four-normal estimates with proper curve
base change discharged by Stacks 0A59. -/
public noncomputable section
namespace DimensionGrowth
open EllipticArtinSchreier

theorem EndpointOrthogonality.manuscriptOrthogonality_of_traceAndBetti (base : EtaleData) (ι : Coeff →+* ℂ)
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι))
    (betti : Claim.uniformBetti (base.withGeometricRanks ι)) :
    EndpointOrthogonality.OpenEndpointOrthogonality (base.withGeometricRanks ι) :=
  EndpointOrthogonality.manuscriptNonsplitOrthogonality base ι EndpointOrthogonality.properCurveBaseChange trace betti

theorem fourNormalSingle_of_traceAndBetti (base : EtaleData) (ι : Coeff →+* ℂ)
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι))
    (betti : Claim.uniformBetti (base.withGeometricRanks ι)) : Claim.fourNormalSingle :=
  fourNormalSingle_of_locallyClosedSources base ι EndpointOrthogonality.properCurveBaseChange trace betti

end DimensionGrowth
