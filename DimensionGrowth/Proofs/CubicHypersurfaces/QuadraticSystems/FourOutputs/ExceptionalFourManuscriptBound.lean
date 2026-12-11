/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityManuscriptOrthogonality
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourProjective

/-! The exceptional four-output count over a fixed number field via geometric orthogonality on the
original endpoint open. -/
public noncomputable section
namespace DimensionGrowth.ExceptionalFour
open EllipticArtinSchreier

/-- The sharp projective count for the exceptional four-output system uses
only the hyperplane complement in `Claim.nonsplitOrthogonality`. All rank and trace hypotheses use
one geometric realization. -/
theorem sharpOfManuscriptOrthogonality (good : Claim.goodReduction) (base : EtaleData) (ι : Coeff →+* ℂ)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι))
    (betti : Claim.uniformBetti (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) :
    Claim.exceptionalFourOutputModel :=
  sharpOfGroundRows good (geometricNonoppositeRows_of_openOrthogonality _
    (EndpointOrthogonality.manuscriptNonsplitOrthogonality base ι curves trace betti) fourier (geometricRanks_fibre base ι) 14)

end DimensionGrowth.ExceptionalFour
