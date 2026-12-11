/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryOpenPairRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryOpenPrimeBox

/-! The six independent ternary quadrics on the endpoint open of nonzero normal coordinates. -/
public noncomputable section
namespace DimensionGrowth
open EllipticArtinSchreier

/-- The sharp estimate for the original relative projective height,
uniform over each fixed number field, in all ambient dimensions. -/
theorem sixIndependentTernaryQuadrics_of_openEndpoints (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : EndpointOrthogonality.OpenEndpointOrthogonality (base.withGeometricRanks ι))
    (endpoint : Claim.endpointInjection) (budget : Claim.arithmeticDisplacementBudget)
    (top : Claim.topDegreeTwists) (gauss : Claim.quadraticAndScalarSums)
    (good : Claim.goodReduction) (difference : Claim.twoPrimeDifference) : Claim.sixIndependentTernaryQuadrics := by
  obtain ⟨p,b,C,S,pos,_,rows⟩ := sixTernary_openRowsWithSingle base ι orth endpoint top
  intro K _ _ n
  exact sixTernary_sharpOfPrimeBox good K n
    (sixTernary_openPrimeBox_of_rows budget difference gauss p b sixTernaryOpenTable C S pos
      sixTernary_openQuarter rows K n)

end DimensionGrowth
