/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerTwistedSupportComplexity
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierReferenceInput

/-! Support in the original joint parameter and frequency coordinates for
the public realization, with the top-degree affine-span estimate. -/
public section
namespace DimensionGrowth.Fourier

/-- The sign summand on the original mask is controlled by the ordinary
support on the square-root cover, at unchanged parameters and frequencies. -/
theorem quadraticTwistSupport_of_referenceFourier (plain : Claim.fourierSupport referenceEtale) :
    Claim.quadraticTwistSupport referenceEtale :=
  quadraticTwistSupport_of_topAlternatives referenceEtale plain referenceEtale_fourier
    (geometricRanks_kummerTopAlternatives referenceEtaleSeed geometricCoefficientEmbedding
      (kummerTopCompactComparison geometricCoefficientEmbedding))

/-- The established ordinary Fourier support theorem combined with the
square-root comparison gives the full twisted support unconditionally. -/
theorem referenceEtale_quadraticTwistSupport : Claim.quadraticTwistSupport referenceEtale :=
  quadraticTwistSupport_of_referenceFourier
    (geometricRanks_fourierSupport_of_perverseFourier referenceEtaleSeed geometricCoefficientEmbedding referenceEtale_fourier)

/-- The same complexity budget controls the joint loci in every dimension
stratum and cohomological degree, for arbitrary bounded quadratic units. -/
theorem referenceEtale_twistedJointRankComplexity : twistedJointRankComplexity referenceEtale :=
  (geometricRanks_quadraticTwistSupport_iff_jointComplexity referenceEtaleSeed geometricCoefficientEmbedding).mp
    referenceEtale_quadraticTwistSupport

end DimensionGrowth.Fourier
