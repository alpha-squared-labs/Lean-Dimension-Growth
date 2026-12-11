/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSmoothPublicRanks
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierReferenceFrequencySupports
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightReferenceSeedDetection

/-! The complete binary and ternary cubic ratio estimate on the reference
realization, including the dimension of the highest-weight support. -/
public section
namespace DimensionGrowth.CubicRatio

theorem cubicRatio_proved : Claim.cubicRatio referenceEtale := by
  have support := geometricRanks_fourierSupport_of_perverseFourier referenceEtaleSeed
    geometricCoefficientEmbedding Fourier.referenceEtale_fourier
  exact cubicRatio_reference support
    (referenceEtale_topWeightDetection support Deligne.referenceEtale_traceAndWeights)

end DimensionGrowth.CubicRatio
