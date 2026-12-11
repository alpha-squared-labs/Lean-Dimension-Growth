/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierReferenceFrequencySupports
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilAssembly
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilTwistedSupports
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilSevenAverage
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilRegularFrequencies

/-! The count for large regular binary pencils. The ordinary normal frequencies use the quadratic-twist
support and the trace and Betti estimates on the same realization.
The seven-dimensional tangent block also uses cancellation on every
radial scale, even on a full two-dimensional exceptional scalar fibre. -/
public noncomputable section
namespace DimensionGrowth.RegularPencil

theorem largeRegularPencil_of_twisted (E : EtaleData) (trace : Claim.traceAndWeights E)
    (betti : Claim.uniformBetti E) (poles : Claim.pencilRows) (seven : Claim.cubicSevenfolds)
    (projection : Claim.projectScalarStrata) (twist : Claim.quadraticTwistSupport E) :
    Claim.largeRegularPencil := by
  have rows := Pencil.smallPairExceptional_of_normalFrequencies
    (Pencil.normalFrequencyBounds_of_twisted E twist trace betti)
  refine largeRegularPencil_of_smallPairs poles seven projection ?_ Pencil.sevenRegularAverage_proved ?_
  · convert rows 7 1 (by decide) (by decide) using 1
    norm_num
  · convert rows 8 2 (by decide) (by decide) using 1
    norm_num

/-- The large regular-pencil inference on a common realization with trace, weight bounds and
uniform Betti estimates. -/
theorem largeRegularPencilInference (E : EtaleData) (trace : Claim.traceAndWeights E)
    (betti : Claim.uniformBetti E) : Inference.largeRegularPencil E :=
  fun poles _ _ _ _ seven projection twist ↦
    largeRegularPencil_of_twisted E trace betti poles seven projection twist

/-- Specializing to the verified arithmetic realization discharges the
finite-field hypotheses, leaving the original sevenfold base alone. -/
theorem largeRegularPencil_of_sevenfolds (seven : Claim.cubicSevenfolds) : Claim.largeRegularPencil :=
  largeRegularPencil_of_twisted referenceEtale Deligne.referenceEtale_traceAndWeights referenceEtale_uniformBetti
    Pencil.pencilRows_proof seven projectScalarStrata Fourier.referenceEtale_quadraticTwistSupport

end DimensionGrowth.RegularPencil
