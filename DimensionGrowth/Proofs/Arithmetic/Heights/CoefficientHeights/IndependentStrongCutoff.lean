/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.StrongCoefficientReduction
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.FiniteFieldPlaneCurveCount
import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.LocalSmithGain
import DimensionGrowth.Proofs.Arithmetic.Divisibility.MinorProductUpper
import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.NumberFieldPrimeEstimates
import DimensionGrowth.Proofs.Arithmetic.Divisibility.PrimeToSpecifiedMinors
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedTernary
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.RuledCubicSurface

/-! The strong coefficient cutoff over each fixed number
field. The higher-degree components of the auxiliary cut and the proper
polar cuts for short tangent directions use the degree-uniform affine
curve count. Repeated lines use the projective count on the curve of
directions. Both bounds are available in the original coordinates. -/

public noncomputable section
namespace DimensionGrowth

/-- At coefficient height at least B^(19/25), all geometrically integral
cubics in at least four coordinates satisfy the projective dimension
growth estimate of the strong coefficient-height cutoff, uniformly in their coefficients. -/
theorem strongCoefficientCutoff_proved : Claim.strongCoefficientCutoff := by
  have other : Claim.otherPrimesGain :=
    ⟨weightedMinorProductUpper, primeToSpecifiedMinorLower numberFieldPrimeEstimates publishedCover.2⟩
  exact curveCountingInput_proved.strongCoefficientCutoff_of_lowCurves
    nonnormalOrPlaneCubicBase_proved affineRuledCubic_proved other localSmithGain
    numberFieldPrimeEstimates retainedTernaryRestriction ruledSurfaceGeometry
    (fun K _ _ ↦ ordinaryLowCurveEstimate_proved other localSmithGain K)

end DimensionGrowth
