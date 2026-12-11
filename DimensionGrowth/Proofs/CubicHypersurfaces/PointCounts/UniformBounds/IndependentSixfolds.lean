/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.IndependentFivefolds
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.WeakCubicPointCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sixfolds.SixfoldShortSpaces
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeProductDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldBase
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.IndependentCubicSurfaces
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sixfolds.SixfoldParentlessCount

/-! Cubic sixfolds and arbitrary cones on bases of dimension at most four. -/

public noncomputable section
namespace DimensionGrowth

theorem sixfoldWeakPointBounds_proved : SixfoldWeakPointBounds := by
  intro K _ _ ε hε
  simpa only [Nat.cast_ofNat,show (8-2+1/6:ℝ) = 37/6 by norm_num] using
    weakProjectiveCubic_count K 8 (by decide) ε hε

/-- All integral cubic sixfolds in their original relative height. -/
theorem cubicSixfolds_proved : Claim.cubicSixfolds :=
  cubicSixfolds_of_weakPoints_and_spaces cubicFivefolds_proved shortFlags_proved cubicSurfaces_proved
    sixfoldWeakPointBounds_proved nonnormalOrPlaneCubicBase_proved threefoldBase_proved conjugateIntersection
    finiteProjection (sixfoldParentlessCount_of_points_and_fibres sixfoldWeakPointBounds_proved sixfoldParentlessFibres)

/-- The point bound in every ambient dimension for cubics with at most six effective variables. -/
theorem basesThroughFour_proved : Claim.basesThroughFour :=
  basesThroughFour_of_shortQuotient coarseCoefficientCutoff_proved nonnormalOrPlaneCubicBase_proved
    surfaceBase_proved threefoldBase_proved cubicFourfolds_proved cubicFivefolds_proved cubicSixfolds_proved
    shortVertexQuotient quotientMonomials latticeMinima boxesAndGrid_proved

end DimensionGrowth
