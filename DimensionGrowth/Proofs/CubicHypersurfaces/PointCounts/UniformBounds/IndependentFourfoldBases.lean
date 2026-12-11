/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldGoodSections
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldBaseCount
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.AuxiliaryCovers
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeProductDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodCubicSurface
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.IndependentCubicSurfaces
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeSurfaceCount
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankThreeConic
import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibility
import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.ResidualPencilCount
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.RuledCubicSurface
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceBase
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldBaseWeights

/-! The surface-parameter input shared by the low effective-rank
and fourfold cases. All changes of coordinates act in the original
relative height or have a uniform bound supplied by the projection. -/

public noncomputable section
namespace DimensionGrowth

/-- The contribution of good short three-space sections to the cubic fourfold count. -/
theorem goodFourfoldSections_proved : goodFourfoldSectionEstimate :=
  goodFourfoldSections_of_surfaceEstimate
    (goodCubicSurface_of_curves surfaceAndConicCovers projectiveCurvePointBounds_proved residualConics
      (goodSurfaceLines_of_ruledGeometry ruledSurfaceGeometry) (cubicSurfaceConicGeometry_of_projection finiteProjection))

/-- The point bound for a cone over a cubic surface with an arbitrary vertex follows from the
cubic threefold estimate, the independent high-coefficient cutoff, and the short quotient. -/
theorem surfaceBase_proved : Claim.surfaceBase :=
  surfaceBase_of_shortQuotient nonnormalOrPlaneCubicBase_proved coarseCoefficientCutoff_proved
    shortVertexQuotient cubicSurfaces_proved cubicThreefolds_proved latticeMinima quotientMonomials

/-- The cubic fourfold count uses the fixed-degree estimate for surfaces in its bad sections. -/
theorem cubicFourfolds_proved : Claim.cubicFourfolds :=
  cubicFourfolds_of_surfaceBounds conjugateIntersection finiteProjection nonnormalOrPlaneCubicBase_proved
    surfaceBase_proved fixedDegreeIntegralSurface_count goodFourfoldSections_proved

/-- The point bound for a cone over a cubic threefold with arbitrary vertex dimension, including
original quotient frames with two large vertex minima. -/
theorem threefoldBase_proved : Claim.threefoldBase :=
  threefoldBase_of_linearCount threefoldBase_longLinearCount shortVertexQuotient surfaceBase_proved
    cubicFourfolds_proved cubicThreefolds_proved nonnormalOrPlaneCubicBase_proved coarseCoefficientCutoff_proved
    quotientMonomials boxesAndGrid_proved latticeMinima resultantCount

end DimensionGrowth
