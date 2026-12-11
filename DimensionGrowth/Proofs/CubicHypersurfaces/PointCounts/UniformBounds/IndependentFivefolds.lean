/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.IndependentFourfoldBases
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldShortSpaces
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.AbnormalHyperplanePoints
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.AbnormalInitialSections
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.AuxiliaryCovers
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeProductDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.IndependentCubicSurfaces
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.LineCount
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumSurfaceFlags
import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.ResidualPencilCount
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.RuledCubicSurface
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.ShortCubicSpaces
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFlagCutoff
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortIntegralSections

/-! The short-flag estimate and cubic fivefold count in the original
relative height. The sixfold clause in the short-flag statement takes
the fivefold bound as an explicit argument. -/

public noncomputable section
namespace DimensionGrowth

theorem shortFlags_proved : Claim.shortFlags := by
  apply shortFlags_of_curves_and_exceptions projectiveCurvePointBounds_proved surfaceAndConicCovers
    residualConics cubicSurfaces_proved lineCount ruledSurfaceGeometry
  apply shortFlagExceptions_of_minimumFlags latticeMinima
  · intro K _ _ η hη
    apply minimumFlagExceptions_of_regularSections fivefoldFlag_indices.1 fivefoldFlag_indices.2
    exact regularMinimumExceptions_of_abnormal latticeMinima K 0 hη
      (abnormalHyperplanePoints_at_cutoff K 4 (by decide) hη (cubicFourfolds_proved K 6 η hη))
      (abnormalInitial_ambient_empty K 6 η)
  · intro K _ _ η hη fivefold
    apply minimumFlagExceptions_of_regularSections sixfoldFlag_indices.1 sixfoldFlag_indices.2
    exact regularMinimumExceptions_of_abnormal latticeMinima K 1 hη
      (abnormalRankSix_at_cutoff cubicSurfaces_proved cubicFourfolds_proved K hη)
      (abnormalHyperplanePoints_at_cutoff K 5 (by decide) hη (fivefold 7 η hη))

/-- All integral cubic fivefolds, including arbitrary embeddings and
geometrically reducible varieties. The constant is uniform in the variety. -/
theorem cubicFivefolds_proved : Claim.cubicFivefolds :=
  cubicFivefolds_of_shortFlags shortFlags_proved cubicSurfaces_proved nonnormalOrPlaneCubicBase_proved
    surfaceBase_proved threefoldBase_proved conjugateIntersection finiteProjection

end DimensionGrowth
