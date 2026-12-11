/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedHigherDegreeHypersurfaceBounds
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldParameterCount
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeProductDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldAbnormalPointCount
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFanoDimension
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFanoFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFourParentCount
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFourSpaceCharts
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFourSpaceFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldGeneralContact
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldInitialFlags
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldTangentCuts
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Cones.SmallCubicCones

/-! The counting inputs for the sevenfold count with large Gauss image. The preliminary count on
the cubic itself comes from smooth ternary sections. Degree at least
four occurs on the six-dimensional components of a polar cut and on
the four-dimensional parameter components of three-spaces. -/

public noncomputable section
namespace DimensionGrowth

theorem sevenfoldGaussImage_of_fixedDegrees (higher : FixedHigherDegreeHypersurfaceBounds) :
    Claim.sevenfoldGaussImage := by
  apply sevenfoldGaussImage_of_fixedDegrees_and_witnesses (fivefoldBase_of_strongCutoff strongCoefficientCutoff_proved)
    shortVertexQuotient cubicSixfolds_proved nonnormalOrPlaneCubicBase_proved shortFlags_proved higher
    conjugateIntersection finiteProjection quadrics boxesAndGrid_proved latticeMinima
  intro K _ _ ε hε L hL
  apply sevenfoldSmoothResidual_of_spaceGeometry K hε hL
  apply sevenfoldSpaceGeometry_of_fixedDegrees cubicFourfolds_proved higher conjugateIntersection finiteProjection
    quadrics K ε L
  apply sevenfoldResidualCharts_of_openGeometry K ε L
  apply sevenfoldOpenGeometry_of_tangents K ε L
  apply sevenfoldOpenTangentGeometry_of_flags K hε
  apply sevenfoldShortFlagGeometry_of_initialSections latticeMinima K hε
  · exact fun _ hom irr rank small _ ↦ sevenfold_smallSingular_largeGauss hom irr rank small
  · apply sevenfold_abnormalMinimum_of_fourParents latticeMinima cubicFourfolds_proved cubicFivefolds_proved K hε
    apply sevenfold_markedFour_of_frameCover K hε
    exact sevenfold_frameCover_of_fourSpaceFibres K (sevenfold_fourSpacePointGeometry K)

end DimensionGrowth
