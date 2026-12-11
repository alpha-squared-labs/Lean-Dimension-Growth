/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedProjective
public import DimensionGrowth.DependencyTypes
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldRemainingModels
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryOpenTheorem
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.QuinticSpanningDeterminant
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantMatrixCorrelation
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantProjectiveCount
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantField
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSixReductionCertificate
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineLargeRows
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarMovingSpecialization
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelSinglePairTheorem
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricsThroughSpanningCone
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeProductDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection

/-! The original `Claim.lineAndIsolatedPoints` direct implication. The sevenfold base uses
`Claim.cubicSevenfolds` on the same rank realization, and the six-output singular-plane bound uses
`Claim.geometricSingularPlane` at all vertices. -/
public noncomputable section
namespace DimensionGrowth.LinePoint
open EllipticArtinSchreier

theorem inference (good : Claim.goodReduction) (diff : Claim.twoPrimeDifference)
    (gauss : Claim.quadraticAndScalarSums) (endpoint : Claim.endpointInjection)
    (top : Claim.topDegreeTwists) (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι)) :
    Inference.lineAndIsolatedPoints (base.withGeometricRanks ι) := by
  intro _ single _ fourier low budget rows diagonal
  have ternary := sixIndependentTernaryQuadrics_of_openEndpoints base ι orth endpoint budget.2 top gauss good diff
  have determinant := determinantAndSections_of_correlation good budget.2 diff
    determinantField_presentations matrixCorrelation_of_rankSpectra
    (determinantCosets_of_matrixEstimates determinantField_presentations matrixCorrelation_of_rankSpectra)
  have seven := cubicSevenfolds_of_recognition conjugateIntersection finiteProjection
    nonnormalOrPlaneCubicBase_proved sevenfoldGaussImage_proved (ambientSpanRecognition_of_counts determinant low)
    (ternaryQuadricsOrRankOneSection_of_jointOpenEndpoints base ι orth fourier ternary good budget.2 diff)
    (sevenfoldRecognition_of_quadraticIdeal quadraticIdealOfSpan_bound)
    (fivefoldBase_of_strongCutoff strongCoefficientCutoff_proved) determinant
  have ground := descendedSingularPlane_proved (finiteBaseSixOutputs_proved endpoint budget.2 good top gauss diff)
    ternary top good budget.2 diff
  exact complete good budget.2 diff gauss base ι orth fourier rows diagonal seven single
    (SixPolarBinaryModel.geometricSingularPlane_of_topDegreeTwists ground top)

end DimensionGrowth.LinePoint
