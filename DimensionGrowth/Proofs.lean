/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.DependencyTypes
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonArithmeticFibre
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonGeometricArithmeticInput
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricCurveSignature
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricGraphSignature
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricComplexSignature
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierReferenceInput
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierReferenceFrequencySupports
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.GeometricKummerTopSupport
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityVerifiedCurveEndpoints
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.BettiUniformBound
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierCubeModification
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricRankRealization
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.NumberFieldPrimeEstimates
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzPencilChartApplications
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzClosedPencilEstimate
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.NoBinaryOutputHeight
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.InvariantVertexMinima
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.TwoShortDirections
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagOrdinaryAverage
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourComplete
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.SkewLinesOrConic
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineRadicalAllHeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.OutputSystems.SingleLineFiveProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputSimpleAxisProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputDoubleAxisProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputTripleAxisRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputTripleConjugate
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputTripleAxisSpecialization
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputSingularAxisReduction
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargeRegularPencilTheorem
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelSinglePairTheorem
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularOrdinaryScales
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarProjectiveCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarPointwiseRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarHigherPointwise
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveStratum
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeClassification
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.QuinticSpanningDeterminant
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantMatrixCorrelation
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.FiniteFieldPlaneCurveCount
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantProjectiveCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryOpenTheorem
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.VariableDegreeSurfaceCut
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldRemainingModels
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptDescent
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreTop
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreReduction
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricSharedRootNondescendedRows
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalAssembly
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedInference
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseFourOutputComplete
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseManuscript
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRayAssembly
public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationReference
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneMonodromyWeights
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedFibreSpectra
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleTraceRealization
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePolynomialFibreRealization
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneAffineFibreRealization
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineLargeRows
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSixReductionCertificate
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerFrequencySupport
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixPrimeBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixProjective
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCosetRankTwoRow
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantField
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.HyperplaneSpanCount
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilRootCount
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeights
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds
public import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibility
public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointInjection
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.HessianRankLocus
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarFiveProjectiveCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSliceEstimate
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointDisplacementCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightVariableHessian
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineOneBinaryRemaining
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.TernaryOutputs.NineTernaryOriginalHeight
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightResidueModel
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRowTheorem
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootRemainingCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SplitPolarGeometricHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalPairCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.TransverseFlagHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpacePolarTheorem
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothCubicRestrictions
public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.GoodPrimes
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.IncidenceHeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticSums
public import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanWeilBound
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioGraphRealization
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioReferenceEstimate
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryNumberField
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryWideResidueRows
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilUniversalBoundarySmooth
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputMoment
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightReferenceSeedDetection
public import DimensionGrowth.Proofs.ExponentialSums.Differencing.Differencing
public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.IdealShifts
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
public import DimensionGrowth.Proofs.ExponentialSums.Differencing.Displacement
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.PoissonBudget
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothSevenfoldCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.LargeCodimensionCount
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricsThroughSpanningCone
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.MainTheorem
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimension
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.AuxiliaryCovers
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FixedFamilies.FixedFamilyInduction
public import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibility
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.NegativeSectionMoment
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldShortSpaces
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sixfolds.SixfoldParentlessCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldBase
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilOriginalBoxCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFourSpaceFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldGeneralContact
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldGoodSections
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodCubicSurface
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.CubicSurfaceBounds
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.CubicSurfaceLineParameters
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ResidualConicPoints
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ConicProjectionHeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedTernary
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.SmallWeightConeFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.NonnormalCubicSlices
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.IntegralPlaneSections
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldGoodSections
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceBase
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldBaseCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.CoarseCoefficientCutoff
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.ResidualPencilCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankThreeConic
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.RuledCubicSurface
public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.LocalSmithGain
public import DimensionGrowth.Proofs.Arithmetic.Divisibility.PrimeToSpecifiedMinors
public import DimensionGrowth.Proofs.Arithmetic.Divisibility.MinorProductUpper
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.StrongCoefficientReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.FlatBoundary
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimension
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularSpans
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.Quadrics
public import DimensionGrowth.Proofs.Arithmetic.Divisibility.Denominators
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeProductDegree
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourManuscriptBound
public import DimensionGrowth.FiniteField
public import DimensionGrowth.Geometry
public import DimensionGrowth.Models
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.AbnormalHyperplanePoints
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.AbnormalInitialSections
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityManuscriptOrthogonality
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProperCurveInput
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphRankModel
public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoSpanCount
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneCompactFibreRealization
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneFinitePhaseRealization
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightBinaryReduction
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticArtinSchreierCoinvariants
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineCubicModel
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBaseReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarArithmeticRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarRetainedRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldReduction
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricConstructiblePhaseRank
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricConstructibleTopSupport
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzFinitePunctureEtale
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.Kummer.KummerFiniteEtaleProjection
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.LargeCodimensionTwoSpan
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.LineCount
public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.MaskedExceptionalPrime
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointComponentClassification
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumSurfaceFlags
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightProjectiveBox
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightResidueDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NinePositiveEffectiveRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NinePositivePrimeRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneCubicBaseSlices
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarDisplacementStrata
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricNondescendedSharedRootRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryEndpointStrata
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternarySurfaceFibreConic
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankTwoDisplacementCount
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.RectangularCone
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ResidualConicLines
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldAbnormalPointCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFanoDimension
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFanoFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFourParentCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFourSpaceCharts
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldInitialFlags
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldParameterCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSmoothSpaceCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSpaceWitness
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldTangentCuts
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.ShortCubicSpaces
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFlagCutoff
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortIntegralSections
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexQuotient
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineFiniteLevelCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.OutputSystems.SingleLineFiveEffectiveRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSharpBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputCubicAxisProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputTripleAxisReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputZeroAxisReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sixfolds.SixfoldParentlessFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sixfolds.SixfoldShortSpaces
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLineReciprocals
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLines
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.TangentCurveSections
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernarySectionOpen
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyBaseReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyPlaneCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldBaseWeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldReduction
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistParameterRanks
public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticSeedDetection
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.TwoOutputMoment
public import DimensionGrowth.Statements.Analytic
public import DimensionGrowth.Statements.Arithmetic
public import DimensionGrowth.Statements.Cubics
public import DimensionGrowth.Statements.FiniteModels
public import DimensionGrowth.Statements.Flags
public import DimensionGrowth.Statements.Lattices
public import DimensionGrowth.Statements.Local
public import DimensionGrowth.Statements.Poisson
public import DimensionGrowth.Statements.Polars
public import DimensionGrowth.Statements.Reductions
public import DimensionGrowth.Statements.Sources
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.Proper
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarMovingSpecialization

/-! Proofs of the local inferences in `DimensionGrowth.Inference`. -/
public noncomputable section
namespace DimensionGrowth

/-- Relative integral boxes over every fixed number field and geometric
coordinate grids of arbitrary codimension, with the two uniform constants. -/
theorem boxesAndGrid : Claim.boxesAndGrid := boxesAndGrid_proved

/-- Conic and small-fibre estimates give the five-output single-line bound,
using the sevenfold count as the base of short-vertex induction on the radical family. -/
theorem fiveOutputsOneLine_of_smallFibers (conics : Claim.skewLinesOrConic)
    (small : Claim.singleLineSmallFibers) (seven : Claim.cubicSevenfolds) : Claim.fiveOutputsOneLine := by
  intro K _ _ n
  apply ((conics K n).withEpsilon.union (((small K n).1).union
    (fiveSingleLineRadical_allHeights_of_seven seven K n))).monoFamily
  rintro F _ _ ⟨cod,Q,model,line⟩
  by_cases surface : ∃ y≠0,2≤affineDim (Q.fiber y)
  · obtain ⟨y,ny,dim⟩ := surface
    exact Or.inl (Or.inr ⟨Q,model,Or.inr ⟨cod,quaternarySurfaceFibre_vanishesOnPlaneConic Q y ny dim⟩⟩)
  by_cases gen : Q.genericallyFinite
  · have low (y) (ny : y≠0) : affineDim (Q.fiber y)≤1 :=
      ENat.WithBot.lt_add_one_iff.mp (lt_of_not_ge (fun h ↦ surface ⟨y,ny,h⟩))
    exact Or.inr (Or.inl ⟨5,Q,model,by decide,by decide,line,gen,low⟩)
  exact Or.inr (Or.inr ⟨cod,fiveSingleLine_radicalModel cod Q model line gen⟩)

/-- Simultaneous good reduction for an original integral model follows from the prime-ideal estimates. -/
theorem goodReduction_of_primeEstimates (primes : Claim.primeIdealEstimates) : Claim.goodReduction := by
  refine ⟨finiteIncidenceHeight_bound, ?_⟩
  intro K _ _ n A η hA hη
  obtain ⟨Bp, selectPrime⟩ := exists_good_prime K primes A η hA hη
  obtain ⟨C, hrec⟩ := cubicCoefficient_reconstruction K n
  exact ⟨C, max 1 Bp, fun B hB ↦ ⟨hrec B ((le_max_left ..).trans hB),
    selectPrime B ((le_max_right ..).trans hB)⟩⟩

/-- The single-line surface-image estimate uses the line-and-isolated-points
and five-output single-line bounds. Fourier support, trace, weights and Betti
bounds are taken on the same realization. -/
theorem singleLineSurfaceImage_inference_of_geometricSources (base : EtaleData)
    (ι : EllipticArtinSchreier.Coeff →+* ℂ)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι))
    (betti : Claim.uniformBetti (base.withGeometricRanks ι)) :
    Inference.singleLineSurfaceImage (base.withGeometricRanks ι) :=
  SingleLineCubicScroll.inference_of_open (goodReduction_of_primeEstimates numberFieldPrimeEstimates) _
    (EndpointOrthogonality.manuscriptNonsplitOrthogonality base ι curves trace betti) (geometricRanks_fibre base ι)

/-- At every original vertex dimension only the rank-one directions
with geometric singular lifts remain in the six-output count. -/
theorem sixOutput_singleLine_iff_singularAxis (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ singleLineSmallFibreModel 6 F) ↔
      sharp K n (fun F _ ↦ geomNormal F 4 6 sixOutputSingularAxisSystem) :=
  sixOutput_singleLine_iff_singularAxis_of_simpleSharp K n (sixOutput_simpleAxis_sharp K n)

/-- After counting the double-root case, the binary cubic on the base
plane in the remaining six-output family is a scalar times a cube. -/
theorem sixOutput_singleLine_iff_tripleAxis (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ singleLineSmallFibreModel 6 F) ↔
      sharp K n (fun F _ ↦ geomNormal F 4 6 sixOutputTripleAxisSystem) :=
  (sixOutput_singleLine_iff_singularAxis K n).trans
    (sixOutput_singularAxis_iff_triple_of_doubleSharp K n (sixOutput_doubleAxis_sharp K n))

/-- At the counting prime the split table is unconditional. A table for
the genuinely moving conjugate planes suffices for every original
six-output cubic over every fixed number field and at every height. -/
theorem sixOutput_singleLine_sharp_of_tripleMovingRows (moving : SixOutputTripleMovingRows)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ singleLineSmallFibreModel 6 F) := by
  apply (sixOutput_singleLine_iff_tripleAxis K n).mpr
  let S := fun (k : Type) [Field k] (M : NormalForms k 4 6) ↦ (2:k)≠0 ∧ sixOutputTripleAxisSystem M
  have localRows : SingleLineEffectiveRowsOn 6 S := by
    obtain ⟨p,z,b,T,C,cp,budget,rows⟩ := sixOutput_tripleAxis_rows_of_moving moving
    refine ⟨p,z,b,T,C,cp,budget,?_⟩
    rintro k _ _ F high geo ⟨M,form,_,shape⟩
    exact rows k F high geo ⟨M,form,shape⟩
  obtain ⟨C,pos,count⟩ := sixOutput_singleLine_sharp_of_systemTests S
    (fun _ _ _ _ h ↦ ⟨h.2.1.1.1,h.2.1.1.2.1,h.2.1.1.2.2.1⟩)
    sixOutput_tripleAxis_systemTests localRows K n
  refine ⟨C,pos,?_⟩
  rintro F geo B high ⟨M,form,shape⟩
  exact count F geo B high ⟨M,form,two_ne_zero,shape⟩

/-- The six-output small-fibre case in every original dimension over a
fixed number field, including conjugate free planes. -/
theorem sixOutput_singleLine_sharp_proved (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ singleLineSmallFibreModel 6 F) :=
  sixOutput_singleLine_sharp_of_tripleMovingRows sixOutput_tripleMovingRows K n

/-- The single-line small-fibre estimate with the original geometric free plane.
For five outputs, apply Fourier support on the two descended open endpoints
and geometric orthogonality over the same residue field and additive character. -/
theorem singleLineSmallFibers_of_openEndpoints (base : EtaleData) (ι : EllipticArtinSchreier.Coeff →+* ℂ) :
    Inference.singleLineSmallFibers (base.withGeometricRanks ι) :=
  fun _ orth _ seven cut ind _ _ _ _ _ _ fourier _ _ ↦
    SingleLineFive.smallFibres seven cut ind (SingleLineFive.effectiveRows base ι orth fourier)
      sixOutput_singleLine_sharp_proved

private theorem finiteFourNormalBase_inference (base : EtaleData)
    (trace : Claim.traceAndWeights (base.withGeometricRanks geometricCoefficientEmbedding))
    (betti : Claim.uniformBetti (base.withGeometricRanks geometricCoefficientEmbedding)) :
    Inference.finiteFourNormalBase (base.withGeometricRanks geometricCoefficientEmbedding) := by
  intro small ground ternary _ support seven cut _ budget _ _
  exact finiteFourNormalBase_of_manuscriptInputs
    (goodReduction_of_primeEstimates numberFieldPrimeEstimates) budget.2
    ⟨twoPrimeDifference, arithmeticTwoPrimeDifference, vertexDisplacement_budget⟩
    quadraticAndScalarSums_proved base geometricCoefficientEmbedding
    (EndpointOrthogonality.manuscriptOrthogonality_of_traceAndBetti base geometricCoefficientEmbedding trace betti)
    support small ground ternary seven cut

/-- The line-and-isolated-points bound uses the original Fourier support,
the arithmetic displacement budget and the single-line count on the shared realization. -/
theorem lineAndIsolatedPoints_inference_of_geometricSources (base : EtaleData)
    (trace : Claim.traceAndWeights (base.withGeometricRanks geometricCoefficientEmbedding))
    (betti : Claim.uniformBetti (base.withGeometricRanks geometricCoefficientEmbedding)) :
    Inference.lineAndIsolatedPoints (base.withGeometricRanks geometricCoefficientEmbedding) :=
  LinePoint.inference (goodReduction_of_primeEstimates numberFieldPrimeEstimates)
    ⟨twoPrimeDifference,arithmeticTwoPrimeDifference,vertexDisplacement_budget⟩ quadraticAndScalarSums_proved
    twoEndpointGeometry (PlanePhaseCover.topDegreeTwists_of_parameterRanks _ trace betti
      (geometricRanks_parameterRanks base geometricCoefficientEmbedding)) base geometricCoefficientEmbedding
    (EndpointOrthogonality.manuscriptOrthogonality_of_traceAndBetti base geometricCoefficientEmbedding trace betti)

/-- The nonopposite quadric-span rows on the prescribed geometric endpoint open
over the original residue field. -/
theorem quadricLocalRows_of_manuscriptInputs (centre : Claim.regularTernaryCentre referenceEtale)
    (projection : Claim.projectScalarStrata) (gauss : Claim.quadraticAndScalarSums) : Claim.quadricLocalRows :=
  (quadricLocalRows_iff_sharedRoot CubicRatio.cubicRatio_proved Deligne.referenceEtale_traceAndWeights
    referenceEtale_uniformBetti WeilDeformation.smoothLeadingFormSum_proved centre projection gauss).mpr
    (quadricSharedRoot_remainingRows projection)

/-- A witness must supply geometric compact supports, Frobenius weights and lissity
for the very same families, together with their listed source and comparison results. -/
theorem etaleGraphRealizationInputsExist :
    ∃ seed : EtaleData, EtaleObligations
      ((seed.withBettiGraphRanks geometricCoefficientEmbedding).withGeometricRanks geometricCoefficientEmbedding) := by
  let initial := referenceEtaleRankCurveSeed
  let raw := initial.withGeometricCurveSystems
  let spectral := Deligne.withCompactFibreSpectra raw geometricCoefficientEmbedding
  let arithmetic := Deligne.withClosedFibreSpectra spectral geometricCoefficientEmbedding
  let phaseSeed := Deligne.withFinitePhaseSpectra (Deligne.withAffineFibreSpectra arithmetic)
  let seed := phaseSeed.withGeometricFourier geometricCoefficientEmbedding
  let base := seed.withBettiGraphRanks geometricCoefficientEmbedding
  let E := base.withGeometricRanks geometricCoefficientEmbedding
  have fourier : Claim.perverseFourierInput E := by
    refine ⟨Fourier.referenceEtale_fourier.1, Fourier.referenceEtale_fourier.2.1, ?_, ?_⟩
    · intro k _ _ m ψ L odd nt
      obtain ⟨hp, hs⟩ := Fourier.geometricGraphFourier_iff phaseSeed geometricCoefficientEmbedding k m ψ L odd nt
      exact ⟨hp.mpr, hs.mpr⟩
    · intro k _ _ P L odd
      exact Fourier.geometricCurveSignature_curveFormula P initial L odd
  have support : Claim.perverseFourierInput E → Claim.fourierSupport E :=
    geometricRanks_fourierSupport_of_perverseFourier base geometricCoefficientEmbedding
  have trace : Claim.traceAndWeights E :=
    Deligne.traceAndWeights_of_nonprincipalSpectra raw geometricCoefficientEmbedding
      (Deligne.nonprincipalSpectra_of_polynomialFibres raw geometricCoefficientEmbedding
        (Deligne.polynomialFibreSpectra raw geometricCoefficientEmbedding))
  have betti : Claim.uniformBetti E := uniformBetti_geometricRanks seed geometricCoefficientEmbedding
  have pencilChart : Katz.PencilChartVanishingInRange geometricCoefficientEmbedding :=
    Katz.pencilChartInRange geometricCoefficientEmbedding
  have top : Claim.topDegreeTwists := PlanePhaseCover.topDegreeTwists_of_parameterRanks E trace betti
    (geometricRanks_parameterRanks base geometricCoefficientEmbedding)
  exact ⟨seed, {
      traceAndWeights := trace
      singularAtInfinity := Katz.singularAtInfinity_geometricRanks base geometricCoefficientEmbedding
      uniformBetti := betti
      perverseFourierInput := fourier
      scalarDilation := fun _ _ _ _ ↦ ScalarDilation.referenceEtale_scalarDilation
      quadraticAndScalarSums := fun _ _ ↦ quadraticAndScalarSums_proved
      allGeometricSections := fun katz trace betti _ ↦
        Katz.allGeometricSections_of_chart base geometricCoefficientEmbedding pencilChart katz trace betti
      projectScalarStrata := fun _ _ ↦ DimensionGrowth.projectScalarStrata
      ratioDescent := fun _ _ ↦ RatioLeray.manuscriptRatioDescent_graph seed
      topDegreeTwists := fun trace betti _ ↦ PlanePhaseCover.topDegreeTwists_of_parameterRanks E trace betti
        (geometricRanks_parameterRanks base geometricCoefficientEmbedding)
      nonsplitOrthogonality := fun _ trace betti ↦
        EndpointOrthogonality.manuscriptOrthogonality_of_traceAndBetti base geometricCoefficientEmbedding trace betti
      fourierSupport := fun _ perverse ↦ support perverse
      endpointInjection := fun _ _ _ ↦ twoEndpointGeometry
      oppositeShifts := fun _ _ _ gauss _ ↦ ⟨oppositeShifts_bound,oppositeCubic_fitsFifth gauss⟩
      detectTopWeight := fun _ _ ↦
        Deligne.arithmeticSeed_detectTopWeight raw geometricCoefficientEmbedding
      quadraticTwistSupport := fun plain _ ↦ quadraticTwistSupport_of_topAlternatives E plain fourier
        (geometricRanks_kummerTopAlternatives base _ (kummerTopCompactComparison geometricCoefficientEmbedding))
      polarSlice := fun katz marmon _ _ ↦ polarSlice_of_katz_marmon katz marmon
      pencilRows := fun _ _ _ _ ↦ Pencil.pencilRows_proof
      cubicRatio := fun support _ _ detect _ tr ratio ↦
        CubicRatio.cubicRatio_graphRealization seed support detect tr betti ratio
      twoOutputMoment := fun _ _ _ ↦ twoOutputMoment_of_inverseDifference
      squareOutputMoment := fun _ _ _ ↦ squareOutputMoment_of_inverseDifference
      regularTernaryCentre := fun _ _ _ _ ↦ RegularTernaryCentre.regularTernaryCentre seed
      highCodimPolarStrata := fun _ _ _ _ _ _ ↦ highCodimPolarStrata_geometry
      fourNormalRows := fun _ _ _ _ _ ↦ DimensionGrowth.fourNormalRows
      fourNormalSingle := fun _ _ _ ↦ fourNormalSingle_of_traceAndBetti base geometricCoefficientEmbedding trace betti
      largeTernaryBlock := fun _ _ projection budget good centre ↦
        largeTernaryBlock_of_originalRows good budget.2
          (largeTernary_residueRows_of_inputs
            ((RegularTernaryCentre.regularTernaryCentre_iff_oddTop referenceEtaleGraphSeed).mpr
              ((RegularTernaryCentre.regularTernaryCentre_iff_oddTop seed).mp centre)) projection)
      quadricLocalRows := fun _ _ _ projection gauss _ _ centre _ _ ↦
        quadricLocalRows_of_manuscriptInputs
          ((RegularTernaryCentre.regularTernaryCentre_iff_oddTop referenceEtaleGraphSeed).mpr
            ((RegularTernaryCentre.regularTernaryCentre_iff_oddTop seed).mp centre)) projection gauss
      ternaryQuadricsOrRankOneSection := fun six _ support orth budget _ good _ _ _ diff _ _ ↦
        ternaryQuadricsOrRankOneSection_of_jointOpenEndpoints base geometricCoefficientEmbedding
          orth support six good budget.2 diff
      geometricSingularPlane := fun ground _ _ _ _ _ _ _ ↦
        SixPolarBinaryModel.geometricSingularPlane_of_topDegreeTwists ground top
      skewLinesOrConic := skewLinesOrConic_of_manuscriptInputs base geometricCoefficientEmbedding
        (EndpointOrthogonality.manuscriptOrthogonality_of_traceAndBetti base geometricCoefficientEmbedding trace betti)
        (goodReduction_of_primeEstimates numberFieldPrimeEstimates)
        ⟨twoPrimeDifference, arithmeticTwoPrimeDifference, vertexDisplacement_budget⟩
      exceptionalFourOutputModel := fun _ support _ _ ↦ ExceptionalFour.sharpOfManuscriptOrthogonality
        (goodReduction_of_primeEstimates numberFieldPrimeEstimates) base geometricCoefficientEmbedding
        EndpointOrthogonality.properCurveBaseChange trace betti support
      planeInBase := planeInBase_of_manuscriptInputs base geometricCoefficientEmbedding trace betti top
      nineVariableRationalModel := NineRegular.ofManuscriptInputs
      finiteFourNormalBase := finiteFourNormalBase_inference base trace betti
      singleLineSmallFibers := singleLineSmallFibers_of_openEndpoints base geometricCoefficientEmbedding
      largeRegularPencil := RegularPencil.largeRegularPencilInference E trace betti
      sixVariableRegularPencil := fun _ _ _ _ seven _ _ _ _ _ ratio _ _ _ _ ↦
        (SixRegular.regularPencils_of_sevenfolds_of_ratioDescent seven
          (RatioLeray.manuscriptRatioDescent_transfer seed referenceEtaleGraphSeed ratio)).1
      fiveOutputsOneLine := fun conics small _ _ seven _ ↦ fiveOutputsOneLine_of_smallFibers conics small seven
      largeRegularModuloRadical := fun ordinary seven _ _ _ _ _ _ _ ↦
        RegularRadical.largeRegularModuloRadical_proof ordinary seven
      lineAndIsolatedPoints := lineAndIsolatedPoints_inference_of_geometricSources base trace betti
      movingRadicals := MovingRadical.movingRadicals_inference E
      singleLineSurfaceImage := singleLineSurfaceImage_inference_of_geometricSources base geometricCoefficientEmbedding
        EndpointOrthogonality.properCurveBaseChange trace betti
      maximalLinearComponent := PlaneConicFour.inference
        (goodReduction_of_primeEstimates numberFieldPrimeEstimates) base geometricCoefficientEmbedding
      nineVariableQuadricSpan := by
        intro seven prime _binary twoMoment squareMoment sectionBound linear _transverse
          _fourier scalarProjection opposite _twist det _binaryHeight flags ind strong pair budget _weight
          published quadric grid minima
        apply nineVariableQuadricSpan_of_nonoppositeCertificates published quadric minima seven ind strong flags
          sectionBound det grid linear prime pair opposite.2 budget.2
        apply ninePositiveRowCertificates_of_effective
        exact ninePositiveRows_proved CubicRatio.cubicRatio_proved Deligne.referenceEtale_traceAndWeights
          referenceEtale_uniformBetti quadraticAndScalarSums_proved twoMoment squareMoment scalarProjection
    }⟩

theorem referenceEtale_obligations : EtaleObligations referenceEtale :=
  referenceEtale_obligations_of_graph_exists etaleGraphRealizationInputsExist

theorem hessianIncidence_proved : Claim.hessianIncidence :=
  fun _ _ _ _ _ _ cubic codim ↦ ⟨cubicSmoothRestriction cubic codim, geometricHessianRank_codim cubic.1 codim⟩

namespace Step

/-- Degree-uniform point counts for curves and projective hypersurfaces.

Over a fixed number field, bounded projections, residue-class interpolation and determinant
estimates give the bounds. The hypersurface logarithmic exponent may depend on `K` and `N`.
Theorem 4 takes an exponent depending only on `N`. The two standalone curve bounds have
exponent `12`.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Theorems 1 and 4, Corollary
12 and equations (2), (5)–(6), (27)–(28) and (36). -/
theorem publishedCounting : Inference.publishedCounting :=
  publishedCounting_proved

/-- Projective determinant covers and finite-field hypersurface point counts.

The projective proof treats the number-field case of Theorem 5.2 at unit modulus, with
a separate residue-field estimate for cubics. The bound from Claim 3.17 is proved using
bounded plane sections and curve estimates.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), Theorem 5.2 at unit modulus and Claim 3.17 (arXiv:2101.12174v4, pp. 22 and
16–17). -/
theorem publishedCover : Inference.publishedCover :=
  DimensionGrowth.publishedCover

/-- Dyadic prime-ideal counts and the number-field Mertens estimate.

The cited section treats global fields. This proof supplies the three estimates over
each fixed number field, using Wiener–Ikehara and the Dedekind zeta function for the
dyadic lower bound.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), §2.4, (2.12)–(2.14). -/
theorem primeIdealEstimates : Inference.primeIdealEstimates :=
  numberFieldPrimeEstimates

/-- Classification of nondegenerate integral varieties of minimal degree.

Directrix and Veronese charts prove the affine-cone form of Theorem 0.1 over algebraically
closed fields of characteristic zero. The cited projective classification holds in
arbitrary characteristic.

D. Eisenbud, M. Green, K. Hulek and S. Popescu, *Small schemes and varieties of minimal degree*
(2006), Theorem 0.1. -/
theorem minimalDegree : Inference.minimalDegree := minimalDegree_proved

/-- Exponential-sum bound for a smooth leading form of positive degree prime to the
characteristic.

This gives the numerical conclusion of Theorem 8.4. The deformation proof uses tame
comparison at the universal boundary and the Fermat middle-degree calculation.

P. Deligne, *La conjecture de Weil. I* (1974), Theorem 8.4, Lemma 8.5 and equations (8.10)–(8.11),
pp. 302–306. -/
theorem smoothLeadingFormSum : Inference.smoothLeadingFormSum :=
  WeilDeformation.smoothLeadingFormSum_proved

/-- For a bounded phase family defined over an odd finite field, the Frobenius eigenvalues at each
parameter point over a finite extension give the signed trace, cohomological ranks and integral
weight multiplicities, with weights bounded by degree.

The proof obtains these spectra on `referenceEtale` from power traces for bounded
Artin–Schreier phases with an optional quadratic Kummer twist. The cited weight theorems
apply to general mixed complexes.

P. Deligne, *La conjecture de Weil. II* (1980), Theorems 3.3.1 and 3.4.1(ii) and Corollary 3.3.4.
For the Grothendieck trace formula with ℓ-adic coefficients, see the Stacks Project, Tag 03V2. -/
theorem traceAndWeights : Inference.traceAndWeights referenceEtale :=
  Deligne.referenceEtale_traceAndWeights

/-- Singular-at-infinity sum bounds, wild inertia, and pencil specialization.

The sum bounds use the trace and vanishing range of the closed affine chart for
quadratic–cubic systems in five or six variables. The wild inertia criterion is over
`ℚ_[2]`, and the specialization maps are for projective dimensions four and five with
`a ≤ 1`. The cited Katz results have a wider range of forms and pencils.

N. M. Katz, *Estimates for ‘singular’ exponential sums* (1999), Theorems 5 and 15 for the sum
bounds, Lemmas 6, 7 and 11 and Corollaries 8 and 14 for the pencil estimates. For specialization,
see the proof of Theorem 13, p. 886, citing SGA 7 I, Exposé I, Corollaire 4.3. -/
theorem singularAtInfinity : Inference.singularAtInfinity referenceEtale :=
  referenceEtale_singularAtInfinity

/-- Uniform compact Betti-number bounds for bounded phases in large characteristic.

Hyperplane sections give a bound with fixed 2-adic coefficients and a characteristic
threshold chosen from the complexity bound. Theorem 12 allows a choice of auxiliary
prime distinct from the residue characteristic.

N. M. Katz, *Sums of Betti numbers in arbitrary characteristic* (2001), Theorem 12. -/
theorem uniformBetti : Inference.uniformBetti referenceEtale :=
  referenceEtale_uniformBetti

/-- In odd characteristic, uniform lisse rank strata and Fourier support bounds, preservation of
perversity and simplicity, and the compact curve Euler formula.

These four properties hold on `referenceEtale`. Uniformity for bounded phase families
comes from common lisse opens of bounded degree and induction on the closed complement.
The quantitative estimates cited below treat more general complexes.

A. Beilinson, J. Bernstein and P. Deligne, *Faisceaux pervers* (1982), §4.1, especially 4.1.2. G.
Laumon, *Transformation de Fourier, constantes d’équations fonctionnelles et conjecture de Weil*
(1987), Theorem 1.3.2.3 and Corollary 1.3.2.4. W. Sawin, A. Forey, J. Fresán and E. Kowalski,
*Quantitative sheaf theory* (2023), Theorem 6.8, Propositions 6.21 and 6.24, Lemma 6.26, Corollary
7.7 and Notation and conventions (numbering of arXiv:2101.00635). -/
theorem perverseFourierInput : Inference.perverseFourierInput referenceEtale :=
  Fourier.referenceEtale_fourier

/-- Prime-field point-count estimate for affine complete intersections.

Proposition 3.2 allows arbitrary finite fields. The prime-field proof combines arithmetic
fibre comparison, geometric 2-adic duality and weights from proper-fibre purity.

O. Marmon, *The density of integral points on hypersurfaces of degree at least four* (2010),
Proposition 3.2, p. 223. -/
theorem affineCompleteIntersection : Inference.affineCompleteIntersection := by
  let ι := (Deligne.extendCountableComplexEmbedding (K := ℚ) (Deligne.adicCoefficientCard_le 2 ℚ_[2])
    (algebraMap ℚ ℂ)).choose
  apply Marmon.affineCompleteIntersection_of_arithmetic ι
  apply Marmon.arithmeticFamilyInput_of_geometricBinaryDuality ι
  · exact Marmon.geometricBinaryDuality
  · exact Marmon.properArithmeticWeights_of_geometricFibrePurity ι Marmon.geometricLaumonFibrePurity

/-- The affine fibre-dimension inequality over algebraically closed fields of characteristic zero.

The proof compares transcendence degrees for polynomial maps on constructible affine
sets. The Stacks tags below supply dimension results for schemes.

For the dimension-theoretic ingredients, see the Stacks Project, Tags 0BAG and 0A21. -/
theorem geometricBackground : Inference.geometricBackground :=
  DimensionGrowth.geometricBackground

/-- Projective covers of cubic surfaces and point counts on plane conics.

Determinant interpolation gives both auxiliary covers, and Bézout gives the conic count.
The related results of Liu use arithmetic height.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), §2.1, Notation 5.1, Theorem 5.2 and Corollary 5.8 (arXiv:2101.12174v4). For
the related arithmetic-height covering bounds, see C. Liu, *Conics and rational points of bounded
height on cubic surfaces* (2026), arXiv:2601.10895v5, Proposition 3.4, Theorem 4.10 and
Corollaries 4.12–4.14. The arithmetic Hilbert–Samuel input in Liu’s argument is C. Liu, *Uniform
lower bound of arithmetic Hilbert–Samuel function of hypersurfaces* (2024), Theorem 5.7
(arXiv:2410.12821v3, pp. 35–36). -/
theorem surfaceAndConicCovers : Inference.surfaceAndConicCovers :=
  surfaceAndConicCovers_of_published

/-- Lissity under scalar dilation for a phase of bounded graph complexity.

The proof establishes lissity of the signed compact rows on bounded phase charts over
the punctured scalar line. The cited perverse Fourier and tameness theorems supply a
proof via simple perverse constituents.

N. M. Katz, *Sums of Betti numbers in arbitrary characteristic* (2001), Theorem 12. N. M. Katz,
*Estimates for ‘singular’ exponential sums* (1999), Corollary 8, pp. 882–883. G. Laumon,
*Transformation de Fourier, constantes d’équations fonctionnelles et conjecture de Weil* (1987),
Theorem 1.3.2.3 and Corollary 1.3.2.4. W. Sawin, A. Forey, J. Fresán and E. Kowalski,
*Quantitative sheaf theory* (2023), Notation and conventions (curve Euler–Poincaré formula). -/
theorem scalarDilation : Inference.scalarDilation referenceEtale :=
  fun _ _ _ _ ↦ ScalarDilation.referenceEtale_scalarDilation

/-- Degree bounds for the six-by-six pencil phase and its Kummer unit. -/
theorem pencilGraphDegrees : Inference.pencilGraphDegrees :=
  fun _ ↦ Pencil.graphDegrees

/-- Relative boxes and the grid lemma.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), Proposition 2.2 and its proof, for the balancing of integral
representatives. -/
theorem boxesAndGrid : Inference.boxesAndGrid :=
  fun _ ↦ DimensionGrowth.boxesAndGrid

/-- Smith valuation at one prime in a smooth residue class. -/
theorem localSmithGain : Inference.localSmithGain :=
  fun _ ↦ DimensionGrowth.localSmithGain

/-- Quadratic and scalar complete sums. -/
theorem quadraticAndScalarSums {E : EtaleData} : Inference.quadraticAndScalarSums E :=
  fun _ _ ↦ quadraticAndScalarSums_proved

/-- Exponential-sum bound from all geometric sections of a quadric–cubic pencil.

The specialization maps in projective dimensions four and five give a compact cutoff on
the same closed affine chart used by the trace and Betti estimates for the nontrivial character.

N. M. Katz, *Estimates for ‘singular’ exponential sums* (1999), Lemmas 6, 7 and 11, Corollaries 8
and 14, and the specialization argument in the proof of Theorem 13, p. 886. N. M. Katz, *Sums of
Betti numbers in arbitrary characteristic* (2001), Theorem 12. -/
theorem allGeometricSections : Inference.allGeometricSections referenceEtale :=
  referenceEtale_allGeometricSections

/-- Project a scalar-family bound back to the original variables. -/
theorem projectScalarStrata {E : EtaleData} : Inference.projectScalarStrata E :=
  fun _ _ ↦ DimensionGrowth.projectScalarStrata

/-- Quadratic ideal dimension bound and six-variable reduction for spanning singular components. -/
theorem quadraticIdealOfSpan : Inference.quadraticIdealOfSpan :=
  fun _ _ ↦ quadraticIdealOfSpan_bound

/-- Linear spans of maximal singular components in singular codimension three. -/
theorem possibleSpans : Inference.possibleSpans :=
  fun _ ↦ cubicPossibleSpans

/-- Ruled cubic surfaces with finite singular locus. -/
theorem ruledSurfaceGeometry : Inference.ruledSurfaceGeometry :=
  fun _ ↦ DimensionGrowth.ruledSurfaceGeometry

/-- Descent of a quotient character on the ramified ratio cover. -/
theorem ratioDescent : Inference.ratioDescent referenceEtale :=
  fun _ _ ↦ RatioLeray.manuscriptRatioDescent_reference

/-- Conjugate intersections and dimension zero. -/
theorem conjugateIntersection : Inference.conjugateIntersection :=
  fun _ ↦ DimensionGrowth.conjugateIntersection

/-- Minima, height and fibre counts in original coordinates.

T. D. Browning and D. R. Heath-Brown, *Counting rational points on hypersurfaces* (2005), §2,
(2.2), for the product estimate for successive minima. -/
theorem latticeMinima : Inference.latticeMinima :=
  fun _ _ ↦ DimensionGrowth.latticeMinima

/-- Coefficient reconstruction, good primes, and polynomial-height incidence witnesses.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), §2.4, (2.14), for the prime-ideal estimate. -/
theorem goodReduction : Inference.goodReduction := by
  intro _ primes
  exact goodReduction_of_primeEstimates primes

/-- Finite birational projection at uniformly bounded height.

T. D. Browning, D. R. Heath-Brown and P. Salberger, *Counting rational points on algebraic
varieties* (2006), Theorem 1, Lemmas 3 and 6 and §3, for the projection argument over ℚ. -/
theorem finiteProjection : Inference.finiteProjection :=
  fun _ _ ↦ DimensionGrowth.finiteProjection

/-- Uniform quadric estimate. -/
theorem quadrics : Inference.quadrics :=
  fun _ _ ↦ DimensionGrowth.quadrics

/-- Bounded projections retaining conic coefficient height. -/
theorem conicProjections : Inference.conicProjections :=
  fun _ _ ↦ DimensionGrowth.conicProjections

/-- Square-root saving away from the exceptional frequencies for finite-output twists with unit
one.

P. Deligne, *La conjecture de Weil. II* (1980), Theorem 3.3.1 and Corollary 3.3.4. N. M. Katz,
*Sums of Betti numbers in arbitrary characteristic* (2001), Theorem 12. -/
theorem topDegreeTwists : Inference.topDegreeTwists referenceEtale :=
  referenceEtale_topDegreeTwists

/-- Smooth ternary restriction with retained height. -/
theorem retainedTernaryRestriction : Inference.retainedTernaryRestriction :=
  fun _ _ ↦ DimensionGrowth.retainedTernaryRestriction

/-- Complete-sum bound for nonzero inverse differences. -/
theorem inverseDifference : Inference.inverseDifference :=
  fun _ ↦ DimensionGrowth.inverseDifference

/-- Geometric classification of cubic sevenfolds with small Gauss image.

For the general minimal-degree classification, see D. Eisenbud, M. Green, K. Hulek and S. Popescu,
*Small schemes and varieties of minimal degree* (2006), Theorem 0.1. -/
theorem sevenfoldRecognition : Inference.sevenfoldRecognition :=
  fun _ _ ↦ sevenfoldRecognition_of_quadraticIdeal

/-- Rectangular bound for a homogeneous cone. -/
theorem rectangularCone : Inference.rectangularCone :=
  fun _ _ _ ↦ rectangularCone_of_commonWidths

/-- Counting a line with its Plücker height. -/
theorem lineCount : Inference.lineCount :=
  lineCount_of_minima

/-- Quadratic determinants and heights in saturated flags. -/
theorem transverseDeterminant : Inference.transverseDeterminant :=
  fun _ _ ↦ DimensionGrowth.transverseDeterminant

/-- Weights of monomials on the saturated vertex quotient. -/
theorem quotientMonomials : Inference.quotientMonomials :=
  fun _ _ ↦ DimensionGrowth.quotientMonomials

/-- Two-prime inequality and Fourier normalization. -/
theorem twoPrimeDifference : Inference.twoPrimeDifference :=
  fun _ _ _ ↦ ⟨DimensionGrowth.twoPrimeDifference, DimensionGrowth.arithmeticTwoPrimeDifference,
    vertexDisplacement_budget⟩

/-- Product bounds and prime-ideal divisibility for evaluation minors away from a specified prime.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), Claim 3.17 and §2.4, (2.12)–(2.14) (arXiv:2101.12174v4). -/
theorem otherPrimesGain : Inference.otherPrimesGain :=
  fun _ ps _ pr ↦ ⟨weightedMinorProductUpper, DimensionGrowth.primeToSpecifiedMinorLower pr ps.2⟩

/-- Smooth restrictions and polar rank incidence. -/
theorem hessianIncidence : Inference.hessianIncidence :=
  fun _ _ _ _ ↦ hessianIncidence_proved

/-- Split and Hermitian forms of the determinant over a residue field. -/
theorem formsOfDeterminant : Inference.formsOfDeterminant :=
  fun _ _ ↦ determinantField_presentations

/-- The intrinsic hyperplane and its section vertex over the ground field, with uniform Plücker
heights over each fixed number field. -/
theorem descendedQuadricFlag : Inference.descendedQuadricFlag :=
  fun _ _ ↦ DimensionGrowth.descendedQuadricFlag_bound

/-- Divisibility and images in a height-controlled flag. -/
theorem divisibilityOnFlag : Inference.divisibilityOnFlag :=
  fun _ _ _ ↦ DimensionGrowth.divisibilityOnFlag

/-- Counting parameters from two distinct affine-denominator roots. -/
theorem twoDenominatorRoots : Inference.twoDenominatorRoots :=
  fun _ _ ↦ twoDenominatorRoots_bound

/-- Point counts on conics and a Chow-height bound for residual conics in a cubic surface.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Theorem 1. For the
corresponding point and height estimates on a projective auxiliary intersection, see C. Liu,
*Conics and rational points of bounded height on cubic surfaces* (2026), arXiv:2601.10895v5,
Corollary 7.7, equation (37) and Theorem 7.8. -/
theorem residualConics : Inference.residualConics :=
  fun proj aux pub ↦ residualConics_of_parameterCount proj aux
    (residualConicParameters_of_pencils proj (residualConicPencil_count pub))

/-- Rank vanishing above the cutoff on the reduced phase bounds the normalized sum for a
Zariski-open endpoint. The sum stays over the original residue field, including when the adapted
frame is nonsplit.

P. Deligne, *La conjecture de Weil. II* (1980), Theorem 3.3.1 and Corollary 3.3.4. N. M. Katz,
*Sums of Betti numbers in arbitrary characteristic* (2001), Theorem 12. -/
theorem nonsplitOrthogonality : Inference.nonsplitOrthogonality referenceEtale :=
  fun _ trace betti ↦ EndpointOrthogonality.manuscriptOrthogonality_of_traceAndBetti referenceEtaleSeed
    geometricCoefficientEmbedding trace betti

/-- Joint complexity and fibrewise codimension of Fourier rank support with `T.unit = 1` and
finite output fibres. The top-degree bound uses the span of output differences on the top
components.

A. Beilinson, J. Bernstein and P. Deligne, *Faisceaux pervers* (1982), §4.1, especially 4.1.2. G.
Laumon, *Transformation de Fourier, constantes d’équations fonctionnelles et conjecture de Weil*
(1987), Theorem 1.3.2.3. W. Sawin, A. Forey, J. Fresán and E. Kowalski, *Quantitative sheaf
theory* (2023), Theorem 6.8, Propositions 6.21 and 6.24, Lemma 6.26 and Corollary 7.7 (numbering
of arXiv:2101.00635). For the dense charts in the proper birational comparison, see The Stacks
Project, Lemma 30.18.1 (Tag 0200). -/
theorem fourierSupport : Inference.fourierSupport referenceEtale :=
  fun _ ↦ geometricRanks_fourierSupport_of_perverseFourier referenceEtaleSeed geometricCoefficientEmbedding

/-- Homogeneous-degree comparisons in a completed quadratic pencil. -/
theorem pencilHomogeneousParts : Inference.pencilHomogeneousParts :=
  fun _ _ ↦ Pencil.homogeneousParts

/-- Negative moment of fibre equation heights on rank-four sections. -/
theorem negativeSectionMoment : Inference.negativeSectionMoment :=
  fun _ _ _ _ ↦ DimensionGrowth.negativeSectionMoment

/-- Dividing by short vertex directions. -/
theorem shortVertexQuotient : Inference.shortVertexQuotient :=
  fun _ rect ↦ shortVertexQuotient_of_rectangular rect

/-- Rectangular grid count for a linear coordinate recovered by a resultant. -/
theorem resultantCount : Inference.resultantCount :=
  fun _ _ _ ↦ DimensionGrowth.resultantCount

/-- All integral cubic surfaces, without ε.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Theorem 1. -/
theorem cubicSurfaces : Inference.cubicSurfaces :=
  fun desc proj lines pub aux ↦ cubicSurfaces_of_ruledLineParameters desc proj lines pub aux (by
    intro K _ _
    obtain ⟨H,pos,count⟩ := cubicSurface_lineParameterCount pub K
    exact ⟨H,pos,fun F hf _ ↦ count F hf.1 hf.irreducible⟩)

/-- Hessian minors along a rational hyperplane and original Plücker heights. -/
theorem hessianFlagHeight : Inference.hessianFlagHeight :=
  fun _ _ ↦ DimensionGrowth.hessianFlagHeight

/-- Height of the invariant directions for one nonsingular binary output. -/
theorem binaryOutputHeight : Inference.binaryOutputHeight :=
  fun _ _ ↦ DimensionGrowth.binaryOutputHeight

/-- Dyadic displacement and frequency bounds on the original lattices. -/
theorem displacementBudget : Inference.displacementBudget :=
  fun _ boxes _ ↦ ⟨displacementBudget_of_boxes boxes, arithmeticDisplacementBudget_of_boxes boxes⟩

/-- Sharp cubic point bound in high singular codimension with at least ten effective variables.

P. Deligne, *La conjecture de Weil. I* (1974), Theorem 8.4, pp. 302–303, for the smooth-block
exponential sums. -/
theorem largeSingularCodimension : Inference.largeSingularCodimension :=
  fun _ weil _ good ↦ largeSingularCodimension_of_goodReduction good weil

/-- Sharp point bound for smooth cubic sevenfolds.

P. Deligne, *La conjecture de Weil. I* (1974), Theorem 8.4, pp. 302–303, for the smooth-block
exponential sums. -/
theorem smoothSevenfolds : Inference.smoothSevenfolds :=
  fun _ weil _ good ↦ smoothSevenfolds_of_goodReduction good weil

/-- Original and reduced polar displacement geometry when c=4. -/
theorem codimFourShifts : Inference.codimFourShifts :=
  fun _ _ _ ↦ codimFourShifts_geometry

/-- Full-matrix correlated indicator in the split and Hermitian cases. -/
theorem matrixCorrelation : Inference.matrixCorrelation :=
  fun _ _ ↦ matrixCorrelation_of_rankSpectra

/-- Two actual short directions suffice on an invariant hyperplane section.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Corollary 12 and equations
(28) and (36). -/
theorem twoShortDirections : Inference.twoShortDirections :=
  fun flag lattice pub _ ↦ twoShortDirections_of_invariantSection flag lattice pub

/-- Integral affine points on ruled/singular-line slices.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Corollary 12 and equations
(28) and (36). For the minimum-frame and prime estimates, see T. D. Browning and D. R.
Heath-Brown, *Counting rational points on hypersurfaces* (2005), §2, (2.2), and M. Paredes and R.
Sasyk, *Uniform bounds for the number of rational points on varieties over global fields* (2022),
(2.14). -/
theorem affineRuledCubic : Inference.affineRuledCubic :=
  fun _ aux pub _ good _ ↦ affineRuledCubic_of_counting aux pub good

/-- Ideal-power depth and height estimates for ordinary boundary points. -/
theorem ordinaryBoundaryDepth : Inference.ordinaryBoundaryDepth :=
  fun _ _ _ _ _ ↦ DimensionGrowth.ordinaryBoundaryDepth

/-- Two-scalar incidence and its injective endpoint twists. -/
theorem endpointInjection {E : EtaleData} : Inference.endpointInjection E :=
  fun _ _ _ ↦ twoEndpointGeometry

/-- Opposite-scalar displacement geometry and Fourier bounds. -/
theorem oppositeShifts {E : EtaleData} : Inference.oppositeShifts E :=
  fun _ _ _ gauss _ ↦ ⟨DimensionGrowth.oppositeShifts_bound,oppositeCubic_fitsFifth gauss⟩

/-- A fourth-moment bound over finite extensions of an odd finite field gives a dimension bound
and uniform complexity for the top-weight support.

P. Deligne, *La conjecture de Weil. II* (1980), Theorem 3.4.1(ii), for the weights of the lisse
quotient. -/
theorem detectTopWeight : Inference.detectTopWeight referenceEtale :=
  referenceEtale_topWeightDetection

/-- Fourier support with a bounded invertible quadratic twist.

A. Beilinson, J. Bernstein and P. Deligne, *Faisceaux pervers* (1982), §4.1, especially 4.1.2. G.
Laumon, *Transformation de Fourier, constantes d’équations fonctionnelles et conjecture de Weil*
(1987), Theorem 1.3.2.3. W. Sawin, A. Forey, J. Fresán and E. Kowalski, *Quantitative sheaf
theory* (2023), Theorem 6.8, Propositions 6.21 and 6.24, Lemma 6.26 and Corollary 7.7 (numbering
of arXiv:2101.00635). For the dense charts in the proper birational comparison, see The Stacks
Project, Lemma 30.18.1 (Tag 0200). -/
theorem quadraticTwistSupport : Inference.quadraticTwistSupport referenceEtale :=
  fun plain _ ↦ Fourier.quadraticTwistSupport_of_referenceFourier plain

/-- Induction inside a fixed effective cubic family. -/
theorem fixedFamilyInduction : Inference.fixedFamilyInduction :=
  fixedFamilyInduction_of_shortQuotient

/-- Sharp point bound for six base-free independent quaternary quadrics. -/
theorem baseFreeSixOutputs : Inference.baseFreeSixOutputs :=
  fun budget _ good _ K _ _ ↦ baseFreeSix_sharpOfPrimeBox good K (baseFreeSix_goodPrimeBox budget.2 K)

/-- Slice estimate from the (2,3) complete intersection at infinity.

Katz's specialization gives the nonzero-frequency estimates. At zero frequency this uses
Marmon's affine point count in the prime-field case of Proposition 3.2.

N. M. Katz, *Estimates for ‘singular’ exponential sums* (1999), Theorems 5 and 15, pp. 879–880 and
888. O. Marmon, *The density of integral points on hypersurfaces of degree at least four* (2010),
Proposition 3.2, p. 223. -/
theorem polarSlice {E : EtaleData} : Inference.polarSlice E :=
  fun katz marmon _ _ ↦ polarSlice_of_katz_marmon katz marmon

/-- Lifting a local transform through free vertex variables. -/
theorem freeCoordinates : Inference.freeCoordinates :=
  fun _ _ ↦ DimensionGrowth.freeCoordinates

/-- Sparse rank-two shifts or direct point bounds in singular codimension four.

For the affine curve bound applied to rank-one conics, see G. Binyamini, R. Cluckers and F. Kato,
*Sharp bounds for the number of rational points on algebraic curves and dimension growth, over all
global fields* (2025), Corollary 12 and equations (28) and (36). -/
theorem originalRankTwo : Inference.originalRankTwo :=
  fun lattice _ _ boxes _ pair ↦ originalRankTwo_of_tangentFlags lattice pair boxes

/-- Classification of top-dimensional cubic components of exceptional polar shifts.

For the general minimal-degree classification, see D. Eisenbud, M. Green, K. Hulek and S. Popescu,
*Small schemes and varieties of minimal degree* (2006), Theorem 0.1. -/
theorem topShiftComponents : Inference.topShiftComponents :=
  fun cuts hilbert minimal _ ↦ topShiftComponents_of_smallGaussSections cuts hilbert minimal

/-- Frequency lines at rank-two and rank-three trace normals. -/
theorem determinantCosets : Inference.determinantCosets :=
  determinantCosets_of_matrixEstimates

/-- Two short directions in the vertex of a hyperplane section.

For the binary-conic fibre estimate, see G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for
the number of rational points on algebraic curves and dimension growth, over all global fields*
(2025), Corollary 12 and equations (28) and (36). -/
theorem invariantVertexSmallHeight : Inference.invariantVertexSmallHeight :=
  invariantVertexSmallHeight_of_twoShortDirections

/-- Nonnormal cubics and cones with plane cubic base.

The Stacks Project, Tags 031S, 0G4F and 0FD6 (Serre’s criterion and Bertini). -/
theorem nonnormalOrPlaneCubicBase : Inference.nonnormalOrPlaneCubicBase :=
  by
    intro affine _ _ K _ _ n
    have nonnormal := nonnormalCubic_of_ternarySections affine K n (by
      intro s _ _
      obtain ⟨frames, select⟩ := finiteIntegralTernarySections (3+s) (by omega)
      exact ⟨frames, fun F geo _ ↦ select K F geo⟩)
    apply (nonnormal.union (planeCubicBase_of_affineRuled K affine n)).monoFamily
    rintro F B _ ⟨dim,singular | rank⟩
    · exact Or.inl ⟨dim,singular⟩
    · exact Or.inr ⟨dim,rank⟩

/-- Singular-centre, zero-centre, opposite-scalar and diagonal rows for a regular binary pencil. -/
theorem pencilRows {E : EtaleData} : Inference.pencilRows E :=
  fun _ _ _ _ ↦ Pencil.pencilRows_proof

/-- Compact ranks and exponential sums for the binary and ternary cubic ratio phase.

P. Deligne, *La conjecture de Weil. I* (1974), Lemma 8.5 and (8.10), pp. 303–305, for the smooth
leading-form family. -/
theorem cubicRatio : Inference.cubicRatio referenceEtale :=
  fun support _ _ detect _ tr ratio ↦
    CubicRatio.cubicRatio_graphRealization referenceEtaleGraphSeed support detect tr referenceEtale_uniformBetti ratio

/-- Regular-centre moment for two independent binary outputs in six quadratic variables. -/
theorem twoOutputMoment {E : EtaleData} : Inference.twoOutputMoment E :=
  fun _ _ _ ↦ twoOutputMoment_of_inverseDifference

/-- Signed fourth moment for a single square output. -/
theorem squareOutputMoment {E : EtaleData} : Inference.squareOutputMoment E :=
  fun _ _ _ ↦ squareOutputMoment_of_inverseDifference

/-- Regular-centre estimate in three normals after geometric base change. -/
theorem regularTernaryCentre : Inference.regularTernaryCentre referenceEtale :=
  fun _ _ _ _ ↦ RegularTernaryCentre.referenceEtale_regularTernaryCentre

/-- Displacement strata for the six-direction polar slice in high singular codimension. -/
theorem highCodimPolarStrata {E : EtaleData} : Inference.highCodimPolarStrata E :=
  fun _ _ _ _ _ _ ↦ highCodimPolarStrata_geometry

/-- Point bounds for generically finite six-output systems with finite projective base. -/
theorem finiteBaseSixOutputs : Inference.finiteBaseSixOutputs :=
  fun endpoint budget good _ top gauss diff ↦
    finiteBaseSixOutputs_proved endpoint budget.2 good top gauss diff

/-- Six ternary outputs in the smaller-image branch. -/
theorem sixIndependentTernaryQuadrics : Inference.sixIndependentTernaryQuadrics :=
  fun endpoint budget _ top gauss good difference ↦
    sixIndependentTernaryQuadrics_of_openEndpoints referenceEtaleSeed geometricCoefficientEmbedding
      (EndpointOrthogonality.manuscriptOrthogonality_of_traceAndBetti referenceEtaleSeed geometricCoefficientEmbedding
        Deligne.referenceEtale_traceAndWeights referenceEtale_uniformBetti)
      endpoint budget.2 top gauss good difference

/-- Quaternary nonzero-centre fibre bounds and the opposite rank test. -/
theorem fourNormalRows {E : EtaleData} : Inference.fourNormalRows E :=
  fun _ _ _ _ _ ↦ DimensionGrowth.fourNormalRows

/-- Single transform for a four-normal system with fibre dimension at most one. -/
theorem fourNormalSingle : Inference.fourNormalSingle referenceEtale :=
  fun _ _ _ ↦ fourNormalSingle_of_traceAndBetti referenceEtaleSeed geometricCoefficientEmbedding
    Deligne.referenceEtale_traceAndWeights referenceEtale_uniformBetti

/-- Uniform counting on the determinant and two hyperplane types. -/
theorem determinantAndSections : Inference.determinantAndSections :=
  fun cosets matrix budget _ good difference descent ↦
    determinantAndSections_of_correlation good budget.2 difference descent matrix cosets

/-- All integral cubic threefolds. -/
theorem cubicThreefolds : Inference.cubicThreefolds :=
  by
    intro desc proj nonnormal lines surfaces aux quadrics published ruled
    exact cubicThreefolds_of_goodSections desc proj nonnormal surfaces quadrics published
      (goodThreefoldSections_of_counting lines aux published ruled)

/-- Cubic coefficient-height cutoff at exponent 19/25.

For the other-prime argument, see M. Paredes and R. Sasyk, *Uniform bounds for the number of
rational points on varieties over global fields* (2022), Claim 3.17 and §2.4, (2.12)–(2.14)
(arXiv:2101.12174v4). -/
theorem strongCoefficientCutoff : Inference.strongCoefficientCutoff :=
  by
    intro nonnormal ruledCase other gain boundary primes restriction geometry counting lattices good denominators
    apply strongCoefficientCutoff_of_lowCurves nonnormal ruledCase other gain primes restriction geometry counting
    intro K _ _
    exact ordinaryLowCurveEstimate_proved other gain K

/-- Large ternary quadratic block, at least two binary outputs, over K. -/
theorem largeTernaryBlock : Inference.largeTernaryBlock referenceEtale :=
  largeTernaryBlock_of_manuscriptInputs

/-- Local rows for the quadric component at N=s−3≥7. -/
theorem quadricLocalRows : Inference.quadricLocalRows referenceEtale :=
  fun _ _ _ projection gauss _ _ centre _ _ ↦ quadricLocalRows_of_manuscriptInputs centre projection gauss

/-- Six outputs on a descended singular plane, arbitrary base. -/
theorem descendedSingularPlane : Inference.descendedSingularPlane :=
  fun finiteBase ternary _ budget good top _ diff ↦
    descendedSingularPlane_proved finiteBase ternary top good budget.2 diff

/-- Sharp point bound for rank-one determinant sections and ternary systems with at least five
outputs.

For the comparison using the Kloosterman sheaf at a rank-one centre, see N. M. Katz, *Gauss sums,
Kloosterman sums, and monodromy groups* (1988), Theorem 4.1.1, Corollary 4.1.2 and §7.4.1. For the
compact weight bound in that argument, see P. Deligne, *La conjecture de Weil. II* (1980),
Corollary 3.3.4. -/
theorem ternaryQuadricsOrRankOneSection : Inference.ternaryQuadricsOrRankOneSection referenceEtale :=
  fun six _ support orth budget _ good _ _ _ diff _ _ ↦
    ternaryQuadricsOrRankOneSection_of_jointOpenEndpoints referenceEtaleSeed geometricCoefficientEmbedding
      orth support six good budget.2 diff

/-- High coefficient-height count outside singular codimension one.

For related affine conic estimates, see C. Liu, *Conics and rational points of bounded height on
cubic surfaces* (2026), arXiv:2601.10895v5, Propositions 8.1 and 8.7, Theorem 8.8 and Corollary
8.10. -/
theorem coarseCoefficientCutoff : Inference.coarseCoefficientCutoff :=
  coarseCoefficientCutoff_from_slices

/-- Single large prime for the actual shifts and the diagonal. -/
theorem onePrimeForShifts : Inference.onePrimeForShifts :=
  fun _ _ pub _ _ _ _ ↦ onePrimeForShifts_of_counting pub

/-- Descent for geometric six-output planes. -/
theorem geometricSingularPlane : Inference.geometricSingularPlane referenceEtale :=
  fun ground _ _ _ _ _ _ _ ↦ SixPolarBinaryModel.geometricSingularPlane_of_topDegreeTwists ground
    (referenceEtale_topDegreeTwists Deligne.referenceEtale_traceAndWeights
      referenceEtale_uniformBetti DimensionGrowth.boxesAndGrid)

/-- Two skew base lines or five outputs on a plane conic. -/
theorem skewLinesOrConic : Inference.skewLinesOrConic referenceEtale :=
  skewLinesOrConic_of_manuscriptInputs referenceEtaleSeed geometricCoefficientEmbedding
    (EndpointOrthogonality.manuscriptOrthogonality_of_traceAndBetti referenceEtaleSeed geometricCoefficientEmbedding
      Deligne.referenceEtale_traceAndWeights referenceEtale_uniformBetti)
    (goodReduction_of_primeEstimates numberFieldPrimeEstimates)
    ⟨DimensionGrowth.twoPrimeDifference, arithmeticTwoPrimeDifference, vertexDisplacement_budget⟩

/-- Cones on cubic surfaces. -/
theorem surfaceBase : Inference.surfaceBase :=
  surfaceBase_of_shortQuotient

/-- Exceptional four-output system (x²,y²,yz,yw). -/
theorem exceptionalFourOutputModel : Inference.exceptionalFourOutputModel referenceEtale :=
  fun _ support _ _ ↦ ExceptionalFour.sharpOfManuscriptOrthogonality
    (goodReduction_of_primeEstimates numberFieldPrimeEstimates) referenceEtaleSeed geometricCoefficientEmbedding
    EndpointOrthogonality.properCurveBaseChange Deligne.referenceEtale_traceAndWeights referenceEtale_uniformBetti support

/-- All integral cubic fourfolds. -/
theorem cubicFourfolds : Inference.cubicFourfolds :=
  by
    intro desc proj nonnormal cones _ _ surfaces conics covers quadrics published ruledGeometry
    apply cubicFourfolds_of_goodSections desc proj nonnormal cones surfaces quadrics published
    apply goodFourfoldSections_of_surfaceEstimate
    exact goodCubicSurface_of_curveGeometry covers published conics (goodSurfaceLines_of_ruledGeometry ruledGeometry)
      (cubicSurfaceConicGeometry_of_projection proj)

/-- Cones with three-dimensional base. -/
theorem threefoldBase : Inference.threefoldBase :=
  threefoldBase_of_linearCount threefoldBase_longLinearCount

/-- Short flags, proper surface sections and contained alternatives. -/
theorem shortFlags : Inference.shortFlags := by
  intro _ conics fourfolds _ _ pub aux lines geometry surfaces lattice
  apply shortFlags_of_exceptionalPoints pub aux conics surfaces lines geometry
  apply shortFlagExceptions_of_minimumFlags lattice
  · intro K _ _ η hη
    apply minimumFlagExceptions_of_regularSections fivefoldFlag_indices.1 fivefoldFlag_indices.2
    exact regularMinimumExceptions_of_abnormal lattice K 0 hη
      (abnormalHyperplanePoints_at_cutoff K 4 (by decide) hη (fourfolds K 6 η hη))
      (abnormalInitial_ambient_empty K 6 η)
  · intro K _ _ η hη fivefold
    apply minimumFlagExceptions_of_regularSections sixfoldFlag_indices.1 sixfoldFlag_indices.2
    apply regularMinimumExceptions_of_abnormal lattice K 1 hη
    · exact abnormalRankSix_at_cutoff surfaces fourfolds K hη
    · exact abnormalHyperplanePoints_at_cutoff K 5 (by decide) hη (fivefold 7 η hη)

/-- Uniform point bound for integral cubic fivefolds. -/
theorem cubicFivefolds : Inference.cubicFivefolds :=
  fun flags nonnormal smallBase cones surfaces desc proj ↦
    cubicFivefolds_of_shortFlags flags surfaces nonnormal smallBase cones desc proj

/-- Uniform point bound for integral cubic sixfolds.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Theorem 4, (6). -/
theorem cubicSixfolds : Inference.cubicSixfolds :=
  fun five flags _rect _four pub nonnormal cones surfaces _quad desc proj ↦
    cubicSixfolds_of_parentlessCount five flags surfaces pub nonnormal cones desc proj
      (sixfoldParentlessCount_of_fibres pub sixfoldParentlessFibres)

/-- All integral cubic fivefolds and sixfolds.

For the sixfold branch, see G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of
rational points on algebraic curves and dimension growth, over all global fields* (2025), Theorem
4, (6). -/
theorem fiveAndSixfolds : Inference.fiveAndSixfolds :=
  fiveAndSixfolds_of_cases

/-- Arbitrary vertices over base dimension at most four. -/
theorem basesThroughFour : Inference.basesThroughFour :=
  basesThroughFour_of_shortQuotient

/-- Eight-weight rectangular and linear alternatives on an original quotient. -/
theorem eightWeightAlternatives : Inference.eightWeightAlternatives :=
  fun six _ rect lin _ _ ↦ eightWeightAlternatives_of_tenBinary
    DimensionGrowth.boxesAndGrid DimensionGrowth.latticeMinima lin rect six
    (eightWeight_tenBinaryCount DimensionGrowth.boxesAndGrid DimensionGrowth.latticeMinima lin)

/-- Arbitrary cones with a five-dimensional cubic base. -/
theorem fivefoldBase : Inference.fivefoldBase :=
  fun strong coarse lower five six quotient lin _quadrics rect _pub frames lattice boxes nonnormal ↦
    fivefoldBase_of_rankTwoResidual strong coarse lower five six quotient lin rect frames lattice boxes nonnormal
      (fun K _ _ A hA ↦ fivefoldRankTwo_of_heavyFibres boxes lattice K A hA
        (fivefoldHeavyFibreEstimate_of_three rect K A hA.le
          (fivefoldThreeHeavyEstimate_of_planes boxes lattice K A
            (fivefoldThreeHeavyPlaneEstimate_of_fullKernel A hA.le (fourCoordinateDivisorEstimate_proof K)))))

/-- Original-lattice count of exceptional polar displacement directions. -/
theorem originalExceptionalDirections : Inference.originalExceptionalDirections :=
  fun geometry bases projection quad pub desc _ _ ↦
    originalExceptionalDirections_of_components geometry bases projection quad pub desc

/-- The polar and small-radical alternatives for an eight-variable quotient at low coefficient
height and without short vertex vectors. The fixed dilation accounts for the quotient frame and
balanced projective representatives. -/
theorem eightVariablePolarTest : Inference.eightVariablePolarTest :=
  fun rect lin divide _ _ frames ↦ eightVariablePolarTest_of_flagCounts rect frames
    DimensionGrowth.boxesAndGrid DimensionGrowth.latticeMinima lin divide

/-- Sevenfolds with large Gauss image or small singular locus.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Theorem 4, (6). -/
theorem sevenfoldGaussImage : Inference.sevenfoldGaussImage := by
  intro bases _ quotient six five four flags moment pub nonnormal desc proj quad boxes lattice
  apply sevenfoldGaussImage_of_smoothWitnesses bases quotient six nonnormal flags pub desc proj quad boxes lattice
  intro K _ _ ε hε L hL
  apply sevenfoldSmoothResidual_of_geometry pub K hε hL
  apply sevenfoldSpaceGeometry_of_charts four pub desc proj quad K ε L
  apply sevenfoldResidualCharts_of_openGeometry K ε L
  apply sevenfoldOpenGeometry_of_tangents K ε L
  apply sevenfoldOpenTangentGeometry_of_flags K hε
  apply sevenfoldShortFlagGeometry_of_initialSections lattice K hε
  · exact fun _ hom irr rank small _ ↦ sevenfold_smallSingular_largeGauss hom irr rank small
  · apply sevenfold_abnormalMinimum_of_fourParents lattice four five K hε
    apply sevenfold_markedFour_of_frameCover K hε
    exact sevenfold_frameCover_of_fourSpaceFibres K (sevenfold_fourSpacePointGeometry K)

/-- Every vertex when the vertex-free base has dimension ≤5.

For Serre’s criterion and Bertini in the nonnormal case, see The Stacks Project, Tags 031S, 0G4F
and 0FD6. -/
theorem basesThroughFive : Inference.basesThroughFive :=
  basesThroughFive_of_cases

/-- Codimension-four polar pencils and exceptional displacement geometry.

For the affine point count at zero frequency, see O. Marmon, *The density of integral points on
hypersurfaces of degree at least four* (2010), Proposition 3.2, p. 223. For the Betti bound, see
N. M. Katz, *Sums of Betti numbers in arbitrary characteristic* (2001), Theorem 12. -/
theorem fourPolarRows : Inference.fourPolarRows := by
  intro sections slice strata trueMidpoint trueRank twists marmon budget good primes boxes lattice pair leading
  apply fourPolarRows_of_retainedRows
  apply fourPolarRetainedRows_of_localTable trueMidpoint lattice pair boxes
  apply fourPolarLocalTable_of_pointwise strata
  apply fourPolarPointwise_of_ternarySlice sections marmon slice leading budget.2
  exact fourPolar_ternarySliceBound twists leading budget.2

/-- Determinant recognition when a maximal singular component spans the ambient space.

For the general minimal-degree classification, see D. Eisenbud, M. Green, K. Hulek and S. Popescu,
*Small schemes and varieties of minimal degree* (2006), Theorem 0.1. -/
theorem ambientSpanRecognition : Inference.ambientSpanRecognition :=
  fun _ determinants _ _ small ↦ ambientSpanRecognition_of_counts determinants small

/-- A plane in the four-normal base. -/
theorem planeInBase : Inference.planeInBase referenceEtale :=
  planeInBase_of_manuscriptInputs referenceEtaleSeed geometricCoefficientEmbedding
    Deligne.referenceEtale_traceAndWeights referenceEtale_uniformBetti
    (referenceEtale_topDegreeTwists Deligne.referenceEtale_traceAndWeights
      referenceEtale_uniformBetti DimensionGrowth.boxesAndGrid)

/-- Uniform `B^(7+ε)` bound for rational points of height at most `B` on integral cubic sevenfolds
over each fixed number field and in each projective ambient dimension.

For the general minimal-degree classification, see D. Eisenbud, M. Green, K. Hulek and S. Popescu,
*Small schemes and varieties of minimal degree* (2006), Theorem 0.1. -/
theorem cubicSevenfolds : Inference.cubicSevenfolds :=
  cubicSevenfolds_of_recognition

/-- Uniform point bounds for integral cubics of dimensions one through seven. -/
theorem lowDimensionalCubics : Inference.lowDimensionalCubics :=
  lowDimensionalCubics_of_cases

/-- Uniform point bound for the nine-variable model with a ground-field presentation. -/
theorem nineVariableRationalModel : Inference.nineVariableRationalModel referenceEtale :=
  NineRegular.ofManuscriptInputs

/-- Finite base in four normal variables. -/
theorem finiteFourNormalBase : Inference.finiteFourNormalBase referenceEtale :=
  finiteFourNormalBase_inference referenceEtaleSeed traceAndWeights uniformBetti

/-- One base line, generically finite map and small nonzero fibres. -/
theorem singleLineSmallFibers : Inference.singleLineSmallFibers referenceEtale :=
  singleLineSmallFibers_of_openEndpoints referenceEtaleSeed geometricCoefficientEmbedding

/-- Eight effective variables with a moving kernel and a regular binary block. -/
theorem movingEightModel : Inference.movingEightModel :=
  fun _ _ _ strong ind six seven _ ↦ MovingEightPair.movingEight_of_tenIntegral six seven strong ind
    (fun K _ _ ↦ MovingEightPair.tenIntegral_of_residueDescent MovingEightPair.residueFrameDescent_proved K)

/-- Regular pencils in m≥7 nondegenerate quadratic variables. -/
theorem largeRegularPencil : Inference.largeRegularPencil referenceEtale :=
  RegularPencil.largeRegularPencilInference referenceEtale
    Deligne.referenceEtale_traceAndWeights referenceEtale_uniformBetti

/-- Regular pencils with six quadratic variables and arbitrary vertex. -/
theorem sixVariableRegularPencil : Inference.sixVariableRegularPencil referenceEtale :=
  fun _ _ _ _ seven _ _ _ _ _ ratio _ _ _ _ ↦
    (SixRegular.regularPencils_of_sevenfolds_of_ratioDescent seven ratio).1

/-- Uniform cubic point bound in singular codimension at least five.

For the local slice estimates, see N. M. Katz, *Estimates for ‘singular’ exponential sums* (1999),
Theorems 5 and 15, pp. 879–880 and 888. O. Marmon, *The density of integral points on
hypersurfaces of degree at least four* (2010), Proposition 3.2, p. 223. -/
theorem codimensionAtLeastFive : Inference.codimensionAtLeastFive :=
  fun low strong ind _ gauss _ _ good _ slice budget weil ↦
    codimensionAtLeastFive_of_polarAverages low strong ind good gauss slice weil budget.2

/-- Uniform cubic point bound in singular codimension four. -/
theorem codimensionFour : Inference.codimensionFour :=
  fun rows low small strong ind _ _ diff ↦ codimensionFour_of_polarRows rows low small strong ind diff

/-- Uniform cubic point bound in singular codimension two. -/
theorem codimensionTwo : Inference.codimensionTwo :=
  fun hilbert low small linear _ sectionBound strong ind _ ↦
    codimensionTwo_of_shortSections hilbert low small linear sectionBound strong ind

/-- Uniform cubic point bound when a maximal singular component spans a hyperplane. -/
theorem hyperplaneSpan : Inference.hyperplaneSpan :=
  fun hilbert small low _ _ strong ind ↦
    hyperplaneSpan_of_weights hilbert small low strong ind DimensionGrowth.boxesAndGrid

/-- Squarefree binary section with no binary outputs. -/
theorem noBinaryOutputs : Inference.noBinaryOutputs :=
  fun flag _ _ _ _ _ _ _ ↦ noBinaryOutputs_of_transverseDeterminant flag

/-- Five outputs, a single base line. -/
theorem fiveOutputsOneLine {E : EtaleData} : Inference.fiveOutputsOneLine E :=
  fun conics small _ _ seven _ ↦ fiveOutputsOneLine_of_smallFibers conics small seven

/-- Point bounds for regular pencils modulo the common radical at effective rank at least nine. -/
theorem largeRegularModuloRadical : Inference.largeRegularModuloRadical referenceEtale :=
  fun ordinary seven _ _ _ _ _ _ _ ↦ RegularRadical.largeRegularModuloRadical_proof ordinary seven

/-- Eight effective variables with a regular pencil after the common radical is removed. -/
theorem eightVariableRegularQuotient : Inference.eightVariableRegularQuotient := by
  intro six low strong ind flag _ lin _ _
  exact eightRegularQuotient_of_sixPencil six low strong ind flag lin DimensionGrowth.boxesAndGrid

/-- Cubic point bound for quadric spans in singular codimension three and effective rank at least
ten. -/
theorem largeQuadricSpan : Inference.largeQuadricSpan := by
  intro _binary prime rows flags ind strong sectionBound pair opposite budget
  exact largeQuadricSpan_of_scalarRows ind strong flags sectionBound prime rows pair opposite.2 budget.2

/-- A base line and isolated points / a generically finite single line. -/
theorem lineAndIsolatedPoints : Inference.lineAndIsolatedPoints referenceEtale :=
  lineAndIsolatedPoints_inference_of_geometricSources referenceEtaleSeed traceAndWeights uniformBetti

/-- Moving radicals with at least nine effective variables. -/
theorem movingRadicals : Inference.movingRadicals referenceEtale :=
  MovingRadical.movingRadicals_inference referenceEtale

/-- Regular pencil modulo any common radical. -/
theorem regularModuloRadical : Inference.regularModuloRadical := by
  intro small _ six large K _ _ n
  obtain ⟨largeWithEpsilon, largeSharp⟩ := large K n
  refine ⟨(((small K n).union (six K n)).union largeWithEpsilon).monoFamily ?_, largeSharp⟩
  rintro F _ _ ⟨m, pencil⟩
  by_cases high : 9 ≤ effective F
  · exact Or.inr ⟨high, m, pencil⟩
  by_cases low : effective F ≤ 7
  · exact Or.inl (Or.inl low)
  obtain ⟨P, rank, model, minimum, regular⟩ := pencil
  have : m = 6 := by omega
  subst m
  exact Or.inl (Or.inr ⟨P, rank, model, minimum, regular⟩)

/-- Single base line with a surface as image. -/
theorem singleLineSurfaceImage : Inference.singleLineSurfaceImage referenceEtale :=
  singleLineSurfaceImage_inference_of_geometricSources referenceEtaleSeed geometricCoefficientEmbedding
    EndpointOrthogonality.properCurveBaseChange Deligne.referenceEtale_traceAndWeights referenceEtale_uniformBetti

/-- Cubic point bound for codimension-two singular-component spans at effective rank at least
nine. -/
theorem largeCodimensionTwoSpan : Inference.largeCodimensionTwoSpan :=
  largeCodimensionTwoSpan_fromNormalPencil

/-- Cubic point bound for a maximal linear singular component in singular codimension three. -/
theorem maximalLinearComponent : Inference.maximalLinearComponent referenceEtale :=
  PlaneConicFour.inference (goodReduction_of_primeEstimates numberFieldPrimeEstimates)
    referenceEtaleSeed geometricCoefficientEmbedding

/-- Cubic point bound when a maximal singular component spans a codimension-two space. -/
theorem codimensionTwoSpan : Inference.codimensionTwoSpan :=
  codimensionTwoSpan_fromNormalPencils

/-- Cubic point bound for quadric spans in singular codimension three and effective rank nine. -/
theorem nineVariableQuadricSpan : Inference.nineVariableQuadricSpan referenceEtale :=
  referenceEtale_obligations.nineVariableQuadricSpan

/-- Hessian flag height and roots of the two binary outputs at s=8. -/
theorem eightVariableHessian : Inference.eightVariableHessian :=
  fun _ _ _ _ _ _ height _ ↦ eightVariableHessian_of_flagHeight height

/-- Two conjugate radical spaces and actual differences. -/
theorem conjugateRadicalPair : Inference.conjugateRadicalPair :=
  fun _ _ _ _ _ _ _ _ ↦ conjugateRadicalPair_bound

/-- Cubic span classification and point bounds outside the codimension-two and quadric spans. -/
theorem commonOtherSpans : Inference.commonOtherSpans :=
  commonOtherSpans_of_cases

/-- Cubic point bound for quadric spans in singular codimension three and effective rank eight. -/
theorem eightVariableQuadricSpan : Inference.eightVariableQuadricSpan := by
  intro six seven inductionStep cutoff flag _binary polar hessian pair linear sectionCount boxes
  exact eightVariableQuadricSpan_of_splitPolarHeight six seven inductionStep cutoff flag polar hessian linear
    sectionCount boxes pair splitPolar_geometricHeight

/-- Cubic point bounds outside the quadric-span branch at effective rank at least eight. -/
theorem otherSpans : Inference.otherSpans :=
  otherSpans_of_cases

/-- Cubic point bounds outside the quadric-span branch at effective rank at least nine. -/
theorem largeOtherSpans : Inference.largeOtherSpans :=
  largeOtherSpans_of_cases

/-- Uniform dimension growth for integral projective varieties over a fixed number field. -/
theorem dimensionGrowth : Inference.dimensionGrowth :=
  dimensionGrowth_of_cases

/-- Uniform point bounds for all cubics of effective rank at least ten, including the quadric-span
branch. -/
theorem atLeastTenEffective : Inference.atLeastTenEffective :=
  atLeastTenEffective_of_cases

/-- Uniform point bounds for all cubics of effective rank nine, including the quadric-span branch. -/
theorem nineEffective : Inference.nineEffective :=
  nineEffective_of_cases

end Step

end DimensionGrowth
