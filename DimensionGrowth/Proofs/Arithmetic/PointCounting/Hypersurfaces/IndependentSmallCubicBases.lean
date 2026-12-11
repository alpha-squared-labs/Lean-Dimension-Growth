/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.SmallWeightConeFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldGoodSections
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.AuxiliaryCovers
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeProductDegree
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeSurfaceCount
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.GoodPrimes
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.IncidenceHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.IndependentCubicSurfaces
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.IntegralPlaneSections
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.LineCount
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.NonnormalCubicSlices
import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.NumberFieldPrimeEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedTernary
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.RuledCubicSurface
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.UniformAffineCurveCount

/-! The affine and projective counting inputs for the ruled-slice and cubic threefold counts and
the cubic fourfold count, over every fixed number field and in the original heights. -/

public noncomputable section
namespace DimensionGrowth

theorem curveCountingInput_proved : CurveCountingInput := by
  refine ⟨projectiveCurvePointBounds_proved, ?_⟩
  intro K _ _ N _
  obtain ⟨C,one,count⟩ := uniformAffineCurve_count K N
  exact ⟨C,12,zero_lt_one.trans_le one,fun I _ B hi hd hB two ↦ count I B hi hd two hB⟩

theorem goodReduction_of_primeIdealEstimates (primes : Claim.primeIdealEstimates) : Claim.goodReduction := by
  refine ⟨finiteIncidenceHeight_bound, ?_⟩
  intro K _ _ n A η hA hη
  obtain ⟨Bp,selectPrime⟩ := exists_good_prime K primes A η hA hη
  obtain ⟨C,reconstruct⟩ := cubicCoefficient_reconstruction K n
  exact ⟨C,max 1 Bp,fun B big ↦ ⟨reconstruct B ((le_max_left ..).trans big),
    selectPrime B ((le_max_right ..).trans big)⟩⟩

/-- The ruled affine cubic estimate, including translated cones with arbitrary rational vertex. -/
theorem affineRuledCubic_proved : Claim.affineRuledCubic :=
  affineRuledCubic_of_curves surfaceAndConicCovers curveCountingInput_proved
    (goodReduction_of_primeIdealEstimates numberFieldPrimeEstimates)

theorem nonnormalOrPlaneCubicBase_of_affineBound (affine : Claim.affineRuledCubic) :
    Claim.nonnormalOrPlaneCubicBase := by
  intro K _ _ n
  have nonnormal := nonnormalCubic_of_ternarySections affine K n (by
    intro s _ _
    obtain ⟨frames,select⟩ := finiteIntegralTernarySections (3+s) (by omega)
    exact ⟨frames,fun F geo _ ↦ select K F geo⟩)
  apply (nonnormal.union (planeCubicBase_of_affineRuled K affine n)).monoFamily
  rintro F B _ ⟨dim,singular | rank⟩
  · exact Or.inl ⟨dim,singular⟩
  · exact Or.inr ⟨dim,rank⟩

/-- The count for nonnormal cubics and cones with plane cubic base, uniformly over the nonnormal
family and the family of cones with integral plane cubic base. -/
theorem nonnormalOrPlaneCubicBase_proved : Claim.nonnormalOrPlaneCubicBase :=
  nonnormalOrPlaneCubicBase_of_affineBound affineRuledCubic_proved

/-- The coarse coefficient-height cutoff in the original coordinate box. -/
theorem coarseCoefficientCutoff_proved : Claim.coarseCoefficientCutoff :=
  coarseCutoff_of_affineSlices retainedTernaryRestriction
    (smoothAffine_highCoefficients_of_curves surfaceAndConicCovers curveCountingInput_proved)

/-- The contribution of good hyperplanes in the cubic threefold count. -/
theorem goodThreefoldSections_proved : goodThreefoldSectionEstimate :=
  goodThreefoldSections_of_curves lineCount surfaceAndConicCovers projectiveCurvePointBounds_proved ruledSurfaceGeometry

/-- In the bad-hyperplane contribution for the cubic threefold count, a fixed degree at
least four occurs only in dimension two. A coefficient-uniform estimate
for geometric integral surfaces in ordinary projective three-space suffices. -/
theorem cubicThreefolds_proved : Claim.cubicThreefolds :=
  cubicThreefolds_of_surfaceBounds conjugateIntersection finiteProjection nonnormalOrPlaneCubicBase_proved
    (fun K _ _ ↦ fixedDegreeIntegralSurface_count K 4) goodThreefoldSections_proved

end DimensionGrowth
