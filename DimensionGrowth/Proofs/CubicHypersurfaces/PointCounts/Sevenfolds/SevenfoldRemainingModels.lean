/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFixedDegreeReduction
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeDimensionGrowth
import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantResidueQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryFibres
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricsThroughSpanningCone
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldHyperplaneGauss
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldLinearSpanDeterminant
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldQuadricSpanGauss
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSixSpaceGauss
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularSpaceNormalModel
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularSpans
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Cones.SmallCubicCones

/-! Cubic sevenfolds with small Gauss image and the remaining nine-coordinate family. The residual
family retains the cutoff and the vertex condition in the height of the original cubic over its
field of definition. -/

public noncomputable section
open Module
namespace DimensionGrowth

theorem sevenfoldGaussImage_proved : Claim.sevenfoldGaussImage :=
  sevenfoldGaussImage_of_fixedDegrees fixedHigherDegreeHypersurfaceBounds_proved

/-- Recognition in characteristic zero uses only the quadratic ideal and
span bound in the two intermediate spans. -/
theorem sevenfoldRecognition_of_quadraticIdeal (hilbert : Claim.quadraticIdealOfSpan) :
    Claim.sevenfoldRecognition := by
  intro K _ _ F geo normal large image nonspanning dimension
  rcases dimension with fourfold | fivefold
  · by_cases linear : spanCase F 4
    · exact Or.inr (Or.inl (sevenfold_linearSpan_determinant geo large image fourfold linear))
    have codim : singularCodim F 3 := ⟨5,fourfold,by decide⟩
    have small : ¬6≤affineDim (gaussCone (geometric F)) :=
      fun high ↦ (by decide : ¬(6:WithBot ℕ∞)≤5) (high.trans image)
    obtain ⟨j,limit,span⟩ := exists_spanCase_of_singularCodim geo.1 codim
    interval_cases j
    · exact (nonspanning ⟨codim,span⟩).elim
    · exact (small (sevenfold_hyperplaneSpan_largeGauss hilbert geo large fourfold span)).elim
    · exact (small (sevenfold_sixSpaceSpan_largeGauss hilbert geo large fourfold span linear)).elim
    · exact (small (sevenfold_quadricSpan_largeGauss geo large fourfold span)).elim
    · exact (linear span).elim
  · exact Or.inr (Or.inr (sevenfold_fiveDimensionalSingular_normal hilbert geo large image fivefold))

/-- The exceptional determinant section and a five-output ternary form
both have at most eight independent first derivatives over the original field. -/
theorem sevenfoldResidualModel_effective_le_eight {K : Type} [Field K] [CharZero K] {n : ℕ}
    {F : Poly K n} (model : determinantSection (geometric F) 1 ∨ geomNormal F 3 5 (fun _ ↦ True)) :
    effective F ≤ 8 := by
  rw [← effective_baseChange (E := Alg K) F]
  change effective (geometric F) ≤ 8
  rcases model with det | ⟨M,presentation,_⟩
  · exact (determinantSection_effectiveRank det).le
  · simpa only [finrank_prod,finrank_fin_fun,show 5+3=8 by decide] using effective_le_presentation presentation

/-- At scale `B`, the possible exceptions in the cubic sevenfold classification have one long
vertex direction and small coefficient height in the original coordinates. -/
@[expose] def sevenfoldResidualFamily {K : Type} [Field K] [NumberField K] (A : ℝ) : Family K 9 :=
  fun F B ↦ effective F = 8 ∧ coeffHeight F < B^(19/25:ℝ) ∧ shortFree F (A*B) ∧
    (determinantSection (geometric F) 1 ∨ geomNormal F 3 5 (fun _ ↦ True))

/-- Outside the indicated family, `Claim.determinantAndSections`, `Claim.ambientSpanRecognition`
and the six-output count suffice. Neither an estimate for a rank-one trace normal nor an estimate
for five independent ternary outputs is used here. -/
theorem sevenfoldOutsideResidual_of_modelCounts (ambient : Claim.ambientSpanRecognition)
    (determinant : Claim.determinantAndSections) (six : Claim.sixIndependentTernaryQuadrics)
    (K : Type) [Field K] [NumberField K] (A : ℝ) (pos : 0<A) :
    withEpsilon K 9 (fun F B ↦ ¬sevenfoldResidualFamily A F B) := by
  have initial := sevenfold_vertexAndNonnormalCount (fivefoldBase_of_strongCutoff strongCoefficientCutoff_proved)
    shortVertexQuotient cubicSixfolds_proved nonnormalOrPlaneCubicBase_proved K A pos
  apply (initial.union <| (strongCoefficientCutoff_proved K 9).union <| (sevenfoldGaussImage_proved K).union <|
    (ambient K 9).2.union <| (determinant K 9).withEpsilon.union (six K 9).withEpsilon).monoFamily
  intro F B geo outside
  by_cases removed : singularCodim F 1 ∨ effective F ≤ 7 ∨ ¬shortFree F (A*B)
  · exact Or.inl removed
  right
  by_cases high : B^(19/25:ℝ) ≤ coeffHeight F
  · exact Or.inl ⟨by decide,high⟩
  right
  push Not at removed
  have exclude (model : determinantSection (geometric F) 1 ∨ geomNormal F 3 5 (fun _ ↦ True)) : False :=
    outside ⟨by have := sevenfoldResidualModel_effective_le_eight model; omega,
      lt_of_not_ge high,removed.2.2,model⟩
  rcases sevenfold_modelCases (sevenfoldRecognition_of_quadraticIdeal quadraticIdealOfSpan_bound) geo with
    divisorial | low | gauss | spanning | det | rankOne | ⟨f,M,presentation,large⟩
  · exact (removed.1 divisorial).elim
  · exact (by omega : False).elim
  · exact Or.inl gauss
  · exact Or.inr (Or.inl spanning)
  · exact Or.inr (Or.inr (Or.inl det))
  · exact (exclude (Or.inl rankOne)).elim
  · have upper := ternaryOutputs_le_six M
    rcases (show f=5 ∨ f=6 by omega) with rfl | rfl
    · exact (exclude (Or.inr ⟨M,presentation,trivial⟩)).elim
    · exact Or.inr (Or.inr (Or.inr ⟨M,presentation,trivial⟩))

end DimensionGrowth
