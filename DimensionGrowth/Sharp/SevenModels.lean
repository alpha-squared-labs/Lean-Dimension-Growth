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

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldRemainingModels
public import DimensionGrowth.Sharp.SevenGauss
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.QuinticSpanningDeterminant
import Mathlib.Tactic

/-! Exact endpoint. Adapted from SevenfoldRemainingModels. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth


open SharpHeavy

def Claim.cubicSevenfold : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], sharpHypersurfaceAt K 7 3

theorem SharpSeven.combine (det : Claim.determinantAndSections)
    (ternary : Claim.ternaryQuadricsOrRankOneSection) : Claim.cubicSevenfold := by
  intro K _ _
  obtain ⟨C,hC,bound⟩ := join (Result.sharpSevenInitial K 1 zero_lt_one)
    (join (Result.sharpSevenGauss K) (join (det K 9) (ternary K 9)))
  refine ⟨C,hC,?_⟩
  intro F geo B big
  have cases := sevenfold_modelCases (sevenfoldRecognition_of_quadraticIdeal quadraticIdealOfSpan_bound) geo
  suffices covered : (singularCodim F 1 ∨ effective F ≤ 7 ∨ ¬shortFree F (1*B)) ∨
      (6 ≤ affineDim (gaussCone (geometric F)) ∨ affineDim (singularCone (geometric F)) ≤ 4) ∨
      detHigh (geometric F) ∨
      determinantSection (geometric F) 1 ∨ withNormal F 3 (fun f _ ↦ 5 ≤ f) by
    simpa only [Nat.cast_ofNat,show (9:ℝ)-2=7 by norm_num,add_zero,Real.rpow_ofNat]
      using bound F geo B big covered
  by_cases low : effective F ≤ 7
  · exact Or.inl (Or.inr (Or.inl low))
  rcases cases with bad|rank|gauss|⟨cod,span⟩|other
  · exact Or.inl (Or.inl bad)
  · exact (low rank).elim
  · exact Or.inr (Or.inl gauss)
  · exact Or.inr (Or.inr (Or.inl ((ambientSpan_geometry geo cod span).2 (by omega))))
  · exact Or.inr (Or.inr other)

def Claim.cubicThroughSeven : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ), varietyEstimate K N 3 (· ≤ 7) 0

theorem SharpSeven.through (seven : Claim.cubicSevenfold) : Claim.cubicThroughSeven := by
  intro K _ _ N
  exact ((Result.cubicThroughSix K N).union
    (sharpTransferAt K N 7 3 (by decide) (seven K))).monoFamily (by intro d hd; omega)

end DimensionGrowth
