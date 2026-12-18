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

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFixedDegreeReduction
public import DimensionGrowth.Sharp.SevenFlags

/-! Arithmetic inputs to the first two marked sections in nine coordinates. -/
@[expose] public noncomputable section
namespace DimensionGrowth
open Module SharpSeven

def Claim.sharpSecondMinimum : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n r : ℕ) (_hr : 0 < r),
    ∃ C ≥ (1:ℝ), ∀ (U : Submodule K (Vec K n)), finrank K U = r →
      ∃ b : Basis (Fin r) K U, ∀ T ≥ (1:ℝ), T ≤ relMinimum U 2 →
        ∀ (x : Point K n) (hx : x ∈ linearPoints U), ∀ B ≥ x.mulHeight, ∃ s : Kˣ,
          (s:K) • b.equivFun ⟨x.rep,hx⟩ ∈ rectBox (secondBox r (C*B) (C*B/T))

theorem Result.sharpSecondMinimum : Claim.sharpSecondMinimum :=
  SharpSeven.secondMinimumBox

def Claim.sharpSevenMarked : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], SharpSeven.markedEstimate K 0

theorem Result.sharpSevenMarked : Claim.sharpSevenMarked :=
  fun K _ _ ↦ SharpSeven.markedCount K latticeMinima
    (sevenfold_frameCover_of_fourSpaceFibres K (sevenfold_fourSpacePointGeometry K))

def Claim.sharpSevenNonlinear : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r u : ℕ)
    (_lo : 1 ≤ r) (_cap : r+1 ≤ 3) (_dims : r+1+u = 7) {A : ℝ} (_hA : 1 ≤ A),
    ∃ C > (0:ℝ), ∀ (F : Poly K 9) (B : ℝ), geoForm 3 F → dimAtMost (singularCone (geometric F)) 6 → 2 ≤ B →
      CardBound (sevenfoldNonlinearParentPoints F u B (A*B^(((r+1:ℕ):ℝ)/8))) (C*B^7)

theorem Result.sharpSevenNonlinear : Claim.sharpSevenNonlinear := by
  intro K _ _ r u lo cap dims A hA
  apply SharpSeven.nonlinearCount K r u lo cap dims hA
  rcases (show u = 4 ∨ u = 5 by omega) with rfl|rfl
  · exact cubicFourfolds_proved K _
  · exact cubicFivefolds_proved K _

def Claim.sharpSevenAbnormal : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], sevenfoldAbnormalMinimumEstimate K 0

theorem Result.sharpSevenAbnormal : Claim.sharpSevenAbnormal :=
  fun K _ _ ↦ SharpSeven.abnormal latticeMinima cubicFourfolds_proved cubicFivefolds_proved K
    (Result.sharpSevenMarked K)

end DimensionGrowth
