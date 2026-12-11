/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldSectionLines
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldMinimumSum
public import DimensionGrowth.Proofs.ExponentialSums.Differencing.GoodSectionSum

/-! Passing from a uniform estimate on one cubic surface to all good
short sections in the original projective height of the fourfold. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- The local surface estimate suffices for the good-section part of
the cubic fourfold count. Both height cutoffs and all the points refer to the
original coordinates of the fourfold. -/
theorem goodFourfoldSections_of_surfaceEstimate (surface : goodCubicSurfaceEstimate) : goodFourfoldSectionEstimate := by
  intro K _ _ A ε hA hε
  obtain ⟨C, hC, count⟩ := goodSections_height_count lineCount (β := 16/9) surface
    (by norm_num) (by norm_num) K 5 (5*(ε/2)) (by positivity)
  let M := A^(10/9+ε/2) + (A+1)*A^(1+ε/2)
  have hm : 0 < M := by dsimp [M]; positivity
  refine ⟨C*M, mul_pos hC hm, ?_⟩
  intro F hf _ _ B D hb hD cap
  refine (count F hf B D hb hD).weaken ?_
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC.le
  dsimp only [M]
  rw [add_mul]
  exact add_le_add (fourfold_sectionHeight_budget hA hb hD hε cap) (fourfold_lineHeight_budget hA hb hD hε cap)

end DimensionGrowth
