/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldSurfacePoints
public import DimensionGrowth.Proofs.ExponentialSums.Differencing.GoodSectionSum

/-! The good hyperplanes in the cubic threefold count at the cutoff D⁴ ≤ AB. -/

public noncomputable section
namespace DimensionGrowth

theorem goodThreefoldSections_of_curves (lines : Claim.lineCount) (aux : Claim.surfaceAndConicCovers)
    (curves : ProjectiveCurvePointBounds) (geometry : Claim.ruledSurfaceGeometry) : goodThreefoldSectionEstimate := by
  intro K _ _ A ε hA hε
  obtain ⟨c, hc, count⟩ := goodSections_height_count lines (threefoldSurface_estimate_of_curves aux curves geometry)
    (by norm_num) (by norm_num) K 4 (4*ε) (by positivity)
  let M := A^(17/15+ε) + (A+1)*A^(1+ε)
  have pa := zero_lt_one.trans_le hA
  have pm : 0 < M := by dsimp [M]; positivity
  refine ⟨c*M, mul_pos hc pm, ?_⟩
  intro F hf _ _ B D hb hD cap
  have pb : 0 < B := by linarith
  have base : D^4 ≤ A*B^(1:ℝ) := by rwa [Real.rpow_one]
  have off := shortSection_height_power (β := 28/15) (zero_le_one.trans hD) pa.le pb
    (by linarith : 0 ≤ 17/15+ε) base
  have line := sectionLines_at_cutoff hD hA pb hε.le base
    ((le_self_pow₀ hD (by decide : 4 ≠ 0)).trans (cap.trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ (by linarith : 1 ≤ B) (by decide : 2 ≠ 0)) pa.le)))
  norm_num only [Nat.cast_ofNat, one_mul] at off line
  rw [show (17/15+ε)+(28/15:ℝ) = 3+ε by ring] at off
  rw [show (1+ε)+(2:ℝ) = 3+ε by ring] at line
  refine (count F hf B D hb hD).weaken ?_
  rw [mul_assoc c]
  apply mul_le_mul_of_nonneg_left _ hc.le
  dsimp only [M]
  rw [add_mul]
  rw [show ((4:ℕ):ℝ)+(1-28/15/4)+4*ε = 4*(17/15+ε) by push_cast; ring]
  exact add_le_add off line

theorem goodThreefoldSections_of_counting (lines : Claim.lineCount) (aux : Claim.surfaceAndConicCovers)
    (pub : Claim.publishedCounting) (geometry : Claim.ruledSurfaceGeometry) : goodThreefoldSectionEstimate :=
  goodThreefoldSections_of_curves lines aux (projectiveCurvePointBounds_of_published pub) geometry

end DimensionGrowth
