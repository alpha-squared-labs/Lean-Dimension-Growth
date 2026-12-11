/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.CubicSurfaceBounds

/-! The local exponent in the cubic threefold count. The interval between √3/2 and
13/15 absorbs both the loss in AUX and the logarithms in the curve
estimate. This permits a separate count of the lines in the original coordinates. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

theorem threefoldSurface_estimate_of_curves (aux : Claim.surfaceAndConicCovers) (curves : ProjectiveCurvePointBounds)
    (ruledGeometry : Claim.ruledSurfaceGeometry) : cubicSurfaceSectionEstimate (28/15) := by
  classical
  intro K _ _
  have gap : Real.sqrt 3 / 2 < 13/15 := by
    have h := (Real.sqrt_lt' (by norm_num : (0:ℝ) < 26/15)).mpr (by norm_num : (3:ℝ) < (26/15:ℝ)^2)
    linarith
  let η := (13/15-Real.sqrt 3/2)/2
  let α := Real.sqrt 3/2+η
  have hη : 0 < η := half_pos (sub_pos.mpr gap)
  have lt : α < 13/15 := by dsimp [α, η]; linarith
  have exponent : α + (1+η) = 28/15 := by dsimp [α, η]; ring
  obtain ⟨H, hH, lines⟩ := goodSurfaceLines_of_ruledGeometry ruledGeometry K
  obtain ⟨M, hM, cover⟩ := cubicSurface_curveCover_exponent aux K α (lt_add_of_pos_right _ hη)
  obtain ⟨c, hc, conics⟩ := surfaceCurveCover_degreeTwo_exponent_of_curves curves K M α η hM hη
  obtain ⟨a, ha, large⟩ := surfaceCurveCover_highDegrees_of_curves curves K M hM
  let C := max H (3*M+c+a)
  refine ⟨C, hH.trans_le (le_max_left ..), ?_⟩
  intro F hf sing rank
  refine ⟨((lines F hf sing rank).2).weaken (le_max_left ..), ?_⟩
  intro T hT
  have unit : 1 ≤ T := by linarith
  obtain ⟨Z, total⟩ := cover F hf T hT
  have budget (t : ℝ) (ht : α ≤ t) := total.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le unit ht) hM.le)
  let small (i : Fin Z.size) := if Z.degree i = 1 then idealPoints (Z.curve i) ∩ offSurfaceLines F else ∅
  have each (i) : CardBound (small i) 3 := by
    dsimp only [small]
    split_ifs with one
    · exact degreeOneCurve_offSurfaceLines F hf.1 _ (Z.prime i) (one ▸ Z.dimDegree i) (Z.containsForm i)
    · exact ⟨Set.finite_empty, by norm_num⟩
  have linear := (cardBound_of_finite_cover (⋃ i, small i) small (fun _ h ↦ Set.mem_iUnion.mp h) each).weaken
    (show (Fintype.card (Fin Z.size):ℝ)*3 ≤ (3*M)*T^(28/15:ℝ) by
      rw [Fintype.card_fin]
      linarith [Z.size_le_degreeSum.trans (budget (28/15) (by linarith))])
  have quadratic := conics F T hT Z total
  rw [exponent] at quadratic
  have higher := (large F T hT Z (budget (7/8) (by linarith))).weaken
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit (by norm_num : (16/9:ℝ) ≤ 28/15)) ha.le)
  refine (((linear.union quadratic).union higher).subset ?_).weaken ?_
  · rintro q ⟨⟨onF, away⟩, height⟩
    obtain ⟨i, mem⟩ := Z.covers q ⟨onF, height⟩
    have pos := Z.positive i
    by_cases one : Z.degree i = 1
    · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨i, by simpa only [small, one, ite_true] using
        (show q ∈ idealPoints (Z.curve i) ∩ offSurfaceLines F from ⟨mem, away⟩)⟩))
    by_cases two : Z.degree i = 2
    · exact Or.inl (Or.inr ⟨⟨i, two, mem⟩, height⟩)
    · exact Or.inr ⟨⟨i, by omega, mem⟩, height⟩
  · rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (by linarith) _)

theorem threefoldSurface_estimate (aux : Claim.surfaceAndConicCovers) (pub : Claim.publishedCounting)
    (ruledGeometry : Claim.ruledSurfaceGeometry) : cubicSurfaceSectionEstimate (28/15) :=
  threefoldSurface_estimate_of_curves aux (projectiveCurvePointBounds_of_published pub) ruledGeometry

end DimensionGrowth
