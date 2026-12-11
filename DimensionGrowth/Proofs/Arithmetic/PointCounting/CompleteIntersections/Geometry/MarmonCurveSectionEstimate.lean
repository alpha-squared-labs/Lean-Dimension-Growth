/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveCurveCount
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonBertiniDensity

/-! The affine Marmon estimate over arbitrary finite fields whenever its
smooth sections have dimension at most one. -/

@[expose] public noncomputable section
namespace DimensionGrowth.Marmon

/-- All singular complete intersections whose relevant smooth section is
a curve or has dimension zero, uniformly over all finite fields. -/
theorem projectiveEstimate_curveSections : ProjectiveEstimateIn (fun _ _ ↦ True) (fun d ↦ d ≤ 1) := by
  apply projectiveEstimateIn_of_smoothSections (bertini := smoothSectionDensity_allFields)
  intro n r b hr pos small
  have curve : n-r = 2 := by omega
  obtain ⟨C,hC,count⟩ := smoothProjectiveCurve_count n r b curve
  refine ⟨C,hC,fun k _ _ _ fs ds deg dim smooth ↦ ?_⟩
  have eq : (n : ℝ) = (r : ℝ)+2 := by exact_mod_cast (by omega : n = r+2)
  have exponent : ((n : ℝ)-r-1)/2 = 1/2 := by linarith
  simpa only [curve,exponent,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
    Nat.reduceAdd,add_comm (1:ℝ),← Real.sqrt_eq_rpow] using count k fs ds deg dim smooth

/-- For arbitrary codimension, the original error term holds as soon as
n-r ≤ s+3. In particular every affine complete-intersection surface in
Marmon's hypotheses satisfies the estimate at every allowed s. -/
theorem affineCompleteIntersection_curveSections (n r b : ℕ) (room : r < n) :
    ∃ C : ℝ, ∀ (k : Type) [Field k] [Fintype k] (fs : Fin r → Poly k n) (s : ℤ),
      (∀ i, 1 ≤ (fs i).totalDegree ∧ (fs i).totalDegree ≤ b) →
      affineDim (locus (fun i ↦ atInfinity (fs i))) = ↑(n-r) →
      dimAtMost (singularCI (fun i ↦ atInfinity (fs i))) (s+1) → -1 ≤ s → (n : ℤ)-r ≤ s+3 →
      |((locus fs).ncard : ℝ) - residueSize k^(n-r)| ≤ C*residueSize k^(((n:ℝ)-r+2+s)/2) := by
  obtain ⟨C,h⟩ := affineEstimate_of_projectiveIn projectiveEstimate_curveSections n r b room
  exact ⟨C, fun k _ _ fs s deg dim sing hs range ↦ h k trivial fs s deg dim sing hs (by omega)⟩

end DimensionGrowth.Marmon
