/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.SkewResidualProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveProjective
public import DimensionGrowth.DependencyTypes

/-! The bound for skew lines or a conic in the base of the normal system on the original
number-field equation in arbitrary coordinates. -/
public noncomputable section
namespace DimensionGrowth
open EllipticArtinSchreier

/-- The determinant subcase uses `Claim.ternaryQuadricsOrRankOneSection`. The skew-line
estimates retain the quaternary residual. The plane-conic case uses endpoint injection and
Fourier support at the marked hyperplane. Both use `Claim.displacementBudget`. -/
theorem skewLinesOrConic_of_manuscriptInputs (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (good : Claim.goodReduction) (difference : Claim.twoPrimeDifference) :
    Inference.skewLinesOrConic (base.withGeometricRanks ι) := by
  intro endpoint eight fourier budget K _ _ n
  obtain ⟨A,positive,determinant⟩ := eight K n
  obtain ⟨S,_,skew⟩ := twoSkew_sharp base ι orth fourier good budget.2 difference K n
  obtain ⟨T,_,conic⟩ := PlaneConicFive.fiveOutputSharp endpoint base ι orth fourier budget.2 good K n
  let C := max A (max S T)
  refine ⟨C,positive.trans_le (le_max_left ..),?_⟩
  intro F geo B two model
  have enlarge {a power : ℝ} (le : a≤C) := mul_le_mul_of_nonneg_right le
    (Real.rpow_nonneg (show 0≤B by linarith) power)
  rcases model with lines | plane
  · by_cases det : determinantSection (geometric F) 1
    · exact (determinant F geo B two (Or.inl det)).weaken (enlarge (le_max_left ..))
    · exact (skew F geo B two lines).weaken (enlarge ((le_max_left ..).trans (le_max_right ..)))
  · exact (conic F geo B two plane).weaken (enlarge ((le_max_right ..).trans (le_max_right ..)))

end DimensionGrowth
