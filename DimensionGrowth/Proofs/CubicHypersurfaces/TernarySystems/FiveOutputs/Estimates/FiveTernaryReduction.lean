/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryFibres
public import DimensionGrowth.Statements.Cubics
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! Removing the six-output branch of `Claim.ternaryQuadricsOrRankOneSection` with its exact sharp estimate.
The constants remain uniform in the cubic and independent of its vertex. -/

public noncomputable section
namespace DimensionGrowth

/-- The six-output ternary bound covers every such presentation, including all its linear
pullbacks. It remains to count a rank-one determinant section and the case of exactly five ternary
outputs. -/
theorem ternaryQuadricsOrRankOneSection_of_fiveAndRankOne (six : Claim.sixIndependentTernaryQuadrics)
    (remaining : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      sharp K n (fun F _ ↦ determinantSection (geometric F) 1 ∨ geomNormal F 3 5 (fun _ ↦ True))) :
    Claim.ternaryQuadricsOrRankOneSection := by
  intro K _ _ n
  obtain ⟨A, pos, bound⟩ := remaining K n
  obtain ⟨C, _, full⟩ := six K n
  refine ⟨max A C, pos.trans_le (le_max_left ..), ?_⟩
  intro F geo B hB scope
  have rest (h : determinantSection (geometric F) 1 ∨ geomNormal F 3 5 (fun _ ↦ True)) :=
    (bound F geo B hB h).weaken (mul_le_mul_of_nonneg_right (le_max_left A C) (by positivity))
  rcases scope with det | ⟨f, M, model, large⟩
  · exact rest (Or.inl det)
  · have upper := ternaryOutputs_le_six M
    rcases (show f = 5 ∨ f = 6 by omega) with rfl | rfl
    · exact rest (Or.inr ⟨M, model, trivial⟩)
    · exact (full F geo B hB ⟨M, model, trivial⟩).weaken
        (mul_le_mul_of_nonneg_right (le_max_right A C) (by positivity))

end DimensionGrowth
