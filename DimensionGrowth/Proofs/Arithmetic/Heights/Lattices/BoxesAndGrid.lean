/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedEquations

/-! Uniform counting in the original integral box and on coordinate grids. -/

public noncomputable section
namespace DimensionGrowth

/-- Relative integral boxes over every fixed number field and geometric
coordinate grids of arbitrary codimension, with the two uniform constants. -/
theorem boxesAndGrid_proved : Claim.boxesAndGrid := by
  refine ⟨?_, constructibleGrid_bound⟩
  intro K _ _ n
  obtain ⟨c, hc, balance⟩ := balancedRepresentative K
  let C := max (3^(Module.finrank ℚ K):ℝ) c
  refine ⟨C, ?_⟩
  intro B hB
  obtain ⟨hfin, hcount⟩ := integralWidth_card K B hB
  refine ⟨⟨hfin, hcount.trans (mul_le_mul_of_nonneg_right (le_max_left ..)
    (zero_le_one.trans hB))⟩, ?_⟩
  intro x hx
  obtain ⟨a, ha, hint, hwidth⟩ := balance n x
  exact ⟨a, ha, hint, fun i v ↦ (hwidth i v).trans
    (mul_le_mul (le_max_right _ _) hx x.mulHeight_pos.le ((le_max_right _ _).trans' hc.le))⟩

end DimensionGrowth
