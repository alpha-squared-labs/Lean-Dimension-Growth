/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.GeometricBinaryOutputModel

/-! The single binary output controls the original four-row Plücker
height with exactly one power of the cubic height and one of the
hyperplane height. -/

public noncomputable section
open Matrix
namespace DimensionGrowth

/-- The original flag over any fixed number field satisfies
`J_E ≤ C(K,n) H_K(F) J_H` in the single binary output case. -/
theorem binaryOutputHeight : Claim.binaryOutputHeight := by
  intro K _ _ n
  obtain ⟨c,_,bound⟩ := binaryOutput_fieldHeight n
  exact ⟨c^Module.finrank ℚ K,fun F E S H g flag ↦ bound K F E S H g.1 flag⟩

end DimensionGrowth
