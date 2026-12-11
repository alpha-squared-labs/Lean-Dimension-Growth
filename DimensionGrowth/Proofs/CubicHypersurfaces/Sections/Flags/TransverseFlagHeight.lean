/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.GeometricNormalFlagModels
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.GeometricBinarySectionModel

/-! The rational form of the two determinant inequalities, specialized
from estimates uniform in the field of definition. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Both original flag inequalities, with a single positive height
constant before the cubic, the subspaces, and the rank. -/
theorem transverseDeterminant : Claim.transverseDeterminant := by
  intro K _ _ n
  obtain ⟨C,_,transverse⟩ := geometricTransverseDeterminant K n
  obtain ⟨D,_,binary⟩ := squarefreeBinary_fieldHeight n
  refine ⟨max C (D^finrank ℚ K),?_⟩
  intro F A S H R cubic flag
  have nz : F ≠ 0 := fun zero ↦ cubic.2.ne_zero (by simp [geometric,zero])
  have positive (U : Submodule K (Vec K n)) : 0 ≤ planeHeight U := (Height.mulHeight_pos _).le
  have hp : 0 ≤ coeffHeight F := (Height.mulHeight_pos _).le
  have first := transverse K F A S H R cubic.1 nz (by simpa [MvPolynomial.map_id] using flag)
  constructor
  · exact (show planeHeight A * planeHeight H^((R:ℝ)/2) ≤ C*coeffHeight F^((R:ℝ)/2)*planeHeight S by
      simpa using first).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hp _)) (positive _))
  · intro sf
    exact (binary K F S H cubic.1 flag.2.1 flag.2.2.1 sf).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hp _)) (positive _))

end DimensionGrowth
