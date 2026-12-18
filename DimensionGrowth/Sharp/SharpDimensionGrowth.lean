/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.QuarticSharpStep
public import DimensionGrowth.Sharp.Fivefold
public import DimensionGrowth.Sharp.Surfaces
public import DimensionGrowth.Sharp.SharpCubics
public import DimensionGrowth.Sharp.HigherDegrees
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth
open SharpTest


/-- The quartic hypersurface estimate in the original projective coordinates. -/
theorem Result.sharpQuarticHypersurfaces : Claim.sharpQuarticHypersurfaces := by
  intro K _ _ d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro pos
    by_cases large : 6 ≤ d
    · exact quarticSharpStep K d large (ih (d-1) (by omega) (by omega))
    interval_cases d
    · exact sharpPlaneCurveAt K 4 (by decide)
    · exact sharpSurfaceHypersurface K 4 le_rfl
    · exact quarticThreefold K
    · exact quarticFourfold K
    · exact quarticFivefold K

/-- Uniform dimension growth for integral projective quartics over a number field. -/
theorem Result.sharpQuartics : Claim.sharpQuartics :=
  Step.sharpQuartics sharpQuarticHypersurfaces sharpProjection

/-- For fixed K, N and degree at least three, one constant works for all
integral projective varieties of that degree and every height bound B ≥ 2. -/
theorem Result.sharpDimensionGrowth : Claim.sharpDimensionGrowth :=
  Step.sharpDimensionGrowth sharpCubics sharpQuartics sharpHigherDegrees

end DimensionGrowth
