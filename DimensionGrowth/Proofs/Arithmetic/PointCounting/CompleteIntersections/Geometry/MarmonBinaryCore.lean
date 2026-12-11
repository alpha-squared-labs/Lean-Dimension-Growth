/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.SmoothProperPoincareDuality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.SeparatedCohomologicalDimensionBoundProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LowerShriekLowDegreeInputProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseDualityOfUnit
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.PoincareDualityFibrationStepProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.BoundaryDivisorGysinTrace
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ProperCurveRelativeDualityInputProof

/-! Binary Poincaré duality over the geometric field of the original complete intersection. -/

public section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology
namespace DimensionGrowth.Marmon
attribute [local instance] HasDerivedCategory.standard

theorem geometricBinaryPoincareCore (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)] :
    PoincareDualityCore 2 K :=
  poincareDualityCore_of_inputs 2 (isUnit_iff_ne_zero.mpr (NeZero.ne (2 : K)))
    (cohomologicalDimensionInput_of_isAlgClosed 2 K)
    (relativeCurveDualityInput_of_properCurveRelativeDualityInput 2 K (properCurveRelativeDualityInput 2 K))
    (lowerShriekLowDegreeInput 2 K) (lisseDualityOfUnitInput 2 K)
end DimensionGrowth.Marmon
