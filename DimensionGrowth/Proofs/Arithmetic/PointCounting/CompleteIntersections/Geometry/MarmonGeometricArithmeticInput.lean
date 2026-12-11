/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonArithmeticInputOfDualityAndWeights
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonGeometricArithmetic
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonBinaryCore
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonWeilIICurveInputs
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonLaumonFibrePurity

/-! The arithmetic consequence used by the project only needs the
proposition asserting geometric binary duality. Keep its large derived
category implementation local to the geometric proof. -/

public noncomputable section
namespace DimensionGrowth.Marmon

/-- Mod-two Poincaré duality over every algebraically closed field of
characteristic different from two. -/
def GeometricBinaryDualityCore : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)],
    Stacks.EtaleCohomology.PoincareDualityCore 2 K

/-- Relative curve duality and the elementary-fibration induction give the
mod-two Poincaré duality used by the projective point-count argument. -/
theorem geometricBinaryDuality : GeometricBinaryDualityCore :=
  fun K _ _ _ => geometricBinaryPoincareCore K

theorem arithmeticFamilyInput_of_geometricBinaryDuality (ι : ℚ_[2] →+* ℂ)
    (h : GeometricBinaryDualityCore) (weights : ProperArithmeticWeights ι) : ArithmeticFamilyInput ι :=
  arithmeticFamilyInput_of_geometricDuality_weights ι h weights

/-- Laumon's fibre purity hypothesis in the coefficient universe of the pencil. -/
def GeometricLaumonFibrePurity : Prop := Stacks.EtaleCohomology.LaumonFibrePurityInput.{0}

/-- Fibre purity for the Laumon family in the arithmetic weight argument. -/
theorem geometricLaumonFibrePurity : GeometricLaumonFibrePurity := laumonFibrePurity

theorem properArithmeticWeights_of_geometricFibrePurity (ι : ℚ_[2] →+* ℂ)
    (h : GeometricLaumonFibrePurity) : ProperArithmeticWeights ι :=
  properArithmeticWeights_of_fibrePurity ι h

end DimensionGrowth.Marmon
