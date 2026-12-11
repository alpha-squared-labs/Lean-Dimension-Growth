/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonArithmeticInputOfDualityAndWeights
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonAffineLineAssembly
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonFibreDegeneration
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.RelativeCurvePurityInput
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.TwistNegOneOp
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIAssembly
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonLaumonDegeneration
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonBinaryCurvePurity
import all DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonArithmeticInputOfDualityAndWeights
import all DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonWeilWeight

/-! Specialize the dimension induction in Weil II to Marmon's proper arithmetic tower. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology
namespace DimensionGrowth.Marmon
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem properArithmeticWeights_of_curveInputs (ι : ℚ_[2] →+* ℂ)
    (fibres : LaumonFibrePurityInput.{0})
    (purity : ∀ B : BigEtaleSite.{0}, RelativeCurvePurityInput B 2 (LAdicSheaf.twistNegOneOp B 2)) :
    ProperArithmeticWeights ι := by
  intro B X _ k _ _ f _ p q _ _ card odd
  exact LAdicSheaf.satisfiesWeightBound_of_laumonInputs fibres
    laumonDegeneration (purity B)
    (Alg k) p q card odd ι X f

/-- At the prime two, relative curve purity and the degeneration theorem apply
to the same tower. The fibre-purity statement is the remaining Weil II input. -/
theorem properArithmeticWeights_of_fibrePurity (ι : ℚ_[2] →+* ℂ)
    (fibres : LaumonFibrePurityInput.{0}) : ProperArithmeticWeights ι :=
  properArithmeticWeights_of_curveInputs ι fibres geometricBinaryCurvePurity

end DimensionGrowth.Marmon
