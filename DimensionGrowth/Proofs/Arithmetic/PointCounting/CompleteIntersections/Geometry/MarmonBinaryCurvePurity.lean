/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.RelativeCurvePurityInput
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.TwistNegOneOp
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.RelativeCurvePurityLAdic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.TwistNegOneTowerInverseImageIso
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.KummerClassMapStalks

public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology
namespace DimensionGrowth.Marmon
attribute [local instance] HasDerivedCategory.standard
theorem geometricBinaryCurvePurity (B : BigEtaleSite.{0}) :
    RelativeCurvePurityInput B 2 (LAdicSheaf.twistNegOneOp B 2) :=
  Purity.relativeCurvePurityInput_of_isIsoStalksOver B 2 (Purity.twistNegOneTowerInverseImageInput B 2)
    Purity.purityClassMapStalkIsoInput
end DimensionGrowth.Marmon
