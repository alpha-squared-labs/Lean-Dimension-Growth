/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.SevenModels
import DimensionGrowth.Results

/-! The two original determinant and ternary counting theorems
already give sharp estimates in arbitrary ambient dimension. -/
public noncomputable section
namespace DimensionGrowth

theorem Result.cubicSevenfold : Claim.cubicSevenfold :=
  SharpSeven.combine Result.determinantAndSections Result.ternaryQuadricsOrRankOneSection

theorem Result.cubicThroughSeven : Claim.cubicThroughSeven :=
  SharpSeven.through Result.cubicSevenfold

end DimensionGrowth
