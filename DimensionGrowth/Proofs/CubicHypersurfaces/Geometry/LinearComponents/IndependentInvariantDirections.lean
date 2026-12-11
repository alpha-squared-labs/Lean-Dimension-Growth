/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.TwoShortDirections
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.InvariantVertexMinima
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankTwoDisplacementCount
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibility
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights

/-! The two short directions in an invariant section, the small-height
vertex case, and the original rank-two exceptional displacements. -/

public noncomputable section
namespace DimensionGrowth

theorem twoShortDirections_proved : Claim.twoShortDirections :=
  twoShortDirections_of_affineCurves divisibilityOnFlag latticeMinima curveCountingInput_proved

theorem invariantVertexSmallHeight_proved : Claim.invariantVertexSmallHeight :=
  invariantVertexSmallHeight_of_twoShortDirections latticeMinima twoShortDirections_proved

theorem originalRankTwo_proved : Claim.originalRankTwo :=
  originalRankTwo_of_tangentFlags latticeMinima twoShortDirections_proved boxesAndGrid_proved

end DimensionGrowth
