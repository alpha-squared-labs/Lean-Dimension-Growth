/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveTopCoinvariantsInput
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseCurveTraceFormulaStatement
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveTraceCoreProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveTopCohomologyCoinvariants

/-! The trace and top cohomology inputs to the first weak curve bound in Weil II. -/
public section
open Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne

/-- The lisse curve trace formula for every power of Frobenius. -/
theorem geometricCurveTraceFormula : LisseCurveTraceFormulaInput.{0} := lisseCurveTraceFormulaInput

/-- In degree two the compact representation is the geometric coinvariant space with Tate twist. -/
theorem geometricCurveTopCoinvariants : CurveCoinvariantsInput.{0} := curveCoinvariantsInput

end DimensionGrowth.Deligne
