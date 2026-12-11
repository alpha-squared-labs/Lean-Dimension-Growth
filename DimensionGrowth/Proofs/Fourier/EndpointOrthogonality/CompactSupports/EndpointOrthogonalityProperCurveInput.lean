/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.Proper
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ProperBaseChangeTheoremUnconditional

/-! Proper-curve scalar extension in the universe used by the endpoint modules. -/
public section
namespace DimensionGrowth.EndpointOrthogonality

/-- Stacks Project, Tag 0A59, for the actual torsion sheaves on proper curves. -/
theorem properCurveBaseChange : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0} :=
  Stacks.EtaleCohomology.properBaseChangeOverAlgClosed

end DimensionGrowth.EndpointOrthogonality
