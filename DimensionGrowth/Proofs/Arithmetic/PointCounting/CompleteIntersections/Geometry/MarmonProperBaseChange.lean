/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.BaseChangeCommutation
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ProperBaseChangeTheoremUnconditional

/-! Proper base change for the coefficient universe of the universal
projective family. -/

public section
open AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Marmon

/-- Stacks 095T for torsion sheaves in the universe used by MARMON. -/
theorem proper_torsionBaseChange {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f] :
    CohomologyCommutesWithBaseChange.{0,0} f :=
  cohomologyCommutesWithBaseChange_of_isProper f

end DimensionGrowth.Marmon
