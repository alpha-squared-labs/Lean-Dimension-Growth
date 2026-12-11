/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonFibreDegeneration
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonFlatLevelZeroFirstProjectionProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonDegenerationFamilyAssembly

/-! Laumon's specialization step in the finite-field weight argument. -/

public section
namespace DimensionGrowth.Marmon
open Stacks.EtaleCohomology

theorem laumonDegeneration : LaumonDegenerationFamilyInput.{0} :=
  laumonDegenerationFamilyInput_of_noPunctualSections laumonFamilyNoPunctualSectionsInput'

end DimensionGrowth.Marmon
