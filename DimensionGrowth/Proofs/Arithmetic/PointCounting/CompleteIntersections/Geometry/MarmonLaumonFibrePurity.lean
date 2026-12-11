/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonAffineLineAssembly
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIFinalAssemblyAbsIrrCharNe
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LaumonFourierLineAbsIrrInputProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonFourierLineLatticeInputProof

/-! Fibre purity for the family in Laumon's proof of the weight bound. -/

public section
open Stacks.EtaleCohomology
namespace DimensionGrowth.Marmon

/-- The rank-one transform at each pure absolutely irreducible constituent
and the integral lattice comparison supply the two inputs for fibre purity. -/
theorem laumonFibrePurity : LaumonFibrePurityInput.{0} :=
  laumonFibrePurityInput_of_absIrr' laumonFourierLineAbsIrrInput' laumonFourierLineLatticeInput

end DimensionGrowth.Marmon
