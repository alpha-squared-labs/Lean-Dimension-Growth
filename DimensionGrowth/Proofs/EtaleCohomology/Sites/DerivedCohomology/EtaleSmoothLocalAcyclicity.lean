/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.LocalAcyclicity.SmoothMorphismsRegistered

/-! Smooth local acyclicity in the scheme universe of the Katz pencil. -/
public section
open AlgebraicGeometry
namespace DimensionGrowth.EtaleNearbyCycles

/-- Stacks 0GJQ on the original smooth morphism, after arbitrary base change. -/
theorem universallyLocallyAcyclic_of_smooth {X S : Scheme.{0}} (f : X ⟶ S) [Smooth f] :
    IsUniversallyLocallyAcyclic f :=
  Stacks.EtaleCohomology.SmoothBaseChange.isUniversallyLocallyAcyclic_of_smooth_unconditional f

end DimensionGrowth.EtaleNearbyCycles
