/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.Spectral.Basic
public import Mathlib.Topology.Sheaves.Sheaf
import StacksFrontier.Topology.Sheaves.Cohomology.Vanishing.SpectralSpacesCoefficientUniverse

/-! Zariski vanishing for the coefficient universe of the geometric fibres in `Claim.fourierSupport`. -/

public section
open CategoryTheory TopologicalSpace
namespace DimensionGrowth

theorem fourierZariskiCohomology_zero_of_dimension (X : Type) [TopologicalSpace X] [SpectralSpace X]
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{1}]
    [HasExt.{1} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{1})]
    (d : ℕ) (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{1}) (q : ℕ)
    (hdim : topologicalKrullDim X ≤ (d : WithBot ℕ∞)) (hq : d < q) :
    Subsingleton (Sheaf.H.{1} G q) :=
  Stacks.CohomologyVanishing.subsingleton_sheafH_of_topologicalKrullDim_le_succ d X G q hdim hq

end DimensionGrowth
