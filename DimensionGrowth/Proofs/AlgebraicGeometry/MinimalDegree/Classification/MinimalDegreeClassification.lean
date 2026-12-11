/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeDirectrixReduction
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeDirectrixVeroneseChart
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeVeroneseExtension

/-! The embedded classification of integral varieties of minimal degree
over algebraically closed fields of characteristic zero. -/
public noncomputable section
namespace DimensionGrowth

/-- Classification of nondegenerate integral varieties of minimal degree over algebraically closed
fields of characteristic zero.

The proof works with affine cones and identifies the Veronese cone using directrix charts.
Theorem 0.1 is stated projectively and holds in arbitrary characteristic.

D. Eisenbud, M. Green, K. Hulek and S. Popescu, *Small schemes and varieties of minimal degree*
(2006), Theorem 0.1. -/
theorem minimalDegree_proved : Claim.minimalDegree := by
  apply minimalDegree_of_directrixVeronese
  intro k _ _ _ n d c v S cl pr sp deg size p on _ nv T onto ker E Z W present chart exceptional
  obtain ⟨J,image,cover⟩ := ScrollBlocks.directrix_veronese_chart cl pr sp deg size p on nv T onto ker E
    present chart exceptional
  exact ScrollBlocks.veronese_of_directrixChart cl.1 pr sp T onto E J image cover

end DimensionGrowth
