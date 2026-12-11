/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.FiniteModels
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.TangentCurveSections

/-! A simple zero of the residual binary cubic on the rank-one axis. -/
@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

/-- The residual vanishes at the marked low-rank direction but its derivative
along the plane of common zeros is nonzero in some direction. -/
def sixOutputSimpleAxisSystem {k : Type} [Field k] (M : NormalForms k 4 6) : Prop :=
  singleLine M.base ∧ M.genericallyFinite ∧ (∀ y ≠ 0, affineDim (M.fiber y) ≤ 1) ∧
    ∃ p ≠ 0, M.mapValue p = 0 ∧ (jacobian M.outputs p).rank = 1 ∧ eval p M.residual = 0 ∧
      ∃ w, M.mapValue w = 0 ∧ w ⬝ᵥ gradientAt M.residual p ≠ 0

end DimensionGrowth
