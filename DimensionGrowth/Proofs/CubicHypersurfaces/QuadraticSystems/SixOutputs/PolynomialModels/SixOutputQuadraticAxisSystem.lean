/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.FiniteModels
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.TangentCurveSections

/-! A marked rank-one direction whose quadratic coefficient on every
nonzero exceptional level gives cancellation. -/
@[expose] public noncomputable section
open Matrix
namespace DimensionGrowth

/-- On a line of constant outputs parallel to the marked direction,
vanishing of the residual quadratic coefficient forces the zero level. -/
def sixOutputQuadraticAxisSystem {k : Type} [Field k] (M : NormalForms k 4 6) : Prop :=
  singleLine M.base ∧ M.genericallyFinite ∧ (∀ y ≠ 0, affineDim (M.fiber y) ≤ 1) ∧
    ∃ p ≠ 0, M.mapValue p = 0 ∧ (jacobian M.outputs p).rank = 1 ∧
      ∀ x, jacobian M.outputs p *ᵥ x = 0 → x ⬝ᵥ gradientAt M.residual p = 0 → M.mapValue x = 0

end DimensionGrowth
