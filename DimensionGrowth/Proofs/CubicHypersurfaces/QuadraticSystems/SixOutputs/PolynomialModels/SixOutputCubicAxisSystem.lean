/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.FiniteModels

/-! The marked subfamily of the six-output single-line presentation. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- At the marked geometric base point the transverse Jacobian has rank
one and the residual cubic takes a nonzero value. -/
def sixOutputCubicAxisSystem {k : Type} [Field k] (M : NormalForms k 4 6) : Prop :=
  singleLine M.base ∧ M.genericallyFinite ∧ (∀ y ≠ 0, affineDim (M.fiber y) ≤ 1) ∧
    ∃ p ≠ 0, M.mapValue p = 0 ∧ (jacobian M.outputs p).rank = 1 ∧ eval p M.residual ≠ 0

/-- Effective nonopposite rows for the marked geometric system with
both endpoints in the same original-field open. -/
def SixOutputCubicAxisRows : Prop :=
  ∃ (p z b : ℕ) (T : List (ℝ × ℕ)) (C : ℝ), 0 ≤ C ∧ (∀ a ∈ T, 6*a.1-a.2 ≤ 34) ∧
    ∀ (k : Type) [Field k] [Fintype k] (G : Poly k 10), max 3 p < ringChar k →
      geoForm 3 G → geomNormal G 4 6 sixOutputCubicAxisSystem →
      ∃ Z : Set (Vec (Alg k) 10), complexity Z z ∧ codimAtLeast Z 2 ∧
        ∀ ψ : AddChar k ℂ, ψ ≠ 1 → rows (fun v ↦ if front v = 0 then 0 else
          scalarPiece ψ G {x | ¬geomGrid Z x} (fun _ _ a r ↦ a*r*(a+r) ≠ 0) (front v) (back v)) T b C

end DimensionGrowth
