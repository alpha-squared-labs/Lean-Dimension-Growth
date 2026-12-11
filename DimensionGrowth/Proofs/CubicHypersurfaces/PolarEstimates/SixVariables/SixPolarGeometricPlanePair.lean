/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Models

/-! The geometric plane pair of the six-output case in effective dimension ten. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.SixPolarBinaryModel

/-- The two planes and the presentation are over the given field. -/
def PlanePairOver {k : Type} [Field k] (F : Poly k 10) : Prop :=
  ∃ (M : NormalForms k 4 6) (L : Vec k 10 →ₗ[k] (Vec k 6 × Vec k 4)), Function.Surjective L ∧
    (∀ x,eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual) ∧ M.genericallyFinite ∧
    ∃ V : Submodule k (Vec k 10),(V : Set _)⊆singularCone F ∧
      finrank k ((LinearMap.ker ((LinearMap.snd k _ _).comp L))⊓V : Submodule k (Vec k 10))=5 ∧
      finrank k ((LinearMap.ker ((LinearMap.snd k _ _).comp L))⊔V : Submodule k (Vec k 10))=7

/-- Geometric existence of the presented six-plane and the second singular
six-plane, with intersection of dimension five and sum of dimension seven. -/
abbrev GeometricPlanePair {k : Type} [Field k] (F : Poly k 10) : Prop := PlanePairOver (geometric F)

end DimensionGrowth.SixPolarBinaryModel
