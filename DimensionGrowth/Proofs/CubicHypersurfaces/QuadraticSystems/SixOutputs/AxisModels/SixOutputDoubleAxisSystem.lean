/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputSimpleAxisSystem

/-! Double-root condition for the binary cubic on the six-output base line. -/
@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

/-- At the rank-one base vector the cubic has a singular lift. On the
base plane its derivative in that vector direction is nonzero somewhere. -/
def sixOutputDoubleAxisSystem {k : Type} [Field k] (M : NormalForms k 4 6) : Prop :=
  singleLine M.base ∧ M.genericallyFinite ∧ (∀ y≠0,affineDim (M.fiber y)≤1) ∧
    ∃ p≠0,M.mapValue p=0 ∧ (jacobian M.outputs p).rank=1 ∧ eval p M.residual=0 ∧
      (∃ a : Vec k 6,(jacobian M.outputs p)ᵀ *ᵥ a+gradientAt M.residual p=0) ∧
      ∃ w,M.mapValue w=0 ∧ p ⬝ᵥ gradientAt M.residual w≠0

end DimensionGrowth
