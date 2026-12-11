/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.MainTheorem

/-! Fixed-degree bounds for geometrically integral hypersurfaces of degree
at least four, uniform in the coefficients in their original coordinates. -/

@[expose] public noncomputable section
namespace DimensionGrowth

def FixedHigherDegreeHypersurfaceBounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d δ : ℕ), 1 ≤ d → 4 ≤ δ →
    ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
      ∀ F : Poly K (d+2), geoForm δ F → ∀ B ≥ (2:ℝ),
        CardBound (atHeight (hypersurface F) B) (A*B^((d:ℝ)+ε))

theorem fixedHigherDegreeHypersurfaceBounds_of_published (pub : Claim.publishedCounting) :
    FixedHigherDegreeHypersurfaceBounds :=
  higherDegreeHypersurfaceEstimate pub

end DimensionGrowth
