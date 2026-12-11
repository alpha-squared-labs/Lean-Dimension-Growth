/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ParameterSurfaceHeights

/-! Fixed-degree surfaces in arbitrary embeddings, as used for the
parameters of bad sections in dimensions three and four. -/

@[expose] public noncomputable section
namespace DimensionGrowth

def EmbeddedSurfacePointBounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N δ : ℕ), 2 ≤ δ → ∀ ε : ℝ, 0 < ε →
    varietyEstimate K N δ (· = 2) ε

theorem embeddedSurfacePointBounds_of_published (desc : Claim.conjugateIntersection)
    (proj : Claim.finiteProjection) (cubic : Claim.cubicSurfaces) (quad : Claim.quadrics)
    (pub : Claim.publishedCounting) : EmbeddedSurfacePointBounds :=
  fun K _ _ N δ hd ε hε ↦ parameterSurface_estimate desc proj cubic quad pub K N δ hd ε hε

end DimensionGrowth
