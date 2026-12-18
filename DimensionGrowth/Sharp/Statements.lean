/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Geometry

/-! Sharp estimates use exactly the projective ideals and the relative height of the
original theorem. In particular the constant precedes the choice of ideal and dimension. -/
@[expose] public noncomputable section
namespace DimensionGrowth

def sharpAtDegree (K : Type) [Field K] [NumberField K] (N δ : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (I : Ideal (Poly K (N+1))) (d : ℕ),
    IsProjectiveIdeal I → DimDegree I d δ → ∀ B : ℝ, 2 ≤ B →
    CardBound (atHeight (idealPoints I) B) (C * B ^ d)

def sharpHypersurfaceAt (K : Type) [Field K] [NumberField K] (d δ : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ F : Poly K (d+2), geoForm δ F → ∀ B : ℝ, 2 ≤ B →
    CardBound (atHeight (hypersurface F) B) (C * B ^ d)

namespace Claim

def sharpBase : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N δ : ℕ), 2 ≤ δ →
    varietyEstimate K N δ (· ≤ 1) 0

def sharpProjection : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N δ : ℕ), 2 ≤ δ →
    (∀ d : ℕ, 1 ≤ d → sharpHypersurfaceAt K d δ) → sharpAtDegree K N δ

def sharpCubicHypersurfaces : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), 1 ≤ d → sharpHypersurfaceAt K d 3

def sharpQuarticHypersurfaces : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), 1 ≤ d → sharpHypersurfaceAt K d 4

def sharpCubics : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ), sharpAtDegree K N 3

def sharpQuartics : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ), sharpAtDegree K N 4

def sharpHigherDegrees : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N δ : ℕ), 5 ≤ δ → sharpAtDegree K N δ

def sharpDimensionGrowth : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N δ : ℕ), 3 ≤ δ →
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Ideal (Poly K (N+1))) (d : ℕ),
      IsProjectiveIdeal I → DimDegree I d δ → ∀ B : ℝ, 2 ≤ B →
      CardBound (atHeight (idealPoints I) B) (C * B ^ d)

end Claim

namespace Step

theorem sharpCubics (hyp : Claim.sharpCubicHypersurfaces) (proj : Claim.sharpProjection) :
    Claim.sharpCubics := fun K _ _ N ↦ proj K N 3 (by decide) (hyp K)

theorem sharpQuartics (hyp : Claim.sharpQuarticHypersurfaces) (proj : Claim.sharpProjection) :
    Claim.sharpQuartics := fun K _ _ N ↦ proj K N 4 (by decide) (hyp K)

theorem sharpDimensionGrowth (three : Claim.sharpCubics) (four : Claim.sharpQuartics)
    (higher : Claim.sharpHigherDegrees) : Claim.sharpDimensionGrowth := by
  intro K _ _ N δ deg
  rcases eq_or_ne δ 3 with rfl|ne
  · exact three K N
  rcases eq_or_ne δ 4 with rfl|ne'
  · exact four K N
  exact higher K N δ (by omega)

end Step
end DimensionGrowth
