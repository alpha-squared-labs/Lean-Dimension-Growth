/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.Statements
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.MainTheorem
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeProjectiveCurves
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeProductDegree
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.IndependentCubicSurfaces

/-! Uniform transfer at the exact exponent. The dimension zero alternative is
handled before any projection. -/
public noncomputable section
namespace DimensionGrowth

theorem Result.sharpBase : Claim.sharpBase := by
  intro K _ _ N δ deg
  have zero : varietyEstimate K N δ (· = 0) 0 := by
    refine ⟨1, one_pos, ?_⟩
    rintro I _ hi hd rfl B hB
    have hx := zeroDimensional_noPoint I hi.2.1 hd deg
    have he : atHeight (idealPoints I) B = ∅ := by ext; simp [atHeight, hx]
    rw [he]
    exact ⟨Set.finite_empty, by simp⟩
  exact (zero.union (curveDimensionGrowth K N δ deg)).monoFamily (by intro d hd; omega)

theorem sharpTransferAt (K : Type) [Field K] [NumberField K] (N d δ : ℕ) (deg : 2 ≤ δ)
    (hyp : sharpHypersurfaceAt K d δ) :
    varietyEstimate K N δ (· = d) 0 := by
  obtain ⟨C, pos, estimate⟩ := projectiveBound_of_projection_nonneg finiteProjection
    conjugateIntersection K N d δ deg 0 le_rfl (by
      simpa only [sharpHypersurfaceAt, add_zero, Real.rpow_natCast] using hyp)
  exact ⟨C, pos, fun I _ hi hd he ↦ by subst he; exact estimate I hi hd⟩

theorem Result.sharpProjection : Claim.sharpProjection := by
  intro K _ _ N δ deg hyp
  suffices ∃ C : ℝ, 0 < C ∧ ∀ (I : Ideal (Poly K (N+1))) (d : ℕ),
      IsProjectiveIdeal I → DimDegree I d δ → ∀ B : ℝ, 2 ≤ B →
      CardBound (atHeight (idealPoints I) B) (C * B ^ ((d : ℝ) + 0)) by
    simpa only [sharpAtDegree, add_zero, Real.rpow_natCast] using this
  apply uniform_over_dimensions K N δ deg 0
  intro d
  by_cases low : d.val ≤ 1
  · obtain ⟨C, hC, cnt⟩ := sharpBase K N δ deg
    exact ⟨C, hC, fun I hi hd ↦ cnt I d.val hi hd low⟩
  obtain ⟨C, hC, cnt⟩ := sharpTransferAt K N d.val δ deg (hyp d.val (by omega))
  exact ⟨C, hC, fun I hi hd ↦ cnt I d.val hi hd rfl⟩

theorem sharpCubicThroughTwo (K : Type) [Field K] [NumberField K] (N : ℕ) :
    varietyEstimate K N 3 (· ≤ 2) 0 :=
  ((Result.sharpBase K N 3 (by decide)).union (cubicSurfaces_proved K N)).monoFamily
    (by intro d hd; omega)

end DimensionGrowth
