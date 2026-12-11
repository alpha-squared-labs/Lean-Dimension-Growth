/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.ProjectiveCurveInput

/-! The two curve estimates used for affine cubic surfaces. The logarithmic
power in the integral bound may depend on the field and ambient dimension. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

structure CurveCountingInput : Prop where
  projective : ProjectiveCurvePointBounds
  affine : ∀ (K : Type) [Field K] [NumberField K] (N : ℕ), 2 ≤ N →
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
      ∀ (I : Ideal (Poly K (N+1))) (δ : ℕ) (B : ℝ), IsProjectiveIdeal I →
        DimDegree I 1 δ → 2 ≤ B → 2 ≤ δ →
        CardBound {x : Vec K N | x ∈ integralBox K N B ∧ Fin.snoc x 1 ∈ zeroLocus K I}
          (C*δ^2*B^(1/(δ:ℝ))*(Real.log (3*B))^κ)

theorem curveCountingInput_of_published (pub : Claim.publishedCounting) : CurveCountingInput := by
  refine ⟨projectiveCurvePointBounds_of_published pub, ?_⟩
  intro K _ _ N two
  obtain ⟨C,κ,pos,curves,_⟩ := pub K N two
  exact ⟨C,κ,pos,fun I δ B hi hd hB ↦ (curves I δ B hi hd hB).2⟩

end DimensionGrowth
