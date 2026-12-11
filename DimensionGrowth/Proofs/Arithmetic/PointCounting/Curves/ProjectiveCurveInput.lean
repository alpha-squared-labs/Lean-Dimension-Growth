/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Sources

/-! The projective curve estimate used in counting points and lines on
cubic surfaces. Its constant is uniform in the degree of the curve. -/

@[expose] public noncomputable section
namespace DimensionGrowth

def ProjectiveCurvePointBounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ), 2≤N →
    ∃ C : ℝ, 0<C ∧ ∀ (I : Ideal (Poly K (N+1))) (δ : ℕ) (B : ℝ), IsProjectiveIdeal I →
      DimDegree I 1 δ → 2≤B → 1≤δ →
        CardBound (atHeight (idealPoints I) B) (C*δ^2*B^(2/(δ:ℝ))*(Real.log (3*B))^12)

theorem projectiveCurvePointBounds_of_published (pub : Claim.publishedCounting) :
    ProjectiveCurvePointBounds := by
  intro K _ _ N two
  obtain ⟨C,_,pos,curves,_⟩ := pub K N two
  exact ⟨C,pos,fun I δ B prime degree big ↦ (curves I δ B prime degree big).1⟩

end DimensionGrowth
