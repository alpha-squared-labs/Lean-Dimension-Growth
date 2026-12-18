/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints
public import DimensionGrowth.Sharp.QuarticPay
import Mathlib.Tactic

/-! All counting estimates for quartics once the two geometric hypotheses are available. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpPlane


def Claim.quarticControlled : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d g : ℕ) (L : ℝ), 5 ≤ d → 0 < L →
    ∃ C > (0:ℝ), ∀ F : Poly K (d+2), geoForm 4 F → (∀ v ∈ vertex F, v = 0) →
      lineTest F g → conicTest F g L → ∀ B ≥ (2:ℝ),
      CardBound (atHeight (hypersurface F) B) (C*B^d)

theorem Result.quarticControlled : Claim.quarticControlled := by
  intro K _ _ d g L hd hl
  obtain ⟨m,rfl⟩ : ∃ m, d = m+2 := ⟨d-2,by omega⟩
  obtain ⟨A,hA,c,hc,remove⟩ := quarticSectionReduction K m (by omega)
  obtain ⟨b,hb,count⟩ := pay K (m+3) g (by omega) A L hA hl
  obtain ⟨a,ha,large⟩ := quarticLargeHeight 1 (by norm_num) K (m+2) (by omega)
  refine ⟨max a (c+b),ha.trans_le (le_max_left ..),?_⟩
  intro F geo nv lines conics B big
  have bp : 0 < B := by linarith
  rcases le_total B (coeffHeight F) with high|low
  · exact (large F geo B big (by rwa [Real.rpow_one])).weaken
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  obtain ⟨S,sub,small,away,cover⟩ := remove F geo nv B big
  have cost := count F geo lines conics B big low S sub away cover
  rw [show ((m+3:ℕ):ℝ)-1 = ((m+2:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast] at cost
  refine (((small.union cost).subset ?_).weaken ?_)
  · intro p hp
    by_cases h : p ∈ S
    · exact Or.inr h
    · exact Or.inl ⟨hp,h⟩
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

end DimensionGrowth
