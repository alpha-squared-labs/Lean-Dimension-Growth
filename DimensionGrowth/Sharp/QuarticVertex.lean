/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.VertexLine
public import DimensionGrowth.Sharp.CoefficientCutoff
import Mathlib.Tactic

/-! A nonzero vertex reduces the quartic bound to the next lower dimension.
This also proves the unconditional estimate for every quartic cone surface. -/
@[expose] public noncomputable section
namespace DimensionGrowth

def Claim.quarticVertex : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), 2 ≤ d →
    (3 ≤ d → sharpHypersurfaceAt K (d-1) 4) →
    ∃ C > (0:ℝ), ∀ F : Poly K (d+2), geoForm 4 F →
      (∃ v ∈ vertex F, v ≠ 0) → ∀ B : ℝ, 2 ≤ B →
      CardBound (atHeight (hypersurface F) B) (C*B^d)

theorem Result.quarticVertex : Claim.quarticVertex := by
  intro K _ _ d hd base
  have hp : 0 < ((d+2:ℕ):ℝ) := by positivity
  obtain ⟨a,ha,large⟩ := Result.quarticLargeHeight (((d+2:ℕ):ℝ)⁻¹) (by positivity) K d (by omega)
  have low := smallVertexCount K (d+1) 4 (by omega) (by decide) (by
    intro h
    rw [show d+1-2 = d-1 by omega]
    exact base (by omega))
  rw [show 1+(d+1) = d+2 by omega,Nat.add_sub_cancel] at low
  obtain ⟨b,hb,small⟩ := low
  refine ⟨max a b,ha.trans_le (le_max_left ..),?_⟩
  intro F geo nonzero B big
  have bp : 0 < B := by linarith
  by_cases high : B^(((d+2:ℕ):ℝ)⁻¹) ≤ coeffHeight F
  · exact (large F geo B big high).weaken
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  have cap : (coeffHeight F)^(d+2) ≤ B := by
    have p := pow_le_pow_left₀ (Height.mulHeight_pos _).le (le_of_not_ge high) (d+2)
    exact p.trans_eq (Real.rpow_inv_natCast_pow bp.le (by omega))
  exact (small F geo nonzero B big cap).weaken
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

theorem Result.quarticConeSurface (K : Type) [Field K] [NumberField K] :
    ∃ C > (0:ℝ), ∀ F : Poly K 4, geoForm 4 F →
      (∃ v ∈ vertex F, v ≠ 0) → ∀ B : ℝ, 2 ≤ B →
      CardBound (atHeight (hypersurface F) B) (C*B^2) :=
  Result.quarticVertex K 2 le_rfl (by intro h; omega)

end DimensionGrowth
