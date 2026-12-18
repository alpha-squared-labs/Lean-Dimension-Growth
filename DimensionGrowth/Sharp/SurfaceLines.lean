/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.LinearDivisors
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLineReciprocals
import Mathlib.Tactic

/-! One plane suffices. Its point count has exponent 2/δ, and every
point of the section is subject to the proper polar intersection bound. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def Claim.sharpSurfaceLines : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ), 2 ≤ δ →
    ∃ H > (0:ℝ), ∀ F : Poly K 4, geoForm δ F → ∀ R ≥ (2:ℝ),
      CardBound {U ∈ surfaceLines F | planeHeight U ≤ R} (H*R^(2/(δ:ℝ)))

theorem Result.sharpSurfaceLines : Claim.sharpSurfaceLines := by
  intro K _ _ δ hd
  obtain ⟨H,hH,lines⟩ := Result.sharpLinearDivisors K 1 δ hd
  exact ⟨H,hH,fun F geo R hr ↦ lines F geo R (by linarith)⟩

theorem surfaceReciprocals (K : Type) [Field K] [NumberField K] (δ : ℕ) (hd : 3 ≤ δ) :
    ∃ A > (0:ℝ), ∀ F : Poly K 4, geoForm δ F →
      ∀ T : Finset (Submodule K (Vec K 4)), ↑T ⊆ surfaceLines F →
        ∑ U ∈ T, (planeHeight U)⁻¹ ≤ A := by
  obtain ⟨h,hp,curves⟩ := Result.sharpSurfaceLines K δ (by omega)
  obtain ⟨a,ha,recips⟩ := surfaceLines_reciprocal_sum (K:=K) h hp
  refine ⟨a,ha,fun F geo ↦ recips F (fun R hr ↦ (curves F geo R hr).weaken ?_)⟩
  have three : (3:ℝ) ≤ δ := by exact_mod_cast hd
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith)
    ((div_le_iff₀ (by linarith)).mpr (by linarith))) hp.le

end DimensionGrowth
