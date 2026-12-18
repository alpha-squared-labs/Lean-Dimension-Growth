/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.StrongCutoff
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedTernary
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DimensionGrowth

def Claim.cubicLowerCut : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 4 ≤ n →
    ∃ C > (0:ℝ), ∀ F : Poly K n, geoForm 3 F → ∀ B ≥ (2:ℝ), B^(15199/20000:ℝ) ≤ coeffHeight F →
      CardBound (atHeight (hypersurface F) B) (C*B^(n-2))

theorem Result.cubicLowerCut : Claim.cubicLowerCut := by
  intro K _ _ n hn
  obtain ⟨a,ha,other⟩ := Result.cubicNonnormalSmall K n hn
  obtain ⟨c,hc,normal⟩ := SharpCut.projectiveNormal retainedTernaryRestriction K n
    (by norm_num : 0 < (19/25:ℝ)*(1-1/10000)) (by norm_num : (19/25:ℝ)*(1-1/10000) < 15199/20000)
    (by simpa only [add_zero,Real.rpow_one] using Result.cubicRetainedSlice K)
  refine ⟨a+c,by positivity,?_⟩
  intro F geo B hb high
  have bp : 0 < B := by linarith
  by_cases sg : singularCodim F 1
  · exact (other F geo sg B hb).weaken (mul_le_mul_of_nonneg_right (by linarith : a ≤ a+c) (by positivity))
  have bound := normal F geo B hb ⟨hn,sg,high⟩
  rw [add_zero,←Nat.cast_ofNat (n:=2),←Nat.cast_sub (by omega : 2 ≤ n),Real.rpow_natCast] at bound
  exact bound.weaken (mul_le_mul_of_nonneg_right (by linarith : c ≤ a+c) (by positivity))

end DimensionGrowth
