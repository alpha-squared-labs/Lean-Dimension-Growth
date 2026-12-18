/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.VertexRange
public import DimensionGrowth.Sharp.CoefficientCutoff
public import DimensionGrowth.Sharp.CubicThreefold
public import DimensionGrowth.Sharp.Fivefold
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceBase
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import Mathlib.Tactic

/-! Keep five coordinates on cubic cones and seven on quartic cones.
The image estimate is uniform under any change of quotient coordinates. -/
@[expose] public noncomputable section
namespace DimensionGrowth

def sharpEffective (K : Type) [Field K] [NumberField K] (n δ r : ℕ) : Prop :=
  ∃ C > (0:ℝ), ∀ F : Poly K n, geoForm δ F → effective F ≤ r →
    ∀ B ≥ (2:ℝ), CardBound (atHeight (hypersurface F) B) (C*B^(n-2))

theorem sharpCoefficientInVariables {δ : ℕ} {t : ℝ} (cut : sharpCoefficientBound δ t)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 3 ≤ n) :
    ∃ C > (0:ℝ), ∀ F : Poly K n, geoForm δ F →
      ∀ B ≥ (2:ℝ), B^t ≤ coeffHeight F → CardBound (atHeight (hypersurface F) B) (C*B^(n-2)) := by
  have h := cut K (n-2) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)] at h

def Claim.sharpQuarticRankReduction : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a m : ℕ), 4 ≤ m →
    sharpHypersurfaceAt K (m-2) 4 → sharpEffective K (a+1+m) 4 m

theorem Result.sharpQuarticRankReduction : Claim.sharpQuarticRankReduction := by
  intro K _ _ a m hm base
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨c,hc,high⟩ := sharpCoefficientInVariables
    (Result.quarticLargeHeight ((m:ℝ)⁻¹) (by positivity)) K (a+1+m) (by omega)
  obtain ⟨A,ha,low⟩ := Result.sharpVertexRange K a m 4 m (by omega) (by decide) le_rfl (fun _ ↦ base)
  refine ⟨max c A,hc.trans_le (le_max_left ..),?_⟩
  intro F geo rank B hb
  have bp : 0 < B := by linarith
  by_cases large : B^((m:ℝ)⁻¹) ≤ coeffHeight F
  · exact (high F geo B hb large).weaken
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  have h := pow_le_pow_left₀ (Height.mulHeight_pos _).le (le_of_not_ge large) m
  rw [Real.rpow_inv_natCast_pow bp.le (by omega)] at h
  exact (low F geo rank B hb (by rw [show m+1-m=1 by omega,pow_one]; exact h)).weaken
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

def Claim.sharpQuarticRankSeven : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 7 ≤ n → sharpEffective K n 4 7

theorem Result.sharpQuarticRankSeven : Claim.sharpQuarticRankSeven := by
  intro K _ _ n hn
  by_cases h : n = 7
  · subst n
    obtain ⟨M,hm,all⟩ := Result.quarticFivefold K
    exact ⟨M,hm,fun F geo _ ↦ all F geo⟩
  have rank := Result.sharpQuarticRankReduction K (n-8) 7 (by decide) (Result.quarticFivefold K)
  rwa [show n-8+1+7 = n by omega] at rank

def Claim.sharpCubicSurfaceBase : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 5 ≤ n → sharpEffective K n 3 4

theorem Result.sharpCubicSurfaceBase : Claim.sharpCubicSurfaceBase := by
  intro K _ _ n hn
  by_cases h : n = 5
  · subst n
    obtain ⟨M,hm,all⟩ := Result.cubicThreefold K
    exact ⟨M,hm,fun F geo _ ↦ all F geo⟩
  obtain ⟨a,rfl⟩ : ∃ a, n = a+1+5 := ⟨n-6,by omega⟩
  obtain ⟨c,hc,high⟩ := sharpCoefficientInVariables Result.cubicGeneralCut K (a+1+5) (by omega)
  obtain ⟨A,ha,low⟩ := Result.sharpVertexRange K a 5 3 3 (by decide) (by decide) (by decide)
    (fun _ ↦ Result.cubicThreefold K)
  obtain ⟨D,hd,quot⟩ := surfaceBase_shortQuotient quotientMonomials latticeMinima K a
  obtain ⟨C,hC,base⟩ := Result.sharpVertex K (a+1) 5 3 (by decide) (by decide)
    (fun _ ↦ Result.cubicThreefold K) D hd
  refine ⟨c+A+C,by positivity,?_⟩
  intro F geo rank B hb
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  by_cases large : B^(81/100:ℝ) ≤ coeffHeight F
  · exact (high F geo B hb large).weaken
      (mul_le_mul_of_nonneg_right (by linarith : c ≤ c+A+C) (by positivity))
  have small : coeffHeight F ≤ B := (le_of_not_ge large).trans (Real.rpow_le_self_of_one_le bo (by norm_num))
  by_cases four : effective F = 4
  · obtain ⟨G,L,onto,values,cut⟩ := quot F geo four B bo small
    exact (base F G L geo onto values B hb cut).weaken
      (mul_le_mul_of_nonneg_right (by linarith : C ≤ c+A+C) (by positivity))
  exact (low F geo (by omega) B hb (pow_le_pow_left₀ (Height.mulHeight_pos _).le small 3)).weaken
    (mul_le_mul_of_nonneg_right (by linarith : A ≤ c+A+C) (by positivity))

/-- This includes the whole large singular-divisor range without an upper
or a lower restriction on the height of that divisor. -/
def Claim.cubicNonnormalLarge : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C > (0:ℝ), ∀ F : Poly K 5,
    geoForm 3 F → singularCodim F 1 → ∀ B ≥ (2:ℝ),
      CardBound (atHeight (hypersurface F) B) (C*B^3)

theorem Result.cubicNonnormalLarge : Claim.cubicNonnormalLarge := by
  intro K _ _
  obtain ⟨C,hc,points⟩ := cubicThreefold K
  exact ⟨C,hc,fun F geo _ ↦ points F geo⟩

end DimensionGrowth
