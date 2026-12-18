/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.CubicSixfold
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldBase
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import Mathlib.Tactic

/-! Cubic cones with at most six effective variables. -/
@[expose] public noncomputable section
namespace DimensionGrowth

def Claim.cubicRankSix : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 7 ≤ n → sharpEffective K n 3 6

theorem Result.cubicRankSix : Claim.cubicRankSix := by
  intro K _ _ n hn
  by_cases seven : n = 7
  · subst n
    obtain ⟨M,hm,all⟩ := Result.cubicFivefold K
    exact ⟨M,hm,fun F geo _ ↦ all F geo⟩
  by_cases eight : n = 8
  · subst n
    obtain ⟨M,hm,all⟩ := Result.cubicSixfold K
    exact ⟨M,hm,fun F geo _ ↦ all F geo⟩
  obtain ⟨a,rfl⟩ : ∃ a, n = a+1+8 := ⟨n-9,by omega⟩
  obtain ⟨v,hv,low⟩ := Result.cubicRankFive K (a+1+8) (by omega)
  obtain ⟨b,hb,high⟩ := sharpCoefficientInVariables Result.cubicGeneralCut K (a+1+8) (by omega)
  obtain ⟨D,hd,quot⟩ := fourfoldBase_shortQuotient quotientMonomials latticeMinima K a
  obtain ⟨C,hc,base⟩ := Result.sharpVertex K (a+1) 8 3 (by decide) (by decide)
    (fun _ ↦ Result.cubicSixfold K) D hd
  refine ⟨v+b+C,by positivity,?_⟩
  intro F geo rank B hB
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  by_cases small : effective F ≤ 5
  · exact (low F geo small B hB).weaken
      (mul_le_mul_of_nonneg_right (by linarith : v ≤ v+b+C) (by positivity))
  by_cases large : B^(81/100:ℝ) ≤ coeffHeight F
  · exact (high F geo B hB large).weaken
      (mul_le_mul_of_nonneg_right (by linarith : b ≤ v+b+C) (by positivity))
  obtain ⟨G,L,onto,values,cut⟩ := quot F geo (by omega) B bo
    ((le_of_not_ge large).trans (Real.rpow_le_rpow_of_exponent_le bo (by norm_num)))
  exact (base F G L geo onto values B hB cut).weaken
    (mul_le_mul_of_nonneg_right (by linarith : C ≤ v+b+C) (by positivity))

end DimensionGrowth
