/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ThreeCapStep
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeDimensionGrowth
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeSurfaceCount
import Mathlib.Tactic

/-! Sharp intermediate estimates along a flag of quartic sections. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpCaps SharpQuartic

def Claim.quarticThreefoldGain : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], three K 5 (57/20) (35/16) (3/2) 0

def Claim.quarticFourfoldGain : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], three K 6 (197/50) (33/10) (66/25) 2

theorem Result.quarticThreefoldGain : Claim.quarticThreefoldGain := by
  intro K _ _
  refine stepThree K 2 _ _ _ _ (by norm_num)
    (fun δ hd _ ↦ fixedDegreeIntegralSurface_count K 4 δ hd _ (by norm_num)) ?_ ?_
  · intro E he
    obtain ⟨C,hc,good⟩ := goodSumWith 4 3 id id 0 K 4 (by decide)
      (17/10) 1 0 (57/20) (35/16) (3/2) E he
      (exactMoment K 4 (by decide) _ (by norm_num) (by norm_num))
      (exactMoment K 4 (by decide) _ (by norm_num) (by norm_num))
      (exactMoment K 4 (by decide) _ (by norm_num) (by norm_num))
      (by norm_num [nextExponent]) (by norm_num [nextExponent])
      (by norm_num [nextExponent]) (Result.quarticSurfaceGain K)
    refine ⟨C,hc,?_⟩
    intro F geo B L P J hb hl hp hj S sub cl cp _
    have bp : 0 < B := by linarith
    exact (good F geo B L P hb hl hp S sub cl cp).weaken
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hc.le)
  · obtain ⟨A,ha,divs⟩ := divisorCost K 2 (57/20) (by norm_num)
    refine ⟨A,ha,?_⟩
    intro F geo B L P J hb hl hp hj S sub _ cp _
    have bp : 0 < B := by linarith
    refine (divs F geo B P hb hp S sub cp).weaken (mul_le_mul_of_nonneg_left ?_ ha.le)
    rw [show ((↑(2:ℕ):ℝ)+1)/2 = 3/2 by norm_num]
    unfold budget model
    exact (add_le_add_left (le_add_of_nonneg_right (by positivity)) _).trans
      (le_add_of_nonneg_right (by positivity))

theorem Result.quarticFourfoldGain : Claim.quarticFourfoldGain := by
  intro K _ _
  have est (δ : ℕ) (hd : 2 ≤ δ) (_ : δ ≤ 4) : varietyEstimate K 5 δ (· = 3) (1/10) := by
    by_cases h : δ = 3
    · subst δ
      exact cubicThreefolds_proved K 5 _ (by norm_num)
    obtain ⟨M,hm,all⟩ := noncubicDimensionGrowth K 5 δ hd h (1/10) (by norm_num)
    exact ⟨M,hm,fun I d pr deg _ ↦ all I d pr deg⟩
  refine stepThree K 3 _ _ _ _ (by norm_num) est ?_ ?_
  · intro E he
    exact sumThree K 5 (by decide) (57/20) (35/16) (3/2) 0 (197/50) (33/10) (66/25) 2 E he
      (exactMoment K 5 (by decide) _ (by norm_num) (by norm_num))
      (exactMoment K 5 (by decide) _ (by norm_num) (by norm_num))
      (exactMoment K 5 (by decide) _ (by norm_num) (by norm_num))
      (exactMoment K 5 (by decide) _ (by norm_num) (by norm_num))
      (by norm_num [nextExponent]) (by norm_num [nextExponent])
      (by norm_num [nextExponent]) (by norm_num [nextExponent]) (Result.quarticThreefoldGain K)
  · obtain ⟨A,ha,divs⟩ := divisorCost K 3 (197/50) (by norm_num)
    refine ⟨A,ha,?_⟩
    intro F geo B L P J hb hl hp hj S sub _ _ cj
    have bp : 0 < B := by linarith
    refine (divs F geo B J hb hj S sub cj).weaken (mul_le_mul_of_nonneg_left ?_ ha.le)
    rw [show ((↑(3:ℕ):ℝ)+1)/2 = 2 by norm_num]
    unfold budget model
    gcongr
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

end DimensionGrowth
