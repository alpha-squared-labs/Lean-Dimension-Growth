/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ThreeCapBounds
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeDimensionGrowth
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.IndependentFourfoldBases
import Mathlib.Tactic

/-! The line term reaches 35/8 exactly. All other terms have room to spare. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpCaps SharpQuartic

def Claim.quarticCappedFivefold : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], three K 7 5 (35/8) (56/15) (28/9)

theorem Result.quarticCappedFivefold : Claim.quarticCappedFivefold := by
  intro K _ _
  have est (δ : ℕ) (hd : 2 ≤ δ) (_ : δ ≤ 4) : varietyEstimate K 6 δ (· = 4) (1/10) := by
    by_cases h : δ = 3
    · subst δ
      exact cubicFourfolds_proved K 6 _ (by norm_num)
    obtain ⟨M,hm,all⟩ := noncubicDimensionGrowth K 6 δ hd h (1/10) (by norm_num)
    exact ⟨M,hm,fun I d pr deg _ ↦ all I d pr deg⟩
  refine stepThree K 4 _ _ _ _ (by norm_num) est ?_ ?_
  · intro E he
    exact sumThree K 6 (by decide) (197/50) (33/10) (66/25) 2 5 (35/8) (56/15) (28/9) E he
      (exactMoment K 6 (by decide) _ (by norm_num) (by norm_num))
      (exactMoment K 6 (by decide) _ (by norm_num) (by norm_num))
      (exactMoment K 6 (by decide) _ (by norm_num) (by norm_num))
      (exactMoment K 6 (by decide) _ (by norm_num) (by norm_num))
      (by norm_num [nextExponent]) (by norm_num [nextExponent])
      (by norm_num [nextExponent]) (by norm_num [nextExponent]) (Result.quarticFourfoldGain K)
  · obtain ⟨A,ha,low⟩ := Result.quarticSmallDivisors K 4
    refine ⟨A,ha,?_⟩
    intro F geo B L P J hb hl hp hj S sub _ _ _
    have bo : 1 ≤ B := by linarith
    have bp := zero_lt_one.trans_le bo
    refine ((low F geo B bo).subset ?_).weaken ?_
    · rintro x ⟨mem,no⟩
      change ¬∀ W : Submodule K (Vec K 7), finrank K W = 5 → (∀ y ∈ W, eval y F = 0) →
          planeHeight W ≤ B → x ∉ linearPoints W at no
      push Not at no
      obtain ⟨W,rk,van,small,hit⟩ := no
      exact ⟨⟨W,⟨rk,van⟩,small.trans (le_self_pow₀ bo (by decide)),hit⟩,(sub mem).2⟩
    · rw [budget,model,Real.rpow_ofNat B 5]
      apply mul_le_mul_of_nonneg_left _ ha.le
      exact ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))).trans
        (le_add_of_nonneg_right (by positivity))

end DimensionGrowth
