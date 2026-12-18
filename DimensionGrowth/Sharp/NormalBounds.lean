/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.NormalStep
public import DimensionGrowth.Sharp.ShortNormals
public import DimensionGrowth.Sharp.CubicThreefold
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeSurfaceCount
import Mathlib.Tactic

/-! Two steps of the regular-section estimate. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth
open SharpNormal SharpCaps

def Claim.cubicRegularThreefold : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], regEstimate K 5 (29/10) (7/3) 2 (5/4)

theorem Result.cubicRegularThreefold : Claim.cubicRegularThreefold := by
  intro K _ _
  have ord : ordinary K 4 (18661/10000) (4/3) := by
    obtain ⟨C,hc,bound⟩ := Result.cubicCappedSurface K
    refine ⟨2*C,by positivity,?_⟩
    intro F geo B L hb hl S sub cl
    have bp : 0 < B := by linarith
    refine (bound F geo B L L hb hl hl S sub cl cl).weaken ?_
    dsimp only [model]
    linarith only [show 0 ≤ C*B^(18661/10000:ℝ) by positivity]
  have low : lowCost K 2 (29/10) 2 := by
    obtain ⟨C,hc,cap⟩ := lowCostOfCap K 2 (29/10) (by norm_num)
    rw [show ((↑(2:ℕ):ℝ)+1)*2/3 = 2 by norm_num] at cap
    exact ⟨C,hc,cap⟩
  have zero := exactMoment K 4 (by decide) 0 le_rfl (by norm_num)
  exact SharpNormal.step K 2 (by decide) (7/4) 0 0 0 (29/10) (7/3) 2 (5/4) (18661/10000) (4/3) (1/10)
    (exactMoment K 4 (by decide) _ (by norm_num) (by norm_num)) zero zero zero
    (by norm_num [nextExponent]) (by norm_num [nextExponent]) (by norm_num [nextExponent])
    (by norm_num [nextExponent]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (baseEstimate K) ord
    (fun δ h _ ↦ fixedDegreeIntegralSurface_count K 4 δ h _ (by norm_num)) low

theorem SharpNormal.lowThreeSpaces (K : Type) [Field K] [NumberField K] : lowCost K 3 4 (78/25) := by
  obtain ⟨a,ha,lin⟩ := linearSpacePoint_height_count K 6 3
  obtain ⟨C,hc,cost⟩ := lowCostOfCap K 3 4 (by norm_num)
  have ap := zero_lt_one.trans_le ha
  refine ⟨C*(1+2*a),by positivity,?_⟩
  intro F geo B P hb hp S sub _
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let W := 2*a*B^(4/3:ℝ)
  have wp : 0 < W := by dsimp [W]; positivity
  have cl : cap F S 4 (cubeCap W) := by
    intro U dim _
    refine ((lin U dim B bo).subset ?_).weaken ?_
    · exact fun _ h ↦ ⟨h.2,(sub h.1).2⟩
    · rw [cubeCap,Real.sq_sqrt (by positivity)]
      have d : B^(3+1)/planeHeight U ≤ B^4 := div_le_self (by positivity) (Height.one_le_mulHeight _)
      have y : B^3 ≤ B^4 := pow_le_pow_right₀ bo (by decide)
      refine (mul_le_mul_of_nonneg_left (add_le_add y d) ap.le).trans ?_
      dsimp only [W]
      rw [mul_pow,←Real.rpow_mul_natCast bp.le,show 4/3*(↑(3:ℕ):ℝ) = 4 by norm_num,Real.rpow_ofNat B 4]
      exact (show a*(B^4+B^4) = 2*a*B^4 by ring).trans_le
        (mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by decide)) (by positivity))
  refine (cost F geo B W hb wp S sub cl).weaken ?_
  dsimp only [W]
  rw [mul_assoc (2*a),←Real.rpow_add bp,show 4/3+((↑(3:ℕ):ℝ)+1)*2/3 = 4 by norm_num]
  linarith only [show 0 ≤ C*(1+2*a)*(P*B^(78/25:ℝ)) by positivity]

def Claim.cubicRegularFourfoldCapped : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], regEstimate K 6 4 (86/25) (78/25) (12/5)

theorem Result.cubicRegularFourfoldCapped : Claim.cubicRegularFourfoldCapped := by
  intro K _ _
  have ord : ordinary K 5 3 0 := by
    obtain ⟨C,hc,all⟩ := Result.cubicThreefold K
    refine ⟨C,hc,?_⟩
    intro F geo B L hb hl S sub _
    rw [Real.rpow_ofNat B 3,Real.rpow_zero,mul_one]
    exact ((all F geo B hb).subset sub).weaken (by linarith only [mul_pos hc hl])
  exact SharpNormal.step K 3 (by decide) (29/10) (7/3) 2 (5/4) 4 (86/25) (78/25) (12/5) 3 0 (1/5)
    (exactMoment K 5 (by decide) _ (by norm_num) (by norm_num))
    (exactMoment K 5 (by decide) _ (by norm_num) (by norm_num))
    (exactMoment K 5 (by decide) _ (by norm_num) (by norm_num))
    (exactMoment K 5 (by decide) _ (by norm_num) (by norm_num))
    (by norm_num [nextExponent]) (by norm_num [nextExponent]) (by norm_num [nextExponent])
    (by norm_num [nextExponent]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Result.cubicRegularThreefold K) ord
    (weakSectionEstimate K 5 3 (by decide)) (lowThreeSpaces K)

end DimensionGrowth
