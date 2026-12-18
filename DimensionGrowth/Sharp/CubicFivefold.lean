/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Sharp.CubicRegularFive
public import DimensionGrowth.Sharp.CubicRankFive

/-! The fivefold endpoint in arbitrary projective embeddings. -/
@[expose] public noncomputable section
namespace DimensionGrowth

def Claim.cubicFivefold : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], sharpHypersurfaceAt K 5 3

theorem Result.cubicFivefold : Claim.cubicFivefold := by
  intro K _ _
  obtain ⟨a,ha,low⟩ := Result.cubicRankFive K 7 (by decide)
  obtain ⟨b,hb,double⟩ := Result.cubicNonnormalSmall K 7 (by decide)
  obtain ⟨c,hc,regular⟩ := Result.cubicRegularFive K
  refine ⟨a+b+c,by positivity,?_⟩
  intro F geo B hB
  have bp : 0 < B := by linarith
  by_cases small : effective F ≤ 5
  · exact (low F geo small B hB).weaken
      (mul_le_mul_of_nonneg_right (by linarith : a ≤ a+b+c) (by positivity))
  by_cases bad : singularCodim F 1
  · exact (double F geo bad B hB).weaken
      (mul_le_mul_of_nonneg_right (by linarith : b ≤ a+b+c) (by positivity))
  exact (regular F geo bad (by omega) B hB).weaken
    (mul_le_mul_of_nonneg_right (by linarith : c ≤ a+b+c) (by positivity))

def Claim.cubicThroughFive : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ), varietyEstimate K N 3 (· ≤ 5) 0

theorem Result.cubicThroughFive : Claim.cubicThroughFive := by
  intro K _ _ N
  exact ((Result.cubicThroughFour K N).union
    (sharpTransferAt K N 5 3 (by decide) (Result.cubicFivefold K))).monoFamily (by intro d hd; omega)

end DimensionGrowth
