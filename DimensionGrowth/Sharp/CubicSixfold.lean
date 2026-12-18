/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Sharp.CubicRegularSix
public import DimensionGrowth.Sharp.CubicRankFive

/-! The sixfold endpoint in arbitrary projective embeddings. -/
@[expose] public noncomputable section
namespace DimensionGrowth

def Claim.cubicSixfold : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], sharpHypersurfaceAt K 6 3

theorem Result.cubicSixfold : Claim.cubicSixfold := by
  intro K _ _
  obtain ⟨a,ha,low⟩ := Result.cubicRankFive K 8 (by decide)
  obtain ⟨b,hb,double⟩ := Result.cubicNonnormalSmall K 8 (by decide)
  obtain ⟨c,hc,regular⟩ := Result.cubicRegularSix K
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

def Claim.cubicThroughSix : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ), varietyEstimate K N 3 (· ≤ 6) 0

theorem Result.cubicThroughSix : Claim.cubicThroughSix := by
  intro K _ _ N
  exact ((Result.cubicThroughFive K N).union
    (sharpTransferAt K N 6 3 (by decide) (Result.cubicSixfold K))).monoFamily (by intro d hd; omega)

end DimensionGrowth
