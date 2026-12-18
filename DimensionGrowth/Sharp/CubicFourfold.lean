/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.Nonnormal
public import DimensionGrowth.Sharp.NormalFourfold
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimension
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.CoordinateDimension
import Mathlib.Tactic

/-! All cubic fourfolds, including the nonnormal locus. -/
@[expose] public noncomputable section
namespace DimensionGrowth

def Claim.cubicFourfold : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], sharpHypersurfaceAt K 4 3

theorem Result.cubicFourfold : Claim.cubicFourfold := by
  intro K _ _
  obtain ⟨A,ha,low⟩ := Result.sharpCubicSurfaceBase K 6 (by decide)
  obtain ⟨C,hc,doubled⟩ := Result.cubicNonnormalSmall K 6 (by decide)
  obtain ⟨D,hd,normal⟩ := Result.cubicNormalFourfold K
  refine ⟨A+C+D,by positivity,?_⟩
  intro F geo B hb
  have bp : 0 < B := by linarith
  by_cases small : effective F ≤ 4
  · exact (low F geo small B hb).weaken
      (mul_le_mul_of_nonneg_right (by linarith : A ≤ A+C+D) (by positivity))
  obtain ⟨r,hr,div⟩ := cubic_singularCodim_exists geo
  by_cases one : r = 1
  · subst r
    exact (doubled F geo div B hb).weaken
      (mul_le_mul_of_nonneg_right (by linarith : C ≤ A+C+D) (by positivity))
  obtain ⟨e,he,dim⟩ := div
  have upper : dimAtMost (singularCone (geometric F)) 3 :=
    dimAtMost_of_affineDim_le (d:=3) _ (he.le.trans (by exact_mod_cast (show e ≤ 3 by omega)))
  have rank : 5 ≤ effective (geometric F) := by rw [geometric,effective_baseChange]; omega
  exact (normal F geo rank upper B hb).weaken
    (mul_le_mul_of_nonneg_right (by linarith : D ≤ A+C+D) (by positivity))

def Claim.cubicThroughFour : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ), varietyEstimate K N 3 (· ≤ 4) 0

theorem Result.cubicThroughFour : Claim.cubicThroughFour := by
  intro K _ _ N
  exact ((Result.cubicThroughThree K N).union
    (sharpTransferAt K N 4 3 (by decide) (Result.cubicFourfold K))).monoFamily (by intro d hd; omega)

end DimensionGrowth
