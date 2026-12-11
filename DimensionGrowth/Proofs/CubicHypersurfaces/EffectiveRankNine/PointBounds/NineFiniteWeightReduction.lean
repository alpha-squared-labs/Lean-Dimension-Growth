/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineFiniteAmbientReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineTwelveReduction

/-! The two remaining positive-output families for the quadric-span count in effective rank nine.
In ambient dimension twelve one can also prescribe the heavy quotient
frame after choosing its dilation over the fixed number field. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

def nineRemainingPositiveFlag {K : Type} [Field K] {n : ℕ} (F : Poly K n) : Prop :=
  singularCodim F 3 ∧ quadricSpan F ∧ ¬nineNonsingularHessianBranch F ∧
    ∃ H : Submodule K (Vec K n),
      (∀ Z, maxSingularComponent (geometric F) Z → Z ⊆ (baseSpace H : Set _)) ∧
        positiveBinaryFlag (geometric F) (baseSpace H)

/-- In ten and eleven coordinates count the remaining positive flags.
In twelve coordinates it suffices to do so on the remaining heavy
quotient frames. The conclusion includes all original ambient dimensions. -/
theorem nineVariableQuadricSpan_of_remainingPositiveFlags_heavyTwelve
    (seven : Claim.cubicSevenfolds) (ind : Claim.fixedFamilyInduction) (strong : Claim.strongCoefficientCutoff)
    (flags : Claim.descendedQuadricFlag) (sectionBound : Claim.invariantVertexSmallHeight)
    (det : Claim.hessianFlagHeight) (boxes : Claim.boxesAndGrid)
    (lower : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n → n ≤ 11 →
      ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ nineRemainingPositiveFlag F ∧ effective F=9 ∧
        coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B)))
    (twelve : ∀ (K : Type) [Field K] [NumberField K] (A : ℝ), 1 < A →
      ∃ M ≥ (1:ℝ), withEpsilon K 12 (fun F B ↦ nineRemainingPositiveFlag F ∧ effective F=9 ∧
        coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧ nineHeavyQuotientFrame F A)) :
    Claim.nineVariableQuadricSpan := by
  apply nineVariableQuadricSpan_of_remainingPositiveFlags_smallAmbient seven ind strong flags sectionBound det boxes
  intro K _ _ n lo hi
  have reduced : ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ nineRemainingPositiveFlag F ∧ effective F=9 ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B)) := by
    by_cases few : n ≤ 11
    · exact lower K n lo few
    obtain rfl : n=12 := by omega
    exact nineVariable_twelve_of_heavyFrames boxes K (fun F _ ↦ nineRemainingPositiveFlag F) (twelve K)
  obtain ⟨M,unit,count⟩ := reduced
  refine ⟨M,unit,count.monoFamily ?_⟩
  rintro F B _ ⟨rank,cod,span,low,free,nonsingular,positive⟩
  exact ⟨⟨cod,span,nonsingular,positive⟩,rank,low,free⟩

end DimensionGrowth
