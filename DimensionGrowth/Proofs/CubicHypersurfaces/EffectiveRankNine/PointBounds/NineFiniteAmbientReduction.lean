/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NinePositiveOutputReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineQuotientCount

/-! The positive-output estimate in the quadric-span count in effective rank nine is localized to the three
original ambient vector dimensions ten, eleven, and twelve. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Beyond twelve coordinates all positive flags are covered by the
quotient-width calculation. In the three remaining ambients the two
single nonsingular-output Hessian branches have already been counted. -/
theorem nineVariableQuadricSpan_of_remainingPositiveFlags_smallAmbient
    (seven : Claim.cubicSevenfolds) (ind : Claim.fixedFamilyInduction) (strong : Claim.strongCoefficientCutoff)
    (flags : Claim.descendedQuadricFlag) (sectionBound : Claim.invariantVertexSmallHeight)
    (det : Claim.hessianFlagHeight) (boxes : Claim.boxesAndGrid)
    (remaining : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n → n ≤ 12 →
      ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F=9 ∧ singularCodim F 3 ∧ quadricSpan F ∧
        coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧ ¬nineNonsingularHessianBranch F ∧
        ∃ H : Submodule K (Vec K n), (∀ Z, maxSingularComponent (geometric F) Z → Z ⊆ (baseSpace H : Set _)) ∧
          positiveBinaryFlag (geometric F) (baseSpace H))) : Claim.nineVariableQuadricSpan := by
  apply nineVariableQuadricSpan_of_remainingPositiveFlags seven ind strong flags sectionBound det
  intro K _ _ n lower
  by_cases small : n ≤ 12
  · exact remaining K n lower small
  obtain ⟨M,one,large⟩ := nineVariable_largeAmbient_shortFree boxes K n (by omega)
  exact ⟨M,one,large.monoFamily fun F B _ h ↦ ⟨h.1,h.2.2.2.1,h.2.2.2.2.1⟩⟩

end DimensionGrowth
