/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.LargeCodimensionTwoSpan
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilIsotropicComponent
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! The counting branches of the codimension-two span. The residual
family consists of six-dimensional pencils with a moving kernel and
no common totally isotropic four-space. -/

public noncomputable section
open Module
namespace DimensionGrowth

/-- Estimates available directly for the small, large, regular,
linear-component and explicit eight-variable moving-model cases. -/
theorem codimensionTwoSpan_coveredCases (small : Claim.basesThroughFive)
    (large : Claim.largeCodimensionTwoSpan) (linear : Claim.maximalLinearComponent)
    (regular : Claim.eightVariableRegularQuotient) (moving : Claim.movingEightModel)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    withEpsilon K n (fun F _ ↦ singularCodim F 3 ∧ spanCase F 2 ∧
      (effective F ≠ 8 ∨ pencilCase F 6 (fun P ↦ P.regularModRadical ∨ P.hasIsotropicFour) ∨
        movingEight (geometric F))) := by
  apply ((small K n).union ((large K n).union ((regular K n).union ((linear K n).union (moving K n))))).monoFamily
  rintro F B geo ⟨codim,span,cases⟩
  by_cases low : effective F ≤ 7
  · exact Or.inl low
  by_cases high : 9 ≤ effective F
  · exact Or.inr (Or.inl ⟨high,codim,span⟩)
  have eight : effective F = 8 := by omega
  rcases cases with ne | ⟨P,width,model,rank,reg | ⟨W,size,iso⟩⟩ | model
  · exact (ne eight).elim
  · exact Or.inr (Or.inr (Or.inl ⟨P,width,model,rank,reg⟩))
  · have sizeN := effective_le_variables F
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,codim,P.six_isotropicFour_spanCase geo.1 codim model W size iso⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨eight,model⟩)))

/-- The exceptional family still requiring the residual chain analysis. -/
@[expose] def sixMovingSpanResidual {K : Type} [Field K] {n : ℕ} (F : Poly K n) : Prop :=
  effective F = 8 ∧ singularCodim F 3 ∧ spanCase F 2 ∧ ¬movingEight (geometric F) ∧
    pencilCase F 6 (fun P ↦ ¬P.regularModRadical ∧ ¬P.hasIsotropicFour)

/-- The full codimension-two span estimate follows once the indicated
six-variable moving-pencil family has been estimated. -/
theorem codimensionTwoSpan_of_sixMovingResidual (hilbert : Claim.quadraticIdealOfSpan)
    (small : Claim.basesThroughFive) (large : Claim.largeCodimensionTwoSpan)
    (linear : Claim.maximalLinearComponent) (regular : Claim.eightVariableRegularQuotient)
    (moving : Claim.movingEightModel)
    (residual : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      withEpsilon K n (fun F _ ↦ sixMovingSpanResidual F)) : Claim.codimensionTwoSpan := by
  intro K _ _ n
  apply ((codimensionTwoSpan_coveredCases small large linear regular moving K n).union (residual K n)).monoFamily
  rintro F B geo ⟨codim,span⟩
  by_cases eight : effective F = 8
  · by_cases explicit : movingEight (geometric F)
    · exact Or.inl ⟨codim,span,Or.inr (Or.inr explicit)⟩
    obtain ⟨m,P,width,model,rank,_⟩ := codimensionTwoSpan_pencilCase hilbert geo codim span
    have size : m = 6 := by omega
    subst m
    by_cases known : P.regularModRadical ∨ P.hasIsotropicFour
    · exact Or.inl ⟨codim,span,Or.inr (Or.inl ⟨P,width,model,rank,known⟩)⟩
    exact Or.inr ⟨eight,codim,span,explicit,P,width,model,rank,not_or.mp known⟩
  exact Or.inl ⟨codim,span,Or.inl eight⟩

end DimensionGrowth
