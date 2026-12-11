/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierReferenceSelectedComponentCover
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierUniformParameterComponentSeparators

/-! Completion of the dimension descent from the original selected compact
tower on bounded-degree principal opens of the parameter components. -/
public noncomputable section
namespace DimensionGrowth.Fourier
set_option autoImplicit false

/-- Uniform complexity for each individual component in the original
coordinates over arbitrary algebraically closed fields. -/
theorem uniformParameterComponentComplexity : UniformParameterComponentComplexity := by
  intro c p
  obtain ⟨D,separate⟩ := uniformParameterComponentSeparators c p
  exact ⟨p+max ((D+p).choose p) D+1,fun k _ _ S C r cs dim top ↦
    complexity_of_boundedSeparators C D (separate k S C r cs dim top)⟩

/-- Bounded-degree selected lissity on dense principal opens gives an
actual rank cover, uniformly over finite fields and phases. -/
theorem referenceEtale_selectedLisseRankCovers (opens : SelectedComponentLisseOpens) :
    ∀ b, ∃ N, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n) (ψ : AddChar k ℂ),
      ringChar k ≠ 2 → A.bounded b → ψ ≠ 1 → ∀ i, LisseRankCover referenceEtale A ψ i N :=
  referenceEtale_covers_of_selectedOpens uniformParameterComponentComplexity opens

/-- All four clauses for the same public realization under the local
selected compact lissity input. -/
theorem referenceEtale_selectedComponentFourier (opens : SelectedComponentLisseOpens) :
    Claim.perverseFourierInput referenceEtale :=
  referenceEtale_fourier_of_selectedOpens uniformParameterComponentComplexity opens

end DimensionGrowth.Fourier
