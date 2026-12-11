/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierBoundedSeparatorsComplexity
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierProjectiveSeparatorDegree
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierTopComponentProjectiveDegree

/-! Bounded equations for the individual top components of a constructible
set in the original affine parameter coordinates. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false

/-- The degree budget for separating every exterior point depends only on
the original chart complexity and ambient dimension. -/
theorem uniformParameterComponentSeparators (c p : ℕ) : ∃ N : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k]
    (S C : Set (Vec k p)) (r : ℕ), complexity S c → affineDim S = r → topComponent S C r →
    ∀ x, x ∉ C → ∃ h ∈ vanishingIdeal k C, h.totalDegree ≤ N ∧ eval x h ≠ 0 := by
  obtain ⟨N,models⟩ := topComponent_projectiveDegree c p
  refine ⟨N,fun k _ _ S C r cs dim top x outside ↦ ?_⟩
  obtain ⟨I,d,δ,pr,degree,cap,eq⟩ := models k S C r cs dim top
  have exterior : Fin.cons 1 x ∉ zeroLocus k I := by simpa only [eq,Set.mem_ofPred_eq] using outside
  obtain ⟨h,van,deg,nz⟩ := projectiveChart_degreeSeparator I pr degree x exterior
  exact ⟨h,fun y hy ↦ van y (by simpa only [eq,Set.mem_ofPred_eq] using hy),deg.trans cap,nz⟩

end DimensionGrowth.Fourier
