/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteChartStalkModel
public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.TopPhaseLevelComponents
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseProjectionBoundary

/-! Bounded principal cuts inside each original constructible parameter set,
and the dimension of their geometric points. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth
open DimensionGrowth.Fourier DimensionGrowth.Fourier.FiniteParameterChart
set_option autoImplicit false

variable {K : Type} [Field K] {p e c : ℕ} {S C : Set (Vec K p)}

/-- The polynomial degree is bounded even when the component meets the
complement of the given constructible set. -/
theorem topComponent_boundedPrincipalInSet (cs : complexity S c) (dim : affineDim S = e)
    (top : topComponent S C e) : ∃ h : Poly K p, h ∉ vanishingIdeal K C ∧ h.totalDegree ≤ c*c ∧
      points (vanishingIdeal K C) h ⊆ S := by
  let I := vanishingIdeal K C
  have : I.IsPrime := top.2.1
  have dense := minimalComponent_intersection_ideal S I (topComponent_minimalPrime dim top)
  rw [show zeroLocus K I = C from top.1] at dense
  obtain ⟨_,h,nz,deg,inside⟩ := denseLevel_principalCut C (fun _ : Unit ↦ S) (fun _ ↦ cs) (by
    intro f nf
    by_contra! missing
    apply nf
    change f ∈ I
    rw [← dense]
    rintro z ⟨zs,zc⟩
    by_contra nonzero
    exact missing z zc nonzero () zs)
  exact ⟨h,nz,deg,fun _ hz ↦ inside _ (top.1 ▸ hz.1) hz.2⟩

/-- Localizing away from a nonzero polynomial on an irreducible component
preserves the vanishing ideal and hence the affine dimension. -/
theorem principalComponent_affineDim (closedC : algebraicSet C) (prime : (vanishingIdeal K C).IsPrime)
    {g : Poly K p} (nz : g ∉ vanishingIdeal K C) : affineDim (points (vanishingIdeal K C) g) = affineDim C := by
  let I := vanishingIdeal K C
  have eq : vanishingIdeal K (points I g) = I := by
    refine le_antisymm (fun f hf ↦ ?_) (vanishingIdeal_anti_mono (fun _ h ↦ closedC ▸ h.1))
    apply (prime.mem_or_mem (show f*g ∈ I from ?_)).resolve_right nz
    intro z zc
    rw [map_mul]
    by_cases zero : eval z g = 0
    · exact mul_eq_zero_of_right _ zero
    · exact mul_eq_zero_of_left (hf z ⟨closedC.symm ▸ zc,zero⟩) _
  exact congrArg (fun J : Ideal (Poly K p) ↦ ringKrullDim (Poly K p ⧸ J)) eq

end DimensionGrowth
