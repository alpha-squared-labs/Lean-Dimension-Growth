/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantExceptionalSet
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRootLines
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums

/-! A single proper closed frequency locus for the two reciprocal twist
covectors. Its complexity is uniform in the twist and the additive character. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.RatioLeray
open SixRegular
set_option autoImplicit false
set_option maxHeartbeats 450000

theorem determinantTwists_commonSupport :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
      ∀ (P : Pencil (Alg k) 6), P.regular → ∀ (ψ : AddChar k ℂ), ψ ≠ 1 →
      ∀ (d : (Alg k)ˣ), ∃ E : Set (Vec (Alg k) 8),
        algebraicSet E ∧ E ≠ Set.univ ∧ complexity E b ∧
        ∀ w ∉ E, w ∉ determinantExceptionalSet P ψ ∧
          (↑d : Alg k)⁻¹ • w ∉ determinantExceptionalSet P ψ := by
  obtain ⟨b,size⟩ := determinantThirdSupport_uniform
  obtain ⟨B,close⟩ := coordinateClosure_uniformComplexity 8 (b+(8+b))
  refine ⟨B,fun k _ _ odd P reg ψ nt d ↦ ?_⟩
  let Z := determinantExceptionalSet P ψ
  let L : Vec (Alg k) 8 ≃ₗ[Alg k] Vec (Alg k) 8 := LinearEquiv.smulOfUnit d⁻¹
  let V := Z ∪ L.toLinearMap ⁻¹' Z
  let E := zeroLocus (Alg k) (vanishingIdeal (Alg k) V)
  obtain ⟨_,cx,_,_,dim,_⟩ := size k odd P (determinant_nonzero P reg) ψ nt
  have cod : codimAtLeast Z 1 := Or.inr ⟨by decide,affineDim_le_of_dimAtMost dim⟩
  have cb : complexity V (b+(8+b)) := complexity_union_add cx (complexity_linearPullback L.toLinearMap cx)
  have codV := codimAtLeast_union cod (codimAtLeast_surjectivePreimage L.toLinearMap L.surjective cod)
  have incl : V ⊆ E := zeroLocus_vanishingIdeal_le V
  have ideals : vanishingIdeal (Alg k) E = vanishingIdeal (Alg k) V :=
    le_antisymm (vanishingIdeal_anti_mono incl) (le_vanishingIdeal_zeroLocus _)
  have cap : affineDim V ≤ (7 : ℕ) := by
    rcases codV with h|⟨_,h⟩
    · change V = ∅ at h
      exact affineDim_le_of_dimAtMost (d:=7) (Or.inl h)
    · exact h
  refine ⟨E,congrArg (zeroLocus (Alg k)) ideals,?_,close (Alg k) V cb,?_⟩
  · intro full
    have dimE : affineDim E = affineDim V := congrArg (fun I : Ideal (Poly (Alg k) 8) ↦ ringKrullDim (_ ⧸ I)) ideals
    rw [←dimE,full,affineDim_univ] at cap
    exact (by norm_num : ¬ ((8:ℕ) : WithBot ℕ∞) ≤ (7:ℕ)) cap
  · intro w outside
    refine ⟨fun h ↦ outside (incl (Or.inl h)),fun h ↦ outside (incl (Or.inr ?_))⟩
    change (↑(d⁻¹) : Alg k) • w ∈ Z
    simpa using h

end DimensionGrowth.RatioLeray
