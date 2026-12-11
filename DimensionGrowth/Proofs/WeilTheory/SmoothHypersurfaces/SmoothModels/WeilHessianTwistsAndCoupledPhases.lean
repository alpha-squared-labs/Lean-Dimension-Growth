/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPhaseGeometricInputs
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilBinaryHessianParameter
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.SmoothPhaseReduction

/-! Geometric form of the two residual cases at the WEIL1 entry point.
The finite-field reductions for split, Frobenius and quadratic phases
remain available before using the deformation argument. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.WeilDeformation

/-- Residue direct-image local constancy and the original Frobenius weight
are required only for the Hessian twists and the remaining coupled phases. -/
def RemainingPhaseGeometry : Prop :=
  (∀ (k : Type) [Field k] [Fintype k], 3 < ringChar k → ∀ (ψ : AddChar k ℂ), ψ ≠ 1 →
    ∀ a b c d u l m w : k, binaryCubicDelta a b c d ≠ 0 → u ≠ 0 →
      phaseGeometricInputs k 1 2 (hessianTwistPolynomial a b c d u l m w) ψ) ∧
  (∀ (k : Type) [Field k] [Fintype k] (m d : ℕ) (F : Poly k (m+1)) (ψ : AddChar k ℂ), ψ ≠ 1 →
    F.totalDegree = d+1 → 2 ≤ m+1 → 3 ≤ F.totalDegree → Nat.Coprime F.totalDegree (ringChar k) →
    singularCone (atInfinity F) ⊆ {0} → (F.totalDegree-1)^2 < Fintype.card k →
    ¬(m+1 = 2 ∧ F.totalDegree = 3) → ¬HasFrobeniusQuadraticPresentation F →
    (∀ h, IsEmpty (TraceSeparatedPhase F h)) → ¬HasSmoothPhaseSplit F → phaseGeometricInputs k m d F ψ)

theorem remainingEstimatesOfPhaseGeometry (h : RemainingPhaseGeometry) : RemainingSmoothPhaseEstimates := by
  obtain ⟨binary,coupled⟩ := h
  constructor
  · intro k _ _ p ψ nt a b c d u l m w disc unit
    have three : (3:k) ≠ 0 := fun hz ↦ (Nat.not_le.mpr p) (Nat.le_of_dvd (by decide : 0 < 3)
      ((CharP.cast_eq_zero_iff k (ringChar k) 3).mp (by simpa using hz)))
    obtain ⟨degree,smooth⟩ := hessianTwistPolynomial_parameter a b c d u l m w disc three
    have bound := estimateOfPhaseGeometry k 1 2 _ ψ nt degree smooth (by exact_mod_cast three)
      (binary k p ψ nt a b c d u l m w disc unit)
    unfold SmoothPhaseEstimate at bound
    rw [degree] at bound
    simpa [eval_hessianTwistPolynomial,show (2:ℝ)^2 = 4 by norm_num] using bound
  · intro k _ _ n F ψ nt multi degree cop smooth large binary frob trace split
    cases n with
    | zero => omega
    | succ m =>
      obtain ⟨d,hd⟩ : ∃ d : ℕ, F.totalDegree = d+1 := ⟨F.totalDegree-1, by omega⟩
      have tame : (F.totalDegree : k) ≠ 0 := fun z ↦ (CharP.char_is_prime k (ringChar k)).coprime_iff_not_dvd.mp cop.symm
        ((CharP.cast_eq_zero_iff k (ringChar k) _).mp z)
      exact estimateOfPhaseGeometry k m d F ψ nt hd smooth (hd ▸ tame)
        (coupled k m d F ψ nt hd multi degree cop smooth large binary frob trace split)

end DimensionGrowth.WeilDeformation
