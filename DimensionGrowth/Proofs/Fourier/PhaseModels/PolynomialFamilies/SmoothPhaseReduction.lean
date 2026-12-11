/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.GaloisOrbitPolynomialTrace
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.SmoothPhaseProduct
public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.BinaryCubicHessianPhase
public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.SeparatedCubicWeil
import all DimensionGrowth.Proofs.WeilTheory.PolynomialSums.SeparatedCubicWeil
import all DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.CubicPhaseCoordinates

/-! The remaining WEIL1 inputs after extracting smooth factors, trace-separated
blocks, and Frobenius forms. In the binary cubic case only the normalized
nonzero Hessian twist in characteristic greater than three is needed. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

theorem AffinelySeparatedCubic.tracePresentation {F : Poly k m} (rep : AffinelySeparatedCubic F)
    (deg : F.totalDegree = 3) : Nonempty (TraceSeparatedPhase F m) := by
  obtain ⟨e,w,a,b,c,d,unit,values⟩ := rep
  let f (i : Fin m) : Polynomial k :=
    cubicValue (Polynomial.C (a i)) (Polynomial.C (b i)) (Polynomial.C (c i)) (Polynomial.C (d i)) Polynomial.X
  apply Marmon.AffinelySeparated.tracePresentation
  refine ⟨e,w,f,fun i ↦ ?_,fun x ↦ ?_⟩
  · rw [deg]
    dsimp [f,cubicValue]
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · compute_degree
    · simpa [Polynomial.coeff_X_pow] using unit i
  · simpa [f,cubicValue] using values x

/-- These two families suffice for the statement of Deligne's Theorem 8.4.
The second input is required only after all strict smooth block splittings
and the explicit finite-field families have been removed. -/
def RemainingSmoothPhaseEstimates : Prop :=
  (∀ (k : Type) [Field k] [Fintype k], 3 < ringChar k → ∀ (ψ : AddChar k ℂ), ψ ≠ 1 →
    ∀ a b c d u l m w : k, binaryCubicDelta a b c d ≠ 0 → u ≠ 0 →
      ‖phaseSum ψ Set.univ (fun z ↦ binaryCubicAffinePhase a b c d l m w z +
        u*binaryCubicHessianQuadratic a b c d z)‖ ≤ 4*residueSize k) ∧
  (∀ (k : Type) [Field k] [Fintype k] (m : ℕ) (F : Poly k m) (ψ : AddChar k ℂ), ψ ≠ 1 →
    2 ≤ m → 3 ≤ F.totalDegree → Nat.Coprime F.totalDegree (ringChar k) →
    singularCone (atInfinity F) ⊆ {0} → (F.totalDegree-1)^2 < Fintype.card k →
    ¬(m = 2 ∧ F.totalDegree = 3) → ¬HasFrobeniusQuadraticPresentation F →
    (∀ h, IsEmpty (TraceSeparatedPhase F h)) → ¬HasSmoothPhaseSplit F → SmoothPhaseEstimate F ψ)

theorem smoothLeadingFormSum_of_remaining (inputs : RemainingSmoothPhaseEstimates) : Claim.smoothLeadingFormSum := by
  obtain ⟨hessian,remaining⟩ := inputs
  intro k _ _ m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro F ψ nt pos cop smooth
    change SmoothPhaseEstimate F ψ
    by_cases small : Fintype.card k ≤ (F.totalDegree-1)^2
    · exact smoothPhaseEstimate_of_small_field F ψ small
    by_cases one : F.totalDegree = 1
    · unfold SmoothPhaseEstimate
      rw [degree_one_phase_sum ψ nt F one,norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    by_cases two : F.totalDegree = 2
    · have odd : ringChar k ≠ 2 := by intro h; simp [two,h] at cop
      unfold SmoothPhaseEstimate
      rw [degree_two_phase_norm ψ nt F two odd smooth,two]
      simp
    have degree : 3 ≤ F.totalDegree := by omega
    have tame : (F.totalDegree : k) ≠ 0 := fun z ↦ (CharP.char_is_prime k (ringChar k)).coprime_iff_not_dvd.mp cop.symm
      ((CharP.cast_eq_zero_iff k (ringChar k) _).mp z)
    by_cases empty : m = 0
    · subst m
      have z := (totalDegree_eq_zero_iff _ F).mpr (fun _ _ i ↦ Fin.elim0 i)
      omega
    by_cases line : m = 1
    · subst m
      simpa only [SmoothPhaseEstimate,pow_one,Nat.cast_one,Real.sqrt_eq_rpow] using univariatePolynomial_phase_bound ψ nt F tame
    by_cases frob : HasFrobeniusQuadraticPresentation F
    · exact frobeniusPolynomial_smoothBound F ψ nt frob smooth
    by_cases trace : ∃ h, Nonempty (TraceSeparatedPhase F h)
    · obtain ⟨h,⟨P⟩⟩ := trace
      exact (P.bound ψ nt tame).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ F.totalDegree-1 by omega)) P.blocks_le)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    by_cases split : HasSmoothPhaseSplit F
    · apply smoothPhaseEstimate_of_split F ψ split
      intro j lt G eq sG
      exact ih j lt G ψ nt (eq ▸ pos) (eq ▸ cop) sG
    by_cases binary : m = 2 ∧ F.totalDegree = 3
    · obtain ⟨rfl,d⟩ := binary
      have p3 : ringChar k ≠ 3 := by intro h; simp [d,h] at cop
      have bound : ‖phaseSum ψ Set.univ (fun x ↦ eval x F)‖ ≤ 4*residueSize k := by
        by_cases char : ringChar k = 2
        · exact binaryCubic_charTwo_smoothBound ψ nt char F d smooth
        have prime := (CharP.char_is_prime k (ringChar k)).two_le
        exact binaryCubic_odd_bound_of_hessianTwists ψ nt char p3 (hessian k (by omega) ψ nt) F d smooth
      unfold SmoothPhaseEstimate
      norm_num [d]
      exact bound
    apply remaining k m F ψ nt (by omega) degree cop smooth (Nat.lt_of_not_ge small) binary frob _ split
    exact fun j ↦ not_nonempty_iff.mp (fun h ↦ trace ⟨j,h⟩)

end DimensionGrowth
