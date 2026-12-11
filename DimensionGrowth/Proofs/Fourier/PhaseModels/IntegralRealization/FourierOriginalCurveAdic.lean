/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalCurveAdicGroups
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveBranchCount

/-! Uniform top-degree vanishing for the actual constructible Fourier curve,
its finite-level coefficient reductions and each original nontrivial character. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth
open EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem fourier_uniformOriginalCurveAdic (b : ℕ) :
    ∃ p₀, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (p n m : ℕ) (T : Twists k p n m), (size : T.size b) → ∀ z w,
        (dim : affineDim (T.domain z) = 1) → w ∉ T.levelExceptions 1 z →
        ∀ (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ), ψ ≠ 1 → ∀ d : ℕ,
          IsZero (T.curveAdicCohomology size z w dim ι ψ (d+2)) := by
  obtain ⟨s,top⟩ := fourier_uniformOriginalCurveFibre b
  obtain ⟨C,bounded⟩ := Twists.curveBranchCount_bound b
  refine ⟨max s (2^C),?_⟩
  intro k _ _ hi p n m T size z w dim out ι ψ nt d
  let S := T.domain z
  let I := vanishingIdeal (Alg k) S
  let := fourierCurve_ringNontrivial S dim
  have : Finite I.minimalPrimes := (I.finite_minimalPrimes_of_isNoetherianRing _).to_subtype
  have : Finite (fourierCurveBranches S) := Subtype.finite
  let W := T.curveOpen size z dim.le
  let M := fourierConstructibleCompactification I W
  have groups := top k ((le_max_left ..).trans_lt hi) p n m T size z w dim out M
  have large : 2^Nat.card (fourierCurveBranches S) < ringChar k :=
    (Nat.pow_le_pow_right (by decide) (bounded k p n m T size z)).trans_lt ((le_max_right ..).trans_lt hi)
  exact groups.specialize large ι ψ nt d

end DimensionGrowth
