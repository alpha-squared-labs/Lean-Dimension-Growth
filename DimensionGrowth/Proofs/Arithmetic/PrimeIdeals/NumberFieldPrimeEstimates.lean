/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.IdealHigherPowerSeries
public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.IdealZetaNonvanishing

/-! The arithmetic prime-ideal input for every fixed number field. -/

public noncomputable section
open NumberField Filter
namespace DimensionGrowth
variable (K : Type) [Field K] [NumberField K]

/-- Remove the uniformly convergent contribution of exponents at least
two from the regularized Mangoldt series. -/
theorem primeIdeal_logSeries_boundary :
    ∃ G : ℂ → ℂ, ContinuousOn G {s : ℂ | 1 ≤ s.re} ∧
      Set.EqOn G (fun s : ℂ ↦ LSeries (fun n ↦ (primeIdealLogCoeff K n : ℂ)) s - 1/(s-1))
        {s : ℂ | 1 < s.re} := by
  obtain ⟨G, hG, agree⟩ := idealMangoldt_boundary K
  refine ⟨fun s ↦ G s - LSeries (fun n ↦ ((idealMangoldtCoeff K n-primeIdealLogCoeff K n : ℝ) : ℂ)) s,
    hG.sub (idealHigherPowers_continuousOn K), fun s hs ↦ ?_⟩
  dsimp only
  rw [agree hs, primeIdealSeries_eq_sub_higher K hs]
  ring

/-- Uniformly in the large real cutoff, the actual closed dyadic interval
contains at least `(1/8) x / log x` nonzero prime ideals of the field. -/
theorem primeDyad_lower (K : Type) [Field K] [NumberField K] :
    ∀ᶠ x : ℝ in atTop, (1/8:ℝ)*x/Real.log x ≤ (primeDyad K x).ncard := by
  obtain ⟨G, cont, agree⟩ := primeIdeal_logSeries_boundary K
  exact primeDyad_lower_of_analyticBoundary K G cont agree

/-- Dyadic prime-ideal counts and the number-field Mertens estimate, with one constant covering
the higher residue degrees and the first Mertens error.

The cited estimates treat global fields. This proof works over each fixed number field
and obtains the dyadic lower bound by Wiener–Ikehara applied to the prime-ideal series
after removing prime powers from the negative logarithmic derivative of Dedekind zeta.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), §2.4, (2.12)–(2.14). -/
theorem numberFieldPrimeEstimates : Claim.primeIdealEstimates :=
  primeIdealEstimates_of_dyadicLower (fun F _ _ ↦ ⟨1/8, by norm_num, primeDyad_lower F⟩)

end DimensionGrowth
