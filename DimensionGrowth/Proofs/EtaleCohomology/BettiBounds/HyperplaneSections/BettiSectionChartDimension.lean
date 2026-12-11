/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierChartPresentation
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierAmbientPhase
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Tactic

/-! Dimension of the affine multiplier chart and its coordinate principal
open. Localization is taken before adjoining the multiplier coordinates,
as in the actual compact-cohomology construction. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph
set_option quotPrecheck false
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {m : ℕ} (h : Poly Ω m)
local notation "S" => multiplierChartAlgebra (L:=L) h
local notation "A" n:arg => ↥(multiplierRing (S) n)

theorem multiplierChart_ringDimension :
    ringKrullDim (Localization.Away h) ≤ m := by
  let π := Spec.algebraMap (Poly Ω m) (Localization.Away h)
  letI : IsOpenImmersion π := Scheme.isOpenImmersion_SpecMap_localizationAway (R:=.of (Poly Ω m)) h
  have dim : ringKrullDim (Poly Ω m)=(m:WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,
      zero_add,Nat.card_fin]
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm.le.trans
    (π.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans dim).le)

theorem multiplierChart_ambientDimension (n : ℕ) :
    topologicalKrullDim (Spec (.of (A n)))≤((m+n:ℕ):WithBot ℕ∞) := by
  change topologicalKrullDim (PrimeSpectrum (A n))≤_
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,←ringKrullDim_eq_of_ringEquiv
    (multiplierCoordinates (S) n).toRingEquiv]
  letI : IsNoetherianRing (S) := inferInstanceAs (IsNoetherianRing (Localization.Away h))
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,Nat.card_fin,Nat.cast_add]
  exact add_le_add_left (multiplierChart_ringDimension h) _

end DimensionGrowth.BettiPhaseGraph
