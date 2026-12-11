/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedCoverScalarExtension
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphUnitChart
public import Mathlib.RingTheory.Localization.BaseChange

/-! Scalar extension of a principal localization preserves the defining
coordinate map, including the phase and unit from the original affine chart. -/
@[expose] public noncomputable section
open MvPolynomial Algebra.TensorProduct
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open EllipticHalving BettiPhaseGraph
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E Ω A W : Type} [Field E] [Field Ω] [Algebra E Ω]
    [CommRing A] [Algebra E A] [CommRing W] [Algebra Ω W]
    (e : Ω ⊗[E] A ≃ₐ[Ω] W) (g : A) (h : W) (eq : baseChartRingMap e g = h)
local notation "g₀" => (1 : Ω) ⊗ₜ[E] g
local notation "B" => Localization.Away g
local notation "V" => Localization.Away h

/-- The affine chart of a base-changed principal open, as an algebra over
the larger field. -/
@[no_expose] def principalChartScalarExtension : Ω ⊗[E] (B) ≃ₐ[Ω] (V) := by
  let l := localizedEquiv e.toRingEquiv (g₀) h eq
  let a : Localization.Away (g₀) ≃ₐ[Ω] (V) := AlgEquiv.ofCommutes l (fun c ↦ by
      rw [IsScalarTower.algebraMap_apply Ω (Ω ⊗[E] A) (Localization.Away (g₀)),
        localizedEquiv_base]
      exact (congrArg (algebraMap W (V)) (e.commutes c)).trans (IsScalarTower.algebraMap_apply Ω W (V) c).symm)
  exact (IsLocalization.Away.tensorProductEquivTMulRight E Ω g (B)).trans a

/-- Every class from the source algebra has the expected image after
localization and scalar extension. -/
theorem principalChartScalarExtension_class (r : A) :
    baseChartRingMap (principalChartScalarExtension e g h eq) (algebraMap A (B) r) =
      algebraMap W (V) (baseChartRingMap e r) := by
  change localizedEquiv e.toRingEquiv (g₀) h eq
    (IsLocalization.Away.tensorProductEquivTMulRight E Ω g (B) ((1 : Ω) ⊗ₜ[E] algebraMap A (B) r)) = _
  rw [IsLocalization.Away.tensorProductEquivTMulRight_tmul,localizedEquiv_base]
  rfl

end DimensionGrowth.Deligne
