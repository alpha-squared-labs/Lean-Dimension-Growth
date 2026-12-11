/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The open chart on which a multiplicative twist is defined in Katz,
Lemma 13. If its argument is a unit on the equation scheme, taking this
principal open in the ambient affine space preserves the entire closed
scheme and every residual coordinate. -/
@[expose] public noncomputable section
namespace DimensionGrowth.BettiPhaseGraph
variable {L S : Type} [CommRing L] [CommRing S] [Algebra L S] (u : S) (I : Ideal S)
local notation "U" => Localization.Away u
local notation "J" => I.map (algebraMap S (U))
local notation "Z" => S ⧸ I

theorem multiplierUnitChart_localization : IsLocalization.Away (Ideal.Quotient.mk I u) ((U) ⧸ (J)) := by
  have loc : IsLocalization (Algebra.algebraMapSubmonoid (Z) (Submonoid.powers u)) ((U) ⧸ (J)) := inferInstance
  simpa only [IsLocalization.Away, Algebra.algebraMapSubmonoid, Submonoid.map_powers, Ideal.Quotient.algebraMap_eq] using loc

/-- The map induced by ambient localization is an isomorphism on the
whole scheme-theoretic equation locus as soon as the argument is a unit there. -/
def multiplierUnitChartEquiv (hu : IsUnit (Ideal.Quotient.mk I u)) :
    (Z) ≃ₐ[L] ((U) ⧸ (J)) := by
  have := multiplierUnitChart_localization u I
  have : IsScalarTower L (Z) ((U) ⧸ (J)) := IsScalarTower.of_algebraMap_eq' rfl
  exact (IsLocalization.atUnit (Z) ((U) ⧸ (J)) _ hu).restrictScalars L

theorem multiplierUnitChartEquiv_mk (hu : IsUnit (Ideal.Quotient.mk I u)) (x : S) :
    multiplierUnitChartEquiv (L := L) u I hu (Ideal.Quotient.mk I x) =
      Ideal.Quotient.mk (J) (algebraMap S (U) x) := by
  have e := multiplierUnitChart_localization u I
  exact (IsLocalization.atUnit (Z) ((U) ⧸ (J)) _ hu).commutes (Ideal.Quotient.mk I x)

theorem multiplierUnitChart_equations {r : ℕ} (a : Fin r → S) :
    (Ideal.span (Set.range a)).map (algebraMap S (U)) =
      Ideal.span (Set.range (fun i ↦ algebraMap S (U) (a i))) := by
  rw [Ideal.map_span, ← Set.range_comp]
  rfl

end DimensionGrowth.BettiPhaseGraph
