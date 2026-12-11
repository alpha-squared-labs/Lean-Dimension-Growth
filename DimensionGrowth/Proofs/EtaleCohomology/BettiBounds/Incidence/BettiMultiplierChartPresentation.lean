/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierEquationModel

/-! The principal open in the bounded ambient affine space can be taken
before imposing the equations. Its scheme-theoretic zero fibre retains
all coordinates and the structural morphism to the geometric point. -/
@[expose] public noncomputable section
open AlgebraicGeometry MvPolynomial CategoryTheory
namespace DimensionGrowth.BettiPhaseGraph
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {m : ℕ}
local notation "Polyₘ" => Poly Ω m
variable (h : Poly Ω m)
local notation "U" => Localization.Away (h : Poly Ω m)

/-- The geometric principal open as an algebra over the finite field. -/
abbrev multiplierChartAlgebra (h : Poly Ω m) : CommAlgCat.{0} L :=
  CommAlgCat.of L (Localization.Away h)

local notation "Chart" => multiplierChartAlgebra (L := L) (Ω := Ω) (m := m) h
def multiplierChartGround : Ω →ₐ[L] Chart :=
  IsScalarTower.toAlgHom L Ω (U)

theorem multiplierChartGround_finiteType :
    LocallyOfFiniteType (multiplierSpec (V := CommAlgCat.of L Ω) (W := Chart) (multiplierChartGround (L := L) h)) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr (show Algebra.FiniteType Ω (U) from
    Algebra.FiniteType.trans (S := Polyₘ) inferInstance inferInstance)

variable (F : Finset (Poly Ω m))
def multiplierChartEquation (i : Fin F.card) : U :=
  algebraMap Polyₘ (U) (multiplierEquationFamily F i)
local notation "a" => multiplierChartEquation h F
local notation "Z" => ↥(multiplierZeroRing F.card (Chart) (a))
local notation "z" => multiplierZeroMap F.card (Chart) (a)
local notation "raw" => Ideal.Quotient.mk (equationIdeal F)

theorem multiplierChartEquationIdeal :
    (equationIdeal F).map (algebraMap Polyₘ (U)) = Ideal.span (Set.range (a)) := by
  rw [equationIdeal, ← multiplierEquationFamily_range F]
  exact multiplierUnitChart_equations h (multiplierEquationFamily F)

/-- The closed ring in the multiplier formula is the original unreduced
equation ring on every principal open containing the whole zero locus. -/
def multiplierChartZeroEquiv (unit : IsUnit (raw h)) : equationRing F ≃+* Z :=
  ((multiplierUnitChartEquiv (L := Ω) h (equationIdeal F) unit).toRingEquiv.trans
    (Ideal.quotEquivOfEq (multiplierChartEquationIdeal h F))).trans
    (multiplierZeroEquiv (Chart) F.card (a)).toRingEquiv

theorem multiplierChartZeroEquiv_mk (unit : IsUnit (raw h)) (p : Polyₘ) :
    multiplierChartZeroEquiv (L := L) h F unit (raw p) = (z) (algebraMap Polyₘ (U) p) := by
  change (multiplierZeroEquiv (Chart) F.card (a)) ((Ideal.quotEquivOfEq (multiplierChartEquationIdeal h F))
    ((multiplierUnitChartEquiv (L := Ω) h (equationIdeal F) unit) (raw p))) = _
  rw [multiplierUnitChartEquiv_mk]
  rfl

theorem multiplierChartZeroEquiv_scalar (unit : IsUnit (raw h)) (x : Ω) :
    multiplierChartZeroEquiv (L := L) h F unit (algebraMap Ω (equationRing F) x) =
      (z) (multiplierChartGround (L := L) h x) := by
  exact (multiplierChartZeroEquiv_mk (L := L) h F unit (C x)).trans
    (congrArg (z) (IsScalarTower.algebraMap_apply Ω Polyₘ (U) x).symm)

theorem multiplierRing_nontrivial (S : CommAlgCat.{0} L) [Nontrivial S] (r : ℕ) : Nontrivial ↥(multiplierRing S r) := by
  induction r with
  | zero => exact inferInstanceAs (Nontrivial S)
  | succ r ih => exact inferInstanceAs (Nontrivial (Polynomial (multiplierRing S r)))

theorem multiplierChartZero_noetherian : IsNoetherian (Spec (.of (Z))) := by
  have : IsNoetherianRing (Z) := isNoetherianRing_of_surjective (U) (Z) (z).toRingHom (multiplierZeroMap_surjective F.card (Chart) (a))
  infer_instance

end DimensionGrowth.BettiPhaseGraph
