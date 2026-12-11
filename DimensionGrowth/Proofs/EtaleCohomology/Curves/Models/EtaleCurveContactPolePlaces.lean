/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Divisors.EtaleCurvePrincipalDegree
public import Mathlib.RingTheory.Valuation.IsTrivialOn

/-! The finite family of archimedean-free valuations used in interpolation
is given intrinsically by the closed points where the separating function
has a pole. Their multiplicative normalization is the inverse of ordinary
order of vanishing. -/

@[expose] public noncomputable section
open AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace DimensionGrowth.EtaleCompactSections

variable {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C] (dim : topologicalKrullDim C = 1)

/-- The closed points where a nonzero rational parameter has a pole. -/
abbrev contactPolePlaces (C : Scheme.{0}) [IsIntegral C] [IsNoetherian C] (t : C.functionField) :=
  {x : closedPoints C // C.ord t x.val < 0}

include dim in
/-- Pole places form a finite family because the ordinary principal
divisor has finite support. -/
theorem finite_contactPolePlaces (t : C.functionField) (nonzero : t ≠ 0) :
    Finite (contactPolePlaces C t) := by
  let a : Additive C.functionFieldˣ := Additive.ofMul (Units.mk0 t nonzero)
  let P := ordinaryClosedPrincipalDivisor C dim a
  change Finite {x : closedPoints C // C.ord t x.val < 0}
  refine Set.Finite.to_subtype (s := {x : closedPoints C | C.ord t x.val < 0}) ?_
  apply P.support.finite_toSet.subset
  intro x hx
  apply Finsupp.mem_support_iff.mpr
  have ord := ordinaryClosedPrincipalDivisor_coeff C dim a x
  exact ord.trans_ne (ne_of_lt hx)

/-- The DVR valuation of the stalk, valued in integral exponents. -/
def contactClosedValuation (x : closedPoints C) [IsDiscreteValuationRing (C.presheaf.stalk x.val)] :
    Valuation C.functionField (WithZero (Multiplicative ℤ)) :=
  (IsDiscreteValuationRing.maximalIdeal (C.presheaf.stalk x.val)).valuation C.functionField

include dim in
theorem contactClosedValuation_eq_exp (x : closedPoints C) [IsDiscreteValuationRing (C.presheaf.stalk x.val)]
    (g : C.functionField) (nz : g ≠ 0) :
    contactClosedValuation x g = WithZero.exp (- C.ord g x.val) := by
  have hx := (curveClosedEquivCodimensionOne dim x).property
  have eq : Ring.ordFrac (C.presheaf.stalk x.val) g = WithZero.exp (C.ord g x.val) :=
    (C.ord_eq_iff hx nz).mp rfl
  rw [Ring.ordFrac_eq_valuation_inv] at eq
  simpa only [contactClosedValuation,inv_inv,WithZero.exp_neg] using congrArg Inv.inv eq

include dim in
/-- The valuation of a pole of the parameter is strictly greater than one. -/
theorem contactPolePlace_one_lt (t : C.functionField) (nz : t ≠ 0) (x : contactPolePlaces C t)
    [IsDiscreteValuationRing (C.presheaf.stalk x.val.val)] : 1 < contactClosedValuation x.val t := by
  rw [contactClosedValuation_eq_exp dim _ t nz,WithZero.one_lt_exp_iff,neg_pos]
  exact x.property

include dim in
/-- At every closed point a nonzero rational function is regular precisely
when its normalized valuation is at most one. -/
theorem contactClosedValuation_le_one (x : closedPoints C) [IsDiscreteValuationRing (C.presheaf.stalk x.val)]
    (g : C.functionField) (nz : g ≠ 0) :
    contactClosedValuation x g ≤ 1 ↔ 0 ≤ C.ord g x.val := by
  rw [contactClosedValuation_eq_exp dim _ g nz,WithZero.exp_le_one_iff,neg_nonpos]

/-- All nonzero constants are units in the ordinary stalk, so the
interpolation valuations are trivial on the base field. -/
theorem contactClosedValuation_trivial {k : Type} [Field k] (f : C ⟶ Spec (.of k))
    [Algebra k C.functionField] (scalars : algebraMap k C.functionField = EtaleField.functionFieldConstants f)
    (x : closedPoints C) [IsDiscreteValuationRing (C.presheaf.stalk x.val)] :
    (contactClosedValuation x).IsTrivialOn k := by
  constructor
  intro c hc
  rw [scalars,← curveStalkConstants_functionField f x.val c]
  have unit := (isUnit_iff_ne_zero.mpr hc).map (curveStalkConstants f x.val)
  have one := Ring.ordFrac_of_isUnit (K := C.functionField) unit
  rw [Ring.ordFrac_eq_valuation_inv] at one
  exact inv_eq_one.mp one

end DimensionGrowth.EtaleCompactSections
