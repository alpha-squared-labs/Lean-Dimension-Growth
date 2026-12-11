/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Orders of the pullback of a principal parameter in a finite flat
chart. Two geometric fibres on the same chart have equal total order,
even when some points are ramified or the morphism is inseparable. -/

@[expose] public noncomputable section
namespace DimensionGrowth.EtaleCompactSections

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
  {p : Ideal R} [p.IsPrime] (t : R) (parameter : p = Ideal.span {t})

include parameter in
/-- The ramification index at an actual prime of the fibre is the order
of the pulled-back local equation, computed in the ordinary local ring. -/
theorem finiteFibre_ramificationIdx_eq_ord (q : p.primesOver S) :
    q.val.ramificationIdx R =
      (Ring.ord (Localization.AtPrime q.val) (algebraMap R (Localization.AtPrime q.val) t)).toNat := by
  have e : p.map (algebraMap R (Localization.AtPrime q.val)) =
      Ideal.span {algebraMap R (Localization.AtPrime q.val) t} :=
    (congrArg (Ideal.map (algebraMap R (Localization.AtPrime q.val))) parameter).trans (by rw [Ideal.map_span,Set.image_singleton])
  rw [Ideal.ramificationIdx_eq p q.val,e,Ring.ord]

include parameter in
/-- The weighted sum of local orders in a finite flat fibre of a principal
prime is the generic rank of the chart. -/
theorem finiteFlatFibre_sum_order [IsDomain R] [Module.Finite R S] [Module.Flat R S]
    [Fintype (p.primesOver S)] :
    ∑ q : p.primesOver S, (Ring.ord (Localization.AtPrime q.val)
      (algebraMap R (Localization.AtPrime q.val) t)).toNat * q.val.inertiaDeg R = Module.finrank R S := by
  simpa only [← finiteFibre_ramificationIdx_eq_ord S t parameter] using
    Ideal.sum_ramification_inertia_eq_finrank p S

/-- Geometric fibres count each residue field with weight one. -/
theorem finiteFibre_inertiaDeg_one [Module.Finite R S] [IsAlgClosed p.ResidueField]
    (q : p.primesOver S) : q.val.inertiaDeg R = 1 := by
  let := Localization.AtPrime.algebraOfLiesOver p q.val
  rw [Ideal.inertiaDeg_eq p q.val]
  let e := AlgEquiv.ofBijective (Algebra.ofId p.ResidueField q.val.ResidueField)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact e.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self _)

include parameter in
/-- On a geometric finite flat fibre, the sum of the unweighted ordinary
local orders equals the generic rank. -/
theorem geometricFiniteFlatFibre_sum_order [IsDomain R] [Module.Finite R S] [Module.Flat R S]
    [IsAlgClosed p.ResidueField] [Fintype (p.primesOver S)] :
    ∑ q : p.primesOver S, (Ring.ord (Localization.AtPrime q.val)
      (algebraMap R (Localization.AtPrime q.val) t)).toNat = Module.finrank R S := by
  simpa only [finiteFibre_inertiaDeg_one, mul_one] using finiteFlatFibre_sum_order S t parameter

include parameter in
/-- The zero and pole fibres of a rational coordinate have the same total
ordinary order when both lie on one finite flat chart. -/
theorem geometricFiniteFlatFibre_sum_order_eq [IsDomain R] [Module.Finite R S] [Module.Flat R S]
    {p' : Ideal R} [p'.IsPrime] (s : R) (parameter' : p' = Ideal.span {s})
    [IsAlgClosed p.ResidueField] [IsAlgClosed p'.ResidueField]
    [Fintype (p.primesOver S)] [Fintype (p'.primesOver S)] :
    ∑ q : p.primesOver S, (Ring.ord (Localization.AtPrime q.val)
      (algebraMap R (Localization.AtPrime q.val) t)).toNat =
    ∑ q : p'.primesOver S, (Ring.ord (Localization.AtPrime q.val)
      (algebraMap R (Localization.AtPrime q.val) s)).toNat :=
  (geometricFiniteFlatFibre_sum_order S t parameter).trans
    (geometricFiniteFlatFibre_sum_order S s parameter').symm

end DimensionGrowth.EtaleCompactSections
