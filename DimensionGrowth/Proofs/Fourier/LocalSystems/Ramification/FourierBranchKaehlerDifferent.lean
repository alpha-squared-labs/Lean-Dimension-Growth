/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import StacksFrontier.RingTheory.Kaehler.Monogenic
public import StacksFrontier.RingTheory.Fitting.Annihilator
public import TauCeti.RingTheory.DedekindDomain.Different.Monogenic
public import TauCeti.RingTheory.DiscreteValuationRing.Monogenic

/-! Comparison of the geometric zeroth Fitting ideal with the Dedekind different
of finite local extensions. -/
public noncomputable section
namespace DimensionGrowth.Fourier
open IsLocalRing Module
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- On a finite extension of DVRs with separable fraction and residue extensions,
the Kähler different used for the curve ramification divisor equals the trace different.
This applies in every residue characteristic, including wildly ramified extensions. -/
theorem finiteDVR_fittingDifferent_eq_differentIdeal (A B : Type*)
    [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [IsDiscreteValuationRing A] [IsDiscreteValuationRing B]
    [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B]
    [IsLocalHom (algebraMap A B)] [Algebra.IsSeparable (ResidueField A) (ResidueField B)]
    [Algebra.IsSeparable (FractionRing A) (FractionRing B)] :
    fittingIdeal (R:=B) (M:=Ω[B⁄A]) 0 = differentIdeal A B := by
  obtain ⟨x,hx⟩ := TauCeti.IsDiscreteValuationRing.exists_adjoin_eq_top (R := A) (S := B)
  have : IsIntegralClosure B A (FractionRing B) := IsIntegralClosure.of_isIntegrallyClosed B A _
  rw [fittingIdeal_zero_eq_annihilator_of_span_singleton_eq_top
      (KaehlerDifferential.span_singleton_D_eq_top_of_adjoin_eq_top hx),
    KaehlerDifferential.annihilator_eq_span_aeval_derivative_minpoly
      (Algebra.IsIntegral.isIntegral (R:=A) x) hx,
    TauCeti.differentIdeal_eq_span_aeval_derivative_minpoly A (FractionRing A) (FractionRing B) B x hx]

end DimensionGrowth.Fourier
