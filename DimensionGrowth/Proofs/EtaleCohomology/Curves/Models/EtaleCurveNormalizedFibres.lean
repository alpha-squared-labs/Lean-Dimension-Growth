/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurveNormalizationFinite
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.EtaleCurveFiniteFlatFibres
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.DedekindDomain.Dvr

/-! The actual finite zero and pole fibres on the normalization of a
polynomial chart in a one-variable function field. -/

@[expose] public noncomputable section
open Polynomial
open scoped Polynomial
namespace DimensionGrowth.EtaleCompactSections

variable {k : Type*} [Field k]

/-- The prime (X − c) of the parameter line. -/
def rationalParameterIdeal (c : k) : Ideal k[X] := Ideal.span {X - C c}

instance rationalParameterIdeal_isMaximal (c : k) : (rationalParameterIdeal c).IsMaximal :=
  (prime_X_sub_C c).isMaximal_span_singleton

theorem rationalParameterIdeal_ne_bot (c : k) : rationalParameterIdeal c ≠ ⊥ :=
  Ideal.span_singleton_eq_bot.not.mpr (prime_X_sub_C c).ne_zero

/-- The residue field of the parameter fibre is the original base field. -/
def rationalParameterResidue (c : k) : k ≃+* (rationalParameterIdeal c).ResidueField :=
  (Polynomial.quotientSpanXSubCAlgEquiv c).symm.toRingEquiv.trans
    (RingEquiv.ofBijective _ (rationalParameterIdeal c).bijective_algebraMap_quotient_residueField)

instance rationalParameterResidue_isAlgClosed [IsAlgClosed k] (c : k) :
    IsAlgClosed (rationalParameterIdeal c).ResidueField :=
  IsAlgClosed.of_ringEquiv k _ (rationalParameterResidue c)

variable (k) (L : Type*) [Field L] [Algebra (RatFunc k) L]
  [FiniteDimensional (RatFunc k) L] [Algebra k[X] L] [IsScalarTower k[X] (RatFunc k) L]
local notation "S" => integralClosure k[X] L

/-- The polynomial normalization is Dedekind also for inseparable generic extensions. -/
theorem polynomialNormalization_dedekind [PerfectField k] : IsDedekindDomain (S) := by
  have := finite_polynomial_normalization_of_perfect k L
  have : IsFractionRing (S) L := IsIntegralClosure.isFractionRing_of_finite_extension k[X] (RatFunc k) L (S)
  exact { (isNoetherianRing_iff.mpr (isNoetherian_of_tower k[X] (inferInstance : IsNoetherian k[X] (S)))),
    Ring.DimensionLEOne.of_isIntegral k[X] (S),
    (isIntegrallyClosed_iff L).mpr fun {x} hx ↦
      ⟨IsIntegralClosure.mk' (S) x (isIntegral_trans (R := k[X]) _ hx),IsIntegralClosure.algebraMap_mk' _ _ _⟩ with }

omit [FiniteDimensional (RatFunc k) L] in
/-- The finite normalization is flat over the affine line. -/
theorem polynomialNormalization_flat : Module.Flat k[X] (S) := by
  have : Module.IsTorsionFree k[X] L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective,IsScalarTower.algebraMap_eq k[X] (RatFunc k) L]
    exact (algebraMap (RatFunc k) L).injective.comp (IsFractionRing.injective _ _)
  have : Module.IsTorsionFree k[X] (S) := IsIntegralClosure.isTorsionFree k[X] L
  infer_instance

/-- Finite indexing of all actual primes of the normalization in a rational fibre. -/
instance polynomialNormalization_fibreFintype [PerfectField k] (c : k) :
    Fintype ((rationalParameterIdeal c).primesOver (S)) := by
  have := finite_polynomial_normalization_of_perfect k L
  exact (show ((rationalParameterIdeal c).primesOver (S)).Finite from Algebra.QuasiFinite.finite_primesOver _).fintype

theorem polynomialNormalization_fibreDVR [PerfectField k] (c : k)
    (q : (rationalParameterIdeal c).primesOver (S)) : IsDiscreteValuationRing (Localization.AtPrime q.val) := by
  have := polynomialNormalization_dedekind k L
  have : Module.IsTorsionFree k[X] L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective,IsScalarTower.algebraMap_eq k[X] (RatFunc k) L]
    exact (algebraMap (RatFunc k) L).injective.comp (IsFractionRing.injective _ _)
  have : Module.IsTorsionFree k[X] (S) := IsIntegralClosure.isTorsionFree k[X] L
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (S)
    (Ideal.ne_bot_of_mem_primesOver (rationalParameterIdeal_ne_bot c) q.property) _

/-- Total orders in any two rational fibres of the normalization agree over
an algebraically closed field, with no separability hypothesis on the function field. -/
theorem normalizedFibre_sum_order_eq [IsAlgClosed k] (b c : k) :
    ∑ q : (rationalParameterIdeal b).primesOver (S),
      (Ring.ord (Localization.AtPrime q.val) (algebraMap k[X] (Localization.AtPrime q.val) (X - C b))).toNat =
    ∑ q : (rationalParameterIdeal c).primesOver (S),
      (Ring.ord (Localization.AtPrime q.val) (algebraMap k[X] (Localization.AtPrime q.val) (X - C c))).toNat := by
  have := finite_polynomial_normalization_of_perfect k L
  have := polynomialNormalization_flat k L
  exact geometricFiniteFlatFibre_sum_order_eq (S) _ (p := rationalParameterIdeal b) rfl
    _ (p' := rationalParameterIdeal c) rfl

end DimensionGrowth.EtaleCompactSections
