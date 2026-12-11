/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierInfinityOrders
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.Algebra.GroupWithZero.Range

/-! A normalized discrete valuation extends to a normalized valuation on
any finite separable extension. The construction uses a height-one prime
of the integral closure over the maximal ideal of its valuation ring. -/

@[expose] public noncomputable section
open scoped WithZero
open IsDedekindDomain

namespace DimensionGrowth.ArtinSchreierInfinity

theorem exists_normalized_extension {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] (v : Valuation F ℤᵐ⁰)
    (nv : Function.Surjective v) :
    ∃ w : Valuation E ℤᵐ⁰, Function.Surjective w ∧ (w.comap (algebraMap F E)).IsEquiv v := by
  let A := v.valuationSubring
  let _ : Nontrivial v.valueGroup := v.nontrivial_valueGroup_of_surjective nv
  let _ : IsDiscreteValuationRing A := v.valuationSubring_isDiscreteValuationRing
  let _ : Algebra A E := ((algebraMap F E).comp A.subtype).toAlgebra
  have : IsScalarTower A F E := IsScalarTower.of_algebraMap_eq' rfl
  let B := integralClosure A E
  let _ : IsDedekindDomain B := integralClosure.isDedekindDomain A F E
  let _ : IsFractionRing B E := integralClosure.isFractionRing_of_finite_extension F E
  have inj : Function.Injective (algebraMap A E) := (algebraMap F E).injective.comp Subtype.val_injective
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr
    (fun _ _ h ↦ inj (congrArg (fun b : B ↦ (b : E)) h))
  let P := IsDiscreteValuationRing.maximalIdeal A
  obtain ⟨J, jm, over⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) P.asIdeal
  let Q : HeightOneSpectrum B := ⟨J, jm.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot P.ne_bot J⟩
  have : Q.asIdeal.LiesOver P.asIdeal := over
  refine ⟨Q.valuation E, Q.valuation_surjective E, ?_⟩
  have epos := Ideal.ramificationIdx_pos_of_isDedekindDomain' Q.asIdeal P.ne_bot
  have restrict : ((Q.valuation E).comap (algebraMap F E)).IsEquiv (P.valuation F) := by
    apply Valuation.isEquiv_iff_val_le_one.mpr
    intro f
    rw [Valuation.comap_apply, ← HeightOneSpectrum.valuation_liesOver E P Q,
      pow_le_one_iff_of_nonneg zero_le epos.ne']
  exact restrict.trans ((IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv A).trans
    v.isEquiv_valuation_valuationSubring.symm)

end DimensionGrowth.ArtinSchreierInfinity
