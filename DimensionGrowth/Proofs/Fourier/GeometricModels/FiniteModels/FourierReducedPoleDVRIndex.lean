/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierLowerGroups
public import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
public import StacksFrontier.RingTheory.DiscreteValuationRing.RamificationIndex

/-! Compare the geometric DVR index with the restriction index in the
normalized discrete valuation calculation at a reduced wild pole. -/
public noncomputable section
open scoped WithZero IntermediateField
open IsDedekindDomain
open Stacks.DiscreteValuationRing.Ramification
namespace DimensionGrowth.Fourier
set_option quotPrecheck false
open ArtinSchreierInfinity
variable {A F : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]

/-- The DVR realizes the full integers of the normalized valuation on its fraction field. -/
theorem dvrPoleIntegers :
    ((IsDiscreteValuationRing.maximalIdeal A).valuation F).Integers A where
  hom_inj := IsFractionRing.injective A F
  map_le_one := HeightOneSpectrum.valuation_le_one _
  exists_of_le_one := fun {_} h ↦ IsDiscreteValuationRing.exists_lift_of_le_one h

variable {B E : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Field E] [Algebra B E] [IsFractionRing B E] [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Module.IsTorsionFree A B] [Algebra F E] [Algebra A E] [IsScalarTower A B E] [IsScalarTower A F E]
local notation "P" => IsDiscreteValuationRing.maximalIdeal A
local notation "Q" => IsDiscreteValuationRing.maximalIdeal B
local notation "v" => (P).valuation F
local notation "w" => (Q).valuation E

/-- The restriction of the normalized valuation upstairs lies over the
normalized valuation downstairs, and its value-group index equals the DVR index. -/
theorem dvrPole_restrictionIndex :
    ((w).comap (algebraMap F E)).IsEquiv (v) ∧ restrictionIndex F (w) = ramificationIdx A B := by
  have pos := Ideal.ramificationIdx_pos_of_isDedekindDomain' (Q).asIdeal (P).ne_bot
  have above : ((w).comap (algebraMap F E)).IsEquiv (v) := by
    apply Valuation.isEquiv_iff_val_le_one.mpr
    intro x
    rw [Valuation.comap_apply,←HeightOneSpectrum.valuation_liesOver E P Q,
      pow_le_one_iff_of_nonneg zero_le pos.ne']
  refine ⟨above,?_⟩
  have nv := (P).valuation_surjective F
  obtain ⟨t,ht⟩ := (v).ord_surjective nv 1
  have non : t ≠ 0 := fun h ↦ by simp [h] at ht
  have z := above.ord_eq_ordIndex_mul nv t
  rw [Valuation.ord_comap,ht,mul_one] at z
  have va := (v).valuation_eq_exp_neg_ord ((v).ne_zero_iff.mpr non)
  have wa := (w).valuation_eq_exp_neg_ord ((w).ne_zero_iff.mpr ((map_ne_zero (algebraMap F E)).mpr non))
  have eq := HeightOneSpectrum.valuation_liesOver E (P) (Q) t
  rw [va,wa,ht,z,←WithZero.exp_nsmul,WithZero.exp_inj,nsmul_eq_mul,mul_neg,mul_one,neg_inj] at eq
  have h : restrictionIndex F (w) = (Q).asIdeal.ramificationIdx A := by exact_mod_cast eq.symm
  refine h.trans ?_
  exact (Ideal.ramificationIdx'_eq_ramificationIdx (P).asIdeal (Q).asIdeal (P).ne_bot).symm
end DimensionGrowth.Fourier
