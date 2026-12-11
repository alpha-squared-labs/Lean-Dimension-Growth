/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanPolynomialInfinity
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-! The map on residue fields of the rational place at infinity and the
tameness criterion for the polynomial Kloosterman pullback. -/

@[expose] public noncomputable section

open Polynomial
open scoped WithZero Classical

namespace DimensionGrowth.KloostermanPolynomialCover

variable {k : Type} [Field k]

abbrev infinityRing (k : Type) [Field k] := (infinity k).valuationSubring
abbrev infinityResidue (k : Type) [Field k] := IsLocalRing.ResidueField (infinityRing k)

/-- Euclidean division of the numerator by the monic denominator of a
function regular at infinity has constant quotient. The remaining proper
fraction has positive order there. -/
theorem infinity_exists_constant {f : RatFunc k} (regular : infinity k f ≤ 1) :
    ∃ c : k, infinity k (f - algebraMap k (RatFunc k) c) < 1 := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact ⟨0, by simp⟩
  rw [infinity_apply hf, ← WithZero.exp_zero, WithZero.exp_le_exp] at regular
  have deg : f.num.natDegree ≤ f.denom.natDegree := by
    unfold RatFunc.intDegree at regular
    omega
  let q := f.num /ₘ f.denom
  let r := f.num %ₘ f.denom
  have constant : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero (by
    rw [show q.natDegree = _ from natDegree_divByMonic _ f.monic_denom]
    exact Nat.sub_eq_zero_of_le deg)
  refine ⟨q.coeff 0, ?_⟩
  have nq : value f.denom ≠ 0 := RatFunc.algebraMap_ne_zero f.denom_ne_zero
  have division : value r + value f.denom * value q = value f.num := by
    simpa only [value, map_add, map_mul] using
      congrArg (algebraMap k[X] (RatFunc k)) (modByMonic_add_div f.num f.denom)
  have constant_value : value q = algebraMap k (RatFunc k) (q.coeff 0) := by
    calc
      value q = value (C (q.coeff 0)) := congrArg value constant
      _ = _ := RatFunc.algebraMap_C _
  have difference : f - algebraMap k (RatFunc k) (q.coeff 0) = value r / value f.denom := by
    rw [← constant_value]
    conv_lhs => lhs; rw [← RatFunc.num_div_denom f]
    change value f.num / value f.denom - value q = _
    rw [← division]
    field_simp
    ring
  rw [difference]
  rcases eq_or_ne r 0 with hr | hr
  · simp [hr, value]
  · have nr : value r ≠ 0 := RatFunc.algebraMap_ne_zero hr
    have smaller := natDegree_lt_natDegree hr (degree_modByMonic_lt _ f.monic_denom)
    rw [infinity_apply (div_ne_zero nr nq), ← WithZero.exp_zero, WithZero.exp_lt_exp,
      RatFunc.intDegree_div nr nq, value, value, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    omega

/-- Constants identify k with the full residue field at infinity, over
arbitrary constant fields. -/
theorem infinityResidue_constants :
    Function.Bijective (algebraMap k (infinityResidue k)) := by
  refine ⟨RingHom.injective _, ?_⟩
  intro y
  obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨c, hc⟩ := infinity_exists_constant (show infinity k f.val ≤ 1 from f.property)
  refine ⟨c, Eq.symm ?_⟩
  change IsLocalRing.residue (infinityRing k) f =
    IsLocalRing.residue (infinityRing k) (algebraMap k (infinityRing k) c)
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  exact hc

/-- Substitution on the local ring of infinity, before passing to its
residue field. -/
def infinityLocalMap (P : Polynomial k) (hp : P.derivative ≠ 0) :
    infinityRing k →+* infinityRing k :=
  (substitution P hp).toRingHom.restrict _ _ fun f hf ↦
    (Valuation.isEquiv_iff_val_le_one.mp (infinityRestriction_isEquiv P hp) (x := f)).mpr hf

instance (P : Polynomial k) (hp : P.derivative ≠ 0) : IsLocalHom (infinityLocalMap P hp) where
  map_nonunit := by
    intro f unit
    rw [← IsLocalRing.notMem_maximalIdeal, Valuation.mem_maximalIdeal_iff] at unit ⊢
    exact fun small ↦ unit ((Valuation.isEquiv_iff_val_lt_one.mp
      (infinityRestriction_isEquiv P hp) (x := f)).mpr small)

abbrev infinityResidueMap (P : Polynomial k) (hp : P.derivative ≠ 0) :
    infinityResidue k →+* infinityResidue k := IsLocalRing.ResidueField.map (infinityLocalMap P hp)

/-- The actual map induced by t=P(x) on the residue fields at the
unique point above infinity is the identity. -/
theorem infinityResidueMap_eq_id (P : Polynomial k) (hp : P.derivative ≠ 0) :
    infinityResidueMap P hp = RingHom.id (infinityResidue k) := by
  apply RingHom.ext
  intro x
  obtain ⟨c, rfl⟩ := infinityResidue_constants.2 x
  change IsLocalRing.residue (infinityRing k) (infinityLocalMap P hp (algebraMap k (infinityRing k) c)) =
    IsLocalRing.residue (infinityRing k) (algebraMap k (infinityRing k) c)
  exact congrArg _ (Subtype.ext ((substitution P hp).commutes c))

/-- Tameness at infinity, expressed on the actual residue extension and the
index of the restricted valuation. The criterion applies to imperfect k as well. -/
theorem tame_infinity (P : Polynomial k) (hp : P.derivative ≠ 0) (nd : ¬ ringChar k ∣ P.natDegree) :
    (letI := (infinityResidueMap P hp).toAlgebra
     Algebra.IsSeparable (infinityResidue k) (infinityResidue k)) ∧
      (((infinityRestriction P hp).ordIndex : ℕ) : infinityResidue k) ≠ 0 := by
  constructor
  · rw [infinityResidueMap_eq_id]
    exact Algebra.isSeparable_self _
  · rw [infinity_ramificationIndex, ← map_natCast (algebraMap k (infinityResidue k))]
    exact fun h ↦ nd ((ringChar.spec k P.natDegree).mp
      ((algebraMap k (infinityResidue k)).injective (h.trans (map_zero _).symm)))

/-- For a nonconstant twist of degree at most three, the Artin–Schreier
factor is pulled back by a separable polynomial map, tame at infinity
with ramification index equal to the degree of the twist. -/
theorem nonconstant_twist_tame [NeZero (2 : k)] [NeZero (3 : k)] (R : Polynomial k)
    (positive : 0 < R.natDegree) (small : R.natDegree ≤ 3) :
    ∃ hr : R.derivative ≠ 0, (infinityRestriction R hr).ordIndex = R.natDegree ∧
      (letI := (infinityResidueMap R hr).toAlgebra
       Algebra.IsSeparable (infinityResidue k) (infinityResidue k)) ∧
      (((infinityRestriction R hr).ordIndex : ℕ) : infinityResidue k) ≠ 0 := by
  have cast : (R.natDegree : k) ≠ 0 := by
    rcases (show R.natDegree = 1 ∨ R.natDegree = 2 ∨ R.natDegree = 3 by omega) with h | h | h
    · simp [h]
    · simpa only [h, Nat.cast_ofNat] using (NeZero.ne (2 : k))
    · simpa only [h, Nat.cast_ofNat] using (NeZero.ne (3 : k))
  have hr := derivative_ne_zero_of_degree_cast R cast
  exact ⟨hr, infinity_ramificationIndex R hr, tame_infinity R hr ((ringChar.spec _ _).not.mp cast)⟩

/-- In the actual square-centre family over the algebraic closure, the two
possible ramification indices are 4 and 6. They are invertible there in
residue characteristics different from 2 and 3, and the twisting function
has pole order at most 3. -/
theorem squareCentre_geometric_infinity [NeZero (2 : k)] [NeZero (3 : k)]
    (a μ δ κ m d e : k) (nd : δ ≠ 0) (nk : κ ≠ 0) :
    let P := (squareCentreKloostermanParameter a μ δ κ m d e).map (algebraMap k (Alg k))
    let R := (squareCentreKloostermanTwist a μ δ κ m d e).map (algebraMap k (Alg k))
    ∃ hp : P.derivative ≠ 0,
      (infinityRestriction P hp).ordIndex = (if μ = 0 then 4 else 6) ∧
      (letI := (infinityResidueMap P hp).toAlgebra
       Algebra.IsSeparable (infinityResidue (Alg k)) (infinityResidue (Alg k))) ∧
      (((infinityRestriction P hp).ordIndex : ℕ) : infinityResidue (Alg k)) ≠ 0 ∧
      -3 ≤ (infinity (Alg k)).ord (value R) := by
  intro P R
  obtain ⟨hp, _⟩ := squareCentre_index a μ δ κ m d e nd nk
  have bounds := fiveTernary_klPullback_degrees a μ δ κ m d e nd nk
  have degP : P.natDegree = (if μ = 0 then 4 else 6) :=
    (Polynomial.natDegree_map (p := _) (algebraMap k (Alg k))).trans bounds.1
  have castK : (P.natDegree : k) ≠ 0 := by
    rw [degP]
    split
    · change (4 : k) ≠ 0
      rw [show (4 : k) = 2 * 2 by ring]
      exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
    · change (6 : k) ≠ 0
      rw [show (6 : k) = 2 * 3 by ring]
      exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
  have primeTo : ¬ ringChar (Alg k) ∣ P.natDegree := by
    intro h
    apply castK
    apply (algebraMap k (Alg k)).injective
    rw [map_natCast, map_zero]
    exact (ringChar.spec _ _).mpr h
  have tame := tame_infinity P hp primeTo
  refine ⟨hp, (infinity_ramificationIndex P hp).trans degP, tame.1, tame.2, ?_⟩
  rw [infinity_polynomial_ord, show R.natDegree = _ from Polynomial.natDegree_map _]
  have h := bounds.2.2
  omega

end DimensionGrowth.KloostermanPolynomialCover
