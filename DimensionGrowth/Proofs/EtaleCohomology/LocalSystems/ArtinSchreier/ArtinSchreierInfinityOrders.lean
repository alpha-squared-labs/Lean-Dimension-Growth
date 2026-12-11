/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanInfinityResidue
public import TauCeti.FieldTheory.ArtinSchreier.Basic
public import TauCeti.RingTheory.Valuation.Discrete.PowerSubSelf
public import TauCeti.RingTheory.Valuation.PowSubPow
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The order calculation for an Artin–Schreier pole and integral expansions
in powers of a uniformizer in a totally ramified extension. -/

@[expose] public noncomputable section
open scoped WithZero Classical IntermediateField
open Polynomial Finset Module TauCeti

namespace DimensionGrowth.ArtinSchreierInfinity

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private theorem coord_eq_of_order {n : ℕ} {i j : Fin n} {a b : ℤ}
    (h : (n : ℤ) * a + i.val = (n : ℤ) * b + j.val) : i = j := by
  apply Fin.ext
  have eq := congrArg (· % (n : ℤ)) h
  simpa only [Int.mul_add_emod_self_left, ← Int.natCast_emod,
    Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt, Int.natCast_inj] using eq

/-- In a finite sum of terms of pairwise distinct orders modulo n, every
summand is bounded in valuation by the sum. -/
theorem term_le_sum (w : Valuation E ℤᵐ⁰) {n : ℕ} (A : Fin n → E)
    (classes : ∀ i, A i ≠ 0 → ∃ a : ℤ, w.ord (A i) = (n : ℤ) * a + i.val) (i : Fin n) :
    w (A i) ≤ w (∑ j, A j) := by
  rcases eq_or_ne (A i) 0 with h | hi
  · simp [h]
  obtain ⟨j, hj, maxj⟩ := univ.exists_max_image (fun j ↦ w (A j)) ⟨i, mem_univ _⟩
  have pos := (pos_iff_ne_zero.mpr (w.ne_zero_iff.mpr hi)).trans_le (maxj i (mem_univ _))
  have nj := w.ne_zero_iff.mp pos.ne'
  have val := w.map_sum_eq_of_lt (f := A) hj (fun l hl ↦ by
    obtain ⟨_, hl⟩ := mem_sdiff.mp hl
    have ne : l ≠ j := fun h ↦ hl (mem_singleton.mpr h)
    rcases eq_or_ne (A l) 0 with h | h
    · simpa only [h, map_zero] using pos
    refine lt_of_le_of_ne (maxj l (mem_univ _)) (fun eq ↦ ne ?_)
    obtain ⟨a, ha⟩ := classes l h
    obtain ⟨b, hb⟩ := classes j nj
    apply coord_eq_of_order (a := a) (b := b)
    rw [← ha, ← hb, Valuation.ord_def, Valuation.ord_def, eq])
  rw [val]
  exact maxj i (mem_univ _)

abbrev restrictionIndex (F : Type*) [Field F] [Algebra F E] (w : Valuation E ℤᵐ⁰) :=
  (w.comap (algebraMap F E)).ordIndex

private theorem power_coord_order (w : Valuation E ℤᵐ⁰) {z : E} (hz : w.ord z = 1)
    (c : F) (i : ℕ) (nterm : algebraMap F E c * z ^ i ≠ 0) :
    ∃ a : ℤ, w.ord (algebraMap F E c * z ^ i) = (restrictionIndex F w : ℤ) * a + i := by
  obtain ⟨a, ha⟩ := (w.comap (algebraMap F E)).ordIndex_dvd_ord c
  refine ⟨a, ?_⟩
  rw [w.ord_mul (w.ne_zero_iff.mpr (left_ne_zero_of_mul nterm))
    (w.ne_zero_iff.mpr (right_ne_zero_of_mul nterm)), w.ord_pow, hz, mul_one,
    ← Valuation.ord_comap, ha]

/-- The powers of a uniformizer up to the restriction index are linearly
independent, since their nonzero scalar multiples have distinct orders. -/
theorem uniformizer_independent (w : Valuation E ℤᵐ⁰) {z : E} (hz : w.ord z = 1) :
    LinearIndependent F (fun i : Fin (restrictionIndex F w) ↦ z ^ (i : ℕ)) := by
  have z0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [Fintype.linearIndependent_iff]
  intro c sum i
  let A (j : Fin (restrictionIndex F w)) := algebraMap F E (c j) * z ^ (j : ℕ)
  have s : ∑ j, A j = 0 := by simpa only [A, Algebra.smul_def] using sum
  have le := term_le_sum w A (fun j ↦ power_coord_order w hz (c j) j) i
  rw [s, map_zero, nonpos_iff_eq_zero, w.zero_iff] at le
  simpa [A, z0] using le

theorem restrictionIndex_le_degree [FiniteDimensional F E] (w : Valuation E ℤᵐ⁰)
    (normalized : Function.Surjective w) : restrictionIndex F w ≤ finrank F E := by
  obtain ⟨z, hz⟩ := w.ord_surjective normalized 1
  simpa using (uniformizer_independent (F := F) w hz).fintype_card_le_finrank

/-- In a totally ramified extension, every local integer has an expansion
in the uniformizer with integral coefficients from the base. -/
theorem integral_expansion [FiniteDimensional F E] (v : Valuation F ℤᵐ⁰)
    (w : Valuation E ℤᵐ⁰) (nv : Function.Surjective v)
    (above : (w.comap (algebraMap F E)).IsEquiv v) (total : restrictionIndex F w = finrank F E)
    {z : E} (hz : w.ord z = 1) {x : E} (integral : w x ≤ 1) :
    ∃ c : Fin (restrictionIndex F w) → F,
      (∀ i, v (c i) ≤ 1) ∧ x = ∑ i, algebraMap F E (c i) * z ^ (i : ℕ) := by
  let n := restrictionIndex F w
  let b := basisOfLinearIndependentOfCardEqFinrank' (fun i : Fin n ↦ z ^ (i : ℕ))
    (uniformizer_independent w hz) (by simpa only [Fintype.card_fin] using total)
  let c := b.repr x
  have expand : x = ∑ i, algebraMap F E (c i) * z ^ (i : ℕ) := by
    simpa only [c, b, Algebra.smul_def, coe_basisOfLinearIndependentOfCardEqFinrank'] using
      (b.sum_repr x).symm
  refine ⟨c, fun i ↦ ?_, expand⟩
  rcases eq_or_ne (c i) 0 with hi | hi
  · simp [hi]
  let A (i : Fin n) := algebraMap F E (c i) * z ^ (i : ℕ)
  have bound := (term_le_sum w A (fun i ↦ power_coord_order w hz (c i) i) i).trans
    (show w (∑ j, A j) ≤ 1 by rw [← expand]; exact integral)
  have nz : z ≠ 0 := fun h ↦ by simp [h] at hz
  have cn : algebraMap F E (c i) ≠ 0 := (_root_.map_ne_zero _).mpr hi
  have tn : A i ≠ 0 := mul_ne_zero cn (pow_ne_zero _ nz)
  rw [w.valuation_eq_exp_neg_ord (w.ne_zero_iff.mpr tn), ← WithZero.exp_zero,
    WithZero.exp_le_exp, neg_nonpos] at bound
  rw [show A i = _ from rfl, w.ord_mul (w.ne_zero_iff.mpr cn)
    (w.ne_zero_iff.mpr (pow_ne_zero _ nz)), w.ord_pow, hz, mul_one, ← Valuation.ord_comap,
    above.ord_eq_ordIndex_mul nv] at bound
  rw [v.valuation_eq_exp_neg_ord (v.ne_zero_iff.mpr hi), ← WithZero.exp_zero,
    WithZero.exp_le_exp, neg_nonpos]
  have indexPos : 0 < (n : ℤ) := by exact_mod_cast above.ordIndex_pos nv
  have ilt : (i.val : ℤ) < n := by exact_mod_cast i.isLt
  by_contra! neg
  have small := mul_le_mul_of_nonneg_left (show v.ord (c i) ≤ -1 by omega) indexPos.le
  change 0 ≤ (n : ℤ) * v.ord (c i) + i.val at bound
  linarith

variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- At a pole of order m coprime to p the cover is totally ramified,
and the Artin–Schreier generator has order −m upstairs. -/
theorem pole_orders (v : Valuation F ℤᵐ⁰) (w : Valuation E ℤᵐ⁰)
    (nv : Function.Surjective v) (nw : Function.Surjective w)
    (above : (w.comap (algebraMap F E)).IsEquiv v) {y : E} {u : F}
    (root : y ^ p - y = algebraMap F E u) (gen : F⟮y⟯ = ⊤)
    {m : ℕ} (pos : 0 < m) (cop : p.Coprime m) (pole : v.ord u = -(m : ℤ)) :
    finrank F E = p ∧ restrictionIndex F w = p ∧ w.ord y = -(m : ℤ) := by
  have pp := (Fact.out : p.Prime)
  have nd : ¬ (p : ℤ) ∣ v.ord u := by
    rw [pole, dvd_neg, Int.natCast_dvd_natCast]
    exact pp.coprime_iff_not_dvd.mp cop
  have deg := ArtinSchreier.finrank_eq root gen (fun t ↦
    (v.ne_pow_sub_self_of_ord_neg_of_not_dvd pp.one_lt (by rw [pole]; omega) nd t).symm)
  let _ : FiniteDimensional F E := Module.finite_of_finrank_pos (deg.symm ▸ pp.pos)
  have epos := above.ordIndex_pos nv
  have ord_u := above.ord_eq_ordIndex_mul nv u
  rw [Valuation.ord_comap, ← root, pole] at ord_u
  have yneg := (w.ord_pow_sub_self_neg_iff pp.one_lt y).mp
    (show w.ord (y ^ p - y) < 0 by rw [ord_u]; exact mul_neg_of_pos_of_neg (by exact_mod_cast epos) (by omega))
  rw [w.ord_pow_sub_self_of_ord_neg pp.one_lt yneg] at ord_u
  have divisor : p ∣ restrictionIndex F w := by
    apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_of_dvd_mul_left_of_gcd_one (c := -(m : ℤ))
    · exact ⟨w.ord y, ord_u.symm⟩
    · simpa using cop
  have eq : restrictionIndex F w = p :=
    Nat.le_antisymm ((restrictionIndex_le_degree w nw).trans deg.le) (Nat.le_of_dvd epos divisor)
  change (p : ℤ) * w.ord y = (restrictionIndex F w : ℤ) * -(m : ℤ) at ord_u
  rw [eq] at ord_u
  exact ⟨deg, eq, mul_left_cancel₀ (by exact_mod_cast pp.ne_zero) ord_u⟩

end DimensionGrowth.ArtinSchreierInfinity
