/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.CentreCoefficientHeight
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

/-! Uniform lower and upper bounds on the weighted height used when
passing from exact Hilbert ranks to the covering-degree estimate. -/

public noncomputable section
open MvPolynomial Module NumberField
open scoped BigOperators Classical
namespace DimensionGrowth

theorem weightedHeight_of_boundedCoefficients {K : Type} [Field K] [NumberField K] {n : ℕ}
    (g : Poly (Integers K) n) (ng : g ≠ 0) {T Z : ℝ} (hT : 1 ≤ T) (hZ : 1 ≤ Z)
    (size : largeCoefficients (MvPolynomial.map (algebraMap (Integers K) K) g) Z) :
    1 ≤ weightedCoefficientHeight g T ∧ weightedCoefficientHeight g T ≤ Z := by
  let k := finrank ℚ K
  let R := T^((k:ℝ)⁻¹)
  let L := Z^((k:ℝ)⁻¹)
  let e := g.totalDegree
  let φ := algebraMap (Integers K) K
  let a := MonomialOrder.degLex.degree g
  have top : a.degree = e := degree_degLexDegree
  have ha : a ∈ g.support := MonomialOrder.degLex.degree_mem_support ng
  have nz := mem_support_iff.mp ha
  let : Nonempty g.support := ⟨⟨a,ha⟩⟩
  let A := affineWeightedLocal g e R
  let J := affineCoefficientIdeal g
  let Y := Ideal.span {g.coeff a}
  have yPos : 0 < Y.absNorm := Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp nz))
  have incl : Y ≤ J := (Ideal.span_singleton_le_iff_mem J).mpr (Ideal.subset_span (Set.mem_range_self _))
  have jj : 1 ≤ J.absNorm := Nat.one_le_iff_ne_zero.mpr fun zero ↦
    (Nat.eq_zero_of_zero_dvd (zero ▸ Ideal.absNorm_dvd_absNorm_of_le incl)) |> yPos.ne'
  have jpos : 0 < (J.absNorm:ℝ) := zero_lt_one.trans_le (Nat.one_le_cast.mpr jj)
  have localLo (v : InfinitePlace K) : v (g.coeff a:K) ≤ A v := by
    have h := Finite.le_ciSup (fun d : g.support ↦ v (g.coeff d.val:K)*R^((d.val.degree:ℤ)-(e:ℤ))) ⟨a,ha⟩
    change v (g.coeff a:K) ≤ ⨆ d : g.support, v (g.coeff d.val:K)*R^((d.val.degree:ℤ)-(e:ℤ))
    simpa only [top,sub_self,zpow_zero,mul_one] using h
  have rl : 1 ≤ R := Real.one_le_rpow hT (by positivity)
  have ll : 1 ≤ L := Real.one_le_rpow hZ (by positivity)
  have pL : L^k = Z := Real.rpow_inv_natCast_pow (zero_le_one.trans hZ) finrank_pos.ne'
  have localHi (v : InfinitePlace K) : A v ≤ L := by
    apply ciSup_le
    intro d
    have inF : d.val ∈ (MvPolynomial.map φ g).support := by
      rw [support_map_of_injective _ RingOfIntegers.coe_injective]
      exact d.property
    have val := (size d.val inF).2 v
    rw [coeff_map] at val
    have up := le_of_pow_le_pow_left₀ finrank_pos.ne' (zero_le_one.trans ll) (val.trans_eq pL.symm)
    have sub : (d.val.degree:ℤ) - e ≤ 0 := sub_nonpos.mpr (by exact_mod_cast le_totalDegree d.property)
    exact (mul_le_of_le_one_right (apply_nonneg ..) (zpow_le_one_of_nonpos₀ rl sub)).trans up
  have apos (v : InfinitePlace K) : 0 ≤ A v := (apply_nonneg ..).trans (localLo v)
  rw [affineWeightedHeight_factors g (rfl : g.totalDegree = e) T]
  change 1 ≤ (∏ v, (A v)^v.mult) / J.absNorm ∧ (∏ v, (A v)^v.mult) / J.absNorm ≤ Z
  constructor
  · apply (one_le_div jpos).mpr
    calc
      (J.absNorm:ℝ) ≤ Y.absNorm := Nat.cast_le.mpr (Nat.le_of_dvd yPos (Ideal.absNorm_dvd_absNorm_of_le incl))
      _ = ∏ v : InfinitePlace K, v (g.coeff a:K)^v.mult := by
        rw [show Y = _ from rfl,absNorm_span_eq_abs_fieldNorm,← InfinitePlace.prod_eq_abs_norm]
      _ ≤ _ := Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (apply_nonneg ..) _)
        (fun v _ ↦ pow_le_pow_left₀ (apply_nonneg ..) (localLo v) _)
  · apply (div_le_iff₀ jpos).mpr
    calc
      _ ≤ ∏ v : InfinitePlace K, L^v.mult := Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (apos v) _)
        (fun v _ ↦ pow_le_pow_left₀ (apos v) (localHi v) _)
      _ = Z := by rw [Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq,pL]
      _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans hZ) (Nat.one_le_cast.mpr jj)

end DimensionGrowth
