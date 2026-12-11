/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.CentreCoefficientHeight
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Scaling the integral equation leaves its weighted height unchanged.
Proportional equations have the same reduced affine degree at every
prime where both reductions are nonzero. -/

public noncomputable section
open NumberField MvPolynomial
open scoped BigOperators Classical
namespace DimensionGrowth

theorem weightedHeight_C_mul {K : Type} [Field K] [NumberField K] {n : ℕ}
    (u : Integers K) (nu : u ≠ 0) (g : Poly (Integers K) n) (ng : g ≠ 0) (T : ℝ) :
    weightedCoefficientHeight (C u*g) T = weightedCoefficientHeight g T := by
  let e := g.totalDegree
  have dg : (C u*g).totalDegree = e := by
    rw [totalDegree_mul_of_isDomain (C_ne_zero.mpr nu) ng,totalDegree_C,zero_add]
  have support : (C u*g).support = g.support := by
    apply Finset.ext
    intro d
    rw [mem_support_iff,mem_support_iff,coeff_C_mul,mul_ne_zero_iff]
    exact and_iff_right nu
  have loc (R : ℝ) (v : InfinitePlace K) : affineWeightedLocal (C u*g) e R v =
      v (u:K)*affineWeightedLocal g e R v := by
    unfold affineWeightedLocal
    rw [support]
    simp only [coeff_C_mul,RingOfIntegers.coe_eq_algebraMap,map_mul,mul_assoc,
      Real.mul_iSup_of_nonneg (apply_nonneg v _)]
  have norm := absNorm_span_eq_abs_fieldNorm u
  rw [← InfinitePlace.prod_eq_abs_norm] at norm
  have unit : ((Ideal.span {u}).absNorm:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp nu))
  rw [affineWeightedHeight_factors _ dg,affineWeightedHeight_factors g (rfl : g.totalDegree=e),
    affineCoefficientIdeal_C_mul,map_mul,Nat.cast_mul]
  simp only [loc,mul_pow,Finset.prod_mul_distrib,← norm]
  exact mul_div_mul_left _ _ unit

private theorem proportional_coefficients {K : Type} [Field K] [NumberField K] {n : ℕ}
    {g G : Poly (Integers K) n} {a : K}
    (model : MvPolynomial.map (algebraMap (Integers K) K) G = C a*MvPolynomial.map (algebraMap (Integers K) K) g)
    (i j : Fin n →₀ ℕ) : g.coeff i*G.coeff j = G.coeff i*g.coeff j := by
  let φ := algebraMap (Integers K) K
  have each (d) : φ (G.coeff d) = a*φ (g.coeff d) := by
    simpa only [coeff_map,coeff_C_mul] using congrArg (fun f : Poly K n ↦ f.coeff d) model
  apply RingOfIntegers.coe_injective
  change φ (_*_) = φ (_*_)
  rw [map_mul,map_mul,each,each]; ring

theorem weightedHeight_proportional {K : Type} [Field K] [NumberField K] {n : ℕ}
    {g G : Poly (Integers K) n} (ng : g ≠ 0) {a : K} (na : a ≠ 0)
    (model : MvPolynomial.map (algebraMap (Integers K) K) G = C a*MvPolynomial.map (algebraMap (Integers K) K) g)
    (T : ℝ) : weightedCoefficientHeight G T = weightedCoefficientHeight g T := by
  let φ := algebraMap (Integers K) K
  obtain ⟨i,ni⟩ := exists_coeff_ne_zero ng
  have eq : φ (G.coeff i) = a*φ (g.coeff i) := by
    simpa only [coeff_map,coeff_C_mul] using congrArg (fun f : Poly K n ↦ f.coeff i) model
  have nI : G.coeff i ≠ 0 := fun z ↦ (mul_ne_zero na ((map_ne_zero_iff φ RingOfIntegers.coe_injective).mpr ni))
    (eq.symm.trans (by rw [z,map_zero]))
  have nG : G ≠ 0 := fun z ↦ nI (by simp [z])
  have cleared : C (g.coeff i)*G = C (G.coeff i)*g := by
    apply MvPolynomial.ext
    intro j
    simpa only [coeff_C_mul] using proportional_coefficients model i j
  rw [← weightedHeight_C_mul _ ni G nG,cleared,weightedHeight_C_mul _ nI g ng]

theorem proportional_reduction_degree {K k : Type} [Field K] [NumberField K] [Field k] {n : ℕ}
    {g G : Poly (Integers K) n} {a : K}
    (model : MvPolynomial.map (algebraMap (Integers K) K) G = C a*MvPolynomial.map (algebraMap (Integers K) K) g)
    (red : Integers K →+* k) (ng : MvPolynomial.map red g ≠ 0) (nG : MvPolynomial.map red G ≠ 0) :
    (MvPolynomial.map red G).totalDegree = (MvPolynomial.map red g).totalDegree := by
  obtain ⟨i,ni⟩ := exists_coeff_ne_zero ng
  obtain ⟨j,nj⟩ := exists_coeff_ne_zero nG
  rw [coeff_map] at ni nj
  have cross (u v) := congrArg red (proportional_coefficients model u v)
  simp only [map_mul] at cross
  have loc : red (G.coeff i) ≠ 0 := fun z ↦ (mul_ne_zero ni nj) ((cross i j).trans (by rw [z,zero_mul]))
  have support : (MvPolynomial.map red G).support = (MvPolynomial.map red g).support := by
    ext u
    simp only [mem_support_iff,coeff_map]
    have eq := cross i u
    constructor
    · intro non z; rw [z,mul_zero] at eq; exact mul_ne_zero ni non eq
    · intro non z; rw [z,mul_zero] at eq; exact mul_ne_zero loc non eq.symm
  simp only [totalDegree,support]

end DimensionGrowth
