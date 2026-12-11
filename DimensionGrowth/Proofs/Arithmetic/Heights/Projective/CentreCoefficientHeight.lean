/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ArchimedeanCentre
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.MultiplicationMinors

/-! An integral centre that detects the weighted coefficient height, with
the finite factor given by the coefficient ideal of the original equation. -/

public noncomputable section
open MvPolynomial Module NumberField
open scoped BigOperators Classical
namespace DimensionGrowth

@[expose] def affineWeightedLocal {K : Type} [Field K] [NumberField K] {n : ℕ}
    (g : Poly (Integers K) n) (e : ℕ) (R : ℝ) (v : InfinitePlace K) : ℝ :=
  ⨆ d : g.support, v (g.coeff d.val:K)*R^((d.val.degree:ℤ)-(e:ℤ))

theorem affineWeightedHeight_factors {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (g : Poly (Integers K) n) (dg : g.totalDegree = e) (T : ℝ) :
    weightedCoefficientHeight g T =
      (∏ v : InfinitePlace K, (affineWeightedLocal g e (T^((finrank ℚ K:ℝ)⁻¹)) v)^v.mult) /
        (affineCoefficientIdeal g).absNorm := by
  simp only [weightedCoefficientHeight,one_div]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  congr 1
  change sSup _ = sSup (Set.range _)
  congr 1
  ext z
  constructor
  · rintro ⟨d,hd,rfl⟩
    exact ⟨⟨d,hd⟩,by simp [dg,Finsupp.degree_eq_sum]⟩
  · rintro ⟨d,rfl⟩
    exact ⟨d.val,d.property,by simp [dg,Finsupp.degree_eq_sum]⟩

theorem weightedHeight_at_integralCentre (K : Type) [Field K] [NumberField K] (n e : ℕ) :
    ∃ H C : ℝ, 1 ≤ H ∧ 1 ≤ C ∧ ∀ (g : Poly (Integers K) n) (T : ℝ),
      g.totalDegree = e → g ≠ 0 → 1 ≤ T → ∃ y : Vec (Integers K) n,
        (∀ i (v : InfinitePlace K), v (y i:K) ≤ H*T^((finrank ℚ K:ℝ)⁻¹)) ∧
        0 < weightedCoefficientHeight g T ∧ eval y g ≠ 0 ∧
        weightedCoefficientHeight g T * T^e * (affineCoefficientIdeal g).absNorm ≤
          C * (Ideal.span {eval y g}).absNorm := by
  obtain ⟨H,C,hH,hC,centre⟩ := weightedCoefficients_archimedeanCentre K n e
  let k := finrank ℚ K
  refine ⟨H,C^k,hH,one_le_pow₀ hC,?_⟩
  intro g T dg ng hT
  let R := T^((k:ℝ)⁻¹)
  have hR : 1 ≤ R := Real.one_le_rpow hT (by positivity)
  have pR : 0 < R := zero_lt_one.trans_le hR
  have powR : R^k = T := Real.rpow_inv_natCast_pow (zero_le_one.trans hT) finrank_pos.ne'
  obtain ⟨y,box,detect⟩ := centre g R dg.le hR
  obtain ⟨d₀,hd₀⟩ := support_nonempty.mpr ng
  let a : g.support := ⟨d₀,hd₀⟩
  let : Nonempty g.support := ⟨a⟩
  let term (v : InfinitePlace K) (d : g.support) :=
    v (g.coeff d.val:K) * R^((d.val.degree:ℤ)-(e:ℤ))
  let A (v : InfinitePlace K) := ⨆ d, term v d
  let J := affineCoefficientIdeal g
  have weight : weightedCoefficientHeight g T = (∏ v, (A v)^v.mult) / J.absNorm :=
    affineWeightedHeight_factors g dg T
  have non : (g.coeff d₀:K) ≠ 0 := (map_ne_zero_iff (algebraMap (Integers K) K)
    RingOfIntegers.coe_injective).mpr (mem_support_iff.mp hd₀)
  have posA (v : InfinitePlace K) : 0 < A v :=
    (mul_pos (v.pos_iff.mpr non) (zpow_pos pR _)).trans_le (Finite.le_ciSup (term v) a)
  have bound (v : InfinitePlace K) : A v * R^e ≤ C*v (eval y g:K) := by
    rw [← le_div_iff₀ (pow_pos pR e)]
    apply ciSup_le
    intro d
    simpa only [term,zpow_sub₀ pR.ne',zpow_natCast,← mul_div_assoc] using
      div_le_div_of_nonneg_right (detect d.val d.property v) (pow_nonneg pR.le e)
  have positiveJ : 0 < (J.absNorm:ℝ) := by
    have nz : J ≠ ⊥ := by
      intro zero
      have mem : g.coeff d₀ ∈ J := Ideal.subset_span (Set.mem_range_self _)
      rw [zero,Submodule.mem_bot] at mem
      exact (mem_support_iff.mp hd₀) mem
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp nz)
  have positiveProduct := Finset.prod_pos (s := Finset.univ) (fun v _ ↦ pow_pos (posA v) v.mult)
  have ny : eval y g ≠ 0 := by
    intro z
    let v : InfinitePlace K := Classical.arbitrary _
    have h := (mul_pos (posA v) (pow_pos pR e)).trans_le (bound v)
    simp [z] at h
  refine ⟨y,box,weight ▸ div_pos positiveProduct positiveJ,ny,?_⟩
  have p : (R^e)^k = T^e := by rw [← pow_mul,Nat.mul_comm,pow_mul,powR]
  rw [weight,show (∏ v, (A v)^v.mult) / J.absNorm * T^e * (affineCoefficientIdeal g).absNorm =
    (∏ v, (A v)^v.mult) * T^e by change _ * _ * (J.absNorm:ℝ) = _; field_simp,
    absNorm_span_eq_abs_fieldNorm,← InfinitePlace.prod_eq_abs_norm]
  calc
    _ = ∏ v : InfinitePlace K, (A v * R^e)^v.mult := by
      simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq,p,k]
    _ ≤ ∏ v : InfinitePlace K, (C*v (eval y g:K))^v.mult :=
      Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (mul_nonneg (posA v).le (pow_nonneg pR.le _)) _)
        (fun v _ ↦ pow_le_pow_left₀ (mul_nonneg (posA v).le (pow_nonneg pR.le _)) (bound v) _)
    _ = _ := by simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq,k]

end DimensionGrowth
