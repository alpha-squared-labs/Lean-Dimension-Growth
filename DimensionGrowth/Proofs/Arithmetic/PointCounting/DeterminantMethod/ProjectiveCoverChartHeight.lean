/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverIntegralModel
public import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.ProjectedIntegralEquation
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ArchimedeanCentre
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes
import Mathlib.Data.Finsupp.Fin

/-! Dehomogenization of an integral homogeneous equation preserves its
coefficient tuple up to relabelling. A single bounded integral centre then
detects its projective coefficient height with its entire content norm. -/

@[expose] public noncomputable section
open MvPolynomial NumberField Module
open scoped Classical BigOperators
namespace DimensionGrowth

def integralFirstChart {R : Type} [CommRing R] {n : ℕ} : Poly R (n+1) →ₐ[R] Poly R n :=
  aeval (Fin.cons (1 : Poly R n) X)

theorem integralFirstChart_monomial {R : Type} [CommRing R] {n : ℕ} (d : Fin (n+1) →₀ ℕ) (b : R) :
    integralFirstChart (monomial d b) = monomial d.tail b := by
  rw [integralFirstChart,aeval_monomial,monomial_eq]
  simp only [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
    one_pow,one_mul,Finsupp.tail_apply,algebraMap_eq]

private theorem integralChart_expansion {R : Type} [CommRing R] {n : ℕ} (Q : Poly R (n+1)) :
    integralFirstChart Q = ∑ d ∈ Q.support, monomial d.tail (Q.coeff d) := by
  calc
    _ = integralFirstChart (∑ d ∈ Q.support, monomial d (Q.coeff d)) := congrArg _ (support_sum_monomial_coeff Q).symm
    _ = _ := by simp only [map_sum,integralFirstChart_monomial]

theorem integralFirstChart_coeff {R : Type} [CommRing R] {n δ : ℕ} (Q : Poly R (n+1))
    (hom : Q.IsHomogeneous δ) (d : Fin (n+1) →₀ ℕ) (hd : d ∈ Q.support) :
    (integralFirstChart Q).coeff d.tail = Q.coeff d := by
  have degree (a : Fin (n+1) →₀ ℕ) : a.degree = a 0 + a.tail.degree := by
    simp only [Finsupp.degree_eq_sum,Fin.sum_univ_succ,Finsupp.tail_apply]
  rw [integralChart_expansion,coeff_sum,Finset.sum_eq_single d]
  · simp [coeff_monomial]
  · intro a ha ne
    have distinct : a.tail ≠ d.tail := by
      intro eq
      have da : a.degree = δ := by rw [Finsupp.degree_eq_weight_one]; exact hom (mem_support_iff.mp ha)
      have dd : d.degree = δ := by rw [Finsupp.degree_eq_weight_one]; exact hom (mem_support_iff.mp hd)
      rw [degree a,eq] at da
      rw [degree d] at dd
      exact ne (by rw [← Finsupp.cons_tail (t := a),eq,show a 0 = d 0 by omega,Finsupp.cons_tail])
    simp [coeff_monomial,distinct]
  · simp [hd]

theorem integralFirstChart_content {R : Type} [CommRing R] {n δ : ℕ} (Q : Poly R (n+1))
    (hom : Q.IsHomogeneous δ) : affineCoefficientIdeal (integralFirstChart Q) = affineCoefficientIdeal Q := by
  apply le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨a,rfl⟩
    rw [integralChart_expansion,coeff_sum]
    apply Ideal.sum_mem
    intro d _
    rw [coeff_monomial]
    split
    · exact Ideal.subset_span (Set.mem_range_self d)
    · exact Ideal.zero_mem _
  · rintro _ ⟨d,rfl⟩
    by_cases hd : d ∈ Q.support
    · rw [← integralFirstChart_coeff Q hom d hd]
      exact Ideal.subset_span (Set.mem_range_self _)
    · rw [notMem_support_iff.mp hd]
      exact Ideal.zero_mem _

/-- One centre works simultaneously at every archimedean place. Its
unweighted size and the loss in the height comparison precede Q. The
norm of the content ideal is included even in a nonprincipal ideal class. -/
theorem projectiveCover_chartCentre (K : Type) [Field K] [NumberField K] (n δ : ℕ) :
    ∃ H C : ℝ, 1 ≤ H ∧ 1 ≤ C ∧ ∀ (Q : Poly (𝓞 K) (n+1)), Q.IsHomogeneous δ → Q ≠ 0 →
      let F := MvPolynomial.map (algebraMap (𝓞 K) K) Q
      let g := integralFirstChart Q
      ∃ y : Vec (𝓞 K) n, (∀ i, integralWidth (y i : K) H) ∧ eval y g ≠ 0 ∧
        coeffHeight F * (affineCoefficientIdeal g).absNorm ≤ C*(Ideal.span {eval y g}).absNorm := by
  obtain ⟨H,C,hH,hC,centre⟩ := weightedCoefficients_archimedeanCentre K n δ
  let k := finrank ℚ K
  refine ⟨H^k,C^k,one_le_pow₀ hH,one_le_pow₀ hC,?_⟩
  intro Q hom nz F g
  let φ := algebraMap (𝓞 K) K
  have chart : MvPolynomial.map φ g = firstChart 1 F := integralFirstChart_map φ Q
  have dg : g.totalDegree ≤ δ := by
    have deg := (homogenized_firstChart (hom.map φ)).1
    rw [← chart] at deg
    have suppG : (MvPolynomial.map φ g).support = g.support := support_map_of_injective g RingOfIntegers.coe_injective
    simpa only [totalDegree,suppG] using deg
  obtain ⟨y,wy,detect⟩ := centre g 1 dg le_rfl
  have supp : F.support = Q.support := support_map_of_injective Q RingOfIntegers.coe_injective
  have localBound (a : F.support) (v : InfinitePlace K) : v (Q.coeff a.val : K) ≤ C*v (eval y g : K) := by
    have h : a.val ∈ Q.support := supp ▸ a.property
    have eq : g.coeff a.val.tail = Q.coeff a.val := integralFirstChart_coeff Q hom a.val h
    have mem : a.val.tail ∈ g.support := mem_support_iff.mpr (eq ▸ mem_support_iff.mp h)
    simpa only [eq,one_pow,mul_one] using detect a.val.tail mem v
  obtain ⟨d,hd⟩ := support_nonempty.mpr nz
  let a : F.support := ⟨d,supp.symm ▸ hd⟩
  have : Nonempty F.support := ⟨a⟩
  have ny : eval y g ≠ 0 := by
    intro z
    let v : InfinitePlace K := Classical.arbitrary _
    have positive : 0 < v (Q.coeff a.val:K) := v.pos_iff.mpr ((map_ne_zero_iff φ
      RingOfIntegers.coe_injective).mpr (mem_support_iff.mp hd))
    exact (positive.trans_le (localBound a v)).ne' (by simp [z])
  refine ⟨y,fun i ↦ ⟨(y i).property,fun v ↦ pow_le_pow_left₀ (apply_nonneg ..)
    (by simpa only [mul_one] using wy i v) k⟩,ny,?_⟩
  rw [show affineCoefficientIdeal g = _ from integralFirstChart_content Q hom,
    projectiveCoefficient_contentProduct Q nz,absNorm_span_eq_abs_fieldNorm,← InfinitePlace.prod_eq_abs_norm]
  calc
    _ ≤ ∏ v : InfinitePlace K, (C*v (eval y g:K))^v.mult := Finset.prod_le_prod₀
      (fun v _ ↦ pow_nonneg ((apply_nonneg v (Q.coeff a.val:K)).trans
        (Finite.le_ciSup (fun i : F.support ↦ v (Q.coeff i.val:K)) a)) _)
      (fun v _ ↦ pow_le_pow_left₀ ((apply_nonneg v (Q.coeff a.val:K)).trans
        (Finite.le_ciSup (fun i : F.support ↦ v (Q.coeff i.val:K)) a)) (ciSup_le (fun i ↦ localBound i v)) _)
    _ = _ := by simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq,k]

end DimensionGrowth
