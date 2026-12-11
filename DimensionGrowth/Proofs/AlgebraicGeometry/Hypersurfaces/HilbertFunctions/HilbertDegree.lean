/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertDimension
import TauCeti.RingTheory.MvPolynomial.Groebner.Map
import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

/-! Existence, comparison and base change for the embedded degree used in the height and
projection reductions. -/

public noncomputable section
open MvPolynomial Polynomial
open scoped Polynomial
namespace DimensionGrowth

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

theorem homogeneousIdeal_map_coefficients {k E : Type*} [Field k] [Field E] {n : ℕ}
    (φ : k →+* E) (I : Ideal (Poly k n)) (h : ∀ g ∈ I, ∀ t : ℕ, homogeneousComponent t g ∈ I) :
    (I.map (MvPolynomial.map φ)).IsHomogeneous (homogeneousSubmodule (Fin n) E) := by
  let H := {g : Poly k n | g ∈ I ∧ ∃ t : ℕ, g.IsHomogeneous t}
  have eq : I = Ideal.span H := by
    refine le_antisymm ?_ (Ideal.span_le.mpr fun _ hg ↦ hg.1)
    intro g hg
    rw [← sum_homogeneousComponent g]
    exact Ideal.sum_mem _ fun t _ ↦ Ideal.subset_span ⟨h g hg t,t,homogeneousComponent_mem t g⟩
  rw [eq, Ideal.map_span]
  apply Ideal.homogeneous_span
  rintro _ ⟨g,⟨_,t,ht⟩,rfl⟩
  exact ⟨t,ht.map φ⟩

/-- Standard monomials are unchanged under extension of the field of
coefficients, with their original grading. -/
theorem hilbertFunction_map_coefficients {k E : Type*} [Field k] [Field E] {n : ℕ} (φ : k →+* E)
    (I : Ideal (Poly k n)) (h : ∀ g ∈ I, ∀ t : ℕ, homogeneousComponent t g ∈ I) (t : ℕ) :
    hilbertFunction (I.map (MvPolynomial.map φ)) t = hilbertFunction I t := by
  let m := MonomialOrder.degLex (σ := Fin n)
  have extHom := homogeneousIdeal_map_coefficients φ I h
  have mapGraded := gradedIdeal_of_components (I := I.map (MvPolynomial.map φ)) (fun _ hg j ↦
    homogeneousComponent_mem_of_mem extHom hg j)
  unfold hilbertFunction
  rw [← weightedHomogeneousSubmodule_one, ← weightedHomogeneousSubmodule_one,
    m.finrank_map_weightedHomogeneousSubmodule mapGraded, m.finrank_map_weightedHomogeneousSubmodule
      (gradedIdeal_of_components h), MonomialOrder.standardMonomials_map]

theorem dimDegree_map_coefficients {k E : Type*} [Field k] [Field E] {n d δ : ℕ} (φ : k →+* E)
    (I : Ideal (Poly k n)) (h : ∀ g ∈ I, ∀ t : ℕ, homogeneousComponent t g ∈ I) :
    DimDegree (I.map (MvPolynomial.map φ)) d δ ↔ DimDegree I d δ := by
  simp only [DimDegree, hilbertFunction_map_coefficients φ I h]

theorem hilbertFunction_antitone {k : Type*} [Field k] {n : ℕ} {I J : Ideal (Poly k n)}
    (h : I ≤ J) (t : ℕ) : hilbertFunction J t ≤ hilbertFunction I t := by
  let U := homogeneousSubmodule (Fin n) k t
  let a := Ideal.Quotient.mkₐ k I
  let b := Ideal.Quotient.mkₐ k J
  let f := (Ideal.Quotient.factorₐ k h).toLinearMap
  have eq : (U.map a.toLinearMap).map f = U.map b.toLinearMap := by
    rw [← Submodule.map_comp]
    rfl
  rw [hilbertFunction, ← eq]
  exact Submodule.finrank_map_le f _

/-- In a homogeneous integral coordinate ring a surviving coordinate has
nonzero powers, so the Hilbert function is positive in every degree. -/
private theorem hilbertFunction_positive {k : Type*} [Field k] {n : ℕ} (I : Ideal (Poly k n))
    (hI : IsProjectiveIdeal I) (t : ℕ) : 0 < hilbertFunction I t := by
  obtain ⟨_,prime,i,hi⟩ := hI
  let q := Ideal.Quotient.mkₐ k I
  let V := (homogeneousSubmodule (Fin n) k t).map q.toLinearMap
  let v : V := ⟨q ((X i)^t),_,isHomogeneous_X_pow i t,rfl⟩
  have nz : v ≠ 0 := fun h ↦ hi (prime.mem_of_pow_mem t
    (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h)))
  let : Nontrivial V := ⟨v,0,nz⟩
  exact Module.finrank_pos

/-- Every integral homogeneous projective ideal has a nonzero Hilbert
polynomial with positive integral degree in the convention `DimDegree`. -/
theorem projectiveIdeal_has_dimDegree {k : Type*} [Field k] {n : ℕ}
    (I : Ideal (Poly k n)) (hI : IsProjectiveIdeal I) : ∃ d δ, 0 < δ ∧ DimDegree I d δ := by
  classical
  let m := MonomialOrder.degLex (σ := Fin n)
  obtain ⟨B,T,test⟩ := standardMonomial_patterns m I
  let rank (c : Fin n → Fin (B+1)) := Fintype.card (FreeExponent c)
  let P := ∑ c ∈ T, patternPolynomial c
  have evalP := hilbertPolynomial_of_patterns I (gradedIdeal_of_components hI.1) m T test
  have pn : P ≠ 0 := by
    intro hz
    have he := evalP (n*B+1) (Nat.lt_succ_self _)
    change P.eval _ = _ at he
    have pos := hilbertFunction_positive I hI (n*B+1)
    simp only [hz, Polynomial.eval_zero] at he
    exact pos.ne' (by exact_mod_cast he.symm)
  have hpos : ∃ c ∈ T, 0 < rank c := by
    by_contra! h
    apply pn
    exact Finset.sum_eq_zero fun c hc ↦ by
      simp [patternPolynomial, show Fintype.card (FreeExponent c) = 0 from Nat.eq_zero_of_le_zero (h c hc)]
  obtain ⟨c',hc',hr'⟩ := hpos
  obtain ⟨c,hc,hmax⟩ := Finset.exists_max_image T rank ⟨c',hc'⟩
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (hr'.trans_le (hmax _ hc')).ne'
  let top := T.filter (fun b ↦ rank b = d+1)
  have δpos := Finset.card_pos.mpr (show top.Nonempty from ⟨c,Finset.mem_filter.mpr ⟨hc,hd⟩⟩)
  have hpoly (b) (hb : b ∈ T) : (patternPolynomial b).natDegree ≤ d := by
    have le := (hmax b hb).trans_eq hd
    change Fintype.card (FreeExponent b) ≤ d+1 at le
    cases eq : Fintype.card (FreeExponent b) with
    | zero => simp [patternPolynomial,eq]
    | succ s => simp only [patternPolynomial,eq,natDegree_preHilbertPoly]; omega
  have hpCoeff : P.coeff d = (top.card : ℚ) * (d.factorial : ℚ)⁻¹ := by
    rw [show P = ∑ b ∈ T, patternPolynomial b from rfl, finsetSum_coeff]
    calc
      _ = ∑ b ∈ T, if rank b = d+1 then (d.factorial : ℚ)⁻¹ else 0 := by
        apply Finset.sum_congr rfl
        intro b hb
        have le := (hmax b hb).trans_eq hd
        by_cases he : rank b = d+1
        · simp [patternPolynomial, rank, show Fintype.card (FreeExponent b) = d+1 from he,
            coeff_preHilbertPoly_self]
        · rw [ite_eq_right he]
          cases eq : Fintype.card (FreeExponent b) with
          | zero => simp [patternPolynomial,eq]
          | succ s =>
            change Fintype.card (FreeExponent b) ≤ d+1 at le
            change Fintype.card (FreeExponent b) ≠ d+1 at he
            apply coeff_eq_zero_of_natDegree_lt
            simp only [patternPolynomial,eq,natDegree_preHilbertPoly]
            omega
      _ = _ := by simp [top, ← Finset.sum_filter]
  have pd := natDegree_eq_of_le_of_coeff_ne_zero (Polynomial.natDegree_sum_le_of_forall_le T _ hpoly)
    (show P.coeff d ≠ 0 by rw [hpCoeff]; positivity)
  refine ⟨d,top.card,δpos,P,pn,pd,?_,n*B+1,fun t ht ↦ evalP t (by omega)⟩
  rw [Polynomial.leadingCoeff, pd, hpCoeff]
  field_simp

/-- Among homogeneous quotients of the same projective dimension,
surjection can only lower the embedded degree. -/
theorem degree_le_of_ideal_le {k : Type*} [Field k] {n d u v : ℕ} {I J : Ideal (Poly k n)}
    (h : I ≤ J) (hI : DimDegree I d u) (hJ : DimDegree J d v) : v ≤ u := by
  obtain ⟨P,hp,dp,cp,a,ha⟩ := hI
  obtain ⟨Q,hq,dq,cq,b,hb⟩ := hJ
  by_contra! bad
  have lc : P.leadingCoeff < Q.leadingCoeff := by
    have : P.leadingCoeff * d.factorial < Q.leadingCoeff * d.factorial := by
      rw [cp,cq]; exact_mod_cast bad
    exact lt_of_mul_lt_mul_right this (by positivity)
  have e : P.degree = Q.degree := by rw [degree_eq_natDegree hp,degree_eq_natDegree hq,dp,dq]
  have pos : 0 < (Q-P).leadingCoeff := by
    rw [leadingCoeff_sub_of_degree_eq e.symm lc.ne', sub_pos]
    exact lc
  obtain ⟨t,ht,hpos⟩ := ((Filter.eventually_ge_atTop (max a b)).and (eventually_pos_eval_nat _ pos)).exists
  rw [Polynomial.eval_sub, sub_pos, ha t ((le_max_left ..).trans ht), hb t ((le_max_right ..).trans ht)] at hpos
  exact (hilbertFunction_antitone h t).not_gt (by exact_mod_cast hpos)

end DimensionGrowth
