/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Geometry
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.FilteredEvaluation
import TauCeti.Algebra.Order.Antidiag.Moments
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Nine cubic sections suffice at the volume threshold of the ruled affine cubic estimate.
Smoothness at a coordinate point supplies an omitted coefficient whose
width is at least the product of the three coordinate widths. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

def ternaryCubicExponents : Finset (Fin 3 →₀ ℕ) := Finset.univ.finsuppAntidiag 3

theorem mem_ternaryCubicExponents {a : Fin 3 →₀ ℕ} : a ∈ ternaryCubicExponents ↔ a.degree = 3 := by
  simp [ternaryCubicExponents,Finsupp.degree_eq_sum]

private theorem cubicExponents_card : ternaryCubicExponents.card = 10 := by
  rw [ternaryCubicExponents,Finset.card_finsuppAntidiag_nat_eq_choose]
  decide

def monomialWidth {n : ℕ} (W : Vec ℝ n) (a : Fin n →₀ ℕ) : ℝ := ∏ i, W i ^ a i

private theorem totalCubicWidth (W : Vec ℝ 3) :
    ∏ d ∈ ternaryCubicExponents, monomialWidth W d = (∏ i, W i)^10 := by
  have moment (i : Fin 3) : (∑ d ∈ ternaryCubicExponents, d i) = 10 := by
    have h := Finset.card_mul_sum_finsuppAntidiag_apply (Finset.mem_univ i) 3
    change Finset.univ.card * (∑ d ∈ ternaryCubicExponents, d i) = 3 * ternaryCubicExponents.card at h
    rw [Finset.card_univ,Fintype.card_fin,cubicExponents_card] at h
    omega
  simp only [monomialWidth]
  rw [Finset.prod_comm]
  simp only [Finset.prod_pow_eq_pow_sum,moment,Finset.prod_pow]

private theorem axisCoefficient {k : Type*} [Field k] {n t : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous t) (i : Fin n) (nonzero : eval (Pi.single i 1) F ≠ 0) :
    F.coeff (Finsupp.single i t) ≠ 0 := by
  classical
  rw [eval_support_sum] at nonzero
  obtain ⟨d,_,term⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
  have mon := right_ne_zero_of_mul term
  rw [eval_monomial,one_mul,Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)] at mon
  have outside (j : Fin n) (ji : j ≠ i) : d.val j = 0 := by
    by_contra h
    exact mon (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Pi.single_eq_of_ne ji,h]))
  have diagonal : d.val i = t := by
    have hd : d.val.degree = t := by rw [Finsupp.degree_eq_weight_one]; exact hom (mem_support_iff.mp d.property)
    rwa [Finsupp.degree_eq_sum,Finset.sum_eq_single i (fun j _ h ↦ outside j h) (by simp)] at hd
  have same : d.val = Finsupp.single i t := by
    ext j
    by_cases h : j = i
    · subst j; simpa using diagonal
    · simp [Finsupp.single_eq_of_ne h,outside j h]
  exact same ▸ mem_support_iff.mp d.property

private theorem smoothCubic_axisTerm {k : Type*} [Field k] {F : Poly k 3} (hom : F.IsHomogeneous 3)
    (smooth : singularCone F ⊆ {0}) (i : Fin 3) :
    ∃ j, Finsupp.single i 2 + Finsupp.single j 1 ∈ F.support := by
  classical
  let x : Vec k 3 := Pi.single i 1
  by_cases on : eval x F = 0
  · have nx : x ≠ 0 := fun eq ↦ (one_ne_zero : (1:k) ≠ 0) (by simpa [x] using congrFun eq i)
    obtain ⟨j,hj⟩ : ∃ j, eval x (pderiv j F) ≠ 0 := by
      by_contra! all
      exact nx (smooth ⟨on,all⟩)
    have h := axisCoefficient (t := 2) hom.pderiv i hj
    rw [coeff_pderiv] at h
    exact ⟨j,mem_support_iff.mpr (left_ne_zero_of_mul h)⟩
  · refine ⟨i,mem_support_iff.mpr ?_⟩
    rw [← Finsupp.single_add]
    exact axisCoefficient hom i on

/-- For arbitrary positive sides, the nine remaining cubic monomials
have total width at most (W₁W₂W₃)^9. The omitted monomial has nonzero
coefficient in the curve equation, so the nine sections are independent
modulo that equation. -/
theorem smoothTernaryCubic_monomialWidths {k : Type*} [Field k] {F : Poly k 3}
    (hom : F.IsHomogeneous 3) (smooth : singularCone F ⊆ {0}) (W : Vec ℝ 3) (pos : ∀ i, 0 < W i) :
    ∃ a ∈ F.support, (ternaryCubicExponents.erase a).card = 9 ∧
      ∏ d ∈ ternaryCubicExponents.erase a, monomialWidth W d ≤ (∏ i, W i)^9 := by
  classical
  obtain ⟨i,_,largest⟩ := Finset.univ.exists_max_image W Finset.univ_nonempty
  obtain ⟨j,hj⟩ := smoothCubic_axisTerm hom smooth i
  let a := Finsupp.single i 2 + Finsupp.single j 1
  have ha : a ∈ F.support := hj
  have covered : a ∈ ternaryCubicExponents := mem_ternaryCubicExponents.mpr (by
    rw [Finsupp.degree_eq_weight_one]; exact hom (mem_support_iff.mp ha))
  have single (h : Fin 3) (l : ℕ) : (∏ z, W z ^ (Finsupp.single h l) z) = W h^l := by
    rw [Finset.prod_eq_single h]
    · simp
    · intro z _ ne; simp [Finsupp.single_eq_of_ne ne]
    · simp
  have width : monomialWidth W a = W i^2 * W j := by
    simp only [monomialWidth,a,Finsupp.add_apply,pow_add,Finset.prod_mul_distrib,single,pow_one]
  have rest : ∏ z ∈ Finset.univ.erase j, W z ≤ W i^2 := by
    calc
      _ ≤ ∏ _ ∈ Finset.univ.erase j, W i := Finset.prod_le_prod₀ (fun z _ ↦ (pos z).le)
        (fun z _ ↦ largest z (Finset.mem_univ z))
      _ = _ := by simp
  have dominant : (∏ z, W z) ≤ monomialWidth W a := by
    rw [width,← Finset.prod_erase_mul _ W (Finset.mem_univ j)]
    exact mul_le_mul_of_nonneg_right rest (pos j).le
  have vol : 0 < ∏ i, W i := Finset.prod_pos (fun z _ ↦ pos z)
  refine ⟨a,ha,by rw [Finset.card_erase_of_mem covered,cubicExponents_card],?_⟩
  apply le_of_mul_le_mul_right ?_ vol
  calc
    _ ≤ (∏ d ∈ ternaryCubicExponents.erase a, monomialWidth W d) * monomialWidth W a :=
      mul_le_mul_of_nonneg_left dominant (Finset.prod_nonneg fun d _ ↦ Finset.prod_nonneg fun z _ ↦ pow_nonneg (pos z).le _)
    _ = _ := (Finset.prod_erase_mul _ (monomialWidth W) covered).trans ((totalCubicWidth W).trans (pow_succ _ 9))

end DimensionGrowth
