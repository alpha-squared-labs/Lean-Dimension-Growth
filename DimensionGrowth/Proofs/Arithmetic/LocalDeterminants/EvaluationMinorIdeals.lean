/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.ComplementaryMinorIdeals
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Data.Finsupp.Weight
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! The original minor ideal is invariant under integral translation.
Orthogonality to all bounded-degree multiples of the equation identifies
the full kernel at the Hilbert rank. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Module
open scoped BigOperators Classical
namespace DimensionGrowth

variable {R k : Type} [CommRing R] [Field k] {n m : ℕ}

def affineEvaluationMatrix (x : Fin m → Vec R n) (t : ℕ) : Matrix (Fin m) (AffineTerms n t) R :=
  of fun i j ↦ eval (x i) (monomial j.val 1)

theorem card_affineTerms (n t : ℕ) : Fintype.card (AffineTerms n t) = (t+n).choose n := by
  rw [Fintype.card_coe]
  have set : jetExponents n (t+1) = (Finsupp.finite_of_degree_le (σ := Fin n) t).toFinset := by
    ext d; simp [mem_jetExponents]
  rw [set]
  rw [← Set.ncard_eq_toFinset_card _ (Finsupp.finite_of_degree_le (σ := Fin n) t)]
  exact (Finsupp.card_degree_le_eq_choose (Fin n) t).trans (by simp)

private theorem eval_monomial_one (x : Vec R n) (d : Fin n →₀ ℕ) :
    eval x (monomial d 1) = ∏ i, x i^d i := by simp [eval_monomial,Finsupp.prod_fintype d _ (fun _ ↦ pow_zero _)]

theorem affineEvaluation_minorIdeal (x : Fin m → Vec R n) (t : ℕ) :
    monomialIdeal x t = rowMinorIdeal (affineEvaluationMatrix x t) := by
  apply le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨a,deg,rfl⟩
    let c (j : Fin m) : AffineTerms n t := ⟨Finsupp.equivFunOnFinite.symm (a j),
      mem_jetExponents.mpr (Nat.lt_succ_of_le (by simpa [Finsupp.degree_eq_sum] using deg j))⟩
    exact Ideal.subset_span ⟨c,by simp [rowMinor,affineEvaluationMatrix,monomialMinor,
      eval_monomial_one,c,Matrix.submatrix,Matrix.of_apply]⟩
  · rintro _ ⟨c,rfl⟩
    refine Ideal.subset_span ⟨fun j i ↦ (c j).val i,fun j ↦ ?_,?_⟩
    · simpa [← Finsupp.degree_eq_sum] using Nat.le_of_lt_succ (mem_jetExponents.mp (c j).property)
    · simp [rowMinor,affineEvaluationMatrix,monomialMinor,Matrix.submatrix,eval_monomial_one]

/-- The entire determinant of evaluations of any m polynomials in the
filtered piece already belongs to the original monomial minor ideal. -/
theorem affineEvaluation_det_mem (x : Fin m → Vec R n) (t : ℕ) (F : Fin m → Poly R n)
    (bounded : ∀ j, (F j).totalDegree ≤ t) :
    (of fun i j ↦ eval (x i) (F j)).det ∈ monomialIdeal x t := by
  let E := affineEvaluationMatrix x t
  let A : Matrix (AffineTerms n t) (Fin m) R := of fun d j ↦ (F j).coeff d.val
  have fac : of (fun i j ↦ eval (x i) (F j)) = E*A := by
    ext i j
    change eval (x i) (F j) = ∑ d : AffineTerms n t, E i d * A d j
    conv_lhs => rw [← affineFromCoefficients_recover (F j) (bounded j)]
    simp [affineFromCoefficients,E,A,affineEvaluationMatrix,eval_monomial,mul_comm]
  rw [fac,affineEvaluation_minorIdeal]
  change rowMinor (E*A) id ∈ _
  rw [rowMinor_mul_right]
  exact (rowMinorIdeal E).sum_mem (fun c _ ↦ (rowMinorIdeal E).mul_mem_left _ (Ideal.subset_span (Set.mem_range_self c)))

private theorem translate_degree_le (y : Vec R n) (g : Poly R n) : (affineTranslate y g).totalDegree ≤ g.totalDegree :=
  (totalDegree_aeval_le (D := 1) g (fun i _ ↦ (totalDegree_add ..).trans
    (max_le (TauCeti.totalDegree_X_le _) (by simp)))).trans_eq (mul_one _)

private theorem translated_minorIdeal_le (x : Fin m → Vec R n) (z : Vec R n) (t : ℕ) :
    monomialIdeal (fun i ↦ x i+z) t ≤ monomialIdeal x t := by
  rw [affineEvaluation_minorIdeal (fun i ↦ x i+z)]
  apply Ideal.span_le.mpr
  rintro _ ⟨c,rfl⟩
  let F (j) := affineTranslate z (monomial (c j).val (1:R))
  have bounded (j) : (F j).totalDegree ≤ t := (translate_degree_le ..).trans
    ((totalDegree_monomial_le _ _).trans (Nat.le_of_lt_succ (mem_jetExponents.mp (c j).property)))
  have rel := affineEvaluation_det_mem x t F bounded
  change rowMinor (affineEvaluationMatrix (fun i ↦ x i+z) t) c ∈ monomialIdeal x t
  have same : rowMinor (affineEvaluationMatrix (fun i ↦ x i+z) t) c = (of fun i j ↦ eval (x i) (F j)).det := by
    apply congrArg Matrix.det
    ext i j
    exact (affineTranslate_eval z (x i) (monomial (c j).val 1)).symm
  exact same ▸ rel

theorem translated_minorIdeal (x : Fin m → Vec R n) (z : Vec R n) (t : ℕ) :
    monomialIdeal (fun i ↦ x i+z) t = monomialIdeal x t :=
  le_antisymm (translated_minorIdeal_le x z t)
    (by simpa only [add_neg_cancel_right] using translated_minorIdeal_le (fun i ↦ x i+z) (-z) t)

theorem affineEvaluation_orthogonal (x : Fin m → Vec k n) (g : Poly k n) (h e : ℕ)
    (dg : g.totalDegree ≤ e) (on : ∀ i, eval (x i) g = 0) :
    Submodule.span k (Set.range (affineEvaluationMatrix x (h+e)).row) ≤
      LinearMap.ker (filteredMultiplication g h e).mulVecLin := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply funext
  intro a
  let F : Poly k n := monomial a.val 1*g
  have df : F.totalDegree ≤ h+e := (totalDegree_mul ..).trans (add_le_add
    ((totalDegree_monomial_le _ _).trans (Nat.le_of_lt_succ (mem_jetExponents.mp a.property))) dg)
  have zero : eval (x i) F = 0 := by simp [F,on]
  rw [← affineFromCoefficients_recover F df] at zero
  simpa [affineFromCoefficients,filteredMultiplication,affineEvaluationMatrix,Matrix.mulVec,
    dotProduct,eval_monomial,F] using zero

private theorem independent_of_nonzero_minor {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (E : Matrix ι κ k) {c : ι → κ} (nonzero : rowMinor E c ≠ 0) : LinearIndependent k E.row := by
  have h := Matrix.linearIndependent_row_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr nonzero))
  refine Fintype.linearIndependent_iff.mpr fun w zero i ↦ Fintype.linearIndependent_iff.mp h w ?_ i
  ext j
  simpa [Finset.sum_apply,Matrix.submatrix] using congrFun zero (c j)

/-- At full evaluation rank, all geometric relations in the filtered
piece are exactly the multiples already represented in the matrix. -/
theorem affineEvaluation_kernel {h e : ℕ} (x : Fin m → Vec k n) (g : Poly k n)
    (dg : g.totalDegree ≤ e) (ng : g ≠ 0) (on : ∀ i, eval (x i) g = 0)
    (rank : m + Fintype.card (AffineTerms n h) = Fintype.card (AffineTerms n (h+e)))
    (nz : ∃ c, rowMinor (affineEvaluationMatrix x (h+e)) c ≠ 0) :
    Submodule.span k (Set.range (affineEvaluationMatrix x (h+e)).row) =
      LinearMap.ker (filteredMultiplication g h e).mulVecLin := by
  obtain ⟨c,nc⟩ := nz
  have ind := filteredMultiplication_independent dg ng h
  apply Submodule.eq_of_le_of_finrank_le (affineEvaluation_orthogonal x g h e dg on)
  rw [finrank_span_eq_card (independent_of_nonzero_minor _ nc),Fintype.card_fin]
  have dim := (filteredMultiplication g h e).mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ind.mulVec_surjective,finrank_top,finrank_fintype_fun_eq_card,
    finrank_fintype_fun_eq_card] at dim
  omega

end DimensionGrowth
