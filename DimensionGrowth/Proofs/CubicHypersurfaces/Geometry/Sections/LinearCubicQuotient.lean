/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibility
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.RingTheory.Polynomial.Content

/-! Splitting off the effective linear coordinate of an irreducible cubic.
The quadratic and cubic inherit their coefficient bounds from a single model. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

theorem effective_degreeOf_pos {k : Type} [Field k] {n : ℕ} {G : Poly k n}
    (rank : effective G = n) (i : Fin n) : 0 < G.degreeOf i := by
  have ind : LinearIndependent k (fun j ↦ pderiv j G) :=
    linearIndependent_iff_card_eq_finrank_span.mpr
      (by simpa only [Fintype.card_fin,Set.finrank,effective] using rank.symm)
  exact Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp (by
    by_contra h
    exact ind.ne_zero i (pderiv_eq_zero_of_notMem_vars h)))

/-- On a nonzero scalar multiple of the original cubic the first two
coefficient polynomials are coprime, and both use the same height bound. -/
theorem linearCubicCoefficients {K : Type} [Field K] [NumberField K] {m : ℕ}
    (F : Poly K (m+1)) (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (degree : F.degreeOf 0 = 1) (c : K) (hc : c ≠ 0) {H : ℝ} (size : largeCoefficients (c • F) H) :
    ∃ q g : Poly K m, q.IsHomogeneous 2 ∧ q ≠ 0 ∧ g.IsHomogeneous 3 ∧ IsRelPrime q g ∧
      largeCoefficients q H ∧ largeCoefficients g H ∧
      ∀ x : Vec K (m+1), c * eval x F = x 0 * eval (Fin.tail x) q + eval (Fin.tail x) g := by
  let P := finSuccEquiv K m (c • F)
  have one : P.natDegree = 1 := by
    rw [show P.natDegree = (c • F).degreeOf 0 from natDegree_finSuccEquiv _,smul_eq_C_mul,
      degreeOf_C_mul _ _ (mem_nonZeroDivisors_of_ne_zero hc),degree]
  have ir : Irreducible P := by
    apply (MulEquiv.irreducible_iff (finSuccEquiv K m).toMulEquiv).mpr
    rw [smul_eq_C_mul,mul_comm]
    exact (irreducible_mul_isUnit ((isUnit_iff_ne_zero.mpr hc).map C)).mpr irr
  have nz : P.coeff 1 ≠ 0 := by
    rw [← one]
    exact Polynomial.leadingCoeff_ne_zero.mpr ir.ne_zero
  have hh : (c • F).IsHomogeneous 3 := by simpa only [smul_eq_C_mul] using hom.C_mul c
  have coeffs (j : ℕ) : largeCoefficients (P.coeff j) H := by
    intro u hu
    change integralWidth (((finSuccEquiv K m (c • F)).coeff j).coeff u) H
    rw [finSuccEquiv_coeff_coeff]
    exact size _ (mem_support_coeff_finSuccEquiv.mp hu)
  have cop : IsRelPrime (P.coeff 1) (P.coeff 0) := by
    intro d dq dg
    apply ir.isPrimitive (by omega) d ((Polynomial.C_dvd_iff_dvd_coeff d P).mpr ?_)
    intro i
    rcases i with _ | i
    · exact dg
    cases i with
    | zero => exact dq
    | succ j => rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact dvd_zero _
  refine ⟨P.coeff 1,P.coeff 0,hh.finSuccEquiv_coeff_isHomogeneous 1 2 (by decide),nz,
    hh.finSuccEquiv_coeff_isHomogeneous 0 3 (by decide),cop,coeffs 1,coeffs 0,?_⟩
  intro x
  have val := eval_eq_eval_mv_eval' (Fin.tail x) (x 0) (c • F)
  rw [Fin.cons_self_tail] at val
  change eval x (c • F) = (P.map (eval (Fin.tail x))).eval (x 0) at val
  conv_lhs at val => rw [smul_eq_C_mul,map_mul,eval_C]
  conv_rhs at val => rw [Polynomial.eq_X_add_C_of_natDegree_le_one one.le]
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C] at val
  exact val.trans (by rw [mul_comm])

end DimensionGrowth
