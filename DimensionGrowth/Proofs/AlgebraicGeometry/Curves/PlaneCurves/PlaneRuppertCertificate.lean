/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneRuppertRank
import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! A minor at one irreducible fibre supplies a polynomial certificate for a
parameter family of plane equations. Its degree depends only on the plane
degree and the coefficient degree, independently of the number of parameters. -/

public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

private def familyFunctional {k : Type} [Field k] {p : ℕ} (U : Poly (Poly k p) 2)
    (l : Poly k 2 →ₗ[k] k) : Poly k p :=
  ∑ m ∈ U.support, U.coeff m * C (l (monomial m 1))

private theorem familyFunctional_eval {k : Type} [Field k] {p : ℕ} (U : Poly (Poly k p) 2)
    (l : Poly k 2 →ₗ[k] k) (w : Vec k p) :
    eval w (familyFunctional U l) = l (map (eval w) U) := by
  have expansion : map (eval w) U = ∑ m ∈ U.support, monomial m (eval w (U.coeff m)) := by
    conv_lhs => rw [U.as_sum]
    simp only [map_sum, map_monomial]
  rw [expansion, map_sum]
  simp only [familyFunctional, map_sum, map_mul, eval_C]
  apply Finset.sum_congr rfl
  intro m _
  rw [show monomial m (eval w (U.coeff m)) = eval w (U.coeff m) • monomial m (1 : k) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

/-- If one fibre of a parameter family of affine plane equations is irreducible
of degree t+1, a single bounded-degree polynomial retains both properties. -/
theorem planeRuppert_familyCertificate {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {p : ℕ} (U : Poly (Poly k p) 2) (t E : ℕ) (xDegree : U.totalDegree ≤ t+1)
    (coeffDegree : ∀ m, (U.coeff m).totalDegree ≤ E) (w₀ : Vec k p)
    (irr : Irreducible (map (eval w₀) U)) (deg₀ : (map (eval w₀) U).totalDegree = t+1) :
    ∃ A : Poly k p, eval w₀ A ≠ 0 ∧ A.totalDegree ≤ ((t+2)*(t+1)+1)*E ∧
      ∀ w, eval w A ≠ 0 → Irreducible (map (eval w) U) ∧ (map (eval w) U).totalDegree = t+1 := by
  classical
  let F (w : Vec k p) := map (eval w) U
  let T (w : Vec k p) := planeRuppertOperator t (F w)
  let R := LinearMap.range (T w₀)
  let r := finrank k R
  let b := Module.finBasis k R
  choose u hu using fun j : Fin r ↦ (b j).property
  let π := R.subtype.leftInverse
  let coords := b.equivFun.toLinearMap.comp π
  let l (i j : Fin r) : Poly k 2 →ₗ[k] k := ((LinearMap.proj i).comp coords).comp
    ((LinearMap.applyₗ (u j)).comp (planeRuppertOperator t))
  let M : Matrix (Fin r) (Fin r) (Poly k p) := fun i j ↦ familyFunctional U (l i j)
  have spec (w : Vec k p) (i j : Fin r) :
      eval w (M i j) = coords (T w (u j)) i := familyFunctional_eval U (l i j) w
  have identity : M.map (eval w₀) = 1 := by
    ext i j
    rw [Matrix.map_apply, spec, hu]
    change b.equivFun (R.subtype.leftInverse (R.subtype (b j))) i = _
    rw [LinearMap.leftInverse_apply_of_inj R.ker_subtype]
    simp [Matrix.one_apply, eq_comm]
  have at₀ : eval w₀ M.det ≠ 0 := by
    rw [(eval w₀).map_det]
    change (M.map (eval w₀)).det ≠ 0
    rw [identity, Matrix.det_one]
    exact one_ne_zero
  have minorDegree : M.det.totalDegree ≤ r*E := by
    apply (totalDegree_det_le (M := M) (d := E) ?_).trans_eq (by simp)
    intro i j
    apply totalDegree_finsetSum_le
    intro m _
    exact (totalDegree_mul ..).trans (by simp [coeffDegree])
  have nonempty : (F w₀).support.Nonempty := by simpa only [support_nonempty] using irr.ne_zero
  obtain ⟨m, hm, e⟩ := (F w₀).support.exists_mem_eq_sup nonempty (fun s ↦ s.sum fun _ e ↦ e)
  have top : (m.sum fun _ e ↦ e) = t+1 := e.symm.trans deg₀
  have hit : eval w₀ (U.coeff m) ≠ 0 := by simpa only [F,coeff_map] using mem_support_iff.mp hm
  have full (w : Vec k p) (keep : eval w (U.coeff m) ≠ 0) : (F w).totalDegree = t+1 := by
    apply ((Finset.sup_mono (support_map_subset (eval w) U)).trans xDegree).antisymm
    rw [← top]
    exact le_totalDegree (mem_support_iff.mpr (by simpa only [F,coeff_map] using keep))
  have nullity₀ := (planeRuppert_corank_iff t (F w₀) deg₀).mp irr
  have rank₀ := (T w₀).finrank_range_add_finrank_ker
  change r + finrank k (T w₀).ker = _ at rank₀
  have rankBound : r ≤ (t+2)*(t+1) := by rw [planeRuppertDomain_finrank] at rank₀; omega
  refine ⟨M.det * U.coeff m, by simpa only [map_mul] using mul_ne_zero at₀ hit,
    (totalDegree_mul ..).trans ?_, ?_⟩
  · rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add (minorDegree.trans (Nat.mul_le_mul_right _ rankBound)) (coeffDegree m)
  · intro w keep
    rw [map_mul] at keep
    have degree := full w (right_ne_zero_of_mul keep)
    refine ⟨(planeRuppert_corank_iff t (F w) degree).mpr ?_, degree⟩
    have hdet := left_ne_zero_of_mul keep
    rw [(eval w).map_det] at hdet
    have independent := Matrix.linearIndependent_cols_of_det_ne_zero hdet
    let v (j : Fin r) : (T w).range := ⟨T w (u j), ⟨u j,rfl⟩⟩
    have ind : LinearIndependent k v := by
      apply LinearIndependent.of_comp (coords.comp (T w).range.subtype)
      have columns : (coords.comp (T w).range.subtype) ∘ v = ((eval w).mapMatrix M).col := by
        funext j i
        exact (spec w i j).symm
      rwa [columns]
    have rank := ind.fintype_card_le_finrank
    simp only [Fintype.card_fin] at rank
    have count := (T w).finrank_range_add_finrank_ker
    change finrank k (T w₀).ker ≤ 1 at nullity₀
    change finrank k (T w).ker ≤ 1
    omega

end DimensionGrowth
