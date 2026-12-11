/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankOneImages
import Mathlib.Algebra.MvPolynomial.Funext

/-! Rank and coefficient equations for a geometric ternary determinant
presentation in an arbitrary number of original variables. The zero
trace normal includes the full matrix space. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth

def determinantCoordinateForms {R : Type} [CommRing R] {n : ℕ}
    (A : Matrix (Fin 9) (Fin n) R) : Mat (Poly R n) 3 :=
  Matrix.of fun i j ↦ ∑ t, C (A (finProdFinEquiv (i,j)) t) * X t

theorem determinantCoordinateForms_map {R E : Type} [CommRing R] [CommRing E]
    {n : ℕ} (φ : R →+* E) (A : Matrix (Fin 9) (Fin n) R) :
    (determinantCoordinateForms A).map (MvPolynomial.map φ) = determinantCoordinateForms (A.map φ) := by
  ext i j : 2
  simp [determinantCoordinateForms]

def determinantTraceEquation {R : Type} [CommRing R] {n : ℕ}
    (N : Mat R 3) (A : Matrix (Fin 9) (Fin n) R) : Poly R n :=
  ((N.map C) * determinantCoordinateForms A).trace

theorem determinantTraceEquation_map {R E : Type} [CommRing R] [CommRing E]
    {n : ℕ} (φ : R →+* E) (N : Mat R 3) (A : Matrix (Fin 9) (Fin n) R) :
    MvPolynomial.map φ (determinantTraceEquation N A) = determinantTraceEquation (N.map φ) (A.map φ) := by
  simp [determinantTraceEquation, Matrix.trace, Matrix.diag, Matrix.mul_apply, determinantCoordinateForms]

theorem determinantZeroNormal {k : Type} [Field k] (N : Mat k 3) : N.rank = 0 ↔ N = 0 := by
  constructor
  · intro rank
    have lin := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp
      ((Matrix.finrank_range_mulVecLin N).trans rank))
    simpa using congrArg LinearMap.toMatrix' lin
  · rintro rfl
    exact rank_zero

theorem determinantSection_zeroNormal {k : Type} [Field k] {n : ℕ} (F : Poly k n) :
    determinantSection F 0 ↔ determinantModel F := by
  constructor
  · rintro ⟨N,L,rank,image,values⟩
    obtain rfl := (determinantZeroNormal N).mp rank
    exact ⟨L,Set.range_eq_univ.mp (by simpa using image),values⟩
  · rintro ⟨L,onto,values⟩
    exact ⟨0,L,rank_zero,by simpa using Set.range_eq_univ.mpr onto,values⟩

theorem determinantTraceKernel_finrank {k : Type} [Field k] (N : Mat k 3) (r : ℕ) (hr : N.rank=r) :
    let T := (traceLinearMap (Fin 3) k k).comp (LinearMap.mulLeft k N)
    finrank k T.ker = (if r=0 then 9 else 8) := by
  intro T
  by_cases zero : r=0
  · obtain rfl := (determinantZeroNormal N).mp (hr.trans zero)
    have van : T=0 := LinearMap.ext fun M ↦ by
      change ((0 : Mat k 3)*M).trace=0
      simp
    rw [van,LinearMap.ker_zero,finrank_top,ite_eq_left zero]
    simp [Module.finrank_matrix]
  have nz : T≠0 := by
    intro h
    have nh : N=0 := Matrix.ext_iff_trace_mul_right.mpr (fun M ↦ by
      simpa [T] using DFunLike.congr_fun h M)
    exact zero (hr.symm.trans ((determinantZeroNormal N).mpr nh))
  have size := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  rw [show finrank k (Mat k 3)=9 by simp [Mat,Module.finrank_matrix]] at size
  rw [ite_eq_right zero]
  omega

/-- Vanishing of the trace equation and the exact frame rank identify
the full image with the trace kernel, even for a singular trace normal. -/
theorem determinantSection_iff_coordinateFrame {k : Type} [Field k] [Infinite k]
    {n : ℕ} (F : Poly k n) (r : ℕ) :
    determinantSection F r ↔ ∃ (N : Mat k 3) (A : Matrix (Fin 9) (Fin n) k),
      N.rank = r ∧ A.rank = (if r=0 then 9 else 8) ∧
      determinantTraceEquation N A = 0 ∧ (determinantCoordinateForms A).det = F := by
  let E := ternaryMatrixFrame k
  let L (A : Matrix (Fin 9) (Fin n) k) := E.toLinearMap.comp A.mulVecLin
  let T (N : Mat k 3) := (traceLinearMap (Fin 3) k k).comp (LinearMap.mulLeft k N)
  have dim (A) : finrank k (L A).range = A.rank := by
    rw [show (L A).range = A.mulVecLin.range.map E.toLinearMap from LinearMap.range_comp ..,
      E.finrank_map_eq, Matrix.finrank_range_mulVecLin]
  have traceDim (N : Mat k 3) (hr : N.rank = r) :
      finrank k (T N).ker = (if r=0 then 9 else 8) := determinantTraceKernel_finrank N r hr
  have entries (A) (x : Vec k n) : (determinantCoordinateForms A).map (eval x) = L A x := by
    ext i j : 2
    change eval x (∑ t, C (A (finProdFinEquiv (i,j)) t) * X t) =
      ∑ t, A (finProdFinEquiv (i,j)) t * x t
    simp
  have tr (N : Mat k 3) (A) (x : Vec k n) : eval x (determinantTraceEquation N A) = T N (L A x) := by
    change eval x ((N.map C * determinantCoordinateForms A).trace) = (N*L A x).trace
    rw [AddMonoidHom.map_trace]
    congr 1
    have prod : (N.map C * determinantCoordinateForms A).map (eval x) =
        (N.map C).map (eval x) * (determinantCoordinateForms A).map (eval x) :=
      Matrix.ext fun i j ↦ (eval x).map_matrix_mul _ _ i j
    rw [prod,entries]
    congr 1
    ext i j
    exact eval_C _
  have det (A) (x : Vec k n) : eval x (determinantCoordinateForms A).det = (L A x).det :=
    ((eval x).map_det _).trans (congrArg Matrix.det (entries A x))
  constructor
  · rintro ⟨N,U,hr,image,values⟩
    let A := (E.symm.toLinearMap.comp U).toMatrix'
    have eq : L A = U := by
      apply LinearMap.ext
      intro x
      change E (A.mulVecLin x) = U x
      rw [show A.mulVecLin=E.symm.toLinearMap.comp U from LinearMap.mulVecLin_toMatrix' _]
      exact E.apply_symm_apply _
    have range : (L A).range = (T N).ker := eq ▸ SetLike.coe_injective image
    refine ⟨N,A,hr,(dim A).symm.trans (range ▸ traceDim N hr),?_,?_⟩
    · apply MvPolynomial.funext
      intro x
      rw [tr,map_zero]
      exact (show L A x ∈ (T N).ker from range ▸ LinearMap.mem_range_self _ _)
    · exact MvPolynomial.funext fun x ↦ (det A x).trans (eq ▸ (values x).symm)
  · rintro ⟨N,A,hr,rk,traceEq,detEq⟩
    have inc : (L A).range ≤ (T N).ker := by
      rintro _ ⟨x,rfl⟩
      change T N (L A x) = 0
      rw [←tr,traceEq,map_zero]
    have same := Submodule.eq_of_le_of_finrank_le inc
      ((traceDim N hr).trans ((dim A).trans rk).symm).le
    exact ⟨N,L A,hr,SetLike.ext'_iff.mp same,fun x ↦ detEq ▸ det A x⟩

end DimensionGrowth
