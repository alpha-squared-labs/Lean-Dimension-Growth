/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Models
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A nonzero directional derivative of the ternary determinant
cannot vanish identically on any matrix hyperplane. At a chosen
nonzero entry of the direction, use a complementary invertible
binary block lying in the hyperplane. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- Every linear hyperplane in the four-dimensional space of binary
matrices contains an invertible matrix, over any field. -/
theorem binaryMatrixHyperplane_invertible (T : Mat k 2 →ₗ[k] k) : ∃ M, T M=0 ∧ M.det≠0 := by
  let A : Mat k 2 := !![1,0;0,0]
  let D : Mat k 2 := !![0,0;0,1]
  let W : Mat k 2 := !![0,1;1,0]
  by_cases a : T A=0
  · by_cases d : T D=0
    · refine ⟨A+D,by rw [map_add,a,d,add_zero],?_⟩
      simp [A,D,Matrix.det_fin_two]
    · refine ⟨W-(T W/T D) • D,?_,?_⟩
      · rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ d,sub_self]
      · simp [W,D,Matrix.det_fin_two]
  · refine ⟨W-(T W/T A) • A,?_,?_⟩
    · rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ a,sub_self]
    · simp [W,A,Matrix.det_fin_two]

private def complementaryBlock (i j : Fin 3) : Mat k 2 →ₗ[k] Mat k 3 where
  toFun B := Matrix.of (i.insertNth 0 (fun u ↦ j.insertNth 0 (B u)))
  map_add' := by
    intro B C
    ext u v
    refine Fin.succAboveCases i ?_ (fun a ↦ ?_) u
    · simp
    · refine Fin.succAboveCases j ?_ (fun b ↦ ?_) v <;> simp
  map_smul' := by
    intro c B
    ext u v
    refine Fin.succAboveCases i ?_ (fun a ↦ ?_) u
    · simp
    · refine Fin.succAboveCases j ?_ (fun b ↦ ?_) v <;> simp

private theorem determinantComplementary_slope [Infinite k] (i j : Fin 3) (M D : Mat k 3)
    (row : ∀ v, M i v=0) (col : ∀ u, M u j=0) (f : Polynomial k)
    (values : ∀ t : k, f.eval t=(M+t • D).det) :
    f.derivative.eval 0=(-1:k)^(i.val+j.val)*D i j*(M.submatrix i.succAbove j.succAbove).det := by
  let B : Mat (Polynomial k) 3 := Matrix.of fun u v ↦ Polynomial.C (M u v)+Polynomial.X*Polynomial.C (D u v)
  have evaluated (t : k) : B.map (Polynomial.evalRingHom t)=M+t • D := by
    ext u v
    simp [B,smul_eq_mul]
    exact mul_comm ..
  have det (t : k) : B.det.eval t=(M+t • D).det := ((Polynomial.evalRingHom t).map_det B).trans (congrArg Matrix.det (evaluated t))
  have eq : f=B.det := Polynomial.funext fun t ↦ (values t).trans (det t).symm
  have atZero : B.map (Polynomial.evalRingHom 0)=M := by simpa using evaluated 0
  have minor (s : Fin 3) : (B.submatrix i.succAbove s.succAbove).det.eval 0 =
      (M.submatrix i.succAbove s.succAbove).det := by
    change Polynomial.evalRingHom 0 (B.submatrix i.succAbove s.succAbove).det=_
    rw [RingHom.map_det,RingHom.mapMatrix_apply,←Matrix.submatrix_map,atZero]
  let c (s : Fin 3) := (-1:k)^(i.val+s.val)*D i s
  have extracted : B.det=Polynomial.X*∑ s : Fin 3, Polynomial.C (c s)*(B.submatrix i.succAbove s.succAbove).det := by
    rw [Matrix.det_succ_row B i,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    have on : B i s=Polynomial.X*Polynomial.C (D i s) := by simp [B,row]
    rw [on,show c s=_ from rfl,Polynomial.C_mul,map_pow,map_neg,map_one]
    ring
  rw [eq,extracted,Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,zero_mul,add_zero,Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_mul,Polynomial.eval_C,minor]
  apply Finset.sum_eq_single j
  · intro s _ ns
    obtain ⟨z,hz⟩ := Fin.exists_succAbove_eq ns.symm
    have vanish : (M.submatrix i.succAbove s.succAbove).det=0 := Matrix.det_eq_zero_of_column_eq_zero z
      (fun a ↦ by simpa only [Matrix.submatrix_apply,hz] using col (i.succAbove a))
    rw [vanish,mul_zero]
  · simp

/-- The actual frame kernel is the whole vector vertex, with arbitrary
original vertex dimension and also for the full (zero-normal) model. -/
theorem determinantFrame_vertexKernel [Infinite k] {n : ℕ} (F : Poly k n)
    (N : Mat k 3) (U : Vec k n →ₗ[k] Mat k 3) (image : Set.range U={M | (N*M).trace=0})
    (values : ∀ x, eval x F=(U x).det) : vertex F=(U.ker : Set _) := by
  let T : Mat k 3 →ₗ[k] k := {
    toFun := fun M ↦ (N*M).trace
    map_add' := by intro A B; simp [mul_add]
    map_smul' := by intro c B; simp }
  have range : U.range=T.ker := SetLike.coe_injective image
  ext w
  constructor
  · intro hw
    change U w=0
    by_contra dw
    obtain ⟨i,hi⟩ := Function.ne_iff.mp dw
    obtain ⟨j,dij⟩ := Function.ne_iff.mp hi
    change U w i j≠0 at dij
    let J := complementaryBlock (k:=k) i j
    obtain ⟨B,bt,db⟩ := binaryMatrixHyperplane_invertible (T.comp J)
    let M := J B
    have inside : M∈U.range := range ▸ (show M∈T.ker from bt)
    obtain ⟨x,hx⟩ := inside
    have row (v) : M i v=0 := by simp [M,J,complementaryBlock]
    have col (u) : M u j=0 := by
      refine Fin.succAboveCases i ?_ (fun a ↦ ?_) u <;> simp [M,J,complementaryBlock]
    have block : M.submatrix i.succAbove j.succAbove=B := by ext; simp [M,J,complementaryBlock]
    obtain ⟨f,evals,slope⟩ := affineLine_polar_evaluation F x w
    have sample (t : k) : f.eval t=(M+t • U w).det := by rw [evals,values,map_add,map_smul,hx]
    have start := determinantComplementary_slope i j M (U w) row col f sample
    have zero : polar F w=0 := hw
    rw [slope,zero,map_zero,block] at start
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) dij) db) start.symm
  · intro hw
    change polar F w=0
    apply MvPolynomial.funext
    intro x
    obtain ⟨f,evals,slope⟩ := affineLine_polar_evaluation F x w
    have constant : f=Polynomial.C (U x).det := Polynomial.funext fun t ↦ by
      rw [evals,values,map_add,map_smul,show U w=0 from hw,smul_zero,add_zero,Polynomial.eval_C]
    simpa [constant] using (slope 0).symm

/-- The number of effective variables of a ternary determinant frame
is its linear rank. -/
theorem determinantFrame_effective [Infinite k] {n : ℕ} (F : Poly k n)
    (N : Mat k 3) (U : Vec k n →ₗ[k] Mat k 3) (image : Set.range U={M | (N*M).trace=0})
    (values : ∀ x,eval x F=(U x).det) : effective F=finrank k U.range := by
  obtain ⟨ker,count⟩ := vertex_kernel_rank F
  have eq := SetLike.coe_injective (ker.symm.trans (determinantFrame_vertexKernel F N U image values))
  have size := congrArg (fun W : Submodule k (Vec k n) ↦ finrank k W) eq
  have sum : effective F + finrank k U.ker = n := (congrArg (effective F + ·) size).symm.trans count
  exact Nat.add_right_cancel (sum.trans (U.finrank_range_add_finrank_ker.trans (finrank_fin_fun k)).symm)

/-- A determinant on an entire matrix hyperplane in eight original
coordinates has full effective rank over every infinite field. -/
theorem determinantSection_effective [Infinite k] (F : Poly k 8) {r : ℕ} (nr : r≠0)
    (model : determinantSection F r) : effective F=8 := by
  obtain ⟨N,U,rank,image,values⟩ := model
  let T := (traceLinearMap (Fin 3) k k).comp (LinearMap.mulLeft k N)
  have nt : T≠0 := by
    intro h
    have zero : N=0 := Matrix.ext_iff_trace_mul_right.mpr (fun M ↦ by
      simpa [T] using DFunLike.congr_fun h M)
    exact nr (rank.symm.trans (zero ▸ rank_zero))
  have range : U.range=T.ker := SetLike.coe_injective image
  have dim : finrank k T.ker + 1 = 9 := (Module.Dual.finrank_ker_add_one_of_ne_zero nt).trans
    (by simp [Module.finrank_matrix])
  exact (determinantFrame_effective F N U image values).trans
    ((congrArg (fun W : Submodule k (Mat k 3) ↦ finrank k W) range).trans (Nat.succ.inj dim))

/-- Geometric determinant sections in eight original variables have
full effective rank over the original coefficient field. -/
theorem geometricDeterminantSection_effective (F : Poly k 8) {r : ℕ} (nr : r≠0)
    (model : determinantSection (geometric F) r) : effective F=8 :=
  (effective_baseChange (E:=Alg k) F).symm.trans (determinantSection_effective (geometric F) nr model)

end DimensionGrowth
