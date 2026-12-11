/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientScrollMatrix
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Linear preservers of the two-by-two determinant over an arbitrary
field. Normalizing the two diagonal matrix units leaves either a diagonal
conjugation or its composition with transposition. -/

public noncomputable section
open Module Matrix
namespace DimensionGrowth
namespace SplitQuadric

variable {k : Type} [Field k]

private def E (k : Type) [Field k] (i j : Fin 2) : Mat k 2 := Matrix.single i j 1

private theorem diagonal_frames (T : Mat k 2 →ₗ[k] Mat k 2) (pres : ∀ x, (T x).det=x.det) :
    ∃ (U V : Mat k 2) (S : Mat k 2 →ₗ[k] Mat k 2), IsUnit U ∧ IsUnit V ∧
      (∀ x,T x=U*S x*V) ∧ (∀ i, S (E k i i)=E k i i) ∧ ∀ x,(S x).det=x.det := by
  have tensor (i : Fin 2) : ∃ u v : Vec k 2, T (E k i i)=vecMulVec u v := by
    let A := T (E k i i)
    have zero : A.det=0 := (pres _).trans (by fin_cases i <;> simp [E,Matrix.det_fin_two,Matrix.single])
    obtain ⟨u,v,s,t,aa,ab,ba,bb⟩ := ScrollMatrixBlock.segreBlock_parameters
      (A 0 0) (A 0 1) (A 1 0) (A 1 1) ((Matrix.det_fin_two A).symm.trans zero)
    refine ⟨![u,v],![s,t],?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> first | exact aa | exact ab | exact ba | exact bb
  choose u v hv using tensor
  let U : Mat k 2 := Matrix.of fun i j ↦ u j i
  let V : Mat k 2 := Matrix.of v
  have frame (i) : T (E k i i)=U*E k i i*V := by
    rw [hv i,show E k i i = vecMulVec (Pi.single i 1) (Pi.single i 1) from
      Matrix.single_eq_single_vecMulVec_single i i,mul_vecMulVec,vecMulVec_mul]
    simp [U,V,Matrix.col,Matrix.row]
    rfl
  have units : ∑ i,E k i i=1 := Matrix.sum_single_one
  have all : T 1=U*V := by
    calc
      _ = ∑ i,T (E k i i) := by rw [←map_sum,units]
      _ = U*(∑ i,E k i i)*V := by simp only [frame,Finset.mul_sum,Finset.sum_mul]
      _ = _ := by rw [units,mul_one]
  have prodDet : U.det*V.det=1 := by rw [←det_mul,←all,pres,det_one]
  have nz : U.det * V.det ≠ 0 := prodDet.trans_ne one_ne_zero
  have hu := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul nz)
  have hv' := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul nz)
  let S := (LinearMap.mulRight k V⁻¹).comp ((LinearMap.mulLeft k U⁻¹).comp T)
  have recover (x) : U*S x*V=T x := by
    change U*(U⁻¹*T x*V⁻¹)*V=T x
    rw [←Matrix.mul_assoc U,←Matrix.mul_assoc U,mul_nonsing_inv U hu,one_mul,Matrix.mul_assoc,
      nonsing_inv_mul V hv',mul_one]
  refine ⟨U,V,S,(Matrix.isUnit_iff_isUnit_det _).mpr hu,(Matrix.isUnit_iff_isUnit_det _).mpr hv',
    fun x ↦ (recover x).symm,fun i ↦ ?_,fun x ↦ ?_⟩
  · change U⁻¹*T (E k i i)*V⁻¹=_
    rw [frame,←Matrix.mul_assoc U⁻¹,←Matrix.mul_assoc U⁻¹,nonsing_inv_mul U hu,one_mul,Matrix.mul_assoc,
      mul_nonsing_inv V hv',mul_one]
  · have eq := (congrArg Matrix.det (recover x)).trans (pres x)
    rw [det_mul,det_mul,mul_right_comm U.det,prodDet,one_mul] at eq
    exact eq

private theorem diagonal_conjugation (T : Mat k 2 →ₗ[k] Mat k 2) (fixed : ∀ i, T (E k i i)=E k i i)
    (a b : k) (ab : a*b=1) (up : T (E k 0 1)=a • E k 0 1) (lo : T (E k 1 0)=b • E k 1 0) :
    ∃ U V : Mat k 2, IsUnit U ∧ IsUnit V ∧ ∀ x,T x=U*x*V := by
  let U : Mat k 2 := !![a,0;0,1]
  let V : Mat k 2 := !![b,0;0,1]
  have nonzero : a*b≠0 := ab.trans_ne one_ne_zero
  have hu : IsUnit U.det := by simpa [U,Matrix.det_fin_two] using (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul nonzero))
  have hv : IsUnit V.det := by simpa [V,Matrix.det_fin_two] using (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul nonzero))
  refine ⟨U,V,(Matrix.isUnit_iff_isUnit_det _).mpr hu,(Matrix.isUnit_iff_isUnit_det _).mpr hv,fun x ↦ ?_⟩
  have eq : x=x 0 0 • E k 0 0+x 0 1 • E k 0 1+x 1 0 • E k 1 0+x 1 1 • E k 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E,Matrix.single]
  calc
    _ = x 0 0 • E k 0 0+x 0 1 • (a • E k 0 1)+x 1 0 • (b • E k 1 0)+x 1 1 • E k 1 1 := by
      conv_lhs => rw [eq]
      simp only [map_add,map_smul,fixed,up,lo]
    _ = _ := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [U,V,E,Matrix.single,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
      all_goals first | linear_combination -(x 0 0)*ab | ring

private theorem normalized (T : Mat k 2 →ₗ[k] Mat k 2) (pres : ∀ x, (T x).det=x.det)
    (fixed : ∀ i, T (E k i i)=E k i i) :
    ∃ (swap : Bool) (U V : Mat k 2), IsUnit U ∧ IsUnit V ∧ ∀ x,T x=U*(if swap then xᵀ else x)*V := by
  have diag (x : Mat k 2) : T x 0 0=x 0 0 ∧ T x 1 1=x 1 1 := by
    have p₀ := pres (x+E k 0 0)
    have p₁ := pres (x+E k 1 1)
    have p := pres x
    rw [map_add,fixed] at p₀ p₁
    simp only [Matrix.det_fin_two,Matrix.add_apply,E,Matrix.single,Matrix.of_apply] at p₀ p₁ p
    norm_num at p₀ p₁
    exact ⟨by linear_combination p₁-p,by linear_combination p₀-p⟩
  let A := T (E k 0 1)
  let B := T (E k 1 0)
  have da : A 0 0=0 ∧ A 1 1=0 := by simpa [A,E,Matrix.single] using diag (E k 0 1)
  have db : B 0 0=0 ∧ B 1 1=0 := by simpa [B,E,Matrix.single] using diag (E k 1 0)
  have za : A 0 1*A 1 0=0 := by
    have h := pres (E k 0 1)
    change A.det=_ at h
    simpa [Matrix.det_fin_two,da.1,da.2,E,Matrix.single] using h
  have zb : B 0 1*B 1 0=0 := by
    have h := pres (E k 1 0)
    change B.det=_ at h
    simpa [Matrix.det_fin_two,db.1,db.2,E,Matrix.single] using h
  have cross : A 0 1*B 1 0+B 0 1*A 1 0=1 := by
    have h := pres (E k 0 1+E k 1 0)
    rw [map_add] at h
    change (A+B).det=_ at h
    simp [Matrix.det_fin_two,da.1,da.2,db.1,db.2,E,Matrix.single] at h
    linear_combination h-za-zb
  have corner (M : Mat k 2) (z : M 0 0=0 ∧ M 1 1=0) :
      (M 1 0=0 → M=M 0 1 • E k 0 1) ∧ (M 0 1=0 → M=M 1 0 • E k 1 0) := by
    constructor <;> intro zero <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [E,Matrix.single,z.1,z.2,zero]
  rcases mul_eq_zero.mp za with ua | la
  · have inv : B 0 1*A 1 0=1 := by simpa [ua] using cross
    have nz := left_ne_zero_of_mul (inv.trans_ne one_ne_zero)
    have lb := (mul_eq_zero.mp zb).resolve_left nz
    let σ := transposeLinearEquiv (Fin 2) (Fin 2) k k
    let T' := T.comp σ.toLinearMap
    have tr (i j : Fin 2) : σ (E k i j)=E k j i := Matrix.transpose_single ..
    obtain ⟨U,V,hu,hv,val⟩ := diagonal_conjugation T' (fun i ↦ by
      change T (σ (E k i i))=_; rw [tr,fixed]) _ _ inv
      (by change T (σ (E k 0 1))=_; rw [tr]; exact (corner B db).1 lb)
      (by change T (σ (E k 1 0))=_; rw [tr]; exact (corner A da).2 ua)
    exact ⟨true,U,V,hu,hv,fun x ↦ by simpa [T',σ] using val xᵀ⟩
  · have inv : A 0 1*B 1 0=1 := by simpa [la] using cross
    have nz := right_ne_zero_of_mul (inv.trans_ne one_ne_zero)
    have ub := (mul_eq_zero.mp zb).resolve_right nz
    obtain ⟨U,V,hu,hv,val⟩ := diagonal_conjugation T fixed _ _ inv ((corner A da).1 la) ((corner B db).2 ub)
    exact ⟨false,U,V,hu,hv,val⟩

/-- Every linear preserver of the ordinary two-by-two determinant acts
by left and right basis changes, possibly interchanging rows and columns.
Bijectivity follows from the conclusion and is not assumed. -/
theorem determinantPreserver (T : Mat k 2 →ₗ[k] Mat k 2) (pres : ∀ x, (T x).det=x.det) :
    ∃ (swap : Bool) (U V : Mat k 2), IsUnit U ∧ IsUnit V ∧ ∀ x,T x=U*(if swap then xᵀ else x)*V := by
  obtain ⟨P,Q,S,hP,hQ,frame,fixed,val⟩ := diagonal_frames T pres
  obtain ⟨s,U,V,hU,hV,aligned⟩ := normalized S val fixed
  exact ⟨s,P*U,V*Q,hP.mul hU,hV.mul hQ,fun x ↦ by rw [frame,aligned]; simp only [Matrix.mul_assoc]⟩

end SplitQuadric
end DimensionGrowth
