/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A binary quadratic form on the kernel of a ternary covector. Its
discriminant can be computed from the coefficients in the original
frame without dividing by any coordinate of the covector. -/

@[expose] public noncomputable section
open Matrix
namespace DimensionGrowth

def binaryComplementPair : Fin 3 → Fin 2 → Fin 3 := ![![1,2],![0,2],![0,1]]

private theorem pair00 : binaryComplementPair 0 0 = 1 := rfl
private theorem pair01 : binaryComplementPair 0 1 = 2 := rfl
private theorem pair10 : binaryComplementPair 1 0 = 0 := rfl
private theorem pair11 : binaryComplementPair 1 1 = 2 := rfl
private theorem pair20 : binaryComplementPair 2 0 = 0 := rfl
private theorem pair21 : binaryComplementPair 2 1 = 1 := rfl

/-- The quadratic expression in the hyperplane normal and the two-by-two
minors of the bilinear form. -/
def binaryBorder {k : Type*} [CommRing k] (a : Fin 3 → k) (M : Matrix (Fin 3) (Fin 3) k) : k :=
  ∑ i, ∑ j, (-1:k)^(i.val+j.val) * a i * a j *
    (M.submatrix (binaryComplementPair i) (binaryComplementPair j)).det

private def tangentPair {k : Type*} [CommRing k] (a : Fin 3 → k) (i : Fin 3) :
    Matrix (Fin 3) (Fin 2) k :=
  Matrix.of (fun j l ↦ a i * (if j = binaryComplementPair i l then 1 else 0) -
    a (binaryComplementPair i l) * (if j = i then 1 else 0))

private theorem tangentPair_zero {k : Type*} [CommRing k] (a : Fin 3 → k) (i : Fin 3) (j : Fin 2) :
    a ⬝ᵥ (tangentPair a i).col j = 0 := by
  change (∑ l, a l * (a i * (if l = binaryComplementPair i j then 1 else 0) -
    a (binaryComplementPair i j) * (if l = i then 1 else 0))) = 0
  simp only [mul_sub,
    mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

set_option maxRecDepth 4096 in
private theorem border_tangent_det {k : Type*} [CommRing k] (a : Fin 3 → k)
    (M : Matrix (Fin 3) (Fin 3) k) (i : Fin 3) :
    ((tangentPair a i)ᵀ * M * tangentPair a i).det = a i^2 * binaryBorder a M := by
  fin_cases i <;> simp only [binaryBorder, tangentPair, Matrix.det_fin_two,Matrix.mul_apply,
    Fin.sum_univ_three,Matrix.of_apply,Matrix.transpose_apply,Matrix.submatrix_apply,
    pair00,pair01,pair10,pair11,pair20,pair21,Fin.isValue] <;> norm_num [pair00,pair01,pair10,pair11,pair20,pair21,Fin.isValue] <;>
    ring!

set_option maxRecDepth 4096 in
private theorem projected_tangent_det {k : Type*} [CommRing k] (a : Fin 3 → k)
    (B : Matrix (Fin 2) (Fin 3) k) (i : Fin 3) :
    (B * tangentPair a i).det^2 = a i^2 * (Matrix.of (Fin.cons a B.row)).det^2 := by
  have row0 (j) : Matrix.of (Fin.cons a B.row) (0:Fin 3) j = a j := rfl
  have row1 (j) : Matrix.of (Fin.cons a B.row) (1:Fin 3) j = B 0 j := rfl
  have row2 (j) : Matrix.of (Fin.cons a B.row) (2:Fin 3) j = B 1 j := rfl
  rw [Matrix.det_fin_three (Matrix.of (Fin.cons a B.row))]
  simp only [row0,row1,row2]
  fin_cases i <;> simp only [tangentPair,Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_three,
    Matrix.of_apply,Fin.isValue] <;> norm_num [pair00,pair01,pair10,pair11,pair20,pair21,Fin.isValue] <;>
    ring!

/-- A choice-independent bordered determinant formula. The two independent
coordinates on the hyperplane and the scalar level come from the given
restriction. Both the zero normal and vanishing minors are allowed. -/
theorem binaryBorder_of_restriction {k : Type*} [Field k] (a : Fin 3 → k) (p : k)
    (M : Matrix (Fin 3) (Fin 3) k) (Q : Matrix (Fin 2) (Fin 2) k)
    (B : Matrix (Fin 2) (Fin 3) k)
    (restrict : ∀ x y : Fin 3 → k, a ⬝ᵥ x = 0 → a ⬝ᵥ y = 0 →
      x ⬝ᵥ M *ᵥ y = p * ((B *ᵥ x) ⬝ᵥ Q *ᵥ (B *ᵥ y))) :
    binaryBorder a M = p^2 * Q.det * (Matrix.of (Fin.cons a B.row)).det^2 := by
  classical
  by_cases za : a = 0
  · subst a
    have zero : (Matrix.of (Fin.cons (0 : Fin 3 → k) B.row)).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero 0 (fun j ↦ rfl)
    simp [binaryBorder,zero]
  obtain ⟨i,ne⟩ := Function.ne_iff.mp za
  change a i ≠ 0 at ne
  let X := tangentPair a i
  have eq : Xᵀ * M * X = p • ((B*X)ᵀ * Q * (B*X)) := by
    ext j l
    have h := restrict (X.col j) (X.col l) (tangentPair_zero a i j) (tangentPair_zero a i l)
    rw [Matrix.mul_assoc Xᵀ M X, Matrix.smul_apply, Matrix.mul_assoc (B*X)ᵀ Q (B*X)]
    change X.col j ⬝ᵥ M *ᵥ X.col l = p * ((B*X).col j ⬝ᵥ Q *ᵥ (B*X).col l)
    simpa only [col_mul_eq_mulVec_col] using h
  apply mul_left_cancel₀ (pow_ne_zero 2 ne)
  rw [← border_tangent_det a M i]
  change (Xᵀ * M * X).det = _
  rw [eq, Matrix.det_smul,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Fintype.card_fin]
  have value := projected_tangent_det a B i
  change (B*X).det^2 = _ at value
  linear_combination p^2 * Q.det * value

end DimensionGrowth
