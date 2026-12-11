/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.Module

/-! Integer rows for a rational subspace with bounded homogeneous Plücker
coordinates. A basis of the integer span of the columns removes the common
divisor of the maximal minors. -/

@[expose] public noncomputable section
open Module Matrix
open scoped BigOperators

namespace DimensionGrowth

variable {I J L R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- Maximal minor with the indicated ordered columns. -/
def rowMinor (A : Matrix I J R) (c : I → J) : R := (A.submatrix id c).det

theorem rowMinor_mul_left (P : Matrix I I R) (A : Matrix I J R) (c : I → J) :
    rowMinor (P * A) c = P.det * rowMinor A c :=
  Matrix.det_mul P (A.submatrix id c)

/-- Expansion under a fixed change of ambient coordinates. Repeated column
choices give zero and may be kept in the index set. -/
theorem rowMinor_mul_right [Fintype J] (A : Matrix I J R) (T : Matrix J L R) (c : I → L) :
    rowMinor (A * T) c = ∑ f : I → J, (∏ i, T (f i) (c i)) * rowMinor A f := by
  classical
  have eq : ((A * T).submatrix id c).transpose = (T.submatrix id c).transpose * A.transpose := by
    ext i j
    change (∑ k, A j k * T k (c i)) = ∑ k, T k (c i) * A j k
    simp_rw [mul_comm]
  rw [rowMinor, ← Matrix.det_transpose, eq, Matrix.det_mul_eq_sum_prod_mul_det_submatrix]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  exact congrArg ((∏ i, T (f i) (c i)) * ·) (Matrix.det_transpose (A.submatrix id f))

theorem rowMinor_map {S : Type*} [CommRing S] (φ : R →+* S) (A : Matrix I J R) (c : I → J) :
    rowMinor (A.map φ) c = φ (rowMinor A c) := (φ.map_det (A.submatrix id c)).symm

/-- Both changes of column generators are integral: the columns of A
generate a free abelian group of full rank in the rational column space. -/
theorem rationalColumnBasis [Fintype J] (A : Matrix I J ℚ) (indep : LinearIndependent ℚ A.row) :
    ∃ (P : Matrix I I ℚ) (Z : Matrix I J ℤ) (T : Matrix J I ℤ),
      P.det ≠ 0 ∧ A = P * Z.map (Int.castRingHom ℚ) ∧ P = A * T.map (Int.castRingHom ℚ) := by
  classical
  let D := Submodule.span ℤ (Set.range A.col)
  let : Module.Finite ℤ D := Module.Finite.span_of_finite ℤ (Set.finite_range A.col)
  let b := Module.finBasis ℤ D
  let v (i : Fin (finrank ℤ D)) := (b i).val
  have hli : LinearIndependent ℚ v :=
    (b.linearIndependent.map' D.subtype D.ker_subtype).localization ℚ (nonZeroDivisors ℤ)
  have span : Submodule.span ℚ (Set.range v) = ⊤ := by
    have all : Submodule.span ℚ (Set.range A.col) = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [Matrix.finrank_span_range_col, indep.rank_matrix, finrank_fintype_fun_eq_card])
    apply top_unique
    rw [← all]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    let x : D := ⟨A.col j, Submodule.subset_span (Set.mem_range_self j)⟩
    have h := congrArg Subtype.val (b.sum_equivFun x)
    change (x.val : I → ℚ) ∈ _
    rw [← h]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
    exact (Submodule.span ℚ (Set.range v)).sum_mem fun i _ ↦
      (Submodule.span ℚ (Set.range v)).toAddSubgroup.zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  have card : Fintype.card (Fin (finrank ℤ D)) = Fintype.card I := by
    calc
      _ = finrank ℚ (Submodule.span ℚ (Set.range v)) := (finrank_span_eq_card hli).symm
      _ = _ := by rw [span, finrank_top, finrank_fintype_fun_eq_card]
  let B := b.reindex (Fintype.equivOfCardEq card)
  let P : Matrix I I ℚ := Matrix.of fun i j ↦ (B j).val i
  let x (j : J) : D := ⟨A.col j, Submodule.subset_span (Set.mem_range_self j)⟩
  let Z : Matrix I J ℤ := Matrix.of fun i j ↦ B.equivFun (x j) i
  choose t ht using fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℤ).mp (B i).property
  let T : Matrix J I ℤ := Matrix.of fun j i ↦ t i j
  have cols : LinearIndependent ℚ P.col :=
    (B.linearIndependent.map' D.subtype D.ker_subtype).localization ℚ (nonZeroDivisors ℤ)
  refine ⟨P, Z, T, ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_col_iff_isUnit.mp cols)).ne_zero, ?_, ?_⟩
  · ext i j
    have h := congrArg (fun u : D ↦ u.val i) (B.sum_equivFun (x j))
    simpa only [P, Z, x, Matrix.col_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom,
      Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Pi.intCast_apply, zsmul_eq_mul,
      mul_comm] using h.symm
  · ext i j
    have h := congrFun (ht j) i
    simpa only [P, T, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom,
      Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Pi.intCast_apply, zsmul_eq_mul, Matrix.col_apply, mul_comm] using h.symm

/-- From any integral representative of the rational Plücker point one
obtains integer rows with individual maximal minors bounded by the same H.
The invertible left factor preserves the rational row space. -/
theorem rationalIntegralFrame [Fintype J] (A : Matrix I J ℚ) (indep : LinearIndependent ℚ A.row)
    (a : ℚ) (ha : a ≠ 0) (H : ℝ)
    (bounded : ∀ c : I → J, ∃ z : ℤ, (z : ℚ) = a * rowMinor A c ∧ |(z : ℝ)| ≤ H) :
    ∃ (P : Matrix I I ℚ) (Z : Matrix I J ℤ), P.det ≠ 0 ∧ A = P * Z.map (Int.castRingHom ℚ) ∧
      ∀ c : I → J, |((rowMinor Z c : ℤ) : ℝ)| ≤ H := by
  classical
  obtain ⟨P, Z, T, hP, hZ, hT⟩ := rationalColumnBasis A indep
  choose y hy size using bounded
  let g : ℤ := ∑ f : I → J, (∏ i, T (f i) i) * y f
  have hg : (g : ℚ) = a * P.det := by
    rw [hT, show (A * T.map (Int.castRingHom ℚ)).det = rowMinor (A * T.map (Int.castRingHom ℚ)) id from rfl,
      rowMinor_mul_right, Finset.mul_sum]
    simp only [g, Int.cast_sum, Int.cast_mul, Int.cast_prod, hy, Matrix.map_apply,
      Int.coe_castRingHom, id_eq, mul_left_comm]
  have nonzero : g ≠ 0 := fun h ↦ (mul_ne_zero ha hP) (hg.symm.trans (by simp [h]))
  have one : (1 : ℝ) ≤ |(g : ℝ)| := by exact_mod_cast Int.one_le_abs nonzero
  refine ⟨P, Z, hP, hZ, ?_⟩
  intro c
  have eq : g * rowMinor Z c = y c := by
    apply (Int.cast_injective (α := ℚ))
    rw [Int.cast_mul, hg, hy, hZ, rowMinor_mul_left, rowMinor_map]
    exact mul_assoc ..
  calc
    |((rowMinor Z c : ℤ) : ℝ)| ≤ |(g : ℝ)| * |((rowMinor Z c : ℤ) : ℝ)| :=
      le_mul_of_one_le_left (abs_nonneg _) one
    _ = |(y c : ℝ)| := by rw [← abs_mul, ← Int.cast_mul, eq]
    _ ≤ H := size c

end DimensionGrowth
