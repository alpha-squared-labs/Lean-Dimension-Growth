/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinarySectionDiscriminant
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A bordered determinant for an arbitrary rank on a common kernel.
The formula uses every ordered Plücker coordinate and preserves its
value when some chosen columns repeat. -/

@[expose] public noncomputable section
open Matrix
namespace DimensionGrowth

variable {k α β ν : Type} [Field k] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ν] [DecidableEq ν]

/-- Additions from either side of the row space of the border leave its
determinant unchanged. -/
private theorem border_shear (W : Matrix α ν k) (M : Matrix ν ν k)
    (U : Matrix ν α k) (V : Matrix α ν k) :
    (fromBlocks 0 W Wᵀ (M + U*W + Wᵀ*V)).det = (fromBlocks 0 W Wᵀ M).det := by
  let P : Matrix (α ⊕ ν) (α ⊕ ν) k := fromBlocks 1 0 U 1
  let S : Matrix (α ⊕ ν) (α ⊕ ν) k := fromBlocks 1 V 0 1
  have eq : fromBlocks 0 W Wᵀ (M + U*W + Wᵀ*V) = P * fromBlocks 0 W Wᵀ M * S := by
    simp [P,S,fromBlocks_multiply,add_comm,add_assoc]
  rw [eq,det_mul,det_mul]
  simp [P,S,det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁]

/-- A bilinear form vanishing on the common kernel in both arguments
is a sum of two matrices factoring through its defining rows. -/
private theorem kernel_pair_factor (W : Matrix α ν k) (sur : Function.Surjective W.mulVec)
    (M : Matrix ν ν k) (van : ∀ x y : ν → k, W *ᵥ x = 0 → W *ᵥ y = 0 → x ⬝ᵥ M *ᵥ y = 0) :
    ∃ (U : Matrix ν α k) (V : Matrix α ν k), M = U*W + Wᵀ*V := by
  obtain ⟨T,right⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp sur
  let E : Matrix ν ν k := 1-T*W
  have zero : W*E = 0 := by simp [E,Matrix.mul_sub,← Matrix.mul_assoc,right]
  have col (i : ν) : W *ᵥ E.col i = 0 := by
    rw [← col_mul_eq_mulVec_col,zero]; rfl
  have residual : Eᵀ*M*E = 0 := by
    ext i j
    rw [Matrix.mul_assoc]
    exact van (E.col i) (E.col j) (col i) (col j)
  have other : M*E = Wᵀ*(Tᵀ*(M*E)) := by
    apply sub_eq_zero.mp
    rw [Matrix.mul_assoc] at residual
    change (1 - T*W)ᵀ*(M*E) = 0 at residual
    simpa only [Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_mul,Matrix.sub_mul,
      Matrix.one_mul,Matrix.mul_assoc] using residual
  refine ⟨M*T,Tᵀ*(M*E),?_⟩
  calc M = M*(T*W+E) := by simp [E]
       _ = (M*T)*W + M*E := by rw [Matrix.mul_add,Matrix.mul_assoc]
       _ = _ := by rw [← other]

/-- The determinant of the permutation interchanging equal blocks. -/
def flagBorderUnit (k α : Type) [Field k] [Fintype α] [DecidableEq α] : k :=
  (fromBlocks (0 : Matrix α α k) (1 : Matrix α α k) (1 : Matrix α α k) 0).det

theorem flagBorderUnit_ne_zero (k α : Type) [Field k] [Fintype α] [DecidableEq α] :
    flagBorderUnit k α ≠ 0 := by
  let G := fromBlocks (0 : Matrix α α k) (1 : Matrix α α k) (1 : Matrix α α k) 0
  have square : G*G = 1 := by simp [G,fromBlocks_multiply]
  have det := congrArg Matrix.det square
  rw [Matrix.det_mul,Matrix.det_one] at det
  exact left_ne_zero_of_mul_eq_one det

private def borderModel (Q : Matrix β β k) : Matrix (α ⊕ (α ⊕ β)) (α ⊕ (α ⊕ β)) k :=
  fromBlocks 0 (fromCols 1 0) (fromRows 1 0) (fromBlocks 0 0 0 Q)

private theorem borderModel_det (Q : Matrix β β k) :
    (borderModel (α := α) Q).det = flagBorderUnit k α * Q.det := by
  let e := (Equiv.sumAssoc α α β).symm
  let I : Matrix α α k := 1
  let N := fromBlocks (fromBlocks 0 I I 0) 0 0 Q
  have eq : borderModel (α := α) Q = N.submatrix e e := by
    ext (i | i | i) (j | j | j) <;> rfl
  rw [eq,Matrix.det_submatrix_equiv_self]
  exact det_fromBlocks_zero₂₁ ..

private theorem borderModel_pull (W : Matrix α (α ⊕ β) k) (B : Matrix β (α ⊕ β) k)
    (Q : Matrix β β k) :
    (fromBlocks 0 W Wᵀ (Bᵀ*Q*B)).det =
      flagBorderUnit k α * Q.det * (fromRows W B).det^2 := by
  let P := fromRows W B
  let Z : Matrix (α ⊕ (α ⊕ β)) (α ⊕ (α ⊕ β)) k := fromBlocks 1 0 0 P
  have eq : fromBlocks 0 W Wᵀ (Bᵀ*Q*B) = Zᵀ*borderModel Q*Z := by
    simp [Z,P,borderModel,fromBlocks_transpose,fromBlocks_multiply,transpose_fromRows,
      fromCols_mul_fromBlocks,fromCols_mul_fromRows]
  rw [eq,det_mul,det_mul,det_transpose,borderModel_det]
  simp [Z,P,det_fromBlocks_zero₂₁]
  ring

/-- With `W` the ambient normals and `B` coordinates on the residual
quotient, the bordered restriction equals a square of the full original
Plücker coordinate times the discriminant and the scalar to its rank. -/
theorem transverseFlag_border_identity (W : Matrix α ν k) (sur : Function.Surjective W.mulVec)
    (B : Matrix β ν k) (Q : Matrix β β k) (M : Matrix ν ν k) (t : k)
    (restrict : ∀ x y : ν → k, W *ᵥ x = 0 → W *ᵥ y = 0 →
      x ⬝ᵥ M *ᵥ y = t*((B *ᵥ x) ⬝ᵥ Q *ᵥ (B *ᵥ y)))
    (c : α ⊕ β → ν) :
    let A := W.submatrix id c
    (fromBlocks 0 A Aᵀ (M.submatrix c c)).det =
      flagBorderUnit k α * Q.det * t^Fintype.card β * (rowMinor (fromRows W B) c)^2 := by
  classical
  let D := t • Q
  let N := Bᵀ*D*B
  have pull (x y : ν → k) : x ⬝ᵥ N *ᵥ y = t*((B *ᵥ x) ⬝ᵥ Q *ᵥ (B *ᵥ y)) := by
    simp only [N,D,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,
      Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  obtain ⟨U,V,decomp⟩ := kernel_pair_factor W sur (M-N) fun x y hx hy ↦ by
    rw [Matrix.sub_mulVec,dotProduct_sub,restrict x y hx hy,pull,sub_self]
  let A := W.submatrix id c
  let T := B.submatrix id c
  have part : M.submatrix c c = Tᵀ*D*T + U.submatrix c id*A + Aᵀ*V.submatrix id c := by
    have eq : M = N + U*W + Wᵀ*V := (sub_eq_iff_eq_add.mp decomp).trans (by abel)
    rw [eq]
    rfl
  change (fromBlocks 0 A Aᵀ (M.submatrix c c)).det = _
  rw [part,border_shear,borderModel_pull,show D = _ from rfl,Matrix.det_smul]
  have minor : (fromRows A T).det = rowMinor (fromRows W B) c := by
    apply congrArg Matrix.det
    ext (i | i) j <;> rfl
  rw [minor]
  ring

end DimensionGrowth
