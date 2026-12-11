/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRankTwoMembers
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import Mathlib.Algebra.MvPolynomial.Funext

/-! Irreducibility of the actual transverse quadric on independent
columns, including singular quadrics of rank at least three. -/

public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth
variable {k : Type} [Field k] {n s : ℕ}

theorem flagFrameQuadric_homogeneous (Q : Mat k n) : (flagFrameQuadric Q).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ ↦ (isHomogeneous_X k i).mul
    (show (∑ j, C (Q i j)*X j : Poly k n).IsHomogeneous 1 from
      IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X (Q i j) j)

theorem flagFrameQuadric_effective [NeZero (2:k)] [Infinite k] (Q : Mat k n) (sym : Q.IsSymm) :
    effective (flagFrameQuadric Q) = Q.rank := by
  let M := quadricHessian k n (flagFrameQuadric Q)
  have h := flagFrameQuadric_homogeneous Q
  obtain ⟨symM,_,values⟩ := quadricHessian_spec h
  have diag (x : Vec k n) : quad M x = 2*quad Q x := (values x).trans (by rw [flagFrameQuadric_eval])
  have bil (v w : Vec k n) : dot v (M *ᵥ w) = 2 * dot v (Q *ᵥ w) := by
    have first := Pencil.quad_expand M symM v w 1
    have second := Pencil.quad_expand Q sym v w 1
    simp only [one_smul,one_pow,one_mul,mul_one] at first second
    rw [diag,diag,diag] at first
    apply mul_left_cancel₀ (NeZero.ne (2:k))
    linear_combination 2*second - first
  have eq : M = (2:k) • Q := by
    ext i j
    simpa [dot,Pi.single_apply,ite_mul,smul_eq_mul] using bil (Pi.single i 1) (Pi.single j 1)
  rw [← quadricHessian_rank_effective h]
  change M.rank = _
  rw [eq,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (NeZero.ne (2:k)))]

theorem quadric_irreducible_of_effective [Infinite k] {P : Poly k n} (hom : P.IsHomogeneous 2)
    (rank : 3 ≤ effective P) : Irreducible P := by
  have nz : P ≠ 0 := by
    rintro rfl
    have zero := quadricHessian_rank_effective hom
    rw [map_zero,Matrix.rank_zero] at zero
    omega
  by_contra red
  obtain ⟨a,b,_,_,factor,_⟩ := rankTwoQuadric_distinctFactors hom nz red (by omega)
  let L : Vec k n →ₗ[k] Vec k 2 := LinearMap.pi ![dotProductEquiv k _ a,dotProductEquiv k _ b]
  let f : Poly k 2 := X 0 * X 1
  have lift : linearPullback L f = P := by
    apply MvPolynomial.funext
    intro x
    rw [eval_linearPullback,factor]
    simp [f,L,linForm,dotProduct]
  have small := effective_pullback_le L f
  rw [lift] at small
  omega

theorem flagFrameQuadric_restriction_irreducible [Infinite k] [NeZero (2:k)] (Q : Mat k n) (sym : Q.IsSymm)
    (M : Matrix (Fin n) (Fin s) k) (high : 3 ≤ (Mᵀ*Q*M).rank) :
    Irreducible (linearPullback M.mulVecLin (flagFrameQuadric Q)) := by
  have form : linearPullback M.mulVecLin (flagFrameQuadric Q) = flagFrameQuadric (Mᵀ*Q*M) := by
    apply MvPolynomial.funext
    intro x
    rw [eval_linearPullback,flagFrameQuadric_eval,flagFrameQuadric_eval]
    change (M *ᵥ x) ⬝ᵥ Q *ᵥ (M *ᵥ x) = x ⬝ᵥ (Mᵀ*Q*M) *ᵥ x
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_transpose_mulVec]
    exact dotProduct_comm _ _
  rw [form]
  apply quadric_irreducible_of_effective (flagFrameQuadric_homogeneous _)
  rwa [flagFrameQuadric_effective _ (by simp [Matrix.IsSymm,transpose_mul,sym.eq,Matrix.mul_assoc])]

end DimensionGrowth
