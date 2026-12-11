/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes

/-! Hessian rank under a surjective presentation of a cubic. All
polars are taken at the specified original displacement. -/

public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {m n : ℕ}

private theorem secondPolarValue {F : Poly k n} (hom : F.IsHomogeneous 3) (h u v : Vec k n) :
    eval h (polar (polar F v) u) = u ⬝ᵥ (hessian F h) *ᵥ v := by
  rw [eval_polar_eq_dot_gradient]
  apply congrArg (u ⬝ᵥ ·)
  have rows := (quadricHessian_spec (cubicPolar_homogeneous hom v)).2.1
  rw [cubicHessian_mul_swap hom,←cubicHessianMap_apply hom]
  ext i
  change eval h (pderiv i (polar F v))=_
  rw [rows]
  simp [linForm,Matrix.mulVec,dotProduct]
  rfl

/-- The cubic Hessian at a displacement is a bilinear form pulled
back by the very same coordinate map as the cubic. -/
theorem cubicHessian_linearPullback (L : Vec k n →ₗ[k] Vec k m)
    {G : Poly k m} (hom : G.IsHomogeneous 3) (h : Vec k n) :
    hessian (linearPullback L G) h = L.toMatrix'ᵀ*(hessian G (L h)*L.toMatrix') := by
  have gram (u v : Vec k n) : u ⬝ᵥ (L.toMatrix'ᵀ*(hessian G (L h)*L.toMatrix')) *ᵥ v =
      L u ⬝ᵥ hessian G (L h) *ᵥ L v := by
    rw [←mulVec_mulVec,←mulVec_mulVec,Matrix.dotProduct_mulVec,vecMul_transpose]
    simp only [LinearMap.toMatrix'_mulVec]
  have pair (u v : Vec k n) : u ⬝ᵥ (hessian (linearPullback L G) h) *ᵥ v =
      u ⬝ᵥ (L.toMatrix'ᵀ*(hessian G (L h)*L.toMatrix')) *ᵥ v := by
    rw [←secondPolarValue (homogeneous_linearPullback L hom),polar_linearPullback,polar_linearPullback,
      eval_linearPullback,secondPolarValue hom,gram]
  ext i j
  simpa using pair (Pi.single i 1) (Pi.single j 1)

/-- Pullback by a surjective linear map leaves the Hessian rank
unchanged, including when the original cubic has vertex directions. -/
theorem cubicHessian_rank_surjectivePullback (L : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective L)
    {G : Poly k m} (hom : G.IsHomogeneous 3) (h : Vec k n) :
    (hessian (linearPullback L G) h).rank=(hessian G (L h)).rank := by
  obtain ⟨R,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let M := hessian G (L h)
  let A := L.toMatrix'
  let B := R.toMatrix'
  have split : A*B=1 := by
    change L.toMatrix'*R.toMatrix'=1
    rw [←LinearMap.toMatrix'_comp,right,LinearMap.toMatrix'_id]
  have recover : Bᵀ*((Aᵀ*(M*A))*B)=M := calc
    _ = (A*B)ᵀ*(M*(A*B)) := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = M := by rw [split,Matrix.transpose_one,mul_one,one_mul]
  rw [cubicHessian_linearPullback L hom]
  change (Aᵀ*(M*A)).rank=M.rank
  refine le_antisymm ((rank_mul_le_right ..).trans (rank_mul_le_left ..)) ?_
  exact (congrArg Matrix.rank recover.symm).trans_le ((rank_mul_le_right ..).trans (rank_mul_le_left ..))

end DimensionGrowth
