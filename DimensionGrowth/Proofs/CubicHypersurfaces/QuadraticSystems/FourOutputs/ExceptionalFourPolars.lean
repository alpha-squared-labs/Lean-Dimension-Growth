/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourNormal
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeDisplacements

/-! Explicit mixed-block ranks and the critical hyperplane restriction
for opposite scalar pairs in the exceptional four-output presentation. -/
public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth.ExceptionalFour
variable {k : Type} [Field k]

theorem jacobian_eq (p : Vec k 4) : jacobian (forms k) p =
    !![2*p 0,0,0,0; 0,2*p 1,0,0; 0,p 2,p 1,0; 0,p 3,0,p 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jacobian,forms,Derivation.leibniz,pderiv_X,smul_eq_mul]

theorem rank_three_of_y [NeZero (2:k)] (p : Vec k 4) (ny : p 1 ≠ 0) :
    3 ≤ (jacobian (forms k) p).rank := by
  let J := jacobian (forms k) p
  let r : Fin 3 → Fin 4 := ![1,2,3]
  have unit : (J.submatrix r r).det≠0 := by
    rw [det_fin_three]
    simp [J,r,jacobian_eq,submatrix_apply,ny,NeZero.ne (2:k)]
  simpa only [rank_of_det_ne_zero unit,Fintype.card_fin] using J.rank_submatrix_le r r

theorem rank_two_of_x [NeZero (2:k)] (p : Vec k 4) (nx : p 0 ≠ 0) (tail : p 2≠0 ∨ p 3≠0) :
    2 ≤ (jacobian (forms k) p).rank := by
  let J := jacobian (forms k) p
  let s : Fin 2 → Fin 4 := ![0,1]
  have get (r : Fin 2 → Fin 4) (unit : (J.submatrix r s).det ≠ 0) : 2 ≤ J.rank := by
    simpa only [rank_of_det_ne_zero unit,Fintype.card_fin] using J.rank_submatrix_le r s
  rcases tail with nz | nw
  · exact get ![0,2] (by rw [det_fin_two]; simp [J,s,jacobian_eq,submatrix_apply,nx,nz,NeZero.ne (2:k)])
  · exact get ![0,3] (by rw [det_fin_two]; simp [J,s,jacobian_eq,submatrix_apply,nx,nw,NeZero.ne (2:k)])

/-- The general base point determines its normal hyperplane intrinsically
as the kernel of the actual differential. -/
theorem base_kernel (p : Vec k 4) (hx : p 0=0) (hy : p 1=0) (tail : p 2≠0 ∨ p 3≠0) :
    jacobian (forms k) p ≠ 0 ∧ ∀ t, t ∈ (jacobian (forms k) p).mulVecLin.ker ↔ t 1=0 := by
  constructor
  · intro zero
    rcases tail with nz | nw
    · exact nz (by simpa [jacobian_eq] using congrArg (fun J : Mat k 4 ↦ J 2 1) zero)
    · exact nw (by simpa [jacobian_eq] using congrArg (fun J : Mat k 4 ↦ J 3 1) zero)
  intro t
  change (jacobian (forms k) p) *ᵥ t=0 ↔ t 1=0
  rw [jacobian_eq]
  constructor
  · intro zero
    rcases tail with nz | nw
    · simpa [mulVec,dotProduct,Fin.sum_univ_four,hy,nz] using congrFun zero 2
    · simpa [mulVec,dotProduct,Fin.sum_univ_four,hy,nw] using congrFun zero 3
  · intro zero
    funext i
    fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_four,hx,hy,zero]

variable [Infinite k] [NeZero (2:k)] {n : ℕ} {F : Poly k n}
variable (hom : F.IsHomogeneous 3) (C : Poly k 4) (hC : C.IsHomogeneous 3)
    (e : Vec k n ≃ₗ[k] (Vec k 4 × Vec k 4))
    (form : ∀ h, eval h F=dot (e h).1 (output (e h).2)+eval (e h).2 C)
include hom hC form

theorem hessian_bounds (h : Vec k n) :
    ((e h).2 1 ≠ 0 → 6 ≤ (hessian F h).rank) ∧
    ((e h).2 0 ≠ 0 → ((e h).2 2 ≠ 0 ∨ (e h).2 3 ≠ 0) → 4 ≤ (hessian F h).rank) := by
  have mixed := normalModel_displacementCrossRank (normal C hC) F hom e
    (fun x ↦ by rw [normal_value]; exact form x) h
  change 2*(jacobian (forms k) (e h).2).rank ≤ (hessian F h).rank at mixed
  exact ⟨fun ny ↦ (Nat.mul_le_mul_left 2 (rank_three_of_y _ ny)).trans mixed,
    fun nx nz ↦ (Nat.mul_le_mul_left 2 (rank_two_of_x _ nx nz)).trans mixed⟩

/-- A polar of rank at most two on the binary displacement axis forces
the derivative of the residual cubic to equal a specified multiple of
the first square everywhere on the endpoint hyperplane. -/
theorem lowHessian_base_restriction (h : Vec k n)
    (hx : (e h).2 0=0) (hy : (e h).2 1=0) (tail : (e h).2 2≠0 ∨ (e h).2 3≠0)
    (low : (hessian F h).rank≤2) (t : Vec k 4) (on : t 1=0) :
    eval t (polar C (e h).2)+(e h).1 0*t 0^2=0 := by
  obtain ⟨nz,ker⟩ := base_kernel (e h).2 hx hy tail
  have van := normalModel_lowHessian_restriction (normal C hC) F hom e
    (fun x ↦ by rw [normal_value]; exact form x) h nz low t ((ker t).mpr on)
  rw [normal_value] at van
  simpa [dot,output,Fin.sum_univ_four,on,normal] using van

end DimensionGrowth.ExceptionalFour
