/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Analytic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-! The Jacobian of the three free outputs of the moving eight-variable
model. Its determinant has slope `-2 H(t)` in the free coordinate `ξ`.
The regular pencil and this Jacobian have a common nonsingular point. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type*} [Field k]

/-- Rows are the derivatives of `t₀ ξ + b₀(t)`, `t₁ ξ + b₁(t)` and
`H(t)` in the order `t₀, t₁, ξ`. -/
def movingEightOutputJacobian (b : Fin 2 → Poly k 2) (H : Poly k 2) (t : Vec k 2) (ξ : k) : Mat k 3 :=
  !![ξ + eval t (pderiv 0 (b 0)), eval t (pderiv 1 (b 0)), t 0;
    eval t (pderiv 0 (b 1)), ξ + eval t (pderiv 1 (b 1)), t 1;
    eval t (pderiv 0 H), eval t (pderiv 1 H), 0]

/-- The free outputs as polynomials on the three source coordinates. -/
def movingEightOutputPolynomials (b : Fin 2 → Poly k 2) (H : Poly k 2) : Fin 3 → Poly k 3 :=
  ![X 0 * X 2 + rename Fin.castSucc (b 0), X 1 * X 2 + rename Fin.castSucc (b 1), rename Fin.castSucc H]

/-- Identification with the polynomial Jacobian, including the derivative
in the third coordinate which the binary polynomials omit. -/
theorem movingEightOutputJacobian_eq_jacobian (b : Fin 2 → Poly k 2) (H : Poly k 2) (t : Vec k 2) (ξ : k) :
    movingEightOutputJacobian b H t ξ = jacobian (movingEightOutputPolynomials b H) ![t 0,t 1,ξ] := by
  have left (Q : Poly k 2) : pderiv 0 (rename Fin.castSucc Q) = rename Fin.castSucc (pderiv 0 Q) :=
    pderiv_rename (Fin.castSucc_injective _) (0 : Fin 2) Q
  have right (Q : Poly k 2) : pderiv 1 (rename Fin.castSucc Q) = rename Fin.castSucc (pderiv 1 Q) :=
    pderiv_rename (Fin.castSucc_injective _) (1 : Fin 2) Q
  have tail (Q : Poly k 2) : pderiv 2 (rename Fin.castSucc Q) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro mem
    obtain ⟨i,_,eq⟩ := mem_vars_rename Fin.castSucc Q mem
    exact Fin.castSucc_ne_last i eq
  have coords : ![t 0,t 1,ξ] ∘ Fin.castSucc = t := by funext i; fin_cases i <;> rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [movingEightOutputJacobian,movingEightOutputPolynomials,jacobian,pderiv_X,
      left,right,tail,eval_rename,coords]

/-- The differential of the free outputs in the direction `(s,r)`. -/
theorem movingEightOutputJacobian_mulVec (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (t : Vec k 2) (ξ : k) (s : Vec k 2) (r : k) :
    movingEightOutputJacobian b H t ξ *ᵥ ![s 0,s 1,r] =
      ![ξ*s 0 + t 0*r + ∑ j,eval t (pderiv j (b 0))*s j,
        ξ*s 1 + t 1*r + ∑ j,eval t (pderiv j (b 1))*s j,
        ∑ j,eval t (pderiv j H)*s j] := by
  funext i
  fin_cases i <;> simp [movingEightOutputJacobian,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Fin.sum_univ_two] <;> ring

theorem movingEightOutputJacobian_det (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hom : H.IsHomogeneous 2) (t : Vec k 2) (ξ : k) :
    (movingEightOutputJacobian b H t ξ).det = (movingEightOutputJacobian b H t 0).det - 2 * eval t H * ξ := by
  have euler := congrArg (eval t) hom.sum_X_mul_pderiv
  simp [Fin.sum_univ_two,nsmul_eq_mul] at euler
  simp [movingEightOutputJacobian,Matrix.det_fin_three]
  linear_combination -ξ * euler

/-- On a regular binary pencil the three derivatives have full rank at a
single point with invertible pencil member, for arbitrary binary polynomials `b`. -/
theorem movingEight_jacobianWitness [CharZero k] (P : Pencil k 2) (reg : P.regular)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (hom : H.IsHomogeneous 2) (nz : H ≠ 0) :
    ∃ (t : Vec k 2) (ξ : k), (P.matrix t).det ≠ 0 ∧ (movingEightOutputJacobian b H t ξ).det ≠ 0 := by
  classical
  let D := (pencilPolynomial P).det
  have evalD (t : Vec k 2) : eval t D = (P.matrix t).det := by
    have matrix_eq : (eval t).mapMatrix (pencilPolynomial P) = P.matrix t := by
      ext i j
      simp [RingHom.mapMatrix_apply,pencilPolynomial,Pencil.matrix,smul_eq_mul]
    exact (RingHom.map_det _ _).trans (congrArg Matrix.det matrix_eq)
  obtain ⟨u,hu⟩ := reg
  have nd : D ≠ 0 := fun h ↦ hu ((evalD u).symm.trans (h ▸ map_zero _))
  obtain ⟨t,ht⟩ : ∃ t : Vec k 2, eval t (D*H) ≠ 0 := by
    by_contra! vanish
    exact mul_ne_zero nd nz (MvPolynomial.funext fun t ↦ (vanish t).trans (map_zero _).symm)
  rw [map_mul,evalD] at ht
  have pencil := left_ne_zero_of_mul ht
  by_cases zero : (movingEightOutputJacobian b H t 0).det = 0
  · refine ⟨t,1,pencil,?_⟩
    rw [movingEightOutputJacobian_det b H hom,zero,zero_sub,mul_one]
    exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (right_ne_zero_of_mul ht))
  · exact ⟨t,0,pencil,zero⟩

end DimensionGrowth
