/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.ResidualPencilSpecialization
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.ResidualPencilForms
import Mathlib.Algebra.MvPolynomial.Funext

/-! A cubic containing the coordinate space y=z=0 yields a symmetric
residual matrix over k[t]. Its entries have degree at most three,
independently of the coefficients and of the chosen coordinates. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- Membership in (y,z) gives two quadratic cofactors in the original
coordinates. Only the restriction to the vector base plane is required. -/
theorem cubic_coordinateBaseFactors [Infinite k] (j : Fin n) (F : Poly k (n+1)) (hom : F.IsHomogeneous 3)
    (van : ∀ x : Vec k (n+1), x j.castSucc = 0 → x (Fin.last n) = 0 → eval x F = 0) :
    ∃ G H : Poly k (n+1), G.IsHomogeneous 2 ∧ H.IsHomogeneous 2 ∧
      F = G * X j.castSucc + H * X (Fin.last n) := by
  classical
  let I : Ideal (Poly k (n+1)) := Ideal.span {X j.castSucc,X (Fin.last n)}
  let π := Ideal.Quotient.mkₐ k I
  let a (i : Fin (n+1)) : Poly k (n+1) := if i = j.castSucc ∨ i = Fin.last n then 0 else X i
  let P := aeval (R := k) a
  have zero : P F = 0 := MvPolynomial.funext fun x ↦ by
    change aeval (R := k) x (aeval a F) = eval x 0
    rw [comp_aeval_apply,MvPolynomial.aeval_eq_eval,map_zero]
    apply van
    · simp [a]
    · simp [a]
  have modI : π.comp P = π := by
    ext i
    change π (aeval a (X i)) = π (X i)
    rw [aeval_X]
    by_cases hit : i = j.castSucc ∨ i = Fin.last n
    · rw [show a i = 0 by simp [a,hit],map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by rcases hit with rfl | rfl <;> simp))).symm
    · rw [show a i = X i by simp [a,hit]]
  have mem : F ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (show π F = 0 from
    (DFunLike.congr_fun modI F).symm.trans (by change π (P F) = 0; rw [zero,map_zero]))
  obtain ⟨U,V,eq⟩ := Ideal.mem_span_pair.mp mem
  have top := congrArg (homogeneousComponent 3) eq
  rw [map_add,component_mul_form (isHomogeneous_X k j.castSucc),
    component_mul_form (isHomogeneous_X k (Fin.last n)),homogeneousComponent_eq_self hom] at top
  exact ⟨_,_,homogeneousComponent_isHomogeneous ..,homogeneousComponent_isHomogeneous ..,top.symm⟩

private theorem symmetricQuadric [CharZero k] {Q : Poly k n} (hom : Q.IsHomogeneous 2) :
    ∃ A : Mat k n, A.IsSymm ∧ ∀ x : Vec k n, eval x Q = x ⬝ᵥ (A *ᵥ x) := by
  obtain ⟨A,sym,_,value⟩ := quadric_gradient hom
  refine ⟨(2:k)⁻¹ • A,sym.smul _,fun x ↦ ?_⟩
  rw [Matrix.smul_mulVec,dotProduct_smul]
  change eval x Q = (2:k)⁻¹ * quad A x
  rw [value,inv_mul_cancel_left₀ (two_ne_zero : (2:k) ≠ 0)]

private theorem matrixProduct_degree {a b c r s : ℕ}
    (A : Matrix (Fin a) (Fin b) (Polynomial k)) (B : Matrix (Fin b) (Fin c) (Polynomial k))
    (ha : ∀ i j, (A i j).natDegree ≤ r) (hb : ∀ i j, (B i j).natDegree ≤ s) :
    ∀ i j, ((A*B) i j).natDegree ≤ r+s := fun i j ↦
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ ↦
    Polynomial.natDegree_mul_le_of_le (ha i l) (hb l j)

/-- The matrix J embeds the pencil member by (v,t*vⱼ). If F=yG+zH
and A,B represent G,H, the residual matrix is Jᵀ(A+tB)J. -/
theorem cubic_coordinateResidualMatrix [CharZero k] (j : Fin n) (F : Poly k (n+1)) (hom : F.IsHomogeneous 3)
    (van : ∀ x : Vec k (n+1), x j.castSucc = 0 → x (Fin.last n) = 0 → eval x F = 0) :
    ∃ M : Matrix (Fin n) (Fin n) (Polynomial k), M.IsSymm ∧ (∀ i l, (M i l).natDegree ≤ 3) ∧
      pencilRestriction j F = Polynomial.C (X j) * residualMatrixFamily M := by
  classical
  obtain ⟨G,H,hG,hH,factor⟩ := cubic_coordinateBaseFactors j F hom van
  obtain ⟨A,symA,valA⟩ := symmetricQuadric hG
  obtain ⟨B,symB,valB⟩ := symmetricQuadric hH
  let J : Matrix (Fin (n+1)) (Fin n) (Polynomial k) :=
    Matrix.of fun i l ↦ Fin.snoc (α := fun _ ↦ Polynomial k)
      (fun a : Fin n ↦ if l = a then 1 else 0) (if l = j then Polynomial.X else 0) i
  let P := A.map Polynomial.C + (Polynomial.X : Polynomial k) • B.map Polynomial.C
  let M := Jᵀ * P * J
  have dJ (i l) : (J i l).natDegree ≤ 1 := by
    cases i using Fin.lastCases <;> simp only [J,Matrix.of_apply,Fin.snoc_last,Fin.snoc_castSucc] <;> split <;> simp
  have dP (i l) : (P i l).natDegree ≤ 1 := by
    change (Polynomial.C (A i l) + Polynomial.X * Polynomial.C (B i l)).natDegree ≤ 1
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · exact Polynomial.natDegree_mul_le_of_le (n := 0) Polynomial.natDegree_X_le (by simp)
  have symP : P.IsSymm := (symA.map Polynomial.C).add ((symB.map Polynomial.C).smul _)
  have sym : M.IsSymm := by
    change (Jᵀ * P * J)ᵀ = Jᵀ * P * J
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,symP.eq,Matrix.mul_assoc]
  refine ⟨M,sym,matrixProduct_degree _ _ (matrixProduct_degree _ P (fun i l ↦ dJ l i) dP) dJ,?_⟩
  apply pencilRestriction_of_memberValues
  intro t v
  let ev := Polynomial.evalRingHom t
  let T := J.map ev
  have lift : T *ᵥ v = Fin.snoc v (t*v j) := by
    funext i
    cases i using Fin.lastCases with
    | last =>
      change (J.map ev).row (Fin.last n) ⬝ᵥ v = _
      simp [J,Matrix.row,dotProduct,ev,apply_ite (Polynomial.eval t),ite_mul]
    | cast i =>
      change (J.map ev).row i.castSucc ⬝ᵥ v = _
      simp [J,Matrix.row,dotProduct,ev,apply_ite (Polynomial.eval t),ite_mul]
  have evalP : P.map ev = A + t • B := by
    apply Matrix.ext
    intro i l
    change ev (Polynomial.C (A i l) + Polynomial.X * Polynomial.C (B i l)) = A i l + t * B i l
    rw [map_add,map_mul]
    simp [ev]
  have evalM : M.map ev = Tᵀ*(A+t • B)*T := by
    change (Jᵀ * P * J).map ev = _
    rw [Matrix.map_mul,Matrix.map_mul,evalP]
    rfl
  let x : Vec k (n+1) := Fin.snoc v (t*v j)
  have pair : v ⬝ᵥ (M.map ev *ᵥ v) = x ⬝ᵥ (A *ᵥ x) + t * (x ⬝ᵥ (B *ᵥ x)) := by
    rw [evalM,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose,lift,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul]
    rfl
  rw [show M.map (Polynomial.evalRingHom t) = M.map ev from rfl,pair,factor,map_add,map_mul,map_mul,eval_X,eval_X,
    Fin.snoc_castSucc,Fin.snoc_last,valA,valB]
  change _ * v j + _ * (t*v j) = v j * (_ + t*_)
  ring

end DimensionGrowth
