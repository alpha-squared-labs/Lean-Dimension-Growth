/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneCubicWeierstrassChart
import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.OrdinaryTaylorExpansion
import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.DenominatorPoles
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Coordinates at an arbitrary rational smooth point of an affine plane
cubic. Sending its tangent to infinity yields the quadratic-in-y chart. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth
variable {k : Type} [Field k]

private theorem normalCoordinates (g : Vec k 2) (nonzero : g ≠ 0) :
    ∃ J : Vec k 2 ≃ₗ[k] Vec k 2, ∀ z, dot g (J z) = z 1 := by
  by_cases ng : g 1 ≠ 0
  · let T : Mat k 2 := !![1,0;-g 0/g 1,(g 1)⁻¹]
    have det : T.det ≠ 0 := by simpa [T,Matrix.det_fin_two] using inv_ne_zero ng
    let J := T.toLinearEquiv' (T.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr det))
    refine ⟨J,fun z ↦ ?_⟩
    change g ⬝ᵥ (T *ᵥ z)=z 1
    simp [T,mulVec,dotProduct,Fin.sum_univ_two]
    field_simp
    ring
  · have n0 : g 0 ≠ 0 := by
      intro zero
      apply nonzero
      ext i
      fin_cases i <;> simp [zero,not_ne_iff.mp ng]
    let T : Mat k 2 := !![0,(g 0)⁻¹;1,0]
    have det : T.det ≠ 0 := by simpa [T,Matrix.det_fin_two] using inv_ne_zero n0
    let J := T.toLinearEquiv' (T.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr det))
    refine ⟨J,fun z ↦ ?_⟩
    change g ⬝ᵥ (T *ᵥ z)=z 1
    simp [T,mulVec,dotProduct,Fin.sum_univ_two,not_ne_iff.mp ng,n0]

private theorem binaryHomogenize_value (P : Polynomial k) (n : ℕ) (z : Vec k 2) :
    eval z (P.homogenize n) = ∑ i ∈ Finset.range (n+1), P.coeff i*z 0^i*z 1^(n-i) := by
  simp only [Polynomial.homogenize,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,eval_sum,eval_monomial]
  simp [mul_assoc]

/-- In coordinates x=J(u,v)+p the original affine polynomial has
linear term v, with no division by two or three in the Taylor expansion. -/
theorem planeCubic_tangentCoordinates (F : Poly k 2) (degree : F.totalDegree=3)
    (p : Vec k 2) (on : eval p F=0) (regular : ∃ i, eval p (pderiv i F) ≠ 0) :
    ∃ (J : Vec k 2 ≃ₗ[k] Vec k 2) (H : PlaneCubicTangentChart k), ∀ z : Vec k 2,
      eval (J z+p) F = z 1 +
        (H.A*(z 0)^2+H.B*z 0*z 1+H.C*(z 1)^2) -
        (H.D*(z 0)^3+H.E*(z 0)^2*z 1+H.F*z 0*(z 1)^2+H.G*(z 1)^3) := by
  let g (i : Fin 2) := eval p (pderiv i F)
  obtain ⟨i,nz⟩ := regular
  obtain ⟨J,normal⟩ := normalCoordinates g (fun eq ↦ nz (congrFun eq i))
  let F' := affineTranslate p F
  have deg : F'.totalDegree = 3 := (affineTranslate_degree p F).trans degree
  have zero : F'.coeff 0=0 := by simpa only [F',eval_zero,constantCoeff_eq,zero_add,on] using affineTranslate_eval p 0 F
  have parts := sum_homogeneousComponent F'
  rw [deg] at parts
  have eq : F'=homogeneousComponent 1 F'+homogeneousComponent 2 F'+homogeneousComponent 3 F' := by
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,homogeneousComponent_zero,zero,map_zero,zero_add]
      using parts.symm
  let Q := linearPullback J.toLinearMap (homogeneousComponent 2 F')
  let G := linearPullback J.toLinearMap (homogeneousComponent 3 F')
  obtain ⟨P,_,pol,_⟩ := binaryForm_univariate Q (homogeneous_linearPullback _ (homogeneousComponent_mem 2 F'))
  obtain ⟨S,_,cub,_⟩ := binaryForm_univariate G (homogeneous_linearPullback _ (homogeneousComponent_mem 3 F'))
  let H : PlaneCubicTangentChart k := ⟨P.coeff 2,P.coeff 1,P.coeff 0,-S.coeff 3,-S.coeff 2,-S.coeff 1,-S.coeff 0⟩
  refine ⟨J,H,fun z ↦ ?_⟩
  have lin : eval (J z) (homogeneousComponent 1 F') = z 1 := by
    rw [show F'=_ from rfl,translatedCubic_linearPart]
    simpa only [linForm,map_sum,map_mul,eval_C,eval_X,dot,g] using normal z
  have quad : eval (J z) (homogeneousComponent 2 F') = _ :=
    (eval_linearPullback J.toLinearMap z _).symm.trans ((congrArg (eval z) pol.symm).trans (binaryHomogenize_value P 2 z))
  have third : eval (J z) (homogeneousComponent 3 F') = _ :=
    (eval_linearPullback J.toLinearMap z _).symm.trans ((congrArg (eval z) cub.symm).trans (binaryHomogenize_value S 3 z))
  rw [←affineTranslate_eval p (J z) F,←show F'=affineTranslate p F from rfl,eq,map_add,map_add,lin,quad,third]
  norm_num [H,Finset.sum_range_succ]
  ring

end DimensionGrowth
