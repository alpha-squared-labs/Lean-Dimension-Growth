/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveModel
public import DimensionGrowth.FiniteField
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FullImageFiniteFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.GenericallyFiniteNormalVertex
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightRayFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import Mathlib.Algebra.MvPolynomial.Funext

/-! The four products with the plane equation have independent
differentials off the plane, regardless of the ternary conic or the
quaternary residual. The mixed Hessian block has rank at least eight. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n r : ℕ}

/-- The normal Jacobian has rank four everywhere off one hyperplane. -/
theorem planeConicFive_jacobian (M : NormalForms k 4 5) (shape : M.vanishesOnPlaneConic r) :
    ∃ e : Vec k 4 ≃ₗ[k] Vec k 4,∀ z : Vec k 4,z 0≠0 → (jacobian M.outputs (e z)).rank=4 := by
  obtain ⟨A,e,T,_,_,out⟩ := planeConicFive_normalCoordinates M shape
  refine ⟨e,fun z nz ↦ ?_⟩
  let J := jacobian M.outputs (e z)
  have inj : Function.Injective J.mulVecLin := (injective_iff_map_eq_zero _).mpr fun v zero ↦ by
    let h := e.symm v
    have vh : e h=v := e.apply_symm_apply _
    have add : M.mapValue (e (h+z))=M.mapValue (e h)+M.mapValue (e z) := by
      funext i
      change eval (e (h+z)) (M.outputs i)=eval (e h) (M.outputs i)+eval (e z) (M.outputs i)
      rw [map_add,vh,quadric_normalIncrement (M.quadratic i)]
      have row : J i=quadricHessian k 4 (M.outputs i)*ᵥ e z := by
        funext j
        change eval (e z) (pderiv j (M.outputs i))=_
        rw [(quadricHessian_spec (M.quadratic i)).2.1]
        simp [linForm,mulVec,dotProduct]
      have vanish : (quadricHessian k 4 (M.outputs i)*ᵥ e z) ⬝ᵥ v=0 := row ▸ congrFun zero i
      rw [vanish,add_zero]
    have coords (j : Fin 4) : (h 0+z 0)*(h j+z j)=h 0*h j+z 0*z j := by
      let u := T.symm (Pi.single j.succ 1)
      have eq := out (h+z) u
      rw [add,show dot u (M.mapValue (e h)+M.mapValue (e z)) =
        dot u (M.mapValue (e h))+dot u (M.mapValue (e z)) from dotProduct_add ..,out,out] at eq
      simpa [u,dot,planeConicFiveValues,Pi.single_apply,mul_add] using eq.symm
    have first : h 0=0 := by
      have vanish : 2*(h 0*z 0)=0 := by linear_combination coords 0
      exact (mul_eq_zero.mp ((mul_eq_zero.mp vanish).resolve_left (by norm_num))).resolve_right nz
    have hz : h=0 := by
      funext j
      have vanish : z 0*h j=0 := by simpa [first,mul_add] using coords j
      exact (mul_eq_zero.mp vanish).resolve_left nz
    rw [←vh,hz,map_zero]
  exact (finrank_range_mulVecLin J).symm.trans ((LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun k))

/-- Every such cubic has nine effective variables and admits a Hessian
of rank at least eight in its original surjective presentation. -/
theorem planeConicFive_effective_hessian (F : Poly k n) (hom : F.IsHomogeneous 3)
    (M : NormalForms k 4 5) (model : M.hasModel F) (shape : M.vanishesOnPlaneConic r) :
    effective F=9 ∧ ∃ x,8≤(hessian F x).rank := by
  obtain ⟨e,jac⟩ := planeConicFive_jacobian M shape
  let p := e (Pi.single 0 1)
  have rank : (jacobian M.outputs p).rank=4 := jac _ (by simp)
  obtain ⟨L,onto,values⟩ := model
  obtain ⟨R,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have section_eq (z) : L (R z)=z := DFunLike.congr_fun right z
  let C := MovingEightRayFrame.split (k:=k) 5 4
  let P := C.symm.toLinearMap.comp L
  let S := R.comp C.toLinearMap
  let G := linearPullback S F
  have homG : G.IsHomogeneous 3 := homogeneous_linearPullback S hom
  have form (z) : eval z G=dot (C z).1 (M.mapValue (C z).2)+eval (C z).2 M.residual := by
    rw [show eval z G=eval (R (C z)) F from eval_linearPullback S z F,values,section_eq]
  have val (z) : eval z F=eval (P z) G := by rw [form,values];simp [P]
  have sur : Function.Surjective P := C.symm.surjective.comp onto
  have lift : F=linearPullback P G := MvPolynomial.funext fun z ↦ (val z).trans (eval_linearPullback P z G).symm
  refine ⟨(surjectiveQuotient_effective P sur val).trans (M.genericallyFinite_effective
    ⟨C.toLinearMap,C.surjective,form⟩ (normalForms_genericallyFinite_of_rank M ⟨p,rank.ge⟩) homG),?_⟩
  let y := C.symm (0,p)
  obtain ⟨x,hx⟩ := sur y
  refine ⟨x,?_⟩
  rw [lift,cubicHessian_rank_surjectivePullback P sur homG,hx]
  have lower := normalModel_displacementCrossRank M G homG C form y
  simpa [y,rank] using lower

end DimensionGrowth
