/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LineAndPointsGenericFinite
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSkewLineModel
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Algebra.MvPolynomial.Funext

/-! For a base line and isolated base points, work away from a chosen base point outside the line.
The six quadrics are the entries of the outer product of `(s,t)` and `(t,z₁,z₂)`. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k]

def tensor (z : Vec k 4) : Vec k 6 :=
  ![z 0*z 1,z 0*z 2,z 0*z 3,(z 1)^2,z 1*z 2,z 1*z 3]

private theorem frame (U : Submodule k (Vec k 4)) (two : finrank k U=2)
    (p : Vec k 4) (outside : p∉U) :
    ∃ e : Vec k 4 ≃ₗ[k] Vec k 4, e ![1,0,0,0]=p ∧ ∀ a b, e ![0,0,a,b]∈U := by
  let B := finBasisOfFinrankEq k U two
  let u : Fin 2 → Vec k 4 := fun i ↦ (B i).val
  have hu : LinearIndependent k u := B.linearIndependent.map' U.subtype (ker_subtype _)
  have inc : span k (Set.range u)≤U := span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (B i).property)
  have hp := hu.finCons (fun h ↦ outside (inc h))
  obtain ⟨q,hq⟩ := exists_linearIndependent_cons_of_lt_finrank hp (by simp)
  let v : Fin 4 → Vec k 4 := ![p,q,u 0,u 1]
  have perm : v=(Fin.cons q (Fin.cons p u)) ∘ Equiv.swap (0 : Fin 4) 1 := by
    funext i; fin_cases i <;> rfl
  have hv : LinearIndependent k v := perm ▸ hq.comp _ (Equiv.swap _ _).injective
  let C := basisOfLinearIndependentOfCardEqFinrank' v hv (by simp)
  have val (x : Vec k 4) : C.equivFun.symm x=∑ i,x i • v i := by
    rw [Basis.equivFun_symm_apply,show (C : Fin 4 → Vec k 4)=v from coe_basisOfLinearIndependentOfCardEqFinrank' ..]
  refine ⟨C.equivFun.symm,by simp [val,Fin.sum_univ_four,v],?_⟩
  intro a b
  simp only [val,Fin.sum_univ_four,v,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,zero_smul,zero_add]
  exact U.add_mem (U.smul_mem a (B 0).property) (U.smul_mem b (B 1).property)

/-- The projected Segre presentation at an outside base point, with its
original normal equations. The kernel dimension is exactly six minus f. -/
theorem projection [Infinite k] [NeZero (2:k)] {f : ℕ} (M : NormalForms k 4 f)
    (U : Submodule k (Vec k 4)) (two : finrank k U=2) (line : linearPoints U⊆M.base)
    (p : Vec k 4) (outside : p∉U) (on : M.mapValue p=0) :
    ∃ (e : Vec k 4 ≃ₗ[k] Vec k 4) (A : Matrix (Fin f) (Fin 6) k),
      e ![1,0,0,0]=p ∧ (∀ a b,e ![0,0,a,b]∈U) ∧ Function.Surjective A.mulVecLin ∧
      f+finrank k A.mulVecLin.ker=6 ∧ ∀ z,M.mapValue (e z)=A*ᵥtensor z := by
  obtain ⟨e,ep,eu⟩ := frame U two p outside
  let Q i := linearPullback e.toLinearMap (M.outputs i)
  have hom i : (Q i).IsHomogeneous 2 := homogeneous_linearPullback _ (M.quadratic i)
  let H i := quadricHessian k 4 (Q i)
  let A : Matrix (Fin f) (Fin 6) k := fun i ↦
    ![H i 0 1,H i 0 2,H i 0 3,eval ![0,1,0,0] (Q i),H i 1 2,H i 1 3]
  have values (z : Vec k 4) : M.mapValue (e z)=A*ᵥtensor z := by
    let x : Vec k 4 := ![z 0,0,0,0]
    let y : Vec k 4 := ![0,z 1,0,0]
    let w : Vec k 4 := ![0,0,z 2,z 3]
    have decomp : x+y+w=z := by funext j; fin_cases j <;> simp [x,y,w]
    funext i
    have hx : eval x (Q i)=0 := by
      have eq : x=z 0 • ![(1:k),0,0,0] := by funext j; fin_cases j <;> simp [x]
      rw [eq,(hom i).eval_smul,eval_linearPullback,LinearEquiv.coe_toLinearMap,ep,show eval p (M.outputs i)=0 from congrFun on i,mul_zero]
    have hy : eval y (Q i)=z 1^2*eval ![0,1,0,0] (Q i) := by
      have eq : y=z 1 • ![(0:k),1,0,0] := by funext j; fin_cases j <;> simp [y]
      rw [eq,(hom i).eval_smul]
    have hw : eval w (Q i)=0 := (eval_linearPullback e.toLinearMap w _).trans
      (congrFun (quaternaryBaseLine_values M U line _ (eu _ _)) i)
    change eval (e z) (M.outputs i)=_
    refine (eval_linearPullback e.toLinearMap z (M.outputs i)).symm.trans ?_
    change eval z (Q i)=_
    rw [←decomp,quadric_normalIncrement (hom i) (x+y) w,quadric_normalIncrement (hom i) x y,hx,hy,hw,decomp]
    simp [H,A,tensor,x,y,w,mulVec,dotProduct,Fin.sum_univ_succ]
    ring
  have inj : Function.Injective Aᵀ.mulVecLin := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro c zero
    apply M.independent.fintypeLinearCombination_injective
    rw [map_zero]
    apply MvPolynomial.funext
    intro z
    have h : c ⬝ᵥ M.mapValue z=0 := by
      rw [←e.apply_symm_apply z,values,←dotProduct_transpose_mulVec,dotProduct_comm,
        show Aᵀ*ᵥc=0 from zero,zero_dotProduct]
    simpa [Fintype.linearCombination_apply,smul_eq_C_mul,NormalForms.mapValue,dotProduct] using h))
  have rankA : A.rank=f := by
    rw [←Matrix.rank_transpose,←finrank_range_mulVecLin,LinearMap.finrank_range_of_inj inj,finrank_fin_fun]
  have sur : Function.Surjective A.mulVecLin := LinearMap.range_eq_top.mp (eq_top_of_finrank_eq
    ((finrank_range_mulVecLin _).trans (rankA.trans (finrank_fin_fun k).symm)))
  refine ⟨e,A,ep,eu,sur,?_,values⟩
  simpa only [finrank_range_mulVecLin,rankA,finrank_fin_fun] using A.mulVecLin.finrank_range_add_finrank_ker

/-- On t ≠ 0 the unprojected six entries determine the point up to its
simultaneous sign, including over a nonsplit residue field. -/
theorem chartFibre {x y : Vec k 4} (openX : x 1≠0) (same : tensor y=tensor x) :
    y=x ∨ y=-x := by
  have unique {w : Vec k 4} (eq : tensor w=tensor x) (t : w 1=x 1) : w=x := by
    have st := congrFun eq 0
    have tz₁ := congrFun eq 4
    have tz₂ := congrFun eq 5
    change w 0*w 1=x 0*x 1 at st
    change w 1*w 2=x 1*x 2 at tz₁
    change w 1*w 3=x 1*x 3 at tz₂
    rw [t] at st tz₁ tz₂
    funext i
    fin_cases i
    · exact mul_right_cancel₀ openX st
    · exact t
    · exact mul_left_cancel₀ openX tz₁
    · exact mul_left_cancel₀ openX tz₂
  have square : y 1^2=x 1^2 := congrFun same 3
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp square with eq|eq
  · exact Or.inl (unique same eq)
  have negTensor : tensor (-y)=tensor y := by funext i;fin_cases i <;> simp [tensor]
  exact Or.inr (neg_eq_iff_eq_neg.mp (unique (negTensor.trans same) (by simp [eq])))

end DimensionGrowth.LinePoint
