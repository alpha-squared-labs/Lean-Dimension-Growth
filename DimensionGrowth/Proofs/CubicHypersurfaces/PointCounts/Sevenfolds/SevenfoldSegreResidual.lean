/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalBaseChords
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
import Mathlib.Algebra.MvPolynomial.Funext

/-! In Segre coordinates a small-Gauss cubic is trilinear after a
linear shear of the four free coordinates. Cubic polarization writes
the residual explicitly as one half of the mixed Hessian contracted
against the two complementary binary coordinate blocks. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

@[expose] def segreFourValues (x : Vec k 4) : Vec k 4 :=
  ![x 0*x 2,x 0*x 3,x 1*x 2,x 1*x 3]

private def firstPair (k : Type) [Field k] : Vec k 4 →ₗ[k] Vec k 4 :=
  LinearMap.pi ![LinearMap.proj 0,LinearMap.proj 1,0,0]

private theorem firstPair_apply (x : Vec k 4) : firstPair k x=![x 0,x 1,0,0] := by funext i; fin_cases i <;> rfl

private theorem lastPair_apply (x : Vec k 4) : x-firstPair k x=![0,0,x 2,x 3] := by
  rw [firstPair_apply]; funext i; fin_cases i <;> simp

/-- The mixed Hessian supplies the four actual linear coefficients
which express a cubic with no pure binary terms in the Segre quadrics. -/
theorem segreFour_residualShear [CharZero k] (G : Poly k 4) (hom : G.IsHomogeneous 3)
    (van : ∀ x : Vec k 4,eval ![x 0,x 1,0,0] G=0 ∧ eval ![0,0,x 2,x 3] G=0) :
    ∃ S : Vec k 4 →ₗ[k] Vec k 4, ∀ x,eval x G=dot (S x) (segreFourValues x) := by
  let entry (i j : Fin 4) : Vec k 4 →ₗ[k] k :=
    (LinearMap.proj j).comp ((LinearMap.proj i).comp (cubicHessianMap G))
  have value (i j : Fin 4) (x : Vec k 4) : entry i j x=hessian G x i j :=
    congrArg (fun H : Mat k 4 ↦ H i j) (cubicHessianMap_apply hom x)
  let S := (2:k)⁻¹ • LinearMap.pi ![entry 0 2,entry 0 3,entry 1 2,entry 1 3]
  refine ⟨S,fun x ↦ ?_⟩
  let a : Vec k 4 := ![x 0,x 1,0,0]
  let b : Vec k 4 := ![0,0,x 2,x 3]
  have split : a+b=x := by funext i; fin_cases i <;> simp [a,b]
  have addH : hessian G x=hessian G a+hessian G b := by
    rw [←split,←cubicHessianMap_apply hom,map_add,cubicHessianMap_apply hom,cubicHessianMap_apply hom]
  have diag (u v : Vec k 4) : u ⬝ᵥ hessian G u *ᵥ v=2*eval u (polar G v) := by
    rw [(hessian_isSymm G u).dotProduct_mulVec_comm,cubicHessian_mul_self hom,dotProduct_smul,smul_eq_mul,eval_polar_eq_dot_gradient]
    rfl
  have mixed : a ⬝ᵥ hessian G x *ᵥ b=2*eval x G := by
    have ev := cubic_add_polars hom a b
    rw [split,show eval a G=0 from (van x).1,show eval b G=0 from (van x).2,zero_add,zero_add] at ev
    rw [addH,add_mulVec,dotProduct_add,diag,(hessian_isSymm G b).dotProduct_mulVec_comm,diag,ev]
    ring
  have entrySum : (2:k)*dot (S x) (segreFourValues x)=a ⬝ᵥ hessian G x *ᵥ b := by
    change (2:k)*(((2:k)⁻¹ • (LinearMap.pi ![entry 0 2,entry 0 3,entry 1 2,entry 1 3] x)) ⬝ᵥ segreFourValues x)=_
    rw [smul_dotProduct,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ (by norm_num),one_mul]
    simp [segreFourValues,a,b,Matrix.mulVec,dotProduct,Fin.sum_univ_four,value]
    ring
  exact mul_left_cancel₀ (by norm_num : (2:k)≠0) (entrySum.trans mixed).symm

/-- A residual vanishing on both coordinate planes of the Segre base is
absorbed by a shear of the four free variables. -/
theorem normalModel_segreTrilinear_of_base [CharZero k] {F : Poly k n}
    (M : NormalForms k 4 4) (model : M.hasModel F) (standard : ∀ x,M.mapValue x=segreFourValues x)
    (van : ∀ x : Vec k 4,eval ![x 0,x 1,0,0] M.residual=0 ∧ eval ![0,0,x 2,x 3] M.residual=0) :
    presents F (fun z : Vec k 4×Vec k 4 ↦ dot z.1 (segreFourValues z.2)) := by
  obtain ⟨S,shear⟩ := segreFour_residualShear M.residual M.cubic van
  obtain ⟨L,onto,values⟩ := model
  let U : (Vec k 4×Vec k 4) →ₗ[k] (Vec k 4×Vec k 4) :=
    ((LinearMap.fst k _ _)+S.comp (LinearMap.snd k _ _)).prod (LinearMap.snd k _ _)
  have sur : Function.Surjective U := fun y ↦ ⟨(y.1-S y.2,y.2),Prod.ext (sub_add_cancel ..) rfl⟩
  refine ⟨U.comp L,sur.comp onto,fun x ↦ ?_⟩
  change eval x F=((L x).1+S (L x).2) ⬝ᵥ segreFourValues (L x).2
  rw [values]
  change (L x).1 ⬝ᵥ M.mapValue (L x).2+eval (L x).2 M.residual=_
  rw [standard,shear,add_dotProduct]
  rfl

/-- Any normal model whose four quadratic outputs already have
standard Segre values is a pure trilinear form after a surjective
change of the original coordinates. -/
theorem normalModel_segreTrilinear [IsAlgClosed k] [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (on : ∀ x,eval x F=0 → (hessian F x).rank≤6) (M : NormalForms k 4 4) (model : M.hasModel F)
    (standard : ∀ x,M.mapValue x=segreFourValues x) :
    presents F (fun z : Vec k 4×Vec k 4 ↦ dot z.1 (segreFourValues z.2)) := by
  have projection (x : Vec k 4) : firstPair k (firstPair k x)=firstPair k x := by simp [firstPair_apply]
  have van := normalModel_residualOnComplementaryBase hom on M model (by decide) (firstPair k) projection
    (fun x ↦ by rw [standard,firstPair_apply]; simp [segreFourValues])
    (fun x ↦ by rw [standard,lastPair_apply]; simp [segreFourValues])
  apply normalModel_segreTrilinear_of_base M model standard
  intro x
  have eq := van x
  rwa [lastPair_apply,firstPair_apply] at eq

/-- Reexpress an essential split smooth quadric in a system of
coordinates in which its two rulings are the two binary factors. -/
theorem quaternaryNormal_standardSegreFrame [Infinite k] {F : Poly k n} (M : NormalForms k 4 4)
    (model : M.hasModel F) (essential : ∀ p,(∀ i,p∈vertex (M.outputs i)) → p=0)
    (identity : M.outputs 0*M.outputs 3=M.outputs 1*M.outputs 2) :
    ∃ (N : NormalForms k 4 4) (e : Vec k 4 ≃ₗ[k] Vec k 4),N.hasModel F ∧
      (∀ x,N.mapValue x=M.mapValue (e.symm x)) ∧ N.residual=linearPullback e.symm.toLinearMap M.residual ∧
      ∀ x,N.mapValue x=segreFourValues x := by
  obtain ⟨V,det,q₀,q₁,q₂,q₃⟩ := quaternaryNormal_segreCoordinates M essential identity
  have unit := (Matrix.isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr det)
  let e := LinearEquiv.ofBijective V.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr unit,Matrix.mulVec_surjective_iff_isUnit.mpr unit⟩
  let φ := linearPullback e.symm.toLinearMap
  have inj : Function.Injective φ := by
    intro a b eq
    apply MvPolynomial.funext
    intro x
    simpa only [φ,eval_linearPullback,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply] using congrArg (eval (e x)) eq
  let N : NormalForms k 4 4 := ⟨φ ∘ M.outputs,fun i ↦ homogeneous_linearPullback _ (M.quadratic i),
    M.independent.map' φ.toLinearMap (LinearMap.ker_eq_bot.mpr inj),φ M.residual,homogeneous_linearPullback _ M.cubic⟩
  have value (x : Vec k 4) : N.mapValue x=M.mapValue (e.symm x) := funext fun i ↦ eval_linearPullback _ x _
  have row (i : Fin 4) (x : Vec k 4) : eval (e.symm x) (linForm (V i))=x i := by
    have eq := congrFun (e.apply_symm_apply x) i
    change ∑ j,V i j*e.symm x j=x i at eq
    simpa only [linForm,map_sum,map_mul,eval_C,eval_X] using eq
  refine ⟨N,e,?_,value,rfl,fun x ↦ ?_⟩
  · obtain ⟨L,onto,values⟩ := model
    let C := (LinearEquiv.refl k (Vec k 4)).prodCongr e
    refine ⟨C.toLinearMap.comp L,C.surjective.comp onto,fun x ↦ ?_⟩
    change eval x F=dot (L x).1 (N.mapValue (e (L x).2))+eval (e (L x).2) (φ M.residual)
    simp only [value,φ,eval_linearPullback,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
    exact values x
  rw [value]
  funext i
  fin_cases i
  · change eval (e.symm x) (M.outputs 0)=x 0*x 2; rw [q₀,map_mul,row,row]
  · change eval (e.symm x) (M.outputs 1)=x 0*x 3; rw [q₁,map_mul,row,row]
  · change eval (e.symm x) (M.outputs 2)=x 1*x 2; rw [q₂,map_mul,row,row]
  · change eval (e.symm x) (M.outputs 3)=x 1*x 3; rw [q₃,map_mul,row,row]

theorem quaternaryNormal_standardSegreModel [Infinite k] {F : Poly k n} (M : NormalForms k 4 4)
    (model : M.hasModel F) (essential : ∀ p,(∀ i,p∈vertex (M.outputs i)) → p=0)
    (identity : M.outputs 0*M.outputs 3=M.outputs 1*M.outputs 2) :
    ∃ N : NormalForms k 4 4,N.hasModel F ∧ ∀ x,N.mapValue x=segreFourValues x := by
  obtain ⟨N,_,pres,_,_,std⟩ := quaternaryNormal_standardSegreFrame M model essential identity
  exact ⟨N,pres,std⟩

end DimensionGrowth
