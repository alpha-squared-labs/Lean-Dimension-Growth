/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSegreDeterminant
import Mathlib.LinearAlgebra.QuadraticForm.AlgClosed
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! A smooth quadric relation on the four outputs gives the rank-one
determinant section in arbitrary original target coordinates. Over the
algebraic closure one changes the quadratic target by an isometry and
the free coefficient space by the inverse transpose. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

theorem quadric_equivalentSegre [IsAlgClosed k] [CharZero k] {P : Poly k 4} (hom : P.IsHomogeneous 2)
    (smooth : (quadricHessian k 4 P).det≠0) : ∃ e : Vec k 4 ≃ₗ[k] Vec k 4,∀ y,
      eval y P=e y 0*e y 3-e y 1*e y 2 := by
  classical
  let : Invertible (2:k) := invertibleOfNonzero (by norm_num)
  let A := quadricHessian k 4 P
  let B : Mat k 4 := !![0,0,0,1; 0,0,-1,0; 0,-1,0,0; 1,0,0,0]
  obtain ⟨symA,_,diagA⟩ := quadricHessian_spec hom
  have symB : B.IsSymm := Matrix.IsSymm.ext (by intro i j; fin_cases i <;> fin_cases j <;> rfl)
  have flip (x : Vec k 4) : B*ᵥx=![x 3,-x 2,-x 1,x 0] := by
    funext i; fin_cases i <;> simp [B,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  have twice (x : Vec k 4) : B*ᵥ(B*ᵥx)=x := by rw [flip,flip]; funext i; fin_cases i <;> simp
  have inj : Function.Injective B.mulVec := fun x y h ↦ (twice x).symm.trans ((congrArg B.mulVec h).trans (twice y))
  have detB : B.det≠0 := ((Matrix.mulVec_injective_iff_isUnit.mp inj).map Matrix.detMonoidHom).ne_zero
  have nd (U : Mat k 4) (sym : U.IsSymm) (det : U.det≠0) :
      (QuadraticMap.associated U.toBilin'.toQuadraticMap).SeparatingLeft := by
    rw [show QuadraticMap.associated U.toBilin'.toQuadraticMap=U.toBilin' from
      QuadraticMap.associated_left_inverse _ (Matrix.isSymm_toBilin'_iff_isSymm.mpr sym).eq]
    exact (LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' U det).1
  obtain ⟨e⟩ := QuadraticForm.equivalent_of_isAlgClosed A.toBilin'.toQuadraticMap B.toBilin'.toQuadraticMap
    (nd A symA smooth) (nd B symB detB)
  refine ⟨e.toLinearEquiv,fun y ↦ ?_⟩
  have iso := e.map_app y
  change B.toBilin' (e y) (e y)=A.toBilin' y y at iso
  rw [Matrix.toBilin'_apply',Matrix.toBilin'_apply',flip,show y ⬝ᵥ A*ᵥy=2*eval y P from diagA y] at iso
  change eval y P=e y 0*e y 3-e y 1*e y 2
  simp only [dotProduct,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three] at iso
  change e y 0*e y 3+e y 1*(-e y 2)+e y 2*(-e y 1)+e y 3*e y 0=2*eval y P at iso
  apply mul_left_cancel₀ (by norm_num : (2:k)≠0)
  linear_combination -iso

/-- An invertible linear change of the outputs preserves the normal
presentation and the common vertex, with the contragredient change on
the coefficient variables. -/
theorem fourOutput_changeFrame {F : Poly k n} (M : NormalForms k 4 4) (model : M.hasModel F)
    (essential : ∀ p,(∀ i,p∈vertex (M.outputs i)) → p=0) (e : Vec k 4 ≃ₗ[k] Vec k 4) :
    ∃ N : NormalForms k 4 4,N.hasModel F ∧ (∀ p,(∀ i,p∈vertex (N.outputs i)) → p=0) ∧
      N.residual=M.residual ∧ ∀ x,N.mapValue x=e (M.mapValue x) := by
  classical
  let A := e.toLinearMap.toMatrix'
  have asMap : A.mulVecLin=e.toLinearMap := LinearMap.mulVecLin_toMatrix' ..
  have unit : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp (show Function.Injective A.mulVecLin from asMap ▸ e.injective)
  have det : A.det≠0 := (unit.map Matrix.detMonoidHom).ne_zero
  let T := Fintype.linearCombination k M.outputs
  let Q := T ∘ A.row
  have iq : LinearIndependent k Q := (Matrix.linearIndependent_rows_of_det_ne_zero det).map' T
    (LinearMap.ker_eq_bot.mpr M.independent.fintypeLinearCombination_injective)
  have combo (i : Fin 4) : Q i=∑ j,A i j • M.outputs j := Fintype.linearCombination_apply ..
  let N : NormalForms k 4 4 := ⟨Q,fun i ↦ combo i ▸ (homogeneousSubmodule (Fin 4) k 2).sum_mem
    (fun j _ ↦ (homogeneousSubmodule (Fin 4) k 2).smul_mem _ (M.quadratic j)),iq,M.residual,M.cubic⟩
  have values (x) : N.mapValue x=A*ᵥM.mapValue x := by
    funext i
    change eval x (Q i)=_
    rw [combo]
    simp [Matrix.mulVec,dotProduct,NormalForms.mapValue,smul_eq_C_mul]
  have tr := (Matrix.isUnit_iff_isUnit_det Aᵀ).mpr (by rw [Matrix.det_transpose]; exact (unit.map Matrix.detMonoidHom))
  let B := LinearEquiv.ofBijective Aᵀ.mulVecLin ⟨Matrix.mulVec_injective_iff_isUnit.mpr tr,Matrix.mulVec_surjective_iff_isUnit.mpr tr⟩
  refine ⟨N,?_,?_,rfl,fun x ↦ (values x).trans (DFunLike.congr_fun asMap _)⟩
  · obtain ⟨L,onto,pres⟩ := model
    let C := B.symm.prodCongr (LinearEquiv.refl k (Vec k 4))
    refine ⟨C.toLinearMap.comp L,C.surjective.comp onto,fun x ↦ ?_⟩
    change eval x F=(B.symm (L x).1) ⬝ᵥ N.mapValue (L x).2+eval (L x).2 M.residual
    rw [values,dotProduct_mulVec,←mulVec_transpose]
    change _=B (B.symm (L x).1) ⬝ᵥ M.mapValue (L x).2+_
    rw [B.apply_symm_apply]; exact pres x
  intro p zeros
  let D : Poly k 4 →ₗ[k] Poly k 4 := ∑ j,p j • (pderiv j).toLinearMap
  have derivative (q : Poly k 4) : D q=polar q p := by simp [D,polar]
  let W := Submodule.span k (Set.range M.outputs)
  let V := Submodule.span k (Set.range Q)
  have incl : V≤W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [combo]
    exact W.sum_mem (fun j _ ↦ W.smul_mem _ (Submodule.subset_span (Set.mem_range_self j)))
  let : Module.Finite k W := Module.Finite.span_of_finite k (Set.finite_range _)
  have equal : V=W := Submodule.eq_of_le_of_finrank_le incl (by
    change finrank k (Submodule.span k (Set.range M.outputs))≤finrank k (Submodule.span k (Set.range Q))
    rw [finrank_span_eq_card M.independent,finrank_span_eq_card iq])
  have kill : V≤D.ker := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact (derivative _).trans (zeros i))
  apply essential
  intro i
  rw [equal] at kill
  exact (derivative _).symm.trans (show D (M.outputs i)=0 from kill (Submodule.subset_span (Set.mem_range_self i)))

theorem fourOutput_changeCoordinates {F : Poly k n} (M : NormalForms k 4 4) (model : M.hasModel F)
    (essential : ∀ p,(∀ i,p∈vertex (M.outputs i)) → p=0) (e : Vec k 4 ≃ₗ[k] Vec k 4) :
    ∃ N : NormalForms k 4 4,N.hasModel F ∧ (∀ p,(∀ i,p∈vertex (N.outputs i)) → p=0) ∧
      ∀ x,N.mapValue x=e (M.mapValue x) := by
  obtain ⟨N,pres,each,_,values⟩ := fourOutput_changeFrame M model essential e
  exact ⟨N,pres,each,values⟩

/-- An arbitrary smooth quadric relation on a rank-three, essential
four-output normal system gives the arithmetic rank-one determinant
section of the original cubic. -/
theorem sevenfold_smoothQuadric_determinantSection [IsAlgClosed k] [CharZero k] {F : Poly k n}
    (hom : F.IsHomogeneous 3) (on : ∀ x,eval x F=0 → (hessian F x).rank≤6)
    (M : NormalForms k 4 4) (model : M.hasModel F) (essential : ∀ p,(∀ i,p∈vertex (M.outputs i)) → p=0)
    {P : Poly k 4} (quad : P.IsHomogeneous 2) (smooth : (quadricHessian k 4 P).det≠0)
    (rel : aeval M.outputs P=0) : determinantSection F 1 := by
  obtain ⟨e,std⟩ := quadric_equivalentSegre quad smooth
  obtain ⟨N,pres,each,values⟩ := fourOutput_changeCoordinates M model essential e
  apply sevenfold_segre_determinantSection hom on N pres each
  apply MvPolynomial.funext
  intro x
  have van := congrArg (aeval (R:=k) x) rel
  rw [comp_aeval_apply,map_zero] at van
  have zero : eval (M.mapValue x) P=0 := van
  rw [std,←values,sub_eq_zero] at zero
  simpa only [map_mul,NormalForms.mapValue] using zero

/-- Applied to the actual sevenfold, the smooth quadric image already
gives the rank-one determinant branch. The remaining cases are an
integral singular quadric surface or a general source plane mapping
dominantly and generically one-to-one to the normal image. -/
theorem sevenfold_linearSpan_imageAlternatives {K : Type} [Field K] [CharZero K] {F : Poly K 9}
    (geo : geoForm 3 F) (large : 8≤effective F) (image : affineDim (gaussCone (geometric F))≤5)
    (sing : affineDim (singularCone (geometric F))=5) (span : spanCase F 4) :
    determinantSection (geometric F) 1 ∨
    (∃ M : NormalForms (Alg K) 4 4,M.hasModel (geometric F) ∧
      (∀ p,(∀ i,p∈vertex (M.outputs i)) → p=0) ∧ ∃ P : Poly (Alg K) 4,
        P.IsHomogeneous 2 ∧ Irreducible P ∧ (quadricHessian (Alg K) 4 P).det=0 ∧
          RingHom.ker (aeval (R:=Alg K) M.outputs).toRingHom=Ideal.span {P}) ∨
    ∃ s,∃ M : NormalForms (Alg K) 4 s,M.hasModel (geometric F) ∧ (s=4 ∨ s=5) ∧
      ∃ G : MvPolynomial (Fin 4×Fin 3) (Alg K),G≠0 ∧ ∀ A : Matrix (Fin 4) (Fin 3) (Alg K),
        eval (fun u ↦ A u.1 u.2) G≠0 → Function.Injective A.mulVecLin ∧
          (∀ P : Poly (Alg K) s,aeval (fun i ↦ linearPullback A.mulVecLin (M.outputs i)) P=0 ↔ aeval M.outputs P=0) ∧
          ∃ T : Poly (Alg K) 3,T≠0 ∧ ∀ x y : Vec (Alg K) 3,eval x T≠0 → eval y T≠0 →
            ∀ c : Alg K,c≠0 → M.mapValue (A*ᵥx)=c • M.mapValue (A*ᵥy) → ∃ b : Alg K,b≠0 ∧ x=b • y := by
  obtain ⟨s,M,model,size,upper,_,ess,_⟩ := sevenfold_linearSpan_normalBase geo large image sing span
  by_cases low : s=4 ∧ ∃ Q : Poly (Alg K) s,Q≠0 ∧ Q.IsHomogeneous 2 ∧ aeval M.outputs Q=0
  · obtain ⟨rfl,Q,nQ,hQ,van⟩ := low
    obtain ⟨d,P,lo,_,hP,irr,ideal,_⟩ := quaternaryNormal_fourOutputSurface M upper
    have div : P∣Q := Ideal.mem_span_singleton.mp (ideal ▸ (show Q∈RingHom.ker (aeval (R:=Alg K) M.outputs).toRingHom from van))
    have deg := totalDegree_le_of_dvd_of_isDomain div nQ
    rw [hP.totalDegree irr.ne_zero,hQ.totalDegree nQ] at deg
    have two : d=2 := by omega
    subst d
    by_cases det : (quadricHessian (Alg K) 4 P).det=0
    · exact Or.inr (Or.inl ⟨M,model,ess,P,hP,irr,det,ideal⟩)
    have hom : (geometric F).IsHomogeneous 3 := geo.1.map _
    apply Or.inl (sevenfold_smoothQuadric_determinantSection hom
      (cubicGaussImage_hessianRank hom geo.2 (dimAtMost_of_affineDim_le _ (d:=5) image)) M model ess hP det ?_)
    change P∈RingHom.ker (aeval (R:=Alg K) M.outputs).toRingHom
    rw [ideal]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact Or.inr (Or.inr ⟨s,M,model,size,quaternaryNormal_generalPlaneSeparation M (by omega) upper low⟩)

end DimensionGrowth
