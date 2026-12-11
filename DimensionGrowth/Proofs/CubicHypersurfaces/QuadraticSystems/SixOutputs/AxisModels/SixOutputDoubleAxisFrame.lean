/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputDoubleAxisDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputSimpleAxisFrame
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputSimpleAxisFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! In the double-root subfamily the exact ground-field residual is
czw²+dw³ with c nonzero. -/
@[expose] public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.SixOutputMixedFrame
variable {k : Type} [Field k]

private theorem groundFlat (H : NormalForms k 4 6) (a x : Vec k 4) (s : Alg k) (ns : s≠0)
    (f : Vec (Alg k) 6)
    (kill : (jacobian H.geometricModel.outputs (s • extendVec (algebraMap k (Alg k)) a))ᵀ *ᵥ f+
      gradientAt H.geometricModel.residual (s • extendVec (algebraMap k (Alg k)) a)=0)
    (jx : jacobian H.outputs a *ᵥ x=0) : x ⬝ᵥ gradientAt H.residual a=0 := by
  let φ := algebraMap k (Alg k)
  let v := extendVec φ a
  let y := extendVec φ x
  have lift (Q : Poly k 4) (j : Fin 4) : eval v (pderiv j (geometric Q))=φ (eval a (pderiv j Q)) := by
    rw [show pderiv j (geometric Q)=geometric (pderiv j Q) from pderiv_map ..]
    exact (MvPolynomial.map_eval ..).symm
  have J : jacobian H.geometricModel.outputs (s • v)=s • (jacobian H.outputs a).map φ := by
    ext i j
    change eval (s • v) (pderiv j (geometric (H.outputs i)))=s*φ (eval a (pderiv j (H.outputs i)))
    rw [(show (pderiv j (geometric (H.outputs i))).IsHomogeneous 1 from (H.geometricModel.quadratic i).pderiv).eval_smul,
      pow_one,lift]
  have zero : (jacobian H.outputs a).map φ *ᵥ y=0 := funext fun i ↦
    (φ.map_mulVec _ x i).symm.trans ((congrArg φ (congrFun jx i)).trans φ.map_zero)
  have grad : gradientAt H.geometricModel.residual v=extendVec φ (gradientAt H.residual a) := funext (lift H.residual)
  have h := congrArg (fun z ↦ y ⬝ᵥ z) kill
  change y ⬝ᵥ ((jacobian H.geometricModel.outputs (s • v))ᵀ *ᵥ f+gradientAt H.geometricModel.residual (s • v))=y ⬝ᵥ 0 at h
  rw [dotProduct_add,dotProduct_transpose_mulVec,J,smul_mulVec,zero,smul_zero,dotProduct_zero,zero_add,
    cubicGradient_smul H.geometricModel.cubic,grad,dotProduct_smul,dotProduct_zero] at h
  exact (map_eq_zero φ).mp ((φ.map_dotProduct x _).trans ((smul_eq_zero.mp h).resolve_left (pow_ne_zero _ ns)))

private theorem basePullback (H : NormalForms k 4 6) (line : singleLine H.geometricModel.base)
    (S : Vec k 4 ≃ₗ[k] Vec k 4) (L : Vec k 6 ≃ₗ[k] Vec k 6) (out : ∀ x,H.mapValue (S x)=L (values x))
    (w : Vec (Alg k) 4) (hw : H.geometricModel.mapValue w=0) :
    let b := S.toLinearMap.comp (baseLineCoordinates k)
    let B := (b.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
    w∈B.range := by
  intro b B
  let φ := algebraMap k (Alg k)
  let W := b.range
  have inj : Function.Injective b := by
    intro x y h
    have h' : baseLineCoordinates k x=baseLineCoordinates k y := S.injective h
    funext i;fin_cases i
    · exact congrFun h' 2
    · exact congrFun h' 3
  have rk : finrank k W=2 := (LinearEquiv.ofInjective b inj).finrank_eq.symm.trans (finrank_fin_fun ..)
  obtain ⟨V,dim,fibre⟩ := normalForms_singleLine_zeroFiber H.geometricModel line
  have inc : baseSpace W≤V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
    change extendVec φ (b u)∈(V:Set _)
    rw [←fibre]
    have zero : H.mapValue (b u)=0 := by
      change H.mapValue (S (baseLineCoordinates k u))=0
      rw [out,show values (baseLineCoordinates k u)=0 by funext i;fin_cases i <;> simp [values,baseLineCoordinates],map_zero]
    apply funext
    intro i
    exact (MvPolynomial.map_eval φ (b u) (H.outputs i)).symm.trans ((congrArg φ (congrFun zero i)).trans φ.map_zero)
  have eq : baseSpace W=V := Submodule.eq_of_le_of_finrank_eq inc ((baseSpace_finrank W).trans (rk.trans dim.symm))
  have inside : w∈baseSpace W := by rw [eq];change w∈(V:Set _);rw [←fibre];exact hw
  apply (show baseSpace W≤B.range from ?_) inside
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
  refine ⟨extendVec φ u,funext fun i ↦ ?_⟩
  exact (φ.map_mulVec b.toMatrix' u i).symm.trans (congrArg φ (congrFun (b.toMatrix'_mulVec u) i))

/-- A singular lift at the marked geometric direction kills three
coefficients of the residual after a shear in the ground field. -/
theorem singularLift_mixedCoefficients [NeZero (2:k)] [NeZero (3:k)] (H : NormalForms k 4 6)
    (S : Vec k 4 ≃ₗ[k] Vec k 4) (L : Vec k 6 ≃ₗ[k] Vec k 6) (J : Vec k 4 →ₗ[k] Vec k 6)
    (c : Vec k 5) (out : ∀ x,H.mapValue (S x)=L (values x))
    (res : ∀ x,eval (S x) H.residual=dot (J x) (values x)+dot c (remainder x))
    (coeff : c 1=eval (S (axis k)) H.residual)
    (ray : ∀ p : Vec (Alg k) 4,(jacobian H.geometricModel.outputs p).rank≤1 →
      p∈(Alg k) ∙ extendVec (algebraMap k (Alg k)) (S (axis k)))
    (p : Vec (Alg k) 4) (np : p≠0) (rank : (jacobian H.geometricModel.outputs p).rank=1)
    (zp : eval p H.geometricModel.residual=0) (f : Vec (Alg k) 6)
    (kill : (jacobian H.geometricModel.outputs p)ᵀ *ᵥ f+gradientAt H.geometricModel.residual p=0) :
    c 0=0 ∧ c 1=0 ∧ c 2=0 := by
  let φ := algebraMap k (Alg k)
  let a := S (axis k)
  let v := extendVec φ a
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (ray p rank.le)
  have ns : s≠0 := fun h ↦ np (by simpa only [h,zero_smul] using hs.symm)
  rw [←hs,H.geometricModel.cubic.eval_smul] at zp
  have van : eval v (geometric H.residual)=0 := (mul_eq_zero.mp zp).resolve_left (pow_ne_zero _ ns)
  have c₁ : c 1=0 := coeff.trans ((map_eq_zero φ).mp ((MvPolynomial.map_eval φ a H.residual).trans van))
  rw [←hs] at kill
  have flat (x : Vec k 4) (hx : x 1=0) : c 0*x 0+3*c 1*x 2+c 2*x 3=0 :=
    (axisPolar H S J c res x hx).symm.trans (groundFlat H a (S x) s ns f kill ((axisJacobian_zero_iff H S L out x).mpr hx))
  have c₀ : c 0=0 := by simpa using flat ![1,0,0,0] rfl
  have c₂ : c 2=0 := by simpa using flat ![0,0,0,1] rfl
  exact ⟨c₀,c₁,c₂⟩

private theorem doubleCoefficients [NeZero (2:k)] [NeZero (3:k)] (grid : Finset k) (size : 3<grid.card)
    (H : NormalForms k 4 6) (shape : sixOutputDoubleAxisSystem H.geometricModel)
    (S : Vec k 4 ≃ₗ[k] Vec k 4) (L : Vec k 6 ≃ₗ[k] Vec k 6) (J : Vec k 4 →ₗ[k] Vec k 6)
    (c : Vec k 5) (out : ∀ x,H.mapValue (S x)=L (values x))
    (res : ∀ x,eval (S x) H.residual=dot (J x) (values x)+dot c (remainder x))
    (coeff : c 1=eval (S (axis k)) H.residual)
    (ray : ∀ p : Vec (Alg k) 4,(jacobian H.geometricModel.outputs p).rank≤1 →
      p∈(Alg k) ∙ extendVec (algebraMap k (Alg k)) (S (axis k))) :
    c 0=0 ∧ c 1=0 ∧ c 2=0 ∧ c 3≠0 := by
  let φ := algebraMap k (Alg k)
  let a := S (axis k)
  let v := extendVec φ a
  obtain ⟨line,_,_,p,np,_,rank,zp,⟨f,kill⟩,w,hw,nw⟩ := shape
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (ray p rank.le)
  obtain ⟨c₀,c₁,c₂⟩ := singularLift_mixedCoefficients H S L J c out res coeff ray p np rank zp f kill
  refine ⟨c₀,c₁,c₂,?_⟩
  intro c₃
  let b := S.toLinearMap.comp (baseLineCoordinates k)
  let B := (b.toMatrix'.map φ).mulVecLin
  obtain ⟨u,hu⟩ := basePullback H line S L out w hw
  change B u=w at hu
  have read (t : Vec k 2) : eval (b t) H.residual=c 4*t 1^3 := by
    have z : values (baseLineCoordinates k t)=0 := by funext i;fin_cases i <;> simp [values,baseLineCoordinates]
    have h := res (baseLineCoordinates k t)
    rw [z,show dot (J (baseLineCoordinates k t)) 0=0 from dotProduct_zero _,zero_add] at h
    simpa [b,remainder,baseLineCoordinates,dot,Fin.sum_univ_succ,c₀,c₁,c₂,c₃] using h
  have poly : linearPullback b H.residual=C (c 4)*X (1:Fin 2)^3 := by
    have hx : (X (1:Fin 2)^3 : Poly k 2).IsHomogeneous 3 := by simpa using (isHomogeneous_X k (1:Fin 2)).pow 3
    have h := (homogeneous_linearPullback b H.cubic).sub (hx.C_mul (c 4))
    apply sub_eq_zero.mp
    apply eq_zero_of_eval_zero_at_prod_finset (linearPullback b H.residual-C (c 4)*X (1:Fin 2)^3) (fun _ ↦ grid)
      (fun j ↦ ((MvPolynomial.degreeOf_le_totalDegree _ j).trans h.totalDegree_le).trans_lt size)
    intro t _
    simp only [map_sub,eval_linearPullback,read,map_mul,map_pow,eval_X,eval_C,sub_self]
  have geo : linearPullback B (geometric H.residual)=C (φ (c 4))*X (1:Fin 2)^3 := by
    simpa only [B,geometric,linearPullback_baseChange,map_mul,map_pow,MvPolynomial.map_C,MvPolynomial.map_X]
      using congrArg (MvPolynomial.map φ) poly
  have direction : B ![1,0]=v := by
    have e : extendVec φ (![1,0] : Vec k 2)=![1,0] := by funext i;fin_cases i <;> simp [extendVec]
    rw [←e]
    exact funext fun i ↦ (φ.map_mulVec b.toMatrix' _ i).symm.trans (congrArg φ (congrFun (b.toMatrix'_mulVec _) i))
  have deriv : eval w (DimensionGrowth.polar (geometric H.residual) v)=0 := by
    rw [←hu,←direction,←eval_linearPullback,←polar_linearPullback,geo]
    simp [DimensionGrowth.polar,Fin.sum_univ_succ]
  apply nw
  rw [←hs,smul_dotProduct,show extendVec (algebraMap k (Alg k)) (S (axis k)) ⬝ᵥ gradientAt H.geometricModel.residual w=0 from
    (eval_polar_eq_dot_gradient ..).symm.trans deriv,smul_zero]

end DimensionGrowth.SixOutputMixedFrame

namespace DimensionGrowth
open SixOutputMixedFrame

/-- The double root gives a ground-field frame with the two binary
residual terms and nonzero zw² coefficient. -/
theorem sixOutput_doubleAxis_polynomialFrame {k : Type} [Field k] [IsGalois k (Alg k)]
    [NeZero (2:k)] [NeZero (3:k)] (grid : Finset k) (size : 3<grid.card)
    {F : Poly k 10} (hom : F.IsHomogeneous 3) (model : geomNormal F 4 6 sixOutputDoubleAxisSystem) :
    ∃ (E : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)) (c d : k),c≠0 ∧
      ∀ a x,eval (E.symm (a,x)) F=dot a (values x)+(c*x 2*x 3^2+d*x 3^3) := by
  let φ := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (3:k))⟩
  obtain ⟨e,H,shape,form⟩ := sixOutput_doubleAxis_rationalFrame hom model
  have line := shape.1
  obtain ⟨p,np,hp,rk,_,_⟩ := shape.2.2.2
  obtain ⟨S,L,J,c,out,res,_,_,_,coeff,ray⟩ := groundNormalForm grid (by omega) H line ⟨p,np,hp,rk⟩
  obtain ⟨z₀,z₁,z₂,nz⟩ := doubleCoefficients grid size H shape S L J c out res coeff ray
  obtain ⟨E,stand⟩ := changeAndShear F e S L J (fun x ↦ dot c (remainder x))
    (fun a x ↦ by rw [form,out,res,add_assoc])
  refine ⟨E,c 3,c 4,nz,fun a x ↦ ?_⟩
  rw [stand]
  congr 1
  simp [remainder,dot,Fin.sum_univ_succ,z₀,z₁,z₂,mul_assoc]

end DimensionGrowth
