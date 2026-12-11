/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollGenericPolar
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollGenericPolar
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollDifferential
import all DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals

/-! A nonsingular ternary member of the four-dimensional projected
system, including the case of a nonsplit presentation before extension. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineCubicScroll
variable {k : Type} [Field k] [NeZero (2:k)]

omit [NeZero (2:k)] in
private theorem transverseFunctional (a : Vec k 2) (ha : a≠0) :
    ∃ (l : Vec k 2 →ₗ[k] k) (b : Vec k 2),l a=0 ∧ l b=1 := by
  let l : Vec k 2 →ₗ[k] k := a 0 • LinearMap.proj 1-a 1 • LinearMap.proj 0
  have zero : l a=0 := by simp [l,smul_eq_mul,mul_comm]
  by_cases nz : a 0=0
  · have ny : a 1≠0 := fun h ↦ ha (funext fun i ↦ by fin_cases i <;> assumption)
    exact ⟨l,![-(a 1)⁻¹,0],zero,by simp [l,smul_eq_mul,ny]⟩
  · exact ⟨l,![0,(a 0)⁻¹],zero,by simp [l,smul_eq_mul,nz]⟩

set_option maxHeartbeats 550000 in
theorem Frame.exists_ternaryMember {M : NormalForms k 4 4} (D : Frame M) :
    ∃ c : Vec k 4,3≤(quadricHessian k 4 (∑ i,c i • M.outputs i)).rank := by
  obtain ⟨a,ha,inj⟩ := transverseMoment D
  let u := binaryMomentValue a
  have wu : D.q u≠0 := by
    intro zero
    apply ha
    apply inj
    have diagonal : momentDerivative a a=(2:k) • u := by
      funext i;fin_cases i <;> simp [momentDerivative,binaryMomentPolar,binaryMomentValue,u,smul_eq_mul] <;> ring
    rw [LinearMap.comp_apply,diagonal,map_smul,zero,smul_zero,map_zero]
  obtain ⟨i,ni⟩ : ∃ i,D.q u i≠0 := by by_contra! h;exact wu (funext h)
  obtain ⟨l,b,la,lb⟩ := transverseFunctional a ha
  let f : Vec k 2 →ₗ[k] k := ((1-l (D.h u))/(D.q u i)) • LinearMap.proj i
  have fa : f (D.q u)+l (D.h u)=1 := by simp [f,smul_eq_mul,div_mul_cancel₀ _ ni]
  let L := (f.coprod l).comp D.output.toLinearMap
  let c : Vec k 4 := fun i ↦ L (Pi.single i 1)
  let Q := ∑ i,c i • M.outputs i
  have quad : Q.IsHomogeneous 2 := IsHomogeneous.sum _ _ _ fun i _ ↦ by
    rw [smul_eq_C_mul];exact (M.quadratic i).C_mul _
  let v (x : Vec k 2) (z : k) := D.source.symm (liftDirection x z)
  let g (x : Vec k 2) := f (D.q (binaryMomentValue x))+l (D.h (binaryMomentValue x))
  have val (x : Vec k 2) (z : k) : eval (v x z) Q=g x+z*l x := by
    have dual (t : Vec k 4) : dot c t=L t := by
      simpa [functionalPolynomial,linForm,c,dot] using eval_functionalPolynomial L t
    have ev : eval (v x z) Q=dot c (M.mapValue (v x z)) := by simp [Q,dot,NormalForms.mapValue,smul_eq_C_mul]
    rw [ev,dual]
    change (f.coprod l) (D.output (M.mapValue (v x z)))=_
    rw [D.values]
    rw [show D.source (v x z)=liftDirection x z from D.source.apply_symm_apply _,lift_base]
    simp [g,liftDirection,add_assoc,smul_eq_mul]
  have zeroM : binaryMomentValue (0:Vec k 2)=0 := by funext i;fin_cases i <;> simp [binaryMomentValue]
  have g0 : g 0=0 := by simp [g,zeroM]
  have sum (x : Vec k 2) : v x 0+v 0 1=v x 1 := by
    apply D.source.injective
    simp only [v,map_add,LinearEquiv.apply_symm_apply]
    funext i;fin_cases i <;> simp [liftDirection]
  let H := quadricHessian k 4 Q
  let B (x y : Vec k 4) := x ⬝ᵥ (H *ᵥ y)
  have diag (x) : B x x=2*eval x Q := (quadricHessian_spec quad).2.2 x
  have pair (x : Vec k 2) : B (v x 0) (v 0 1)=l x := by
    have h := quadric_normalIncrement quad (v x 0) (v 0 1)
    rw [sum,val,val,val,g0,map_zero] at h
    rw [show B (v x 0) (v 0 1)=_ from dotProduct_comm ..]
    change _=(l x)
    linear_combination -h
  let A : Matrix (Fin 3) (Fin 4) k := ![v a 0,v b 0,v 0 1]
  let T := A*(H*A.transpose)
  have entry (i j : Fin 3) : T i j=B (A i) (A j) := rfl
  have t00 : T 0 0=2 := by rw [entry,show A 0=v a 0 from rfl,diag,val,show g a=1 from fa];ring
  have t22 : T 2 2=0 := by rw [entry,show A 2=v 0 1 from rfl,diag,val,g0,map_zero];ring
  have t02 : T 0 2=0 := (pair a).trans la
  have t12 : T 1 2=1 := (pair b).trans lb
  have sym (i j : Fin 3) : T i j=T j i := (quadricHessian_spec quad).1.dotProduct_mulVec_comm
  have det : T.det= -2 := by rw [det_fin_three,t00,t22,t02,t12,sym 2 1,sym 2 0,t02,t12];ring
  have nz : T.det≠0 := det ▸ neg_ne_zero.mpr (NeZero.ne (2:k))
  refine ⟨c,?_⟩
  have rk := (A.rank_mul_le_right (H*A.transpose)).trans (H.rank_mul_le_left A.transpose)
  simpa only [←show T=A*(H*A.transpose) from rfl,rank_of_det_ne_zero nz,Fintype.card_fin] using rk

end DimensionGrowth.SingleLineCubicScroll
