/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputMixedNormalForm
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputQuadraticAxisDescent
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilIsotropicComponent
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.ConjugateModels.SixOutputGroundKernel
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Coefficients of the intrinsic quadratic polar on the rank-one
direction of the six-output normal form. -/
@[expose] public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.SixOutputMixedFrame
variable {k : Type} [Field k]

/-- The distinguished base direction in the four normal coordinates. -/
def axis (k : Type) [Field k] : Vec k 4 := ![0,0,1,0]

private theorem shiftValues (x : Vec k 4) :
    values (x+axis k)=values x+Pi.single 4 (x 1) := by
  funext i
  fin_cases i <;> simp [values,axis,mul_add]

private theorem axisBase (H : NormalForms k 4 6) (S : Vec k 4 ≃ₗ[k] Vec k 4)
    (L : Vec k 6 ≃ₗ[k] Vec k 6) (out : ∀ x,H.mapValue (S x)=L (values x)) :
    H.mapValue (S (axis k))=0 := by
  rw [out,show values (axis k)=0 by funext i;fin_cases i <;> simp [values,axis],map_zero]

/-- On the axis the entire Jacobian reads just the second input coordinate
in the fifth output direction, before the output change of basis. -/
theorem axisJacobian [NeZero (2:k)] (H : NormalForms k 4 6) (S : Vec k 4 ≃ₗ[k] Vec k 4)
    (L : Vec k 6 ≃ₗ[k] Vec k 6) (out : ∀ x,H.mapValue (S x)=L (values x)) (x : Vec k 4) :
    jacobian H.outputs (S (axis k)) *ᵥ S x=L (Pi.single 4 (x 1)) := by
  have sum := H.axis_value_add (S x) (S (axis k)) (axisBase H S L out)
  rw [←S.map_add,out,out,shiftValues,map_add] at sum
  exact (add_left_cancel sum).symm

theorem axisJacobian_zero_iff [NeZero (2:k)] (H : NormalForms k 4 6) (S : Vec k 4 ≃ₗ[k] Vec k 4)
    (L : Vec k 6 ≃ₗ[k] Vec k 6) (out : ∀ x,H.mapValue (S x)=L (values x)) (x : Vec k 4) :
    jacobian H.outputs (S (axis k)) *ᵥ S x=0 ↔ x 1=0 := by
  rw [axisJacobian H S L out,L.map_eq_zero_iff]
  constructor
  · intro h
    simpa using congrFun h 4
  · rintro h
    simp [h]

private theorem axisRank [NeZero (2:k)] (H : NormalForms k 4 6) (S : Vec k 4 ≃ₗ[k] Vec k 4)
    (L : Vec k 6 ≃ₗ[k] Vec k 6) (out : ∀ x,H.mapValue (S x)=L (values x)) :
    (jacobian H.outputs (S (axis k))).rank=1 := by
  let D := (jacobian H.outputs (S (axis k))).mulVecLin
  let e : Vec k 6 := Pi.single 4 1
  have ne : e≠0 := fun h ↦ (one_ne_zero : (1:k)≠0) (by simpa [e] using congrFun h 4)
  have col (q : k) : Pi.single 4 q=q • e := by
    funext j
    by_cases h : j=4 <;> simp [e,h]
  have ran : D.range=k ∙ L e := by
    ext y
    constructor
    · rintro ⟨v,rfl⟩
      obtain ⟨x,rfl⟩ := S.surjective v
      exact Submodule.mem_span_singleton.mpr ⟨x 1,(L.map_smul (x 1) e).symm.trans
        ((congrArg L (col (x 1)).symm).trans (axisJacobian H S L out x).symm)⟩
    · rintro h
      obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp h
      exact ⟨S ![0,s,0,0],(axisJacobian H S L out _).trans ((congrArg L (col s)).trans ((L.map_smul s e).trans hs))⟩
  rw [←finrank_range_mulVecLin]
  change finrank k D.range=1
  rw [ran]
  exact finrank_span_singleton (fun h ↦ ne (L.map_eq_zero_iff.mp h))

/-- On the Jacobian kernel a linear shear of the six free directions
contributes zero to the residual polar. The three coefficients shown
belong to the same exact normal frame. -/
theorem axisPolar [NeZero (2:k)] [NeZero (3:k)] (H : NormalForms k 4 6)
    (S : Vec k 4 ≃ₗ[k] Vec k 4) (J : Vec k 4 →ₗ[k] Vec k 6) (c : Vec k 5)
    (res : ∀ x,eval (S x) H.residual=dot (J x) (values x)+dot c (remainder x))
    (x : Vec k 4) (zero : x 1=0) :
    S x ⬝ᵥ gradientAt H.residual (S (axis k))=c 0*x 0+3*c 1*x 2+c 2*x 3 := by
  have plus : values (x+axis k)=values x := by rw [shiftValues,zero];simp
  have minus : values (x-axis k)=values x := by
    funext i
    fin_cases i <;> simp [values,axis,zero]
  have rem : dot c (remainder (x+axis k))+dot c (remainder (x-axis k))-2*dot c (remainder x)=
      2*(c 0*x 0+3*c 1*x 2+c 2*x 3) := by
    simp [dot,remainder,axis,Fin.sum_univ_succ]
    ring
  have both := cubic_evenDifference H.cubic (S x) (S (axis k))
  rw [←S.map_add,←show S (x-axis k)=S x-S (axis k) from S.map_sub x (axis k),
    eval_polar_eq_dot_gradient] at both
  have d {n : ℕ} (a b : Vec k n) : dot a b=a ⬝ᵥ b := rfl
  simp only [d] at rem
  simp only [res] at both
  simp only [plus,minus,map_add,map_sub,d,add_dotProduct,sub_dotProduct] at both
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  linear_combination rem - both

private theorem zeroOnKernel (x : Vec k 4) (zero : x 1=0) : values x=0 ↔ x 0=0 := by
  constructor
  · intro h
    exact sq_eq_zero_iff.mp (congrFun h 0)
  · intro h
    funext i;fin_cases i <;> simp [values,zero,h]

/-- Exact coefficient test for the marked quadratic-axis hypothesis.
The coefficients of zw² and w³ are unrestricted. -/
theorem axisCriterion_iff [NeZero (2:k)] [NeZero (3:k)] (H : NormalForms k 4 6)
    (S : Vec k 4 ≃ₗ[k] Vec k 4) (L : Vec k 6 ≃ₗ[k] Vec k 6) (J : Vec k 4 →ₗ[k] Vec k 6)
    (c : Vec k 5) (out : ∀ x,H.mapValue (S x)=L (values x))
    (res : ∀ x,eval (S x) H.residual=dot (J x) (values x)+dot c (remainder x)) :
    (∀ y,jacobian H.outputs (S (axis k)) *ᵥ y=0 →
      y ⬝ᵥ gradientAt H.residual (S (axis k))=0 → H.mapValue y=0) ↔ c 0≠0 ∧ c 1=0 ∧ c 2=0 := by
  have normal : (∀ y,jacobian H.outputs (S (axis k)) *ᵥ y=0 →
      y ⬝ᵥ gradientAt H.residual (S (axis k))=0 → H.mapValue y=0) ↔
      ∀ x : Vec k 4,x 1=0 → c 0*x 0+3*c 1*x 2+c 2*x 3=0 → x 0=0 := by
    constructor
    · intro all x hx hv
      apply (zeroOnKernel x hx).mp
      apply L.map_eq_zero_iff.mp
      rw [←out]
      exact all _ ((axisJacobian_zero_iff H S L out x).mpr hx) ((axisPolar H S J c res x hx).trans hv)
    · intro all y jac hv
      obtain ⟨x,rfl⟩ := S.surjective y
      have hx := (axisJacobian_zero_iff H S L out x).mp jac
      rw [out,L.map_eq_zero_iff,zeroOnKernel x hx]
      exact all x hx ((axisPolar H S J c res x hx).symm.trans hv)
  rw [normal]
  constructor
  · intro all
    have a : c 0≠0 := by
      intro hz
      exact one_ne_zero (all ![1,0,0,0] rfl (by simp [hz]))
    have b : 3*c 1=0 := all ![3*c 1,0,-c 0,0] rfl (by simp;ring)
    have d : c 2=0 := all ![c 2,0,0,-c 0] rfl (by simp;ring)
    exact ⟨a,(mul_eq_zero.mp b).resolve_left (NeZero.ne (3:k)),d⟩
  · rintro ⟨ha,hb,hd⟩ x _ h
    simpa [hb,hd,ha] using h

/-- For the geometric single-line small-fibre family the existence of a
marked quadratic direction is equivalent to the coefficient test in the
given normal frame. Every rank-one direction is on the same ray. -/
theorem quadraticAxisSystem_iff [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    (H : NormalForms k 4 6) (line : singleLine H.base) (gen : H.genericallyFinite)
    (small : ∀ y≠0,affineDim (H.fiber y)≤1)
    (S : Vec k 4 ≃ₗ[k] Vec k 4) (L : Vec k 6 ≃ₗ[k] Vec k 6) (J : Vec k 4 →ₗ[k] Vec k 6)
    (c : Vec k 5) (out : ∀ x,H.mapValue (S x)=L (values x))
    (res : ∀ x,eval (S x) H.residual=dot (J x) (values x)+dot c (remainder x)) :
    sixOutputQuadraticAxisSystem H ↔ c 0≠0 ∧ c 1=0 ∧ c 2=0 := by
  let a := S (axis k)
  have na : a≠0 := fun h ↦ one_ne_zero (congrFun (S.map_eq_zero_iff.mp h) 2)
  have one : (jacobian H.outputs a).rank=1 := axisRank H S L out
  have base : H.mapValue a=0 := axisBase H S L out
  have test := axisCriterion_iff H S L J c out res
  constructor
  · rintro ⟨_,_,_,p,_,_,rank,all⟩
    have inf : H.base.Infinite := by
      intro finite
      obtain ⟨V,rk,fibre⟩ := normalForms_singleLine_zeroFiber H line
      have dim := affineDim_le_of_dimAtMost (normalForms_finiteBase_fibers H finite 0)
      rw [fibre,subspace_affineDim,rk] at dim
      norm_num at dim
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (six_geometric_lowRay H inf a na one p rank.le)
    apply test.mp
    intro x jx hx
    apply all x
    · have jac : jacobian H.outputs (s • a)=s • jacobian H.outputs a := by
        ext i j
        change eval (s • a) (pderiv j (H.outputs i))=s*eval a (pderiv j (H.outputs i))
        simpa only [pow_one] using (show (pderiv j (H.outputs i)).IsHomogeneous 1 from (H.quadratic i).pderiv).eval_smul s a
      rw [←hs,jac,smul_mulVec,show jacobian H.outputs a *ᵥ x=0 from jx,smul_zero]
    · rw [←hs,cubicGradient_smul H.cubic,dotProduct_smul,show x ⬝ᵥ gradientAt H.residual a=0 from hx,smul_zero]
  · intro coeff
    exact ⟨line,gen,small,a,na,base,one,test.mpr coeff⟩

/-- A geometric presentation with these coefficients is an input to the
quadratic-axis counting theorem for the original polynomial, with any
number of ambient coordinates. -/
theorem geomNormal_of_axisCoefficients {n : ℕ} [NeZero (2:Alg k)] [NeZero (3:Alg k)] (F : Poly k n)
    (H : NormalForms (Alg k) 4 6) (present : H.hasModel (geometric F))
    (line : singleLine H.base) (gen : H.genericallyFinite) (small : ∀ y≠0,affineDim (H.fiber y)≤1)
    (S : Vec (Alg k) 4 ≃ₗ[Alg k] Vec (Alg k) 4) (L : Vec (Alg k) 6 ≃ₗ[Alg k] Vec (Alg k) 6)
    (J : Vec (Alg k) 4 →ₗ[Alg k] Vec (Alg k) 6) (c : Vec (Alg k) 5)
    (out : ∀ x,H.mapValue (S x)=L (values x))
    (res : ∀ x,eval (S x) H.residual=dot (J x) (values x)+dot c (remainder x))
    (coeff : c 0≠0 ∧ c 1=0 ∧ c 2=0) : geomNormal F 4 6 sixOutputQuadraticAxisSystem :=
  ⟨H,present,(quadraticAxisSystem_iff H line gen small S L J c out res).mpr coeff⟩

end DimensionGrowth.SixOutputMixedFrame
