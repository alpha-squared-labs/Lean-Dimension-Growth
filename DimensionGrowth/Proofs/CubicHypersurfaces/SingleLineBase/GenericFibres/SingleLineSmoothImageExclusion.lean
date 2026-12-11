/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineSurfaceReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSmoothQuadricImage
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldQuadricImageFactors
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseOutputChange
import Mathlib.Algebra.MvPolynomial.Funext

/-! The base of four independent products from a smooth quadric relation
cannot be a single line, even if the linear factors have a common vertex.
The two factor-pair kernels would then coincide, forcing Jacobian rank at
most two everywhere. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

omit [IsAlgClosed k] [CharZero k] in
private theorem twoRowKernel_eq (A : Matrix (Fin 2) (Fin 4) k) (U : Submodule k (Vec k 4))
    (dim : finrank k U=2) (sub : A.mulVecLin.ker≤U) : A.mulVecLin.ker=U := by
  apply Submodule.eq_of_le_of_finrank_le sub
  have ranks := A.mulVecLin.finrank_range_add_finrank_ker
  have cap := A.rank_le_height
  rw [finrank_range_mulVecLin,finrank_fin_fun] at ranks
  change A.rank≤2 at cap
  change finrank k U≤finrank k A.mulVecLin.ker
  rw [dim]
  omega

omit [IsAlgClosed k] in
private theorem segreRelation_not_singlePlane (N : NormalForms k 4 4) (U : Submodule k (Vec k 4))
    (two : finrank k U=2) (base : ∀ x,N.mapValue x=0 ↔ x∈U)
    (identity : N.outputs 0*N.outputs 3=N.outputs 1*N.outputs 2) : False := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,q₀,q₁,q₂,q₃⟩ := fourQuadrics_segreFactors N.outputs N.quadratic N.independent identity
  obtain ⟨u,rfl⟩ := homogeneous_one ha
  obtain ⟨v,rfl⟩ := homogeneous_one hb
  obtain ⟨w,rfl⟩ := homogeneous_one hc
  obtain ⟨t,rfl⟩ := homogeneous_one hd
  let A : Matrix (Fin 2) (Fin 4) k := ![u,v]
  let B : Matrix (Fin 2) (Fin 4) k := ![w,t]
  have row (D : Matrix (Fin 2) (Fin 4) k) {x : Vec k 4} (hx : x∈D.mulVecLin.ker) (i : Fin 2) :
      eval x (linForm (D i))=0 := by
    simpa [linForm,Matrix.mulVec,dotProduct] using congrFun (LinearMap.mem_ker.mp hx) i
  have left : A.mulVecLin.ker=U := by
    apply twoRowKernel_eq A U two
    intro x hx
    have hu : eval x (linForm u)=0 := row A hx 0
    have hv : eval x (linForm v)=0 := row A hx 1
    apply (base x).mp
    funext i
    fin_cases i <;> simp [NormalForms.mapValue,q₀,q₁,q₂,q₃,hu,hv]
  have right : B.mulVecLin.ker=U := by
    apply twoRowKernel_eq B U two
    intro x hx
    have hw : eval x (linForm w)=0 := row B hx 0
    have ht : eval x (linForm t)=0 := row B hx 1
    apply (base x).mp
    funext i
    fin_cases i <;> simp [NormalForms.mapValue,q₀,q₁,q₂,q₃,hw,ht]
  obtain ⟨P,np,rank⟩ := fourQuadrics_genericJacobian N.outputs N.quadratic N.independent (by decide)
  obtain ⟨x,hx⟩ : ∃ x : Vec k 4, eval x P≠0 := by
    by_contra! h
    exact np (MvPolynomial.funext fun x ↦ (h x).trans (map_zero _).symm)
  have sub : U≤(jacobian N.outputs x).mulVecLin.ker := by
    intro z hz
    have l := left.symm ▸ hz
    have r := right.symm ▸ hz
    have hu : eval z (linForm u)=0 := row A l 0
    have hv : eval z (linForm v)=0 := row A l 1
    have hw : eval z (linForm w)=0 := row B r 0
    have ht : eval z (linForm t)=0 := row B r 1
    have quiet (i) : z∈vertex (N.outputs i) := by
      fin_cases i
      · change z∈vertex (N.outputs 0)
        rw [q₀]; exact linearProduct_vertex ha hc z hu hw
      · change z∈vertex (N.outputs 1)
        rw [q₁]; exact linearProduct_vertex ha hd z hu ht
      · change z∈vertex (N.outputs 2)
        rw [q₂]; exact linearProduct_vertex hb hc z hv hw
      · change z∈vertex (N.outputs 3)
        rw [q₃]; exact linearProduct_vertex hb hd z hv ht
    apply LinearMap.mem_ker.mpr
    funext i
    have van := congrArg (eval x) (show polar (N.outputs i) z=0 from quiet i)
    simpa [jacobian,polar,Matrix.mulVec,dotProduct,smul_eq_C_mul,mul_comm] using van
  have null : finrank k U ≤ finrank k (jacobian N.outputs x).mulVecLin.ker := Submodule.finrank_mono sub
  have ranks := (jacobian N.outputs x).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at ranks
  have high := rank x hx
  omega

/-- A single base line rules out every nonsingular quadratic relation
on the four outputs, leaving their residual cubic unrestricted. -/
theorem singleLine_quadricRelation_singular (M : NormalForms k 4 4) (line : singleLine M.base)
    {P : Poly k 4} (hom : P.IsHomogeneous 2) (rel : aeval M.outputs P=0) : (quadricHessian k 4 P).det=0 := by
  by_contra smooth
  obtain ⟨e,std⟩ := quadric_equivalentSegre hom smooth
  let A := e.toLinearMap.toMatrix'
  have sur : Function.Surjective A.mulVec := fun y ↦ by
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,e.toLinearMap.toMatrix'_mulVec x⟩
  have det : IsUnit Aᵀ.det := by rw [det_transpose];exact (mulVec_surjective_iff_isUnit.mp sur).map detMonoidHom
  obtain ⟨N,_,values,_⟩ := M.changeBlocks Aᵀ 0 1 det (by simp)
  have read (x) : N.mapValue x=e (M.mapValue x) := by simpa [A] using values x
  obtain ⟨U,two,base⟩ := normalForms_singleLine_zeroFiber M line
  refine segreRelation_not_singlePlane N U two (fun x ↦ ?_) ?_
  · rw [read,e.map_eq_zero_iff]
    exact Set.ext_iff.mp base x
  apply MvPolynomial.funext
  intro x
  have test := congrArg (aeval (R:=k) x) rel
  rw [comp_aeval_apply,map_zero] at test
  have van : eval (M.mapValue x) P=0 := test
  rw [std,sub_eq_zero,←read] at van
  exact (map_mul ..).trans (van.trans (map_mul ..).symm)

end DimensionGrowth
