/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseMarkedHyperplane
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicHyperplaneGauss
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeDisplacements
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Opposite displacements for the plane-base model in the count with a plane in the base.
On the marked hyperplane a rank at most two forces a vertex direction
of the restricted cubic, including when the normal displacement is zero. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]

omit [NeZero (3:k)] in
private theorem planeBase_lowResidual {F : Poly k 8} (hom : F.IsHomogeneous 3)
    (M : NormalForms k 4 4) (L : Vec k 8 ≃ₗ[k] Vec k 4 × Vec k 4)
    (form : ∀ x,eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)
    (y : Module.Dual k (Vec k 4)) (e : Vec k 4 ≃ₗ[k] Vec k 4) (ny : y≠0)
    (values : ∀ z,M.mapValue z=y z • e z) (h : Vec k 8) (cut : y (L h).2=0)
    (low : (hessian F h).rank≤2) (z : Vec k 4) (hz : y z=0) :
    eval z (polar M.residual (L h).2)=0 := by
  by_cases dead : (L h).2=0
  · simp [dead,polar]
  obtain ⟨u,live⟩ : ∃ u,y u≠0 := by
    by_contra! all
    exact ny (LinearMap.ext all)
  have jac : jacobian M.outputs (L h).2≠0 := by
    intro zero
    have read := planeBase_jacobian_apply M y e values (L h).2 u
    rw [zero,zero_mulVec,cut,zero_smul,zero_add] at read
    exact dead ((smul_eq_zero.mp (e.map_eq_zero_iff.mp read.symm)).resolve_left live)
  have ker : z∈(jacobian M.outputs (L h).2).mulVecLin.ker := by
    change jacobian M.outputs (L h).2 *ᵥ z=0
    rw [planeBase_jacobian_apply M y e values,cut,hz,zero_smul,zero_smul,zero_add,map_zero]
  have van := normalModel_lowHessian_restriction M F hom L form h jac low z ker
  simpa only [values,hz,zero_smul,dot,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero] using van

omit [IsAlgClosed k] in
private theorem planeBase_vertexSingular {m : ℕ} {P : Poly k m} (hom : P.IsHomogeneous 3)
    {v : Vec k m} (kill : polar P v=0) : v∈singularCone P := by
  have matrix : hessian P v=0 := by
    rw [←cubicHessianMap_apply hom]
    change quadricHessian k m (polar P v)=0
    rw [kill,map_zero]
  have self := cubicHessian_mul_self hom v
  rw [matrix,zero_mulVec] at self
  have grad := (smul_eq_zero.mp self.symm).resolve_left (NeZero.ne (2:k))
  have entries (i) : eval v (pderiv i P)=0 := congrFun grad i
  have eq := congrArg (eval v) hom.sum_X_mul_pderiv
  simp only [map_sum,map_mul,entries,mul_zero,Finset.sum_const_zero,nsmul_eq_mul,map_natCast] at eq
  exact ⟨(mul_eq_zero.mp eq.symm).resolve_left (NeZero.ne (3:k)),entries⟩

/-- At singular codimension three the low Hessian loci in the original
eight geometric coordinates have codimensions at least three and one. -/
theorem planeBase_oppositeRanks {F : Poly k 8} (hom : F.IsHomogeneous 3)
    (sing : affineDim (singularCone F)=4) (M : NormalForms k 4 4)
    (L : Vec k 8 ≃ₗ[k] Vec k 4 × Vec k 4)
    (form : ∀ x,eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)
    (y : Module.Dual k (Vec k 4)) (e : Vec k 4 ≃ₗ[k] Vec k 4) (ny : y≠0)
    (values : ∀ z,M.mapValue z=y z • e z) :
    codimAtLeast {h | (hessian F h).rank≤2} 3 ∧ codimAtLeast {h | (hessian F h).rank≤4} 1 := by
  obtain ⟨H,width,cut,_,outside⟩ := planeBase_hessianRanks F hom M L.toLinearMap L.surjective form y e ny values
  have inside (x : Vec k 8) (lo : (hessian F x).rank≤4) : x∈H := by
    by_contra off
    rw [outside x off] at lo
    omega
  have upper := affineDim_mono (show {x | (hessian F x).rank≤4}⊆(H:Set _) from fun x hx ↦ inside x hx)
  rw [subspace_affineDim,show finrank k H=7 by omega] at upper
  refine ⟨Or.inr ⟨by decide,?_⟩,Or.inr ⟨by decide,upper⟩⟩
  let b := finBasis k H
  let J := frameEmbedding b
  obtain ⟨R,left⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (frameEmbedding_injective b))
  have back (x : Vec k 8) (hx : x∈H) : J (R x)=x := by
    let w := b.equivFun ⟨x,hx⟩
    have hxw : J w=x := congrArg Subtype.val (b.equivFun.symm_apply_apply _)
    exact hxw ▸ congrArg J (DFunLike.congr_fun left w)
  let N := ((LinearMap.snd k (Vec k 4) (Vec k 4)).comp L.toLinearMap).comp J
  have mark (w) : y (N w)=0 := (cut (J w)).mp (b.equivFun.symm w).property
  let P := linearPullback J F
  have restrict : P=linearPullback N M.residual := MvPolynomial.funext fun w ↦ by
    change eval w (linearPullback J F)=_
    rw [eval_linearPullback,eval_linearPullback,form,values,show y (L (J w)).2=0 from mark w,zero_smul]
    simp [dot,N]
  have mapLow (x : Vec k 8) (hx : (hessian F x).rank≤2) : R x∈singularCone P := by
    have on := inside x (hx.trans (by decide))
    have kill : polar P (R x)=0 := by
      rw [restrict,polar_linearPullback]
      apply MvPolynomial.funext
      intro w
      rw [eval_linearPullback,map_zero]
      change eval (N w) (polar M.residual (L (J (R x))).2)=0
      rw [back x on]
      exact planeBase_lowResidual hom M L form y e ny values x ((cut x).mp on) hx (N w) (mark w)
    exact planeBase_vertexSingular (homogeneous_linearPullback J hom) kill
  have dim := cubicHyperplane_singularBound hom (e:=4) (dimAtMost_of_affineDim_le _ (by simpa using sing.le))
    J (frameEmbedding_injective b) width
  exact (linearImage_dimension_le (singularCone P) {x | (hessian F x).rank≤2} R J mapLow (fun x hx ↦ back x (inside x (hx.trans (by decide))))).trans
    (affineDim_le_of_dimAtMost dim)

end DimensionGrowth
