/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalFibreLines
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A rank-three normal parameter gives an actual fibre line and a
geometric base point on it. Applied away from any fixed finite list
of possible centres this rules out a finite base altogether. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n f : ℕ}

/-- The rank-three Jacobian kernel and the radial vector are independent.
The quadratic outputs restrict to a common binary quadratic on their line. -/
theorem quaternaryNormal_fibreLine {F : Poly k n} (hom : F.IsHomogeneous 3)
    (on : ∀ x,eval x F=0 → (hessian F x).rank≤6) (M : NormalForms k 4 f) (model : M.hasModel F)
    (z : Vec k 4) (j : Fin f) (active : M.mapValue z j≠0) (rank : (jacobian M.outputs z).rank=3) :
    ∃ (w : Vec k 4) (d : k),w≠0 ∧ (∀ a : k,a • z+w≠0) ∧
      (∀ i,eval z (polar (M.outputs i) w)=0) ∧
      ∀ a b : k,M.mapValue (a • z+b • w)=(a^2+d*b^2) • M.mapValue z := by
  let J := (jacobian M.outputs z).mulVecLin
  have image : finrank k J.range=3 := (finrank_range_mulVecLin _).trans rank
  have dim := J.finrank_range_add_finrank_ker
  rw [image,finrank_fin_fun] at dim
  have kernel : J.ker≠⊥ := fun h ↦ by rw [h,finrank_bot] at dim; omega
  obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kernel
  have jw : J w=0 := hw
  have jz : J z≠0 := by
    intro zero
    have row := congrFun zero j
    change ∑ i,eval z (pderiv i (M.outputs j))*z i=0 at row
    have euler := congrArg (eval z) (M.quadratic j).sum_X_mul_pderiv
    simp only [map_sum,map_mul,eval_X,two_nsmul,map_add] at euler
    have eq : 2*eval z (M.outputs j)=0 := by
      rw [two_mul,←euler]
      simpa only [mul_comm] using row
    exact active ((mul_eq_zero.mp eq).resolve_left (by norm_num))
  have independent (a : k) (zero : a • z+w=0) : False := by
    have eq := congrArg J zero
    rw [map_add,map_smul,jw,add_zero,map_zero] at eq
    have az := (smul_eq_zero.mp eq).resolve_right jz
    exact nw (by simpa only [az,zero_smul,zero_add] using zero)
  have tangent (i) : eval z (polar (M.outputs i) w)=0 := by
    rw [eval_polar_eq_dot_gradient]
    have row := congrFun jw i
    change ∑ h,eval z (pderiv h (M.outputs i))*w h=0 at row
    simpa only [dot,gradientAt,mul_comm] using row
  obtain ⟨d,line⟩ := normalModel_tangentLine hom on M model z w j active rank.ge tangent
  exact ⟨w,d,nw,independent,tangent,line⟩

/-- On the geometric base of an essential, primitive normal system one
always finds more points than any fixed finite list. This uses the
Hessian bound on the original cubic. -/
theorem quaternaryNormal_infiniteBase [IsAlgClosed k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (on : ∀ x,eval x F=0 → (hessian F x).rank≤6) (M : NormalForms k 4 f) (model : M.hasModel F)
    (many : 4≤f) (upper : ∀ z,(jacobian M.outputs z).rank≤3)
    (essential : ∀ p,(∀ i,p∈vertex (M.outputs i)) → p=0)
    (primitive : ∀ D,(∀ i,D∣M.outputs i) → IsUnit D) : M.base.Infinite := by
  classical
  intro finite
  let centres := finite.toFinset.image (fun p : Point k 4 ↦ p.rep)
  have nz (p) (hp : p∈centres) : p≠0 := by
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
    exact q.rep_ne_zero
  let j : Fin f := ⟨0,by omega⟩
  obtain ⟨R,nR,avoid⟩ := primitiveForms_avoidFibreCentres M.outputs M.quadratic primitive essential j
    (M.independent.ne_zero j) centres nz
  obtain ⟨S,nS,lower⟩ := fourQuadrics_genericJacobian M.outputs M.quadratic M.independent many
  obtain ⟨z,nz⟩ : ∃ z : Vec k 4,eval z (R*S)≠0 := by
    by_contra! vanish
    exact mul_ne_zero nR nS (MvPolynomial.funext fun z ↦ (vanish z).trans (map_zero _).symm)
  rw [map_mul] at nz
  obtain ⟨nzj,avoids⟩ := avoid z (left_ne_zero_of_mul nz)
  obtain ⟨w,d,_,independent,_,line⟩ := quaternaryNormal_fibreLine hom on M model z j nzj
    ((upper z).antisymm (lower z (right_ne_zero_of_mul nz)))
  obtain ⟨a,root⟩ := IsAlgClosed.exists_pow_nat_eq (-d) (by decide : 0<2)
  let p := a • z+w
  let P := Projectivization.mk k p (independent a)
  obtain ⟨c,hc⟩ := Projectivization.exists_smul_eq_mk_rep k p (independent a)
  have rep : (c:k) • p=P.rep := hc
  have zero : M.mapValue p=0 := by
    simpa [p,root] using line a 1
  have base : P∈M.base := by
    change M.mapValue P.rep=0
    rw [←rep]
    funext i
    change eval ((c:k) • p) (M.outputs i)=0
    rw [(M.quadratic i).eval_smul,show eval p (M.outputs i)=0 from congrFun zero i,mul_zero]
  have saved : P.rep∈centres := Finset.mem_image.mpr ⟨P,finite.mem_toFinset.mpr base,rfl⟩
  obtain ⟨y,hy,i,distinct⟩ := avoids P.rep saved
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
  have coord : s • z+t • P.rep=(s+t*(c:k)*a) • z+(t*(c:k)) • w := by
    rw [←rep,smul_smul,add_smul]
    change s • z+(t*(c:k)) • (a • z+w)=_
    rw [smul_add,smul_smul,add_assoc]
  obtain ⟨e,multiple⟩ : ∃ e : k,M.mapValue (s • z+t • P.rep)=e • M.mapValue z :=
    ⟨_,coord ▸ line _ _⟩
  apply distinct
  change M.mapValue _ i*M.mapValue z j=M.mapValue _ j*M.mapValue z i
  rw [multiple]
  change e*M.mapValue z i*M.mapValue z j=e*M.mapValue z j*M.mapValue z i
  ring

/-- The linear four-space branch in the actual sevenfold has an infinite
projective common zero locus over the algebraic closure of its ground field. -/
theorem sevenfold_linearSpan_infiniteBase {K : Type} [Field K] [CharZero K] {F : Poly K 9}
    (geo : geoForm 3 F) (large : 8≤effective F) (image : affineDim (gaussCone (geometric F))≤5)
    (sing : affineDim (singularCone (geometric F))=5) (span : spanCase F 4) :
    ∃ s,∃ M : NormalForms (Alg K) 4 s,M.hasModel (geometric F) ∧ (s=4 ∨ s=5) ∧ M.base.Infinite := by
  obtain ⟨s,M,model,size,upper,_,ess,prim⟩ := sevenfold_linearSpan_normalBase geo large image sing span
  have hom : (geometric F).IsHomogeneous 3 := geo.1.map _
  have on := cubicGaussImage_hessianRank hom geo.2 (dimAtMost_of_affineDim_le _ (d:=5) image)
  exact ⟨s,M,model,size,quaternaryNormal_infiniteBase hom on M model (by omega) upper ess prim⟩

end DimensionGrowth
