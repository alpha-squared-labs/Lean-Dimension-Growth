/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalInfiniteBase
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldSpaceIncidence
import Mathlib.Algebra.MvPolynomial.Funext

/-! A covering family of projective lines in three-space whose general
member avoids every fixed centre has two skew members. Here the lines
are the actual fibres supplied by the original cubic Hessian. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n f : ℕ}

/-- A rank-three normal point and the kernel direction of its output
Jacobian, with the restriction of all outputs to the line they span. -/
structure NormalFibreLine (M : NormalForms k 4 f) where
  point : Vec k 4
  direction : Vec k 4
  coefficient : k
  point_ne : point≠0
  independent : direction∉k ∙ point
  kernel : (jacobian M.outputs point).mulVecLin.ker=k ∙ direction
  values : ∀ a b : k,M.mapValue (a • point+b • direction)=(a^2+coefficient*b^2) • M.mapValue point

variable {M : NormalForms k 4 f}

def NormalFibreLine.space (l : NormalFibreLine M) : Submodule k (Vec k 4) := k ∙ l.point ⊔ k ∙ l.direction

theorem NormalFibreLine.finrank_space (l : NormalFibreLine M) : finrank k l.space=2 := by
  have nd : l.direction≠0 := fun h ↦ l.independent (h ▸ Submodule.zero_mem _)
  have dis : Disjoint (k ∙ l.point) (k ∙ l.direction) := Submodule.disjoint_span_singleton_of_notMem l.independent
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (k ∙ l.point) (k ∙ l.direction)
  rwa [dis.eq_bot,finrank_bot,add_zero,finrank_span_singleton l.point_ne,finrank_span_singleton nd] at eq

private theorem NormalFibreLine.point_mem (l : NormalFibreLine M) : l.point∈l.space :=
  Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)

private theorem NormalFibreLine.values_on_space (l : NormalFibreLine M) (x : Vec k 4) (hx : x∈l.space) :
    ∃ c : k,M.mapValue x=c • M.mapValue l.point := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hv
  exact ⟨_,l.values a b⟩

private theorem quaternaryNormal_fibreAvoids [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (on : ∀ x,eval x F=0 → (hessian F x).rank≤6) (M : NormalForms k 4 f) (model : M.hasModel F)
    (many : 4≤f) (upper : ∀ z,(jacobian M.outputs z).rank≤3)
    (essential : ∀ p,(∀ i,p∈vertex (M.outputs i)) → p=0)
    (primitive : ∀ D,(∀ i,D∣M.outputs i) → IsUnit D)
    (W : Submodule k (Vec k 4)) (proper : W≠⊤) (centres : Finset (Vec k 4))
    (nc : ∀ p∈centres,p≠0) : ∃ l : NormalFibreLine M,l.point∉W ∧ ∀ p∈centres,p∉l.space := by
  classical
  let j : Fin f := ⟨0,by omega⟩
  obtain ⟨L,_,nL,van⟩ := linearForm_on_proper_subspace W proper
  obtain ⟨R,nR,avoid⟩ := primitiveForms_avoidFibreCentres M.outputs M.quadratic primitive essential j
    (M.independent.ne_zero j) centres nc
  obtain ⟨T,nT,lower⟩ := fourQuadrics_genericJacobian M.outputs M.quadratic M.independent many
  obtain ⟨z,nz⟩ : ∃ z : Vec k 4,eval z ((L*R)*T)≠0 := by
    by_contra! all
    exact mul_ne_zero (mul_ne_zero nL nR) nT (MvPolynomial.funext fun z ↦ (all z).trans (map_zero _).symm)
  simp only [map_mul,mul_ne_zero_iff] at nz
  obtain ⟨active,miss⟩ := avoid z nz.1.2
  have rank := (upper z).antisymm (lower z nz.2)
  obtain ⟨w,d,nw,ind,tangent,line⟩ := quaternaryNormal_fibreLine hom on M model z j active rank
  have outside : z∉W := fun h ↦ nz.1.1 (van z h)
  have wz : w∉k ∙ z := by
    rintro h
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp h
    exact ind (-a) (by rw [←ha,neg_smul,neg_add_cancel])
  let J := (jacobian M.outputs z).mulVecLin
  have jw : J w=0 := by
    funext i
    change ∑ h,eval z (pderiv h (M.outputs i))*w h=0
    simpa only [eval_polar_eq_dot_gradient,dot,gradientAt,mul_comm] using tangent i
  have image : finrank k J.range=3 := (Matrix.finrank_range_mulVecLin _).trans rank
  have dim := J.finrank_range_add_finrank_ker
  rw [image,finrank_fin_fun] at dim
  have size : finrank k J.ker=1 := Nat.add_left_cancel (show 3+finrank k J.ker=3+1 from dim)
  have ker : k ∙ w=J.ker := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem w J.ker).mpr jw) (by rw [finrank_span_singleton nw]; exact size.le)
  let l : NormalFibreLine M := ⟨z,w,d,fun zero ↦ outside (zero ▸ W.zero_mem),wz,ker.symm,line⟩
  refine ⟨l,outside,?_⟩
  intro p hp inside
  obtain ⟨y,hy,i,unequal⟩ := miss p hp
  have sub : k ∙ z ⊔ k ∙ p≤l.space := sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem p _).mpr inside)
  obtain ⟨c,eq⟩ := l.values_on_space y (sub hy)
  apply unequal
  change M.mapValue y i*M.mapValue z j=M.mapValue y j*M.mapValue z i
  rw [eq]
  change c*M.mapValue z i*M.mapValue z j=c*M.mapValue z j*M.mapValue z i
  ring

/-- Two genuine rank-three fibre lines of the quaternary normal system
are skew. This excludes both the star of a point and a planar family
using intrinsic hypotheses on the four original normal variables. -/
theorem quaternaryNormal_skewFibreLines [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (on : ∀ x,eval x F=0 → (hessian F x).rank≤6) (M : NormalForms k 4 f) (model : M.hasModel F)
    (many : 4≤f) (upper : ∀ z,(jacobian M.outputs z).rank≤3)
    (essential : ∀ p,(∀ i,p∈vertex (M.outputs i)) → p=0)
    (primitive : ∀ D,(∀ i,D∣M.outputs i) → IsUnit D) :
    ∃ l m : NormalFibreLine M,Disjoint l.space m.space := by
  classical
  have pick := quaternaryNormal_fibreAvoids hom on M model many upper essential primitive
  have proper (W : Submodule k (Vec k 4)) (rank : finrank k W<4) : W≠⊤ := by
    rintro rfl
    simp only [finrank_top,finrank_fin_fun,lt_self_iff_false] at rank
  obtain ⟨l,_,_⟩ := pick ⊥ (proper _ (by simp)) ∅ (by simp)
  obtain ⟨m,off,_⟩ := pick l.space (proper _ (by rw [l.finrank_space]; decide)) ∅ (by simp)
  by_cases skew : Disjoint l.space m.space
  · exact ⟨l,m,skew⟩
  let A := l.space
  let B := m.space
  let H := A⊔B
  let I := A⊓B
  have intersection : I≠⊥ := fun eq ↦ skew (disjoint_iff.mpr eq)
  have size := Submodule.finrank_sup_add_finrank_inf_eq A B
  have bigger : A<H := lt_of_le_of_ne le_sup_left (fun eq ↦ off
    (show m.point∈A from eq ▸ (show m.point∈H from (show B≤H from le_sup_right) m.point_mem)))
  have grow := Submodule.finrank_lt_finrank_of_lt bigger
  have positive := Submodule.one_le_finrank_iff.mpr intersection
  change finrank k H+finrank k I=finrank k l.space+finrank k m.space at size
  change finrank k l.space<finrank k H at grow
  rw [l.finrank_space,m.finrank_space] at size
  rw [l.finrank_space] at grow
  obtain ⟨p,hp,np⟩ := Submodule.exists_mem_ne_zero_of_ne_bot intersection
  obtain ⟨s,sh,avoid⟩ := pick H (proper H (by omega)) {p} (by simpa using np)
  by_cases sa : Disjoint s.space A
  · exact ⟨s,l,sa⟩
  by_cases sb : Disjoint s.space B
  · exact ⟨s,m,sb⟩
  exfalso
  let D := s.space⊓H
  have strict : D<s.space := lt_of_le_of_ne inf_le_left (fun eq ↦ sh
    (show s.point∈D from eq ▸ s.point_mem).2)
  have small := Submodule.finrank_lt_finrank_of_lt strict
  rw [s.finrank_space] at small
  have shared (U : Submodule k (Vec k 4)) (within : U≤H) (meet : ¬Disjoint s.space U) : s.space⊓U=D := by
    have pos := Submodule.one_le_finrank_iff.mpr (fun eq ↦ meet (disjoint_iff.mpr eq))
    exact Submodule.eq_of_le_of_finrank_le (inf_le_inf_left _ within) (by omega)
  have left := shared A le_sup_left sa
  have right := shared B le_sup_right sb
  have sub : D≤I := le_inf (left ▸ inf_le_right) (right ▸ inf_le_right)
  have pD := Submodule.one_le_finrank_iff.mpr (fun eq ↦ sa (disjoint_iff.mpr (left.trans eq)))
  have same : D=I := Submodule.eq_of_le_of_finrank_le sub (by omega)
  exact avoid p (Finset.mem_singleton_self _) (show p∈D from same ▸ hp).1

end DimensionGrowth
