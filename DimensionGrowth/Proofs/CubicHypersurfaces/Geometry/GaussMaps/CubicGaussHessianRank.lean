/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicGaussRelations
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! An upper bound for the dimension of the Gauss image gives a
pointwise Hessian rank bound on the whole integral cubic. A nonzero
Hessian minor and the derivatives of all the coordinate relations can
be tested simultaneously on the cubic. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n a : ℕ}

omit [IsAlgClosed k] in
private theorem relationSpace_hessianLine {F : Poly k n} (hom : F.IsHomogeneous 3)
    (x : Vec k n) (onF : eval x F=0) :
    cubicGaussRelationSpace F x ≤ (k ∙ gradientAt F x).comap (hessian F x).mulVecLin := by
  rintro u ⟨c,Q,A,relation,rfl⟩
  let w := gradientAt Q (gradientAt F x)
  let s := eval x A/2
  have ker : (hessian F x) *ᵥ (w-s • x)=0 := (cubicGaussRelation_kernel hom Q A relation x onF).1
  rw [mulVec_sub,mulVec_smul,sub_eq_zero,cubicHessian_mul_self hom] at ker
  apply Submodule.mem_span_singleton.mpr
  refine ⟨c*2+s*2,?_⟩
  change _=(hessian F x) *ᵥ (c • x+w)
  rw [mulVec_add,mulVec_smul,cubicHessian_mul_self hom,ker,smul_smul,smul_smul,add_smul]

/-- For a cubic over an algebraically closed field of characteristic
zero, an affine Gauss cone of dimension at most a forces all Hessians
at points of the cubic, including singular points, to have rank ≤ a+1. -/
theorem cubicGaussImage_hessianRank {F : Poly k n} (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (image : dimAtMost (gaussCone F) a) (y : Vec k n) (onY : eval y F=0) :
    (hessian F y).rank≤a+1 := by
  classical
  let I := Ideal.span {F}
  let V := zeroLocus k I
  let G (i : Fin n) := pderiv i F
  let : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  have on (x) (hx : x∈V) : eval x F=0 := hx _ (Ideal.mem_span_singleton_self F)
  have point (P : Poly k n) (off : P∉I) : ∃ x∈V, eval x P≠0 := by
    by_contra! missing
    exact off ((IsPrime.vanishingIdeal_zeroLocus (K:=k) I) ▸ (show P∈vanishingIdeal k V from missing))
  obtain ⟨j,nj⟩ : ∃ i,pderiv i F≠0 := by
    by_contra! zero
    have e := hom.sum_X_mul_pderiv
    simp only [zero,mul_zero,Finset.sum_const_zero,nsmul_eq_mul] at e
    exact irr.ne_zero ((mul_eq_zero.mp e.symm).resolve_left (by norm_num))
  have proper : pderiv j F∉I := by
    intro mem
    have le := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp mem) nj
    rw [hom.totalDegree irr.ne_zero,hom.pderiv.totalDegree nj] at le
    omega
  obtain ⟨p,hp,regular⟩ := point _ proper
  let S := gradientAt F '' V
  have sub : S⊆gaussCone F := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases sing : x∈singularCone F
    · exact ⟨p,on p hp,fun h ↦ regular (h.2 j),0,fun i ↦ (sing.2 i).trans (zero_mul _).symm⟩
    exact ⟨x,on x hx,sing,1,fun i ↦ (one_mul _).symm⟩
  let T (v : Fin (a+1) → Fin n) : Vec k n →ₗ[k] Vec k (a+1) := LinearMap.funLeft k k v
  let pull (v : Fin (a+1) → Fin n) (Q : Poly k (a+1)) := aeval G (linearPullback (T v) Q)
  have value (v Q) (x : Vec k n) : eval x (pull v Q)=eval (gradientAt F x ∘ v) Q := by
    change aeval (R:=k) x (aeval G _) = _
    simp only [comp_aeval_apply,MvPolynomial.aeval_eq_eval,eval_linearPullback]
    rfl
  have test (v : Fin (a+1) → Fin n) : ∃ (Q : Poly k (a+1)) (j : Fin (a+1)),
      pull v Q∈I ∧ pull v (pderiv j Q)∉I := by
    obtain ⟨P,np,van⟩ := coordinate_equation_of_dimension S (dimAtMost_subset sub image) (Nat.lt_succ_self a) v
    obtain ⟨tests,select⟩ := finiteTangentTests P np
    let S' := (fun x : Vec k n ↦ gradientAt F x ∘ v) '' V
    obtain ⟨⟨Q,i⟩,_,zero,z,⟨x,hx,rfl⟩,nz⟩ := select S' ⟨_,⟨p,hp,rfl⟩⟩
      (fun _ ⟨w,hw,eq⟩ ↦ eq ▸ van _ ⟨w,hw,rfl⟩)
    refine ⟨Q,i,?_,fun h ↦ nz ((value ..).symm.trans (hx _ h))⟩
    rw [← IsPrime.vanishingIdeal_zeroLocus (K:=k) I]
    intro w hw
    exact (value ..).trans (zero _ ⟨w,hw,rfl⟩)
  choose Q i relation nonzero using test
  let D := ∏ v,pull v (pderiv (i v) (Q v))
  have nd : D∉I := fun h ↦ by
    obtain ⟨v,_,h⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact nonzero v h
  let M : Mat (Poly k n) n := fun r c ↦ pderiv r (pderiv c F)
  obtain ⟨r,c,nz⟩ := (flagFrame_rank_iff_minor (hessian F y) _).mp le_rfl
  let minor := (M.submatrix r c).det
  have nminor : minor∉I := by
    intro mem
    obtain ⟨P,eq⟩ := Ideal.mem_span_singleton.mp mem
    have atY : eval y minor=0 := by rw [eq,map_mul,onY,zero_mul]
    rw [show minor=(M.submatrix r c).det from rfl,(eval y).map_det_submatrix] at atY
    exact nz atY
  obtain ⟨x,hx,unit⟩ := point (D*minor) (fun mem ↦ (Ideal.IsPrime.mem_or_mem inferInstance mem).elim nd nminor)
  rw [map_mul] at unit
  let g := gradientAt F x
  let L := cubicGaussRelationSpace F x
  let normals (v : Fin (a+1) → Fin n) := gradientAt (Q v) (g ∘ v)
  have active (v) : normals v≠0 := by
    have all : ∏ w,eval x (pull w (pderiv (i w) (Q w)))≠0 := by
      rw [←map_prod]; exact left_ne_zero_of_mul unit
    intro zero
    exact Finset.prod_ne_zero_iff.mp all v (Finset.mem_univ _) ((value ..).trans (congrFun zero (i v)))
  have orth : coordinateAnnihilator L ≤ coordinateTangent normals := by
    intro u hu v
    obtain ⟨A,rel⟩ := Ideal.mem_span_singleton.mp (relation v)
    have mem : gradientAt (linearPullback (T v) (Q v)) g∈L := ⟨0,_,A,rel,by rw [zero_smul,zero_add]⟩
    have h := (mem_coordinateAnnihilator L u).mp hu _ mem
    change dot u (gradientAt (linearPullback (T v) (Q v)) g)=0 at h
    rw [←eval_polar_eq_dot_gradient,polar_linearPullback,eval_linearPullback,eval_polar_eq_dot_gradient] at h
    exact h
  have cap := (Submodule.finrank_mono orth).trans (coordinateTangent_rank normals active)
  have codim := coordinateAnnihilator_rank L
  let H := hessian F x
  have incl := Submodule.finrank_mono (relationSpace_hessianLine hom x (on x hx))
  have dim := H.mulVecLin.lift_rank_comap_le (k ∙ g)
  simp only [← Submodule.finrank_eq_rank,Cardinal.lift_natCast] at dim
  have pre : finrank k ((k ∙ g).comap H.mulVecLin)≤finrank k (k ∙ g)+finrank k H.mulVecLin.ker := by exact_mod_cast dim
  have one : finrank k (k ∙ g)≤1 := by simpa using finrank_span_le_ncard (R:=k) {g} (Set.finite_singleton _)
  have ranks := H.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun] at ranks
  have atX : eval x minor≠0 := right_ne_zero_of_mul unit
  rw [show minor=(M.submatrix r c).det from rfl,(eval x).map_det_submatrix] at atX
  have transfer : (hessian F y).rank≤H.rank := (flagFrame_rank_iff_minor H _).mpr ⟨r,c,atX⟩
  change finrank k L≤finrank k ((k ∙ g).comap H.mulVecLin) at incl
  omega

end DimensionGrowth
