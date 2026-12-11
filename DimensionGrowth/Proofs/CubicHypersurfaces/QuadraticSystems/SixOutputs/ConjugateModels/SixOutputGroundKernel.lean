/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputMovingRankOne
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixQuaternaryLineDescent
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineDifferential
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Combinatorics.Nullstellensatz

/-! For six original-field quadrics through one geometric line, a geometric
rank-one Jacobian determines a unique rational normal direction. In coordinates
over the field of presentation the missing mixed tensor factors over that field. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k]

private theorem six_geometric_lowRay [IsAlgClosed k] [NeZero (2:k)] (M : NormalForms k 4 6)
    (inf : M.base.Infinite) (p : Vec k 4) (np : p≠0) (hp : (jacobian M.outputs p).rank=1) :
    ∀ q : Vec k 4,(jacobian M.outputs q).rank≤1 → q∈k ∙ p := by
  obtain ⟨T,A,N,one,out,values,_⟩ := sixQuaternary_infiniteBase_adapted M inf
  obtain ⟨r,ray⟩ := baseLineQuotient_lowJacobian_line N A one out
  let v := T (baseLineCoordinates k r)
  have cover (q : Vec k 4) (low : (jacobian M.outputs q).rank≤1) : q∈k ∙ v := by
    obtain ⟨t,rfl⟩ := T.surjective q
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (ray t ((M.jacobianRank_changeCoordinates N T (LinearEquiv.refl k _) values t).le.trans low))
    exact Submodule.mem_span_singleton.mpr ⟨s,(T.map_smul s _).symm.trans (congrArg T hs)⟩
  have eq : k ∙ p=k ∙ v := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr (cover p hp.le))
    (by rw [finrank_span_singleton np];exact (finrank_span_le_card _).trans (by simp))
  simpa only [eq] using cover

private theorem six_matrix_rank_map {l : Type} [Field l] (φ : k →+* l) (D : Matrix (Fin 6) (Fin 4) k) :
    (D.map φ).rank=D.rank := by
  have bound (r : ℕ) : r≤(D.map φ).rank ↔ r≤D.rank := by
    rw [flagFrame_rank_iff_minor,flagFrame_rank_iff_minor]
    have det (p : Fin r ↪ Fin 6) (q : Fin r ↪ Fin 4) :
        ((D.map φ).submatrix p q).det=φ ((D.submatrix p q).det) := (φ.map_det _).symm
    simp only [det,map_ne_zero]
  exact le_antisymm ((bound _).mp le_rfl) ((bound _).mpr le_rfl)

private theorem six_rankOne_groundPoint [IsGalois k (Alg k)] [NeZero (2:k)] (H : NormalForms k 4 6)
    (inf : H.geometricModel.base.Infinite) (p : Vec (Alg k) 4) (np : p≠0) (base : H.geometricModel.mapValue p=0)
    (rank : (jacobian H.geometricModel.outputs p).rank=1) :
    ∃ w : Vec k 4,w≠0 ∧ H.mapValue w=0 ∧ (jacobian H.outputs w).rank=1 ∧
      ∀ q : Vec (Alg k) 4,(jacobian H.geometricModel.outputs q).rank≤1 → q∈(Alg k) ∙ extendVec (algebraMap k (Alg k)) w := by
  let K := Alg k
  let φ := algebraMap k K
  let M := H.geometricModel
  let : NeZero (2:K) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))⟩
  let V := K ∙ p
  have cover := six_geometric_lowRay M inf p np rank
  have stable (σ : K ≃ₐ[k] K) : geometricPlaneAction 4 σ V=V := by
    have same : jacobian M.outputs (extendVec σ.toRingHom p)=(jacobian M.outputs p).map σ.toRingHom := by
      ext i j
      change eval _ (pderiv j (geometric (H.outputs i)))=σ (eval p (pderiv j (geometric (H.outputs i))))
      rw [show pderiv j (geometric (H.outputs i))=geometric (pderiv j (H.outputs i)) from pderiv_map ..]
      exact geometricAut_eval σ (pderiv j (H.outputs i)) p
    have low : extendVec σ.toRingHom p∈V := cover _ (by rw [same,six_matrix_rank_map];exact rank.le)
    apply Submodule.eq_of_le_of_finrank_eq _ (geometricPlaneAction_finrank σ V)
    change geometricPlaneAction 4 σ (Submodule.span K {p})≤V
    rwa [geometricPlaneAction_span,Set.image_singleton,Submodule.span_singleton_le_iff_mem]
  let W := planeFieldPoints k V
  have desc : baseSpace W=V := baseSpace_of_galoisStable _ (fun σ ↦ congrArg SetLike.coe (stable σ))
  have one : finrank k W=1 := (baseSpace_finrank W).symm.trans
    ((congrArg (fun U : Submodule K (Vec K 4) ↦ finrank K U) desc).trans (finrank_span_singleton np))
  obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp one.ge)
  have extnz : extendVec φ w≠0 := by
    intro zero
    apply nw
    funext i
    exact (map_eq_zero φ).mp (congrFun zero i)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (show extendVec φ w∈V from hw)
  have nc : c≠0 := fun zero ↦ extnz (by simpa only [zero,zero_smul] using hc.symm)
  have scaled : jacobian M.outputs (c • p)=c • jacobian M.outputs p := by
    ext i j
    change eval (c • p) (pderiv j (M.outputs i))=c*eval p (pderiv j (M.outputs i))
    simpa only [pow_one] using (show (pderiv j (M.outputs i)).IsHomogeneous 1 from (M.quadratic i).pderiv).eval_smul c p
  have entry : jacobian M.outputs (extendVec φ w)=(jacobian H.outputs w).map φ := by
    ext i j
    change eval _ (pderiv j (map φ (H.outputs i)))=φ (eval w (pderiv j (H.outputs i)))
    rw [pderiv_map];exact (MvPolynomial.map_eval ..).symm
  have output : M.mapValue (extendVec φ w)=0 := by rw [←hc,M.quadraticValue_scale,base,smul_zero]
  have ray : K ∙ extendVec φ w=V := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr hw)
    (by rw [finrank_span_singleton extnz]; exact (finrank_span_singleton np).le)
  refine ⟨w,nw,funext (fun i ↦ (map_eq_zero φ).mp ((MvPolynomial.map_eval φ w (H.outputs i)).trans (congrFun output i))),?_,?_⟩
  · rw [←six_matrix_rank_map φ,←entry,←hc,scaled,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero nc)]
    exact rank
  · exact ray ▸ cover

private theorem six_grid_pullback (grid : Finset k) (size : 2<grid.card) (H : NormalForms k 4 6)
    (T : Vec k 4 ≃ₗ[k] Vec k 4) : ∃ N : NormalForms k 4 6,∀ x,N.mapValue x=H.mapValue (T x) := by
  let Q (i : Fin 6) := linearPullback T.toLinearMap (H.outputs i)
  have indep : LinearIndependent k Q := by
    refine Fintype.linearIndependent_iff.mpr fun c zero i ↦ Fintype.linearIndependent_iff.mp H.independent c ?_ i
    let P := ∑ j,c j • H.outputs j
    have hom : P.IsHomogeneous 2 := (homogeneousSubmodule (Fin 4) k 2).sum_mem
      fun j _ ↦ (homogeneousSubmodule (Fin 4) k 2).smul_mem _ (H.quadratic j)
    apply eq_zero_of_eval_zero_at_prod_finset P (fun _ ↦ grid)
      (fun j ↦ ((P.degreeOf_le_totalDegree j).trans hom.totalDegree_le).trans_lt size)
    intro x _
    obtain ⟨y,rfl⟩ := T.surjective x
    simpa only [P,Q,map_sum,smul_eq_C_mul,map_mul,eval_C,eval_linearPullback,LinearEquiv.coe_toLinearMap,map_zero] using congrArg (eval y) zero
  let N : NormalForms k 4 6 := ⟨Q,fun i ↦ homogeneous_linearPullback _ (H.quadratic i),indep,
    linearPullback T.toLinearMap H.residual,homogeneous_linearPullback _ H.cubic⟩
  exact ⟨N,fun x ↦ funext (fun i ↦ eval_linearPullback _ x (H.outputs i))⟩

/-- The nonzero rank-one locus over the algebraic closure gives an actual
rank-one base direction over the ground field. The ground linear projection
misses precisely the pure mixed tensor with this base factor. -/
theorem sixOutput_groundMixedKernel [IsGalois k (Alg k)] [NeZero (2:k)] (grid : Finset k)
    (size : 2<grid.card) (H : NormalForms k 4 6) (line : singleLine H.geometricModel.base)
    (existsRank : ∃ p≠0,H.geometricModel.mapValue p=0 ∧ (jacobian H.geometricModel.outputs p).rank=1) :
    ∃ (T : Vec k 4 ≃ₗ[k] Vec k 4) (A : Vec k 7 →ₗ[k] Vec k 6) (u z : Vec k 2),
      u≠0 ∧ z≠0 ∧ Function.Surjective A ∧
      (∀ x,H.mapValue (T x)=A (baseLineQuadraticValue x)) ∧
      A.ker=k ∙ ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1] ∧
      let w := T (baseLineCoordinates k z)
      w≠0 ∧ H.mapValue w=0 ∧ (jacobian H.outputs w).rank=1 ∧
        ∀ q : Vec (Alg k) 4,(jacobian H.geometricModel.outputs q).rank≤1 →
          q∈(Alg k) ∙ extendVec (algebraMap k (Alg k)) w := by
  let M := H.geometricModel
  have inf : M.base.Infinite := by
    intro finite
    obtain ⟨U,d,fibre⟩ := normalForms_singleLine_zeroFiber M line
    have cap := affineDim_le_of_dimAtMost (normalForms_finiteBase_fibers M finite 0)
    rw [fibre,subspace_affineDim,d] at cap
    norm_num at cap
  obtain ⟨p,np,base,rank⟩ := existsRank
  obtain ⟨w,nw,zero,low,cover⟩ := six_rankOne_groundPoint H inf p np base rank
  obtain ⟨T,A,onto,one,vals⟩ := sixQuaternary_groundLineQuotient grid size H M (fun _ ↦ rfl) inf
  obtain ⟨N,values⟩ := six_grid_pullback grid size H T
  have output (x) := (values x).trans (vals x)
  let t := T.symm w
  have small : (jacobian N.outputs t).rank≤1 := by
    change (jacobian N.outputs (T.symm w)).rank≤1
    rw [H.jacobianRank_changeCoordinates N T (LinearEquiv.refl k _) values,T.apply_symm_apply,low]
  have dead : ¬(t 0≠0 ∨ t 1≠0) := fun off ↦ (by decide : ¬3≤1)
    ((baseLineQuotient_jacobian_offPlane N A one output t off).trans small)
  push Not at dead
  let z : Vec k 2 := ![t 2,t 3]
  have coord : baseLineCoordinates k z=t := by funext i;fin_cases i <;> simp [baseLineCoordinates,z,dead.1,dead.2]
  have axis : T (baseLineCoordinates k z)=w := (congrArg T coord).trans (T.apply_symm_apply w)
  have nz : z≠0 := fun h ↦ nw (by simpa only [h,map_zero] using axis.symm)
  obtain ⟨u,nu,killed⟩ := baseLineQuotient_lowKernel N A output z (coord ▸ small)
  have ker : A.ker=k ∙ baseLineTensor u z := (Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr killed)
    (by rw [one,finrank_span_singleton (baseLineTensor_ne nu nz)])).symm
  refine ⟨T,A,u,z,nu,nz,onto,vals,?_,?_⟩
  · rw [ker]
    apply congrArg (fun v : Vec k 7 ↦ k ∙ v)
    funext i;fin_cases i <;> simp [baseLineTensor,baseLineMixedMap,baseLineTransverse]
  · dsimp only
    rw [axis]
    exact ⟨nw,zero,low,cover⟩

end DimensionGrowth
