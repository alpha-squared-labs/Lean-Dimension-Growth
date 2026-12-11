/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineBaseDifferential
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryDiscriminant
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryEndpointModels
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernarySectionHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import Mathlib.Algebra.MvPolynomial.Funext

/-! A generically finite quadratic system with a single base line and
small nonzero affine fibres has a nonsingular member. In the adapted
binary coordinates the mixed block has no common left or right kernel. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] {f : ℕ}

namespace QuaternaryBaseFrame
variable {M : NormalForms k 4 f}

private def dualMixed (D : QuaternaryBaseFrame M) (c : Vec k f) :
    Vec k 2 →ₗ[k] Vec k 2 :=
  LinearMap.pi fun i ↦ (dotProductEquiv k _ c).comp (D.columns (Pi.single i 1))

private theorem dualMixed_pair (D : QuaternaryBaseFrame M) (c : Vec k f) (x z : Vec k 2) :
    x ⬝ᵥ D.dualMixed c z=c ⬝ᵥ D.transverse z x := by
  let F := (dotProductEquiv k _ c).comp (D.transverse z)
  have expand : x 0 • Pi.single (0:Fin 2) 1+x 1 • Pi.single (1:Fin 2) 1=x := by
    funext i; fin_cases i <;> simp
  calc
    _ = x 0 * F (Pi.single 0 1)+x 1 * F (Pi.single 1 1) := by rw [dotProduct,Fin.sum_univ_two]; rfl
    _ = F x := by rw [←expand, map_add,map_smul,map_smul]; simp

private theorem dualMixed_bijective [IsAlgClosed k] (D : QuaternaryBaseFrame M) (gen : M.genericallyFinite)
    (base : ∀ x z,M.mapValue (D.source (x,z))=0 ↔ x=0)
    (small : ∀ y≠0,affineDim (M.fiber y)≤1) :
    ∃ c,Function.Bijective (D.dualMixed c) := by
  let G (i j : Fin 2) := linForm (D.columns (Pi.single i 1) (Pi.single j 1))
  have val (c : Vec k f) (i j) : eval c (G i j)=(D.dualMixed c).toMatrix' i j := by
    rw [LinearMap.toMatrix'_apply]
    change eval c (linForm _) = c ⬝ᵥ _
    simp [linForm,dotProduct,mul_comm]
  by_contra! none
  have minors (h i l j) : G h l*G i j=G i l*G h j := by
    apply MvPolynomial.funext
    intro c
    let A := (D.dualMixed c).toMatrix'
    simp only [map_mul,val]
    change A h l*A i j=A i l*A h j
    by_contra ne
    have nz : (A.submatrix ![h,i] ![l,j]).det≠0 := by
      rw [det_fin_two]
      simpa [mul_comm,sub_ne_zero] using ne
    have rank : 2≤A.rank := by
      simpa only [rank_of_det_ne_zero nz,Fintype.card_fin] using A.rank_submatrix_le ![h,i] ![l,j]
    rw [←finrank_range_mulVecLin,show A.mulVecLin=D.dualMixed c from LinearMap.mulVecLin_toMatrix' _] at rank
    have dim : finrank k (D.dualMixed c).range + finrank k (D.dualMixed c).ker=2 :=
      (D.dualMixed c).finrank_range_add_finrank_ker.trans (finrank_fin_fun k)
    change 2≤finrank k (D.dualMixed c).range at rank
    have inject := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp
      (show finrank k (D.dualMixed c).ker=0 by omega))
    exact none c ⟨inject,LinearMap.injective_iff_surjective.mp inject⟩
  have hom (i j) : (G i j).IsHomogeneous 1 :=
    (homogeneousSubmodule (Fin f) k 1).sum_mem fun t _ ↦ (isHomogeneous_X k t).C_mul _
  rcases binaryLinearPencil_dichotomy D.dualMixed G hom val minors with
    ⟨w,nw,fixed⟩|⟨z,nz,kernel⟩
  · let x : Vec k 2 := ![w 1,-w 0]
    have nx : x≠0 := by
      intro zero
      have u : w 1=0 := congrFun zero 0
      have v : -w 0=0 := congrFun zero 1
      apply nw; funext j; fin_cases j
      · exact neg_eq_zero.mp v
      · exact u
    apply D.transverse_no_common_kernel base small nx
    intro z
    apply dotProduct_eq_zero
    intro c
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (fixed c z)
    rw [dotProduct_comm,←D.dualMixed_pair,←eq,dotProduct_smul,dotProduct,Fin.sum_univ_two]
    change a*(w 1*w 0+-w 0*w 1)=0
    ring
  · obtain ⟨x,inj⟩ := D.finite_injectiveColumns gen
    apply nz
    apply inj
    rw [map_zero,←D.transverse_apply]
    apply dotProduct_eq_zero
    intro c
    rw [dotProduct_comm,←D.dualMixed_pair,kernel,dotProduct_zero]

end QuaternaryBaseFrame

variable [IsAlgClosed k] [NeZero (2:k)]

/-- The original coefficient family contains a rank-four quaternary
quadric. Its two binary mixed directions form a perfect pairing. -/
theorem singleLine_nonsingularMember (M : NormalForms k 4 f) (line : singleLine M.base)
    (gen : M.genericallyFinite) (small : ∀ y≠0,affineDim (M.fiber y)≤1) :
    ∃ c : Vec k f,(quadricHessian k 4 (∑ i,c i • M.outputs i)).rank=4 := by
  obtain ⟨U,two,level⟩ := normalForms_singleLine_zeroFiber M line
  have zero (u) : M.mapValue u=0 ↔ u∈U := Set.ext_iff.mp level u
  obtain ⟨D,marked⟩ := quaternaryBaseFrame_marked M U two (fun u hu ↦ (zero u).mpr hu)
  have base (x z) : M.mapValue (D.source (x,z))=0 ↔ x=0 := (zero _).trans (marked x z)
  obtain ⟨c,bij⟩ := D.dualMixed_bijective gen base small
  let Q := ∑ i,c i • M.outputs i
  let H := quadricHessian k 4 Q
  have hom : Q.IsHomogeneous 2 := IsHomogeneous.sum _ _ _ fun i _ ↦ by
    rw [smul_eq_C_mul]; exact (M.quadratic i).C_mul _
  have sym : H.IsSymm := (quadricHessian_spec hom).1
  have val (v) : eval v Q=c ⬝ᵥ M.mapValue v := by simp [Q,dotProduct,NormalForms.mapValue,smul_eq_C_mul]
  have mixed (x y z : Vec k 2) : (H *ᵥ D.source (0,z)) ⬝ᵥ D.source (x,y)=x ⬝ᵥ D.dualMixed c z := by
    have inc := quadric_normalIncrement hom (D.source (x,y)) (D.source (0,z))
    rw [←map_add,show (x,y)+(0,z)=(x,y+z) from Prod.ext (add_zero _) rfl,val,val,val,
      (base 0 z).mpr rfl,dotProduct_zero,add_zero,D.split_columns,D.split_columns x y,map_add,
      dotProduct_add,dotProduct_add,dotProduct_add] at inc
    rw [D.dualMixed_pair,D.transverse_apply]
    linear_combination -inc
  have inject : Function.Injective H.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v killed
    obtain ⟨⟨x,y⟩,rfl⟩ := D.source.surjective v
    change H *ᵥ D.source (x,y)=0 at killed
    have xz : x=0 := by
      apply dotProduct_eq_zero
      intro w
      obtain ⟨z,rfl⟩ := bij.2 w
      rw [←mixed x y z, dotProduct_comm,sym.dotProduct_mulVec_comm,killed,dotProduct_zero]
    subst x
    have yz : D.dualMixed c y=0 := dotProduct_eq_zero _ fun w ↦ by
      rw [dotProduct_comm,←mixed w 0 y,killed,zero_dotProduct]
    have yy : y=0 := bij.1 (yz.trans (D.dualMixed c).map_zero.symm)
    simp [yy]
  refine ⟨c,?_⟩
  change H.rank=4
  rw [←finrank_range_mulVecLin,LinearMap.finrank_range_of_inj inject,finrank_fin_fun]

/-- Singular members of the original coefficient family form a proper
closed locus, also when there are only four outputs. -/
theorem singleLine_singularMember_dimension {d : ℕ} (M : NormalForms k 4 (d+1)) (line : singleLine M.base)
    (gen : M.genericallyFinite) (small : ∀ y≠0,affineDim (M.fiber y)≤1) :
    dimAtMost {c : Vec k (d+1) | (quadricHessian k 4 (∑ i,c i • M.outputs i)).rank<4} d := by
  let A : Mat (Poly k (d+1)) 4 := Matrix.of fun j l ↦ ∑ i,X i*C (quadricHessian k 4 (M.outputs i) j l)
  have model (c : Vec k (d+1)) : A.map (eval c)=quadricHessian k 4 (∑ i,c i • M.outputs i) := by
    ext j l; simp [A,Matrix.map_apply,Matrix.sum_apply]
  obtain ⟨c,full⟩ := singleLine_nonsingularMember M line gen small
  simpa only [model] using fiveTernary_rankDrop_dimension A c (r:=4) (by rw [model,full])

/-- In the original effective coordinates a zero normal shift and Hessian
rank at most three impose at least five joint conditions. -/
theorem singleLine_zeroNormalRank_codim {d n : ℕ} (M : NormalForms k 4 (d+1))
    (line : singleLine M.base) (gen : M.genericallyFinite) (small : ∀ y≠0,affineDim (M.fiber y)≤1)
    (F : Poly k n) (hom : F.IsHomogeneous 3) (e : Vec k n ≃ₗ[k] (Vec k (d+1) × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual) :
    codimAtLeast {h : Vec k n | (e h).2=0 ∧ (hessian F h).rank≤3} 5 := by
  let Q (c : Vec k (d+1)) := ∑ i,c i • M.outputs i
  have quad (c) : (Q c).IsHomogeneous 2 :=
    IsHomogeneous.sum _ _ _ fun i _ ↦ by rw [smul_eq_C_mul]; exact (M.quadratic i).C_mul _
  let S := {c : Vec k (d+1) | (quadricHessian k 4 (Q c)).rank<4}
  let T := {h : Vec k n | (e h).2=0 ∧ (hessian F h).rank≤3}
  let N := (LinearMap.snd k (Vec k (d+1)) (Vec k 4)).comp e.toLinearMap
  let C := (LinearMap.fst k (Vec k (d+1)) (Vec k 4)).comp e.toLinearMap
  let R := e.symm.toLinearMap.comp (LinearMap.inr k (Vec k (d+1)) (Vec k 4))
  let J := e.symm.toLinearMap.comp (LinearMap.inl k (Vec k (d+1)) (Vec k 4))
  have projects (h) (ht : h∈T) : C h∈S := by
    have polarEq : polar F h=linearPullback N (Q (C h)) := normalModel_freePolar M e.toLinearMap form h ht.1
    have recovers : linearPullback R (polar F h)=Q (C h) := by
      apply MvPolynomial.funext
      intro x
      rw [eval_linearPullback,polarEq,eval_linearPullback]
      change eval (e (e.symm (0,x))).2 _=_
      rw [e.apply_symm_apply]
    have rank := effective_pullback_le_effective R (polar F h)
    rw [recovers,←quadricHessian_rank_effective (quad _),←quadricHessian_rank_effective (cubicPolar_homogeneous hom h),
      show quadricHessian k n (polar F h)=hessian F h from cubicHessianMap_apply hom h] at rank
    exact rank.trans_lt (Nat.lt_succ_of_le ht.2)
  have dim := linearImage_dimension_le S T C J projects (fun h ht ↦ by
    change e.symm ((e h).1,0)=h
    rw [←show (e h).2=0 from ht.1,Prod.mk.eta,e.symm_apply_apply])
  have ambient := e.finrank_eq
  simp only [finrank_prod,finrank_fin_fun] at ambient
  exact Or.inr ⟨by omega,dim.trans ((affineDim_le_of_dimAtMost (singleLine_singularMember_dimension M line gen small)).trans_eq
    (by rw [show n-5=d by omega]))⟩

end DimensionGrowth
