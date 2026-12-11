/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSmallImageRankTwo
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSmallImageCoefficientPencil
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineOppositeRows
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeDisplacements
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSingular
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds
import Mathlib.Algebra.MvPolynomial.Funext

/-! Zero normal displacement and the original opposite table away
from common normal radical directions. All output image degrees are
allowed over the algebraic closure of the actual field. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.NormalForms
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] {f n : ℕ}

theorem finiteBase_zeroNormal_lowHessian (M : NormalForms k 4 f) (finite : M.base.Finite) (four : 4≤f)
    (F : Poly k n) (hom : F.IsHomogeneous 3) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual) :
    codimAtLeast {h : Vec k n | (e h).2=0 ∧ (hessian F h).rank≤2} 5 := by
  let Q (c : Vec k f) := ∑ i,c i • M.outputs i
  have quad (c) : (Q c).IsHomogeneous 2 :=
    IsHomogeneous.sum _ _ _ fun i _ ↦ by rw [smul_eq_C_mul]; exact (M.quadratic i).C_mul _
  let S := {c : Vec k f | (quadricHessian k 4 (Q c)).rank≤2}
  let T := {h : Vec k n | (e h).2=0 ∧ (hessian F h).rank≤2}
  let N := (LinearMap.snd k (Vec k f) (Vec k 4)).comp e.toLinearMap
  let C := (LinearMap.fst k (Vec k f) (Vec k 4)).comp e.toLinearMap
  let R := e.symm.toLinearMap.comp (LinearMap.inr k (Vec k f) (Vec k 4))
  let J := e.symm.toLinearMap.comp (LinearMap.inl k (Vec k f) (Vec k 4))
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
    exact rank.trans ht.2
  have dim := linearImage_dimension_le S T C J projects (fun h ht ↦ by
    change e.symm ((e h).1,0)=h
    rw [←show (e h).2=0 from ht.1,Prod.mk.eta,e.symm_apply_apply])
  have ambient := e.finrank_eq
  simp only [finrank_prod,finrank_fin_fun] at ambient
  have small := M.finiteBase_coefficientPencil_lowRank (by omega) finite 0
  have cod : codimAtLeast S 1 := by simpa only [add_zero] using small
  rcases cod with empty | ⟨_,size⟩
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr (fun h hh ↦ Set.eq_empty_iff_forall_notMem.mp empty _ (projects h hh)))
  exact Or.inr ⟨by omega,dim.trans (size.trans_eq (by rw [show n-5=f-1 by omega]))⟩

/-- All cubic variables are essential when the quadratic system has no
common nonzero normal radical. -/
theorem noNormalRadical_effective (M : NormalForms k 4 f)
    (noRadical : ∀ p,jacobian M.outputs p=0 → p=0) {F : Poly k (f+4)} (model : M.hasModel F)
    (hom : F.IsHomogeneous 3) : effective F=f+4 := by
  obtain ⟨L,sur,form⟩ := model
  have dims : finrank k (Vec k (f+4))=finrank k (Vec k f × Vec k 4) := by simp [finrank_prod]
  let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr sur,sur⟩
  have vertexEq : vertex F={0} := by
    apply M.vertex_eq_zero_of_normal L sur form e.injective
    intro h hh
    apply noRadical
    have ker : h∈(cubicHessianMap F).ker := (cubicHessianMap_ker hom).symm ▸ hh
    have cross := normalModel_displacementCrossRank M F hom e form h
    rw [show hessian F h=0 from (cubicHessianMap_apply hom h).symm.trans ker,rank_zero] at cross
    let A := jacobian M.outputs (e h).2
    have small : finrank k A.mulVecLin.range=0 := (finrank_range_mulVecLin A).trans (by change 2*A.rank≤0 at cross;omega)
    have lin := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp small)
    change A=0
    exact Matrix.mulVecLin_injective (by simpa using lin)
  obtain ⟨same,total⟩ := vertex_kernel_rank F
  have trivial : (Fintype.linearCombination k (fun i ↦ pderiv i F)).ker=⊥ :=
    SetLike.coe_injective (same.symm.trans vertexEq)
  rwa [trivial,finrank_bot,add_zero] at total

theorem finiteBase_noRadical_polarCosts (M : NormalForms k 4 f) (finite : M.base.Finite) (four : 4≤f)
    (noRadical : ∀ p,jacobian M.outputs p=0 → p=0) {F : Poly k (f+4)} (model : M.hasModel F)
    (hom : F.IsHomogeneous 3) (r : ℕ) :
    codimAtLeast {h | h∉(⊥ : Submodule k (Vec k (f+4))) ∧ (hessian F h).rank=r} (singleLineOppositeCost r) := by
  by_cases small : r=2
  · subst r
    obtain ⟨L,sur,form⟩ := model
    have dims : finrank k (Vec k (f+4))=finrank k (Vec k f × Vec k 4) := by simp [finrank_prod]
    let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr sur,sur⟩
    have both := codimAtLeast_union (M.finiteBase_zeroNormal_lowHessian finite four F hom e form)
      (M.finiteBase_nonradical_lowHessian finite four F hom e form)
    apply codim_subset _ both (by decide)
    rintro h ⟨_,two⟩
    by_cases zero : jacobian M.outputs (e h).2=0
    · exact Or.inl ⟨noRadical _ zero,two.le⟩
    · exact Or.inr ⟨zero,two.le⟩
  refine codim_subset ?_ (M.finiteBase_hessianRank_addTwo four model hom finite r) ?_
  · intro h hh
    exact (show (hessian F h).rank=r from hh.2).le
  by_cases hi : 5≤r
  · unfold singleLineOppositeCost
    split <;> (try split) <;> omega
  have rlo : r≤4 := by omega
  interval_cases r <;> first | contradiction | decide

/-- Original-residue opposite rows for every image degree with no
common nonzero normal radical. -/
theorem finiteBase_noRadical_oppositeRows (gauss : Claim.quadraticAndScalarSums) (f : ℕ) (four : 4≤f) :
    let n := f+4
    ∃ b : ℕ,(oppositeRankTable n singleLineOppositeCost).length≤b ∧
      ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (F : Poly k n) (ψ : AddChar k ℂ),
        F.IsHomogeneous 3 → geomNormal F 4 f (fun M ↦ M.base.Finite ∧ ∀ p,jacobian M.outputs p=0 → p=0) →
        ψ≠1 → ringChar k≠2 → rows (fun z : Vec k (n+n) ↦ if front z=0 then 0 else
          scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) (oppositeRankTable n singleLineOppositeCost) b 2 := by
  intro n
  obtain ⟨b,len,use⟩ := oppositeCubic_rankRows gauss n singleLineOppositeCost (by
    intro r _
    unfold singleLineOppositeCost n
    split <;> (try split) <;> omega)
  refine ⟨b,len,?_⟩
  rintro k _ _ _ _ F ψ hom ⟨M,model,finite,radical⟩ nt odd
  let φ := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))⟩
  have geo := hom.map φ
  have eff := (effective_baseChange (E:=Alg k) F).symm.trans (M.noNormalRadical_effective radical model geo)
  have origin (h : Vec k n) : geomGrid (⊥ : Submodule (Alg k) (Vec (Alg k) n)) h ↔ h=0 := by
    change extendVec φ h=0 ↔ _
    exact ⟨fun eq ↦ funext fun i ↦ φ.injective ((congrFun eq i).trans φ.map_zero.symm),fun eq ↦ by ext;simp [eq,extendVec]⟩
  simpa only [origin] using use k F ψ ⊥ hom eff nt odd (M.finiteBase_noRadical_polarCosts finite four radical model geo)

end DimensionGrowth.NormalForms
