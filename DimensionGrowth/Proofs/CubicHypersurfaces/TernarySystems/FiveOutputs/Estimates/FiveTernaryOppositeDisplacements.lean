/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryDifferential
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryDiscriminant
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSingular
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernarySectionHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import Mathlib.Algebra.MvPolynomial.Funext

/-! Geometric rank costs on the eight original displacement coordinates
of the eight-variable endpoint estimates. The five ternary quadrics are independent, with arbitrary
base and arbitrary residual cubic. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]
  (M : NormalForms k 3 5) (F : Poly k 8) (hom : F.IsHomogeneous 3)
  (e : Vec k 8 ≃ₗ[k] (Vec k 5 × Vec k 3))
  (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual)

include hom form

private theorem fiveTernary_lowRank_zeroNormal (h : Vec k 8) (low : (hessian F h).rank≤2) :
    (e h).2=0 := by
  by_contra nz
  have jac := fiveTernary_jacobianRank_lower M (e h).2 nz
  have cross := normalModel_displacementCrossRank M F hom e form h
  omega

private theorem fiveTernary_modelEffective : effective F=8 := by
  have vertexEq : vertex F={0} := by
    apply M.vertex_eq_zero_of_normal e.toLinearMap e.surjective form e.injective
    intro h hv
    have member : h∈(cubicHessianMap F).ker := (cubicHessianMap_ker hom).symm ▸ hv
    have zero : hessian F h=0 := (cubicHessianMap_apply hom h).symm.trans member
    exact fiveTernary_lowRank_zeroNormal M F hom e form h (by rw [zero,Matrix.rank_zero];decide)
  obtain ⟨same,total⟩ := vertex_kernel_rank F
  have trivial : (Fintype.linearCombination k (fun i ↦ pderiv i F)).ker=⊥ :=
    SetLike.coe_injective (same.symm.trans vertexEq)
  rwa [trivial,finrank_bot,add_zero] at total

private theorem fiveTernary_lowRank_codimension :
    codimAtLeast {h : Vec k 8 | (hessian F h).rank≤2} 4 := by
  let Q (c : Vec k 5) := ∑ i,c i • M.outputs i
  have quad (c) : (Q c).IsHomogeneous 2 :=
    IsHomogeneous.sum _ _ _ fun i _ ↦ by rw [smul_eq_C_mul];exact (M.quadratic i).C_mul _
  let S := {c : Vec k 5 | (quadricHessian k 3 (Q c)).rank<3}
  let T := {h : Vec k 8 | (hessian F h).rank≤2}
  let N := (LinearMap.snd k (Vec k 5) (Vec k 3)).comp e.toLinearMap
  let C := (LinearMap.fst k (Vec k 5) (Vec k 3)).comp e.toLinearMap
  let R := e.symm.toLinearMap.comp (LinearMap.inr k (Vec k 5) (Vec k 3))
  let J := e.symm.toLinearMap.comp (LinearMap.inl k (Vec k 5) (Vec k 3))
  have zeroNormal (h) (low : h∈T) := fiveTernary_lowRank_zeroNormal M F hom e form h low
  have step (h) (hn : (e h).2=0) : (quadricHessian k 3 (Q (C h))).rank≤(hessian F h).rank := by
    have polarEq : polar F h=linearPullback N (Q (C h)) := normalModel_freePolar M e.toLinearMap form h hn
    have backEq : linearPullback R (polar F h)=Q (C h) := by
      apply MvPolynomial.funext
      intro x
      rw [eval_linearPullback,polarEq,eval_linearPullback]
      change eval (e (e.symm (0,x))).2 _=_
      rw [e.apply_symm_apply]
    have eq : quadricHessian k 8 (polar F h)=hessian F h := cubicHessianMap_apply hom h
    rw [quadricHessian_rank_effective (quad _),←eq,quadricHessian_rank_effective (cubicPolar_homogeneous hom h),←backEq]
    exact effective_pullback_le_effective R (polar F h)
  have dim := linearImage_dimension_le S T C J
    (fun h hT ↦ (step h (zeroNormal h hT)).trans_lt (Nat.lt_succ_of_le hT))
    (fun h hT ↦ by
      change e.symm ((e h).1,0)=h
      rw [←zeroNormal h hT,Prod.mk.eta,e.symm_apply_apply])
  exact Or.inr ⟨by decide,dim.trans (affineDim_le_of_dimAtMost (fiveTernary_lowMember_dimension M))⟩

private theorem fiveTernary_middleRank_codimension :
    codimAtLeast {h : Vec k 8 | (hessian F h).rank≤4} 1 := by
  obtain ⟨p,full⟩ := fiveTernary_jacobianRank_full M
  let w := e.symm (0,p)
  have jac : (jacobian M.outputs (e w).2).rank=3 := by simpa [w] using full
  have cross := normalModel_displacementCrossRank M F hom e form w
  rw [jac] at cross
  let A : Mat (Poly k 8) 8 := Matrix.of fun i j ↦ pderiv i (pderiv j F)
  have evalA (z : Vec k 8) : A.map (eval z)=hessian F z := rfl
  have dim := fiveTernary_rankDrop_dimension (d:=7) A w (r:=5) (by rw [evalA];omega)
  have le : dimAtMost {z : Vec k 8 | (hessian F z).rank≤4} (7:ℕ) := by
    simpa only [evalA,Nat.lt_succ_iff] using dim
  exact Or.inr ⟨by decide,affineDim_le_of_dimAtMost le⟩

omit form

/-- In every eight-variable five-output presentation the cubic is
essential. Its original Hessian-rank loci of ranks at most two and
four have codimension at least four and one, respectively. -/
theorem fiveTernary_oppositeGeometry (model : M.hasModel F) :
    effective F=8 ∧ codimAtLeast {h | (hessian F h).rank≤2} 4 ∧
      codimAtLeast {h | (hessian F h).rank≤4} 1 := by
  obtain ⟨L,onto,values⟩ := model
  have dim : finrank k (Vec k 8)=finrank k (Vec k 5 × Vec k 3) := by simp [finrank_prod]
  let E := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr onto,onto⟩
  exact ⟨fiveTernary_modelEffective M F hom E values,fiveTernary_lowRank_codimension M F hom E values,
    fiveTernary_middleRank_codimension M F hom E values⟩

end DimensionGrowth
