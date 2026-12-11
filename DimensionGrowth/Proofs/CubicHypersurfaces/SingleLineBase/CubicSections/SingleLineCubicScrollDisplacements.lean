/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollTernaryMember
import all DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianWitness
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFanoDimension
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernarySectionHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineNonsingularMember

/-! The two Hessian displacement bounds for the full opposite character
sum of a cubic surface image. All ranks refer to the original cubic. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineCubicScroll
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]

omit [NeZero (2:k)] in
private theorem rankCut {n d r : ℕ} (F : Poly k n) (W : Submodule k (Vec k n))
    (rank : finrank k W≤d+1) (sub : ∀ h,(hessian F h).rank≤r → h∈W)
    (point : ∃ h∈W,r+1≤(hessian F h).rank) :
    dimAtMost {h | (hessian F h).rank≤r} d := by
  obtain ⟨p,hp,large⟩ := point
  obtain ⟨I,J,det⟩ := (flagFrame_rank_iff_minor _ _).mp large
  let Q := hessianMinorPolynomial F I J
  have cut := subspaceCut_dimension W Q rank (fun _ ↦ ⟨p,hp,(hessianMinor_eval F I J p).symm ▸ det⟩)
  apply dimAtMost_subset _ cut
  intro h hh
  refine ⟨sub h hh,?_⟩
  by_contra nz
  have lower := (flagFrame_rank_iff_minor (hessian F h) (r+1)).mpr
    ⟨I,J,fun zero ↦ nz ((hessianMinor_eval F I J h).trans zero)⟩
  exact (Nat.not_succ_le_self r) (lower.trans hh)

/-- Ranks at most two cost four conditions and ranks at most four cost one.
On the omitted axis the extra equation comes from a nonsingular ternary
member of the coefficient system, independently of the residual cubic. -/
theorem displacementRanks (F : Poly k 8) (hom : F.IsHomogeneous 3)
    (M : NormalForms k 4 4) (model : M.hasModel F) (shape : M.singleLineCubicImage) :
    codimAtLeast {h | (hessian F h).rank≤2} 4 ∧ codimAtLeast {h | (hessian F h).rank≤4} 1 := by
  obtain ⟨L,sur,values⟩ := model
  let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [finrank_prod])).mpr sur,sur⟩
  have form (v) : eval v F=dot (e v).1 (M.mapValue (e v).2)+eval (e v).2 M.residual := values v
  obtain ⟨D⟩ := frame_of_cubicImage M shape
  let N := (LinearMap.snd k (Vec k 4) (Vec k 4)).comp e.toLinearMap
  let A := (LinearMap.funLeft k k Fin.succ).comp (D.source.toLinearMap.comp N)
  have onto : Function.Surjective A := (LinearMap.funLeft_surjective_of_injective k k _ (Fin.succ_injective 3)).comp
    (D.source.surjective.comp (Prod.snd_surjective.comp sur))
  have rk := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rk
  have sub (v) (hv : (hessian F v).rank≤2) : v∈A.ker := by
    have lower := normalModel_displacementCrossRank M F hom e form v
    exact D.lowJacobian (e v).2 (by omega)
  obtain ⟨c,hc⟩ := D.exists_ternaryMember
  let h := e.symm (c,0)
  let Q := ∑ i,c i • M.outputs i
  let R := e.symm.toLinearMap.comp (LinearMap.inr k (Vec k 4) (Vec k 4))
  have read : e h=(c,0) := e.apply_symm_apply _
  have polarEq : polar F h=linearPullback N Q := by
    have eq := normalModel_freePolar M e.toLinearMap form h (show (e h).2=0 from congrArg Prod.snd read)
    simpa only [LinearEquiv.coe_toLinearMap,read] using eq
  have recovers : linearPullback R (polar F h)=Q := by
    apply MvPolynomial.funext
    intro x
    rw [eval_linearPullback,polarEq,eval_linearPullback]
    change eval (e (e.symm (0,x))).2 _=_
    rw [e.apply_symm_apply]
  have quad : Q.IsHomogeneous 2 := IsHomogeneous.sum _ _ _ fun i _ ↦ by
    rw [smul_eq_C_mul];exact (M.quadratic i).C_mul _
  have mem : h∈A.ker := by change Fin.tail (D.source (e h).2)=0;rw [read];simp only [map_zero];rfl
  have large := effective_pullback_le_effective R (polar F h)
  rw [recovers,←quadricHessian_rank_effective quad,←quadricHessian_rank_effective (cubicPolar_homogeneous hom h),
    show quadricHessian k 8 (polar F h)=hessian F h from cubicHessianMap_apply hom h] at large
  refine ⟨Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=4) (rankCut F A.ker (by omega) sub ⟨h,mem,hc.trans large⟩)⟩,?_⟩
  obtain ⟨p,jac⟩ := D.exists_largeJacobian
  have more := normalModel_displacementCrossRank M F hom e form (e.symm (0,p))
  rw [e.apply_symm_apply] at more
  apply Or.inr
  refine ⟨by decide,affineDim_le_of_dimAtMost (d:=7) (rankCut F ⊤ (by simp) (fun _ _ ↦ trivial)
    ⟨e.symm (0,p),trivial,?_⟩)⟩
  change 2*(jacobian M.outputs p).rank≤_ at more
  omega

end DimensionGrowth.SingleLineCubicScroll
