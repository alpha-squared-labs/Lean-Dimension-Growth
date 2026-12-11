/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseRadicalCoefficientRanks
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSmallImageInactive
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSmallImageOpposite
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeHessianPairs
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeGradientPairs
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import Mathlib.Algebra.MvPolynomial.Funext

/-! Over an active common radical the nonzero normal axis costs three
parameters and its rank-two coefficient pencil costs another two. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.NormalForms
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] {f n : ℕ}

omit [NeZero (2:k)] in
private theorem normalPencil_rank_le (M : NormalForms k 4 f) (F : Poly k n) (hom : F.IsHomogeneous 3)
    (e : Vec k n ≃ₗ[k] (Vec k f × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual)
    (h : Vec k n) : (quadricHessian k 4 ((∑ i,(e h).1 i • M.outputs i)+polar M.residual (e h).2)).rank≤(hessian F h).rank := by
  let R := e.symm.toLinearMap.comp (LinearMap.inr k (Vec k f) (Vec k 4))
  have read (x : Vec k 4) : e (R x)=(0,x) := e.apply_symm_apply _
  have pull : linearPullback R (polar F h)=(∑ i,(e h).1 i • M.outputs i)+polar M.residual (e h).2 := by
    apply MvPolynomial.funext
    intro x
    rw [eval_linearPullback,map_add,map_sum]
    have val := M.evaluatedPolar e.toLinearMap form (R x) h
    simp only [LinearEquiv.coe_toLinearMap,read,Pi.zero_apply,zero_mul,zero_add] at val
    simpa only [smul_eq_C_mul,map_mul,eval_C,mul_comm] using val
  have rk := effective_pullback_le_effective R (polar F h)
  rw [←quadricHessian_rank_effective (homogeneous_linearPullback R (cubicPolar_homogeneous hom h)),pull,
    ←quadricHessian_rank_effective (cubicPolar_homogeneous hom h),
    show quadricHessian k n (polar F h)=hessian F h from cubicHessianMap_apply hom h] at rk
  exact rk

theorem finiteBase_activeRadical_lowHessian (M : NormalForms k 4 f) (finite : M.base.Finite) (four : 4≤f)
    (active : M.activeOnNormalRadical) (F : Poly k n) (hom : F.IsHomogeneous 3)
    (e : Vec k n ≃ₗ[k] (Vec k f × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual) :
    codimAtLeast {h | (e h).2≠0 ∧ (jacobian M.outputs (e h).2).rank=0 ∧ (hessian F h).rank≤2} 5 := by
  let E := (e.trans (LinearEquiv.prodComm k (Vec k f) (Vec k 4))).trans (splitEndpointCoordinates k 4 f).symm
  let P := LinearMap.funLeft k k (Fin.castAdd f : Fin 4 → Fin (4+f))
  let S := {p : Vec k 4 | p≠0 ∧ (jacobian M.outputs p).rank=0}
  let T := {h | (e h).2≠0 ∧ (jacobian M.outputs (e h).2).rank=0 ∧ (hessian F h).rank≤2}
  let Z := E.symm ⁻¹' T
  have read (z : Vec k (4+f)) : e (E.symm z)=(back (m:=4) z,front (n:=f) z) := e.apply_symm_apply _
  obtain ⟨a,ca⟩ := M.outputRank_eq_constructible 0
  let O := (⊥ : Submodule k (Vec k 4))
  have co := quadricZeroCentre_linearSpace_complexity O
  obtain ⟨c,compl⟩ := constructibleComplement_bound 4 (4+(4+1)+1)
  have cs : ∃ b,complexity S b := by
    refine ⟨c+a+c*a,?_⟩
    convert (compl k _ co).inter ca using 1
    ext p
    exact and_congr (not_congr (Submodule.mem_bot k).symm) Iff.rfl
  obtain ⟨b,cb⟩ := cs
  obtain ⟨d,ch⟩ := hessianRankLt_complexity n 3
  have cz : ∃ m,complexity Z m := by
    let left := (4+f)+b
    let right := (4+f)+d
    refine ⟨left+right+left*right,?_⟩
    convert (complexity_linearPullback P cb).inter (complexity_linearPullback E.symm.toLinearMap (ch k F hom)) using 1
    ext z
    change ((e (E.symm z)).2≠0 ∧ (jacobian M.outputs (e (E.symm z)).2).rank=0 ∧ (hessian F (E.symm z)).rank≤2) ↔
      ((P z≠0 ∧ (jacobian M.outputs (P z)).rank=0) ∧ (hessian F (E.symm z)).rank<3)
    rw [read]
    exact ⟨fun h ↦ ⟨⟨h.1,h.2.1⟩,Nat.lt_succ_of_le h.2.2⟩,fun h ↦ ⟨h.1.1,h.1.2,Nat.le_of_lt_succ h.2⟩⟩
  obtain ⟨_,cx⟩ := cz
  have small : dimAtMost Z ((1+(f-2):ℕ):ℤ) := by
    apply incidence_dimension_over_head _ cx {p | (jacobian M.outputs p).rank≤0}
      (by simpa using M.finiteBase_jacobianRank_addOne finite 0) (d:=f-2) (by
      intro z hz
      have rank : (jacobian M.outputs (e (E.symm z)).2).rank=0 := hz.2.1
      rw [read] at rank
      exact rank.le)
    intro p
    by_cases hit : ∃ c : Vec k f,Fin.append p c∈Z
    swap
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr (fun c h ↦ hit ⟨c,h⟩))
    obtain ⟨c₀,hc⟩ := hit
    have coords (c : Vec k f) : e (E.symm (Fin.append p c))=(c,p) := (read _).trans (Prod.ext
      (funext (Fin.append_right p c)) (funext (Fin.append_left p c)))
    have np : p≠0 := by simpa only [coords] using (show (e (E.symm (Fin.append p c₀))).2≠0 from hc.1)
    have rank : (jacobian M.outputs p).rank=0 := by simpa only [coords] using
      (show (jacobian M.outputs (e (E.symm (Fin.append p c₀))).2).rank=0 from hc.2.1)
    have zero : jacobian M.outputs p=0 := Matrix.mulVecLin_injective (by
      have ker := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp ((finrank_range_mulVecLin (jacobian M.outputs p)).trans rank))
      simpa using ker)
    let D := polar M.residual p
    have ax : quadricHessian k 4 D *ᵥ p≠0 := by
      change quadricHessian k 4 (polar M.residual p) *ᵥ p≠0
      rw [show quadricHessian k 4 (polar M.residual p)=hessian M.residual p from cubicHessianMap_apply M.cubic p,cubicHessian_mul_self M.cubic]
      exact smul_ne_zero (NeZero.ne _) (fun dead ↦ np (active p zero dead))
    let A := {c : Vec k f | (quadricHessian k 4 ((∑ i,c i • M.outputs i)+D)).rank≤2}
    have cap : codimAtLeast A 2 := M.finiteBase_radical_coefficientRank finite four np zero D (cubicPolar_homogeneous M.cubic p) ax
    apply dimAtMost_subset (T:=A)
    · intro c hc
      have rk := M.normalPencil_rank_le F hom e form (E.symm (Fin.append p c))
      rw [coords] at rk
      exact rk.trans hc.2.2
    rcases cap with empty|⟨_,dim⟩
    · exact Or.inl empty
    exact dimAtMost_of_affineDim_le _ dim
  have cod : codimAtLeast Z 5 := Or.inr ⟨by omega,by
    rw [show 4+f-5=1+(f-2) by omega]
    exact affineDim_le_of_dimAtMost small⟩
  have result := codimAtLeast_surjectivePreimage E.toLinearMap E.surjective cod
  have eq : E ⁻¹' Z=T := Set.ext fun h ↦ by change E.symm (E h)∈T ↔ h∈T;rw [E.symm_apply_apply]
  change codimAtLeast (E ⁻¹' Z) 5 at result
  rwa [eq] at result

end DimensionGrowth.NormalForms
