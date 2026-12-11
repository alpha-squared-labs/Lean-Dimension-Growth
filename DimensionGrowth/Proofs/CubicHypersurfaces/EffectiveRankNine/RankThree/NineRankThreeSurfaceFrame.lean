/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryContractedSingularNet
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreePolarFactors
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTenFreePolarCover
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveGridKernels
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricResidueFlagDescent

/-! If the original radical polars have neither a common external null
axis nor a common hyperplane, any contracted line of the descended net
forces a nonsingular ground member. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem quadricRadical_surfaceFrame {k : Type} [Field k] [NeZero (2:k)] [NeZero (2:Alg k)] {N R : ℕ}
    {F : Poly k (N+3)} (hom : F.IsHomogeneous 3) {H U : Submodule k (Vec k (N+3))}
    {A : Submodule (Alg k) (Vec (Alg k) (N+3))} (flag : normalFlag (geometric F) A (baseSpace U) (baseSpace H) R)
    (width : finrank k U=N) (regular : noCommonRadicalHyperplane (geometric F) A (baseSpace U))
    (nonconic : ¬transverseRadicalPolarKernel (geometric F) A (baseSpace U))
    (E : Vec k (N+3) ≃ₗ[k] (Vec k N × Vec k 3)) (M : Mat k N) (rank : M.rank=R) (B : Fin N → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (span : ∀ v,v∈U ↔ (E v).2=0)
    (output : ∀ x t,eval (E.symm (0,t)) (polar F (E.symm (x,0)))=x ⬝ᵥ quadricZeroCentreOutputs B t)
    (kill : ∀ a,M*ᵥa=0 → ∀ v∈U,hessian F (E.symm (a,0))*ᵥv=0) :
    noContractedRadicalLine (quadricRadicalOutputMap M B).range ∨
      ∃ Q∈(quadricRadicalOutputMap M B).range,(quadricHessian k 3 Q).det≠0 := by
  let η := algebraMap k (Alg k)
  let I := E.symm.toLinearMap.comp (LinearMap.inl k (Vec k N) (Vec k 3))
  let P := (LinearMap.snd k (Vec k N) (Vec k 3)).comp E.toLinearMap
  let D := M.mulVecLin.ker.map I
  have geom : baseSpace D=A := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
      exact groundHessian_mem_radical hom flag ((span _).mpr (by simp [I])) (kill a ha)
    · have inj : Function.Injective I := fun a b e ↦ congrArg Prod.fst (E.symm.injective e)
      have rk := M.mulVecLin.finrank_range_add_finrank_ker
      rw [finrank_range_mulVecLin,rank,Module.finrank_fin_fun] at rk
      obtain ⟨_,_,_,_,_,_,_,_,_,_,dim⟩ := flag
      rw [baseSpace_finrank,width] at dim
      rw [baseSpace_finrank,show finrank k D=finrank k M.mulVecLin.ker from (Submodule.equivMapOfInjective I inj M.mulVecLin.ker).finrank_eq.symm]
      omega
  have present (a : M.mulVecLin.ker) : polar F (I a.val)=linearPullback P (quadricRadicalOutputMap M B a) := by
    apply (cubicPolar_homogeneous hom _).funext_of_le_card (homogeneous_linearPullback P (quadricRadicalOutput_homogeneous M B bh _ ⟨a,rfl⟩))
    · intro y
      let t := (E y).2
      let p := E.symm (0,t)
      let s := E.symm ((E y).1,0)
      have decomp : p+s=y := by rw [←map_add];simp [t]
      have ks := kill a.val a.property s ((span s).mpr (by simp [s]))
      change hessian F (I a.val) *ᵥ s=0 at ks
      have val (x : Vec k (N+3)) : x ⬝ᵥ hessian F (I a.val) *ᵥ x=2*eval x (polar F (I a.val)) := by
        rw [←cubicHessianMap_apply hom]
        exact (quadricHessian_spec (cubicPolar_homogeneous hom _)).2.2 x
      have shift : eval y (polar F (I a.val))=eval p (polar F (I a.val)) := by
        apply mul_left_cancel₀ (NeZero.ne (2:k))
        rw [←val,←val,←decomp,mulVec_add,ks,add_zero,add_dotProduct,
          (hessian_isSymm F (I a.val)).dotProduct_mulVec_comm (x:=s),ks,dotProduct_zero,add_zero]
      rw [shift,eval_linearPullback,quadricRadicalOutput_eval]
      exact output a.val t
    · have inj : Function.Injective (![0,1] : Vec k 2) := by intro i j e;fin_cases i <;> fin_cases j <;> simp_all
      simpa using Cardinal.mk_le_of_injective inj
  let V := (quadricRadicalOutputMap M B).range
  by_cases clean : noContractedRadicalLine V
  · exact Or.inl clean
  right
  by_contra! sing
  rcases ternaryContracted_singularNet V (quadricRadicalOutput_homogeneous M B bh) clean sing with axis|plane
  · obtain ⟨v,nv,kv⟩ := axis
    let z := E.symm (0,v)
    have zv : P z=v := by simp [P,z]
    have zu : z∉U := fun hz ↦ nv ((show (E z).2=v by simp [z]).symm.trans ((span z).mp hz))
    have own : D≤(hessian F z).mulVecLin.ker := by
      rintro t ⟨c,hc,rfl⟩
      let a : M.mulVecLin.ker := ⟨c,hc⟩
      let Q := quadricRadicalOutputMap M B a
      have qh := quadricRadicalOutput_homogeneous M B bh Q ⟨a,rfl⟩
      have vanish : gradientAt Q v=0 := (quadricHessianEval_gradient qh v).symm.trans (kv Q ⟨a,rfl⟩)
      change hessian F z *ᵥ I c=0
      rw [cubicHessian_mul_swap hom,←cubicHessianMap_apply hom]
      change quadricHessianEvalLinear z (polar F (I c))=0
      rw [quadricHessianEval_gradient (cubicPolar_homogeneous hom _) z,present a]
      funext i
      rw [gradientAt_linearPullback,zv,show gradientAt (quadricRadicalOutputMap M B a) v=0 from vanish]
      simp
    have lift : A≤(hessian (geometric F) (extendVec η z)).mulVecLin.ker := by
      rw [←geom,←hessianKernel_baseSpace]
      exact Submodule.span_mono (Set.image_mono own)
    apply nonconic ⟨extendVec η z,?_,fun a ha ↦ (cubicHessian_mul_swap (hom.map _) _ _).trans (lift ha)⟩
    intro inside
    exact zu ((show planeFieldPoints k (baseSpace U)=U from planeFieldPoints_extension U) ▸ (show z∈planeFieldPoints k (baseSpace U) from inside))
  · obtain ⟨l,nl,vl⟩ := plane
    let g := l.comp P
    have ng : g≠0 := by
      intro zero
      apply nl
      apply LinearMap.ext
      intro t
      have at₀ := DFunLike.congr_fun zero (E.symm (0,t))
      simpa [g,P] using at₀
    have dim := Module.Dual.finrank_ker_add_one_of_ne_zero ng
    rw [finrank_fin_fun] at dim
    have uh : U≤g.ker := by intro x hx;change l (P x)=0;rw [show P x=0 from (span x).mp hx,map_zero]
    have du : D≤U := by rintro x ⟨c,_,rfl⟩;exact (span _).mpr (by simp [I])
    apply regular (baseSpace g.ker) (by rwa [baseSpace_finrank]) (Submodule.span_mono (Set.image_mono uh))
    intro a ha x hx
    by_contra nz
    obtain ⟨d,hd,t,ht,hit⟩ := normalFlag_positive_ground hom (du.trans uh) ⟨a,geom.symm ▸ ha,x,hx,nz⟩
    obtain ⟨c,hc,rfl⟩ := hd
    let b : M.mulVecLin.ker := ⟨c,hc⟩
    apply hit
    rw [present b,eval_linearPullback]
    exact vl _ ⟨b,rfl⟩ _ ht

end DimensionGrowth
