/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeBaseFreeLevels
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals

/-! The active normal quadrics have empty geometric projective base if the
common zero locus of the original radical polars is the tangent span. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def baseFreeRadicalPolars {K : Type} [Field K] {n : ℕ} (F : Poly K n) (A S : Submodule K (Vec K n)) : Prop :=
  ∀ z : Vec K n,(∀ a∈A,eval z (polar F a)=0) → z∈S

theorem quadricRadical_baseFreeFrame {k : Type} [Field k] [NeZero (2:Alg k)] {N R : ℕ}
    {F : Poly k (N+3)} (hom : F.IsHomogeneous 3) {H U : Submodule k (Vec k (N+3))}
    {A : Submodule (Alg k) (Vec (Alg k) (N+3))} (flag : normalFlag (geometric F) A (baseSpace U) (baseSpace H) R)
    (width : finrank k U=N) (free : baseFreeRadicalPolars (geometric F) A (baseSpace U))
    (E : Vec k (N+3) ≃ₗ[k] (Vec k N × Vec k 3)) (M : Mat k N) (rank : M.rank=R) (B : Fin N → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (span : ∀ v,v∈U ↔ (E v).2=0)
    (output : ∀ x t,eval (E.symm (0,t)) (polar F (E.symm (x,0)))=x ⬝ᵥ quadricZeroCentreOutputs B t)
    (kill : ∀ a,M*ᵥa=0 → ∀ v∈U,hessian F (E.symm (a,0))*ᵥv=0) :
    ∀ t : Vec (Alg k) 3,(∀ a : M.mulVecLin.ker,eval t (geometric (quadricRadicalOutputMap M B a))=0) → t=0 := by
  let η := algebraMap k (Alg k)
  let I := E.symm.toLinearMap.comp (LinearMap.inl k (Vec k N) (Vec k 3))
  let J := E.symm.toLinearMap.comp (LinearMap.inr k (Vec k N) (Vec k 3))
  let P := (LinearMap.snd k (Vec k N) (Vec k 3)).comp E.toLinearMap
  let J' := (J.toMatrix'.map η).mulVecLin
  let P' := (P.toMatrix'.map η).mulVecLin
  let D := M.mulVecLin.ker.map I
  have geom : baseSpace D=A := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
      exact groundHessian_mem_radical hom flag ((span _).mpr (by simp [I])) (kill a ha)
    · have inj : Function.Injective I := fun a b eq ↦ congrArg Prod.fst (E.symm.injective eq)
      have rk := M.mulVecLin.finrank_range_add_finrank_ker
      rw [finrank_range_mulVecLin,rank,finrank_fin_fun] at rk
      obtain ⟨_,_,_,_,_,_,_,_,_,_,dim⟩ := flag
      rw [baseSpace_finrank,width] at dim
      rw [baseSpace_finrank,show finrank k D=finrank k M.mulVecLin.ker from (Submodule.equivMapOfInjective I inj M.mulVecLin.ker).finrank_eq.symm]
      omega
  have proj : baseSpace U≤P'.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change P' (extendVec η x)=0
    rw [show P' (extendVec η x)=_ from geometricQuotient_extendVec P x,show P x=0 from (span x).mp hx]
    exact funext fun _ ↦ map_zero η
  have split : P'.comp J'=LinearMap.id := by
    apply (Pi.basisFun (Alg k) (Fin 3)).ext
    intro i
    have axis : extendVec η (Pi.single i (1:k))=Pi.single i 1 := by
      funext j;by_cases h : i=j <;> simp [h,extendVec,η]
    rw [Pi.basisFun_apply]
    change P' (J' (Pi.single i 1))=Pi.single i 1
    rw [←axis,show J' (extendVec η _)=_ from geometricQuotient_extendVec J _,show P' (extendVec η _)=_ from geometricQuotient_extendVec P _]
    simp [P,J,η]
  intro t van
  let z := J' t
  let f := dotProductEquiv (Alg k) (Fin (N+3)) (gradientAt (geometric F) z)
  have fzero : A≤f.ker := by
    rw [←geom]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨c,hc,rfl⟩,rfl⟩
    let a : M.mulVecLin.ker := ⟨c,hc⟩
    let Q := quadricRadicalOutputMap M B a
    have fsize : (2:ℕ)≤Cardinal.mk k := by
      have inj : Function.Injective (![0,1] : Vec k 2) := by intro i j e; fin_cases i <;> fin_cases j <;> simp_all
      simpa using Cardinal.mk_le_of_injective inj
    have eq : Q=linearPullback J (polar F (I c)) := (quadricRadicalOutput_homogeneous M B bh _ ⟨a,rfl⟩).funext_of_le_card
      (homogeneous_linearPullback J (cubicPolar_homogeneous hom _)) (fun u ↦ (quadricRadicalOutput_eval M B a u).trans
        ((output c u).symm.trans (eval_linearPullback J u _).symm)) fsize
    have pm : geometric (polar F (I c))=polar (geometric F) (extendVec η (I c)) := by
      simp only [geometric,η,polar,smul_eq_C_mul,map_sum,map_mul,MvPolynomial.map_C,pderiv_map,extendVec]
    have val := van a
    change eval t (MvPolynomial.map η Q)=0 at val
    rw [eq,linearPullback_baseChange,eval_linearPullback,show MvPolynomial.map η (polar F (I c))=_ from pm,eval_polar_eq_dot_gradient] at val
    change gradientAt (geometric F) z ⬝ᵥ extendVec η (I c)=0
    rw [dotProduct_comm];exact val
  have inside := free z (fun a ha ↦ by rw [eval_polar_eq_dot_gradient];exact (dotProduct_comm ..).trans (fzero ha))
  have zero : P'.comp J' t=0 := proj inside
  simpa only [split,LinearMap.id_coe,id_eq] using zero

end DimensionGrowth
