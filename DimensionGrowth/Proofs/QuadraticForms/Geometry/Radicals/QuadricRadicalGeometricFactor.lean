/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeUncontractedFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm

/-! A geometric linear factor of the active ternary quadrics cuts a
hyperplane containing the original tangent span and killing every original
radical polar. The putative factor may be defined only over the closure. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def noCommonRadicalHyperplane {K : Type} [Field K] {n : ℕ} (F : Poly K n) (A S : Submodule K (Vec K n)) : Prop :=
  ∀ J : Submodule K (Vec K n),finrank K J+1=n → S≤J → ¬∀ a∈A,∀ x∈J,eval x (polar F a)=0

theorem quadricRadical_geometricUnfactored {k : Type} [Field k] [NeZero (2:k)] [NeZero (2:Alg k)] {N R : ℕ}
    {F : Poly k (N+3)} (hom : F.IsHomogeneous 3) {H U : Submodule k (Vec k (N+3))}
    {A : Submodule (Alg k) (Vec (Alg k) (N+3))} (flag : normalFlag (geometric F) A (baseSpace U) (baseSpace H) R)
    (width : finrank k U=N) (regular : noCommonRadicalHyperplane (geometric F) A (baseSpace U))
    (E : Vec k (N+3) ≃ₗ[k] (Vec k N × Vec k 3)) (M : Mat k N) (rank : M.rank=R) (B : Fin N → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (span : ∀ v,v∈U ↔ (E v).2=0)
    (output : ∀ x t,eval (E.symm (0,t)) (polar F (E.symm (x,0)))=x ⬝ᵥ quadricZeroCentreOutputs B t)
    (kill : ∀ a,M*ᵥa=0 → ∀ v∈U,hessian F (E.symm (a,0))*ᵥv=0) :
    ∀ L : Poly (Alg k) 3,L.IsHomogeneous 1 → L≠0 →
    ∃ Q∈(quadricRadicalOutputMap (M.map (algebraMap k (Alg k))) (fun i ↦ geometric (B i))).range,¬L∣Q := by
  let η := algebraMap k (Alg k)
  let I := E.symm.toLinearMap.comp (LinearMap.inl k (Vec k N) (Vec k 3))
  let P := (LinearMap.snd k (Vec k N) (Vec k 3)).comp E.toLinearMap
  let P' := (P.toMatrix'.map η).mulVecLin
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
  have proj : baseSpace U≤P'.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change P' (extendVec η x)=0
    rw [show P' (extendVec η x)=_ from geometricQuotient_extendVec P x,show P x=0 from (span x).mp hx]
    exact funext fun _ ↦ map_zero η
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
  intro L lin nl
  by_contra! divides
  obtain ⟨a,rfl⟩ := homogeneous_one lin
  have nz : a≠0 := by rintro rfl;apply nl;simp [linForm]
  let l := dotProductEquiv (Alg k) (Fin 3) a
  let g := l.comp P'
  have onto : Function.Surjective P' := geometricQuotient_surjective P (fun t ↦ ⟨E.symm (0,t),by simp [P]⟩)
  have ng : g≠0 := by
    intro eq
    apply (dotProductEquiv (Alg k) _).map_ne_zero_iff.mpr nz
    apply LinearMap.ext
    intro t
    obtain ⟨x,rfl⟩ := onto t
    exact DFunLike.congr_fun eq x
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero ng
  rw [Module.finrank_fin_fun] at dim
  apply regular g.ker dim (fun x hx ↦ by change l (P' x)=0;rw [show P' x=0 from proj hx,map_zero])
  intro c hc x hx
  let f := dotProductEquiv (Alg k) (Fin (N+3)) (gradientAt (geometric F) x)
  have van : A≤f.ker := by
    rw [←geom]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    let b : M.mulVecLin.ker := ⟨v,hv⟩
    let b' : (M.map η).mulVecLin.ker := ⟨extendVec η v,funext fun i ↦ (η.map_mulVec M v i).symm.trans ((congrArg η (congrFun (show M*ᵥv=0 from hv) i)).trans η.map_zero)⟩
    have pm : geometric (polar F (I v))=polar (geometric F) (extendVec η (I v)) := by
      simp only [geometric,η,polar,smul_eq_C_mul,map_sum,map_mul,MvPolynomial.map_C,pderiv_map,extendVec]
    have qmap : geometric (quadricRadicalOutputMap M B b)=quadricRadicalOutputMap (M.map η) (fun j ↦ geometric (B j)) b' := by
      change MvPolynomial.map η (∑ j,v j • B j)=∑ j,η (v j) • geometric (B j)
      simp only [smul_eq_C_mul,map_sum,map_mul,MvPolynomial.map_C,geometric,η]
    obtain ⟨Q,eq⟩ := divides _ ⟨b',rfl⟩
    have expr := congrArg (MvPolynomial.map η) (present b)
    rw [linearPullback_baseChange,show MvPolynomial.map η (quadricRadicalOutputMap M B b)=_ from qmap,eq] at expr
    have z : eval (P' x) (linForm a)=0 := by change l (P' x)=0 at hx;simpa [linForm,l,dotProduct] using hx
    change gradientAt (geometric F) x ⬝ᵥ extendVec η (I v)=0
    rw [dotProduct_comm]
    change dot (extendVec η (I v)) (gradientAt (geometric F) x)=0
    rw [←eval_polar_eq_dot_gradient,←pm]
    change eval x (MvPolynomial.map η (polar F (I v)))=0
    rw [expr,eval_linearPullback,map_mul,show eval _ (linForm a)=0 from z,zero_mul]
  rw [eval_polar_eq_dot_gradient]
  exact (dotProduct_comm ..).trans (van hc)

theorem noCommonRadicalHyperplane_of_uncontracted {K : Type} [Field K] {n : ℕ} {F : Poly K n} {A S : Submodule K (Vec K n)}
    (two : 2≤finrank K A) (unc : uncontractedRadicalPolars F A S) : noCommonRadicalHyperplane F A S := by
  intro J dim sub van
  have size := unc J A dim sub le_rfl van
  omega

end DimensionGrowth
