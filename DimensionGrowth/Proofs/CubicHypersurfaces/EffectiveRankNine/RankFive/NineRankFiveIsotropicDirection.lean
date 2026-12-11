/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveIsotropicSlope
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals

/-! A ground smooth isotropic point of the radical polar on H can be
made the last normal direction. The resulting scalar level is linear
in that direction except on at most one slope z/y. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

def groundSmoothRadicalZero {k : Type} [Field k] (F : Poly k 9) (A : Submodule (Alg k) (Vec (Alg k) 9)) (H : Submodule k (Vec k 9)) : Prop :=
  ∃ u∈A,u≠0 ∧ ∃ p∈H,let z := extendVec (algebraMap k (Alg k)) p
    eval z (polar (geometric F) u)=0 ∧ hessian (geometric F) u *ᵥ z≠0

theorem rankFive_isotropicRadical_ground {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (2:Alg k)]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) {H U : Submodule k (Vec k 9)}
    {A : Submodule (Alg k) (Vec (Alg k) 9)} (flag : normalFlag (geometric F) A (baseSpace U) (baseSpace H) 5)
    (width : finrank k U=6) (isotropic : groundSmoothRadicalZero F A H)
    (E : Vec k 9 ≃ₗ[k] (Vec k 6 × Vec k 3)) (M : Mat k 6) (rank : M.rank=5) (B : Fin 6 → Poly k 3)
    (span : ∀ v,v∈U ↔ (E v).2=0) (hyper : ∀ v,v∈H ↔ (E v).2 0=0)
    (output : ∀ x t,eval (E.symm (0,t)) (polar F (E.symm (x,0)))=x ⬝ᵥ quadricZeroCentreOutputs B t)
    (kill : ∀ a,M*ᵥa=0 → ∀ v∈U,hessian F (E.symm (a,0))*ᵥv=0) :
    ∃ (a : M.mulVecLin.ker),a≠0 ∧ ∃ (W : Vec k 3 ≃ₗ[k] Vec k 3) (κ δ : k → k),
      (∀ t,W t 0=t 0) ∧ (univ.filter fun s ↦ δ s=0).card≤1 ∧
      ∀ y s w : k,a.val ⬝ᵥ quadricZeroCentreOutputs B (W ![y,s*y,w])=κ s*y^2+δ s*y*w := by
  classical
  let η := algebraMap k (Alg k)
  let lift := extendVec (n:=9) η
  have hk := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,rank,finrank_fin_fun] at hk
  let a := (finBasisOfFinrankEq k M.mulVecLin.ker (show finrank k M.mulVecLin.ker=1 by omega)) 0
  have na : a≠0 := Basis.ne_zero _ _
  let d := E.symm (a.val,0)
  have dg : lift d∈A := groundHessian_mem_radical hom flag ((span d).mpr (by simp [d])) (kill a.val a.property)
  have nd : lift d≠0 := by
    intro hz
    have zero : d=0 := funext fun i ↦ η.injective ((congrFun hz i).trans η.map_zero.symm)
    have z := congrArg E zero
    rw [show d=_ from rfl,E.apply_symm_apply,map_zero] at z
    exact na (Subtype.ext (congrArg Prod.fst z))
  obtain ⟨u,ua,nu,p,ph,iso,active⟩ := isotropic
  obtain ⟨_,_,_,_,_,_,_,_,_,_,dim⟩ := flag
  rw [baseSpace_finrank,width] at dim
  have one : finrank (Alg k) A=1 := by omega
  obtain ⟨s,hs⟩ := exists_smul_eq_of_finrank_eq_one one (show (⟨u,ua⟩ : A)≠0 from fun h ↦ nu (congrArg Subtype.val h)) (⟨lift d,dg⟩ : A)
  have scaled : s • u=lift d := congrArg Subtype.val hs
  have ns : s≠0 := by rintro rfl;exact nd (scaled.symm.trans (zero_smul ..))
  let Q := polar F d
  let D := hessian F d
  have zero : eval p Q=0 := by
    apply η.injective
    rw [map_zero,show Q=polar F d from rfl,evalPolar_extension η]
    change eval (lift p) (polar (geometric F) (lift d))=0
    rw [←scaled,eval_polar_eq_dot_gradient,show dot (s • u) (gradientAt (geometric F) (lift p))=s*dot u (gradientAt (geometric F) (lift p)) from smul_dotProduct ..,
      ←eval_polar_eq_dot_gradient,iso,mul_zero]
  have nq : D*ᵥp≠0 := by
    intro vanish
    have mv : hessian (geometric F) (lift d)*ᵥlift p=0 := by
      rw [show hessian (geometric F) (lift d)=D.map η from Matrix.ext (hessianSamples_map η F d)]
      exact funext fun i ↦ (η.map_mulVec D p i).symm.trans ((congrArg η (congrFun vanish i)).trans η.map_zero)
    have gh : (geometric F).IsHomogeneous 3 := hom.map _
    rw [←scaled,←cubicHessianMap_apply gh,map_smul,cubicHessianMap_apply gh,smul_mulVec,smul_eq_zero,or_iff_right ns] at mv
    exact active mv
  let v := (E p).2
  have nv : v≠0 := fun z ↦ nq (kill a.val a.property p ((span p).mpr z))
  obtain ⟨W,wy,wv⟩ := normalLastAxis v ((hyper p).mp ph) nv
  let K := E.symm.toLinearMap.comp ((LinearMap.inr k (Vec k 6) (Vec k 3)).comp W.toLinearMap)
  let L := W.symm.toLinearMap.comp ((LinearMap.snd k (Vec k 6) (Vec k 3)).comp E.toLinearMap)
  let P := linearPullback K Q
  have qh := cubicPolar_homogeneous hom d
  have matrix : quadricHessian k 9 Q=D := cubicHessianMap_apply hom d
  have unchanged (x t : Vec k 9) (ht : t∈U) : eval (x+t) Q=eval x Q := by
    have zv : D*ᵥt=0 := kill a.val a.property t ht
    have ev := (quadricHessian_spec qh).2.2 t
    change t ⬝ᵥ (quadricHessian k 9 Q)*ᵥt=2*eval t Q at ev
    rw [matrix,zv,dotProduct_zero] at ev
    rw [quadric_normalIncrement qh,matrix,zv,zero_dotProduct,(mul_eq_zero.mp ev.symm).resolve_left (NeZero.ne (2:k)),add_zero,add_zero]
  have evalAll (x : Vec k 9) : eval (L x) P=eval x Q := by
    rw [show P=_ from rfl,eval_linearPullback]
    have tan : x-K (L x)∈U := (span _).mpr (by simp [K,L])
    have add := unchanged (K (L x)) (x-K (L x)) tan
    simpa only [add_sub_cancel] using add.symm
  let e : Vec k 3 := ![0,0,1]
  have ep : L p=e := (W.symm_apply_eq.mpr wv.symm)
  have isoP : eval e P=0 := ep ▸ (evalAll p).trans zero
  have hp := homogeneous_linearPullback K qh
  have smooth : (quadricHessian k 3 P)*ᵥe≠0 := by
    intro no
    apply nq
    apply dotProduct_eq_zero _
    intro x
    have t := quadric_normalIncrement hp (L x) (L p)
    rw [←map_add,evalAll,evalAll,evalAll,ep,no,zero_dotProduct,add_zero] at t
    have orig := quadric_normalIncrement qh x p
    change D*ᵥp ⬝ᵥ x=0
    rw [matrix] at orig
    linear_combination t-orig
  obtain ⟨κ,δ,count,phase⟩ := normalIsotropic_slope P hp isoP smooth
  refine ⟨a,na,W,κ,δ,wy,count,fun y s w ↦ ?_⟩
  rw [←output,←phase,show P=_ from rfl,eval_linearPullback]
  rfl

end DimensionGrowth
