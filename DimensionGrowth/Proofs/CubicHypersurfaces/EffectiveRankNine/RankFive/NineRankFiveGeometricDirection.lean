/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveIsotropicDirection
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularRadicalSystem

/-! The geometric radical polar in a descended flag pulls back from the
original ternary normal coordinates, including its smooth isotropic points. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def geometricSmoothRadicalZero {K : Type} [Field K] {n : ℕ}
    (F : Poly K n) (A H : Submodule K (Vec K n)) : Prop :=
  ∃ u∈A,u≠0 ∧ ∃ p∈H,eval p (polar F u)=0 ∧ hessian F u *ᵥ p≠0

theorem rankFive_radicalGeometricIsotropic {k : Type} [Field k] [NeZero (2:k)] [NeZero (2:Alg k)]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) {H U : Submodule k (Vec k 9)} {A : Submodule (Alg k) (Vec (Alg k) 9)}
    (flag : normalFlag (geometric F) A (baseSpace U) (baseSpace H) 5) (width : finrank k U=6)
    (isotropic : geometricSmoothRadicalZero (geometric F) A (baseSpace H))
    (E : Vec k 9 ≃ₗ[k] (Vec k 6 × Vec k 3)) (M : Mat k 6) (rank : M.rank=5)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (span : ∀ v,v∈U ↔ (E v).2=0) (hyper : ∀ v,v∈H ↔ (E v).2 0=0)
    (output : ∀ x t,eval (E.symm (0,t)) (polar F (E.symm (x,0)))=x ⬝ᵥ quadricZeroCentreOutputs B t)
    (kill : ∀ a,M*ᵥa=0 → ∀ v∈U,hessian F (E.symm (a,0))*ᵥv=0) :
    ∃ (a : M.mulVecLin.ker),a≠0 ∧ ∃ (g h : Vec (Alg k) 3),g 0=0 ∧
      let Q := geometric (quadricRadicalOutputMap M B a)
      eval g Q=0 ∧ eval (h+g) Q≠eval h Q := by
  classical
  let η := algebraMap k (Alg k)
  let lift := extendVec (n:=9) η
  have rk := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,rank,finrank_fin_fun] at rk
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
  let π := (LinearMap.snd k (Vec k 6) (Vec k 3)).comp E.toLinearMap
  let π' := (π.toMatrix'.map η).mulVecLin
  let Q := quadricRadicalOutputMap M B a
  let R := polar F d
  have rh := cubicPolar_homogeneous hom d
  have qh := quadricRadicalOutput_homogeneous M B bh _ ⟨a,rfl⟩
  have fsize : (2:ℕ)≤Cardinal.mk k := by
    have inj : Function.Injective (![0,1] : Vec k 2) := by intro i j eq;fin_cases i <;> fin_cases j <;> simp_all
    simpa using Cardinal.mk_le_of_injective inj
  have rep : R=linearPullback π Q := by
    apply rh.funext_of_le_card (homogeneous_linearPullback π qh) _ fsize
    intro x
    let t := E.symm (0,π x)
    let y := x-t
    have uy : y∈U := (span _).mpr (by simp [y,t,π])
    have vanish : (quadricHessian k 9 R)*ᵥy=0 := (cubicHessianMap_apply hom d) ▸ kill a.val a.property y uy
    have ev := (quadricHessian_spec rh).2.2 y
    change y ⬝ᵥ (quadricHessian k 9 R)*ᵥy=2*eval y R at ev
    rw [vanish,dotProduct_zero] at ev
    have zy := (mul_eq_zero.mp ev.symm).resolve_left (NeZero.ne (2:k))
    have unchanged := quadric_normalIncrement rh t y
    rw [vanish,zero_dotProduct,zy,add_zero,add_zero,show t+y=x from add_sub_cancel ..] at unchanged
    rw [eval_linearPullback,unchanged,show eval t R=_ from output a.val (π x),quadricRadicalOutput_eval]
  have pol : geometric R=polar (geometric F) (lift d) := by
    simp only [R,geometric,η,polar,smul_eq_C_mul,map_sum,map_mul,MvPolynomial.map_C,pderiv_map,lift,extendVec]
  have evalAll (x : Vec (Alg k) 9) : eval (π' x) (geometric Q)=eval x (polar (geometric F) (lift d)) := by
    rw [←pol,rep,show geometric (linearPullback π Q)=linearPullback π' (geometric Q) from linearPullback_baseChange η π Q,eval_linearPullback]
  have hz : eval p (polar (geometric F) (lift d))=0 := by
    rw [←scaled,eval_polar_eq_dot_gradient,show dot (s • u) (gradientAt (geometric F) p)=s*dot u (gradientAt (geometric F) p) from smul_dotProduct ..,
      ←eval_polar_eq_dot_gradient,iso,mul_zero]
  have gh : (geometric F).IsHomogeneous 3 := hom.map η
  have smooth : (hessian (geometric F) (lift d))*ᵥp≠0 := by
    rw [←scaled,←cubicHessianMap_apply gh,map_smul,cubicHessianMap_apply gh,smul_mulVec]
    exact smul_ne_zero ns active
  obtain ⟨x,touch⟩ : ∃ x,(hessian (geometric F) (lift d))*ᵥp ⬝ᵥ x≠0 := by
    by_contra! no
    exact smooth (dotProduct_eq_zero _ no)
  have onH : baseSpace H≤((LinearMap.proj (R:=Alg k) (φ:=fun _ : Fin 3 ↦ Alg k) 0).comp π').ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    change π' (extendVec η v) 0=0
    rw [show π' (extendVec η v)=_ from geometricQuotient_extendVec π v]
    exact (congrArg η ((hyper v).mp hv)).trans η.map_zero
  refine ⟨a,na,π' p,π' x,onH ph,(evalAll p).trans hz,?_⟩
  rw [←map_add,evalAll,evalAll]
  have eq := quadric_normalIncrement (cubicPolar_homogeneous gh (lift d)) x p
  rw [show quadricHessian (Alg k) 9 (polar (geometric F) (lift d))=hessian (geometric F) (lift d) from cubicHessianMap_apply gh _,hz,add_zero] at eq
  rw [eq]
  intro hit
  exact touch (by linear_combination hit)

end DimensionGrowth
