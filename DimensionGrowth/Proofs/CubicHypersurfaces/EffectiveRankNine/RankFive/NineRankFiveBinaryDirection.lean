/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveBinaryLevel
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveGridKernels
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagBlockFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals

/-! When the Hessian of the geometric radical polar has a null vector
off H, one such vector is defined over the residue field in a descended
span. It can be made the direction of the first normal coordinate. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def offHyperplaneRadicalDirection {K : Type} [Field K] {n : ℕ} (G : Poly K n) (A H : Submodule K (Vec K n)) : Prop :=
  ∃ u∈A,u≠0 ∧ ∃ p∉H,hessian G u *ᵥ p=0

private theorem normalAxisChange {k : Type} [Field k] (v : Vec k 3) (unit : v 0=1) :
    ∃ W : Vec k 3 ≃ₗ[k] Vec k 3,∀ t,W t=flagTailLift (Fin.tail t)+t 0 • v := by
  let T := flagTailLift.comp (LinearMap.funLeft k k (Fin.succ : Fin 2 → Fin 3))+
    (LinearMap.proj (R:=k) (φ:=fun _ : Fin 3 ↦ k) 0).smulRight v
  have eq (t : Vec k 3) : T t=flagTailLift (Fin.tail t)+t 0 • v := rfl
  have inj : Function.Injective T := (injective_iff_map_eq_zero T).mpr (fun t h ↦ by
    rw [eq] at h
    have y : t 0=0 := by simpa [flagTailLift,unit] using congrFun h 0
    rw [y,zero_smul,add_zero] at h
    funext i;cases i using Fin.cases with
    | zero => exact y
    | succ j => exact congrFun h j.succ)
  exact ⟨LinearEquiv.ofBijective T ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩,eq⟩

theorem rankFive_binaryRadical_ground {k : Type} [Field k] [NeZero (2:k)] [NeZero (2:Alg k)]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) {H U : Submodule k (Vec k 9)}
    {A : Submodule (Alg k) (Vec (Alg k) 9)} (flag : normalFlag (geometric F) A (baseSpace U) (baseSpace H) 5)
    (width : finrank k U=6) (axis : offHyperplaneRadicalDirection (geometric F) A (baseSpace H))
    (E : Vec k 9 ≃ₗ[k] (Vec k 6 × Vec k 3)) (M : Mat k 6) (rank : M.rank=5) (B : Fin 6 → Poly k 3)
    (span : ∀ v,v∈U ↔ (E v).2=0) (hyper : ∀ v,v∈H ↔ (E v).2 0=0)
    (output : ∀ x t,eval (E.symm (0,t)) (polar F (E.symm (x,0)))=x ⬝ᵥ quadricZeroCentreOutputs B t)
    (kill : ∀ a,M*ᵥa=0 → ∀ v∈U,hessian F (E.symm (a,0))*ᵥv=0) :
    ∃ (a : M.mulVecLin.ker),a≠0 ∧ ∃ (W : Vec k 3 ≃ₗ[k] Vec k 3) (P : Poly k 2),P.IsHomogeneous 2 ∧
      (∀ t,W t 0=t 0) ∧ ∀ t : Vec k 3,a.val ⬝ᵥ quadricZeroCentreOutputs B (W t)=eval (Fin.tail t) P := by
  classical
  let η := algebraMap k (Alg k)
  let lift := extendVec (n:=9) η
  have hk := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,rank,finrank_fin_fun] at hk
  let a := (finBasisOfFinrankEq k M.mulVecLin.ker (show finrank k M.mulVecLin.ker=1 by omega)) 0
  have na : a≠0 := Basis.ne_zero _ _
  let d := E.symm (a.val,0)
  have dg : lift d∈A := groundHessian_mem_radical hom flag ((span d).mpr (by simp [d])) (kill a.val a.property)
  obtain ⟨u,ua,nu,z,off,ann⟩ := axis
  obtain ⟨_,_,_,_,_,_,_,_,_,_,dim⟩ := flag
  rw [baseSpace_finrank,width] at dim
  have one : finrank (Alg k) A=1 := by omega
  obtain ⟨s,hs⟩ := exists_smul_eq_of_finrank_eq_one one (show (⟨u,ua⟩ : A)≠0 from fun h ↦ nu (congrArg Subtype.val h)) (⟨lift d,dg⟩ : A)
  have scaled : s • u=lift d := congrArg Subtype.val hs
  let V := (hessian F d).mulVecLin.ker
  have liftKernel : z∈baseSpace V := by
    rw [show baseSpace V=_ from hessianKernel_baseSpace F d]
    change hessian (geometric F) (lift d)*ᵥz=0
    have gh : (geometric F).IsHomogeneous 3 := hom.map _
    rw [←scaled,←cubicHessianMap_apply gh,map_smul,cubicHessianMap_apply gh,smul_mulVec,ann,smul_zero]
  have outside : ¬V≤H := fun sub ↦ off ((Submodule.span_mono (Set.image_mono sub) : baseSpace V≤baseSpace H) liftKernel)
  obtain ⟨p,hp,np⟩ := Set.not_subset.mp outside
  let y := (E p).2 0
  have ny : y≠0 := fun zero ↦ np ((hyper p).mpr zero)
  let v := y⁻¹ • (E p).2
  have unit : v 0=1 := inv_mul_cancel₀ ny
  let K := E.symm.toLinearMap.comp (LinearMap.inr k (Vec k 6) (Vec k 3))
  let D := hessian F d
  have null : D*ᵥ K v=0 := by
    have rep : K (E p).2=p-E.symm ((E p).1,0) := by apply E.injective;simp [K];ext <;> simp
    change D*ᵥ K (y⁻¹ • (E p).2)=0
    rw [map_smul,mulVec_smul,rep,mulVec_sub,show D*ᵥp=0 from hp,kill a.val a.property _ ((span _).mpr (by simp)),sub_zero,smul_zero]
  obtain ⟨W,form⟩ := normalAxisChange v unit
  let Q := polar F d
  have qh := cubicPolar_homogeneous hom d
  have matrix : quadricHessian k 9 Q=D := cubicHessianMap_apply hom d
  let P := linearPullback (K.comp flagTailLift) Q
  refine ⟨a,na,W,P,homogeneous_linearPullback _ qh,fun t ↦ ?_,fun t ↦ ?_⟩
  · rw [form]
    simp [flagTailLift,unit]
  · rw [←output,eval_linearPullback]
    change eval (K (W t)) Q=eval (K (flagTailLift (Fin.tail t))) Q
    let h := t 0 • K v
    have vanish : D*ᵥ h=0 := by rw [show h=_ from rfl,mulVec_smul,null,smul_zero]
    have ev := (quadricHessian_spec qh).2.2 h
    rw [show quadricHessian k 9 (polar F d)=D from matrix] at ev
    change h ⬝ᵥ (D*ᵥh)=2*eval h Q at ev
    rw [vanish,dotProduct_zero] at ev
    have zq : eval h Q=0 := (mul_eq_zero.mp ev.symm).resolve_left (NeZero.ne (2:k))
    rw [form,map_add,map_smul,show t 0 • K v=h from rfl,quadric_normalIncrement qh,matrix,vanish,zero_dotProduct,zq,add_zero,add_zero]

end DimensionGrowth
