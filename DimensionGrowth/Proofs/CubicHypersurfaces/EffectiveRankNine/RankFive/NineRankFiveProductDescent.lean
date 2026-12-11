/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveProductCoordinates
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagBlockFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularRadicalSystem

/-! Descent of the second linear factor of the unique radical polar when
the first factor is the equation of the original ground hyperplane. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def productRadicalPolar {K : Type} [Field K] {n : ℕ} (G : Poly K n) (A H : Submodule K (Vec K n)) : Prop :=
  ∃ (u : Vec K n) (l m : Vec K n →ₗ[K] K),u∈A ∧ u≠0 ∧ H=l.ker ∧ (∃ v∈H,m v≠0) ∧
    ∀ v,eval v (polar G u)=l v*m v

private theorem secondFactor_ground {k : Type} [Field k] [NeZero (2:k)] {n : ℕ} (Q : Poly k n) (hom : Q.IsHomogeneous 2)
    (H U : Submodule k (Vec k n)) (y : Vec k n →ₗ[k] k) (p : Vec k n) (yp : y p=1) (hyp : H=y.ker)
    (inside : U≤H) (kill : ∀ u∈U,(quadricHessian k n Q)*ᵥu=0)
    (l m : Vec (Alg k) n →ₗ[Alg k] Alg k) (geo : baseSpace H=l.ker) (active : ∃ v∈baseSpace H,m v≠0)
    (read : ∀ v : Vec k n,algebraMap k (Alg k) (eval v Q)=l (extendVec (algebraMap k (Alg k)) v)*m (extendVec (algebraMap k (Alg k)) v)) :
    ∃ f : Vec k n →ₗ[k] k,(∀ u∈U,f u=0) ∧ (∃ v∈H,f v≠0) ∧ ∀ v : Vec k n,eval v Q=y v*f v := by
  classical
  let η := algebraMap k (Alg k)
  let lift := extendVec (n:=n) η
  have off : p∉H := fun h ↦ one_ne_zero (yp.symm.trans (show p∈y.ker from hyp ▸ h))
  have np : l (lift p)≠0 := fun h ↦ off
    ((show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H) ▸ (show p∈planeFieldPoints k (baseSpace H) from geo ▸ (show lift p∈l.ker from h)))
  have normal (v : Vec k n) : l (lift v)=η (y v)*l (lift p) := by
    have h : v-(y v) • p∈H := hyp ▸ (show y (v-(y v) • p)=0 by simp [yp])
    have hv : lift (v-(y v) • p)∈baseSpace H := Submodule.subset_span ⟨_,h,rfl⟩
    have image : lift (v-(y v) • p)=lift v-(η (y v)) • lift p := by
      funext i;exact (η.map_sub _ _).trans (congrArg (fun u ↦ η (v i)-u) (η.map_mul _ _))
    simpa only [image,geo,LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,sub_eq_zero] using hv
  let M := quadricHessian k n Q
  let L := dotProductEquiv k (Fin n) (M *ᵥ p)
  let f := L-(eval p Q) • y
  have formula (v : Vec k n) : η (f v)=l (lift p)*m (lift v) := by
    have delta : L v=eval (v+p) Q-eval v Q-eval p Q := by
      change ((quadricHessian k n Q)*ᵥp) ⬝ᵥ v=_
      linear_combination -(quadric_normalIncrement hom v p)
    change η (L v-eval p Q*y v)=_
    have add : lift (v+p)=lift v+lift p := funext fun i ↦ η.map_add (v i) (p i)
    rw [delta,map_sub,map_sub,map_sub,map_mul,read,read,read]
    change l (lift (v+p))*m (lift (v+p))-l (lift v)*m (lift v)-l (lift p)*m (lift p)-l (lift p)*m (lift p)*η (y v)=_
    rw [add,map_add,map_add,normal v]
    ring
  refine ⟨f,?_,?_,?_⟩
  · intro u hu
    change (M *ᵥ p) ⬝ᵥ u-eval p Q*y u=0
    rw [dotProduct_comm,((quadricHessian_spec hom).1).dotProduct_mulVec_comm,kill u hu,dotProduct_zero,
      show y u=0 from (show u∈y.ker from hyp ▸ inside hu),mul_zero,sub_zero]
  · by_contra! van
    have le : baseSpace H ≤ m.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v,hv,rfl⟩
      have eq := formula v
      rw [van v hv,map_zero] at eq
      exact (mul_eq_zero.mp eq.symm).resolve_left np
    obtain ⟨v,hv,nv⟩ := active
    exact nv (le hv)
  · intro v
    apply η.injective
    rw [map_mul,formula,read]
    change l (lift v)*m (lift v)=_
    rw [normal,mul_assoc]

theorem rankFive_productRadical_ground {k : Type} [Field k] [NeZero (2:k)] [NeZero (2:Alg k)]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) {H U : Submodule k (Vec k 9)}
    {A : Submodule (Alg k) (Vec (Alg k) 9)} (flag : normalFlag (geometric F) A (baseSpace U) (baseSpace H) 5)
    (width : finrank k U=6) (prod : productRadicalPolar (geometric F) A (baseSpace H))
    (E : Vec k 9 ≃ₗ[k] (Vec k 6 × Vec k 3)) (M : Mat k 6) (rank : M.rank=5) (B : Fin 6 → Poly k 3)
    (span : ∀ v,v∈U ↔ (E v).2=0) (hyper : ∀ v,v∈H ↔ (E v).2 0=0)
    (output : ∀ x t,eval (E.symm (0,t)) (polar F (E.symm (x,0)))=x ⬝ᵥ quadricZeroCentreOutputs B t)
    (kill : ∀ a,M*ᵥa=0 → ∀ v∈U,hessian F (E.symm (a,0))*ᵥv=0) :
    ∃ (a : M.mulVecLin.ker),a≠0 ∧ ∃ W : Vec k 3 ≃ₗ[k] Vec k 3,(∀ t,W t 0=t 0) ∧
      ∀ t : Vec k 3,a.val ⬝ᵥ quadricZeroCentreOutputs B (W t)=t 0*t 1 := by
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
  obtain ⟨u,l,m,ua,nu,hl,active,product⟩ := prod
  obtain ⟨_,_,_,_,_,_,_,_,_,_,dim⟩ := flag
  rw [baseSpace_finrank,width] at dim
  have one : finrank (Alg k) A=1 := by omega
  have nu' : (⟨u,ua⟩ : A)≠0 := fun h ↦ nu (congrArg Subtype.val h)
  obtain ⟨s,hs⟩ := exists_smul_eq_of_finrank_eq_one one nu' (⟨lift d,dg⟩ : A)
  have scaled : s • u=lift d := congrArg Subtype.val hs
  have ns : s≠0 := by rintro rfl;exact nd (scaled.symm.trans (zero_smul ..))
  have read (v : Vec k 9) : η (eval v (polar F d))=l (lift v)*(s • m) (lift v) := by
    rw [evalPolar_extension η F v d]
    change eval (lift v) (polar (geometric F) (lift d))=_
    rw [←scaled,eval_polar_eq_dot_gradient,show dot (s • u) (gradientAt (geometric F) (lift v))=s*dot u (gradientAt (geometric F) (lift v)) from smul_dotProduct ..,
      ←eval_polar_eq_dot_gradient,product,LinearMap.smul_apply,smul_eq_mul]
    ring
  let y := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 3 ↦ k) 0).comp ((LinearMap.snd k (Vec k 6) (Vec k 3)).comp E.toLinearMap)
  let p := E.symm (0,![1,0,0])
  have yp : y p=1 := by simp [p,y]
  have inside : U≤H := fun v hv ↦ (hyper v).mpr (congrFun ((span v).mp hv) 0)
  obtain ⟨v,vh,nv⟩ := active
  have live : ∃ v∈baseSpace H,(s • m) v≠0 := ⟨v,vh,mul_ne_zero ns nv⟩
  obtain ⟨f,zero,nonzero,diag⟩ := secondFactor_ground (polar F d) (cubicPolar_homogeneous hom d) H U y p yp (Submodule.ext hyper)
    inside (fun u hu ↦ (show quadricHessian k 9 (polar F d)=hessian F d from cubicHessianMap_apply hom d) ▸ kill a.val a.property u hu)
    l (s • m) hl live read
  let K := E.symm.toLinearMap.comp (LinearMap.inr k (Vec k 6) (Vec k 3))
  let g := f.comp K
  have ng : g.comp flagTailLift≠0 := by
    intro eq
    obtain ⟨v,vh,nv⟩ := nonzero
    let t := (E v).2
    have tail : flagTailLift (Fin.tail t)=t := by
      funext i;cases i using Fin.cases with
      | zero => exact ((hyper v).mp vh).symm
      | succ j => rfl
    have van : f (K t)=0 := tail ▸ (show f (K (flagTailLift (Fin.tail t)))=0 from DFunLike.congr_fun eq _)
    have rep : E.symm ((E v).1,0)+K t=v := by apply E.injective;simp [K,t]
    apply nv
    rw [←rep,map_add,van,zero _ ((span _).mpr (by simp)),add_zero]
  obtain ⟨W,wy,wz⟩ := productNormalChange g ng
  refine ⟨a,na,W,wy,fun t ↦ ?_⟩
  rw [←output,diag]
  change y (E.symm (0,W t))*g (W t)=_
  rw [wz,show y (E.symm (0,W t))=t 0 from (by simpa [y] using wy t)]

end DimensionGrowth
