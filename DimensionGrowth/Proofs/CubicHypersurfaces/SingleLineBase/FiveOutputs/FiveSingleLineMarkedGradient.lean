/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteFibreGeometry
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteFibreGeometry
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPolarImages
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The marked gradient of a low-rank polar gives an invariant section as
soon as its image has positive rank. In the rank-one case the common
factor is the marked gradient itself. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [CharZero k] {n : ℕ}

omit [CharZero k] in
private theorem vanishesOnGradientKernel {V : Type*} [AddCommGroup V] [Module k V]
    (H : V →ₗ[k] Mat k n) (p : Vec k n) (A : V →ₗ[k] Module.Dual k (Vec k n))
    (gradient : ∀ h,A h=(H h).toBilin' p) (sym : ∀ h,(H h).IsSymm) (low : ∀ h,(H h).rank≤2)
    (zero : ∀ h,(H h).toBilin' p p=0) (rank : finrank k A.range=1) (a : V) (ha : A a≠0) :
    ∀ h x,A a x=0 → (H h).toBilin' x x=0 := by
  let e : A.range := ⟨A a,a,rfl⟩
  have nonzero : e≠0 := fun z ↦ ha (congrArg Subtype.val z)
  have proportional (g : V) : ∃ c : k,c • A a=A g := by
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' e nonzero).mp rank ⟨A g,g,rfl⟩
    exact ⟨c,congrArg Subtype.val hc⟩
  intro h x hx
  have vanish (g : V) (active : A g≠0) : (H g).toBilin' x x=0 := by
    obtain ⟨m,_,eq⟩ := fiveSingleLineFinite_markedFactor (H g) p (sym g) (low g) (zero g)
      (by rwa [←gradient])
    obtain ⟨c,hc⟩ := proportional g
    rw [eq,←gradient,←hc,LinearMap.smul_apply,hx,smul_zero,zero_mul]
  by_cases pos : A h≠0
  · exact vanish h pos
  have z : A h=0 := not_ne_iff.mp pos
  have sum := vanish (h+a) (by simpa only [map_add,z,zero_add] using ha)
  simpa only [map_add,LinearMap.add_apply,vanish a ha,add_zero] using sum

/-- At a point of Hessian rank at least eight, each actual singular-space
difference class of dimension at least n−7 whose polars all have rank at
most two gives an invariant hyperplane over the same field. -/
theorem fiveSingleLineFinite_activeMarkedSection {F : Poly k n} (hom : F.IsHomogeneous 3)
    (S : Submodule k (Vec k n)) (sing : (S:Set _)⊆singularCone F)
    (X : Set (Vec k n)) (zeros : ∀ x∈X,eval x F=0) (p : Vec k n) (hp : p∈X)
    (high : 8≤(hessian F p).rank) : let P:=quotientFibreSpan S X p
      (n-7≤finrank k P ∨ ¬P≤(hessian F p).mulVecLin.ker) →
      (∀ h∈P,(hessian F h).rank≤2) → ∃ T,invariantSection F T P := by
  intro P big low
  have sub : P≤S := Submodule.span_le.mpr (by
    rintro _ ⟨x,⟨_,eq⟩,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero S).mp ((map_sub S.mkQ x p).trans (sub_eq_zero.mpr eq)))
  let ev := (aeval (R:=k) p).toLinearMap.comp (Fintype.linearCombination k fun i ↦ pderiv i F)
  have point : P≤ev.ker := Submodule.span_le.mpr (by
    rintro _ ⟨x,mem,rfl⟩
    exact smallRadical_actualPolar hom (zeros x mem.1) (zeros p hp) (sing (sub (Submodule.subset_span ⟨x,mem,rfl⟩))))
  let H := (cubicHessianMap F).comp P.subtype
  let D := (hessian F p).mulVecLin.comp P.subtype
  let A := (dotProductEquiv k (Fin n)).toLinearMap.comp D
  have hv (h : P) : H h=hessian F h.val := cubicHessianMap_apply hom _
  have eqA (h : P) : A h=(H h).toBilin' p := by
    apply LinearMap.ext
    intro x
    change ((hessian F p)*ᵥh.val) ⬝ᵥ x=_
    rw [Matrix.toBilin'_apply',hv,cubicHessian_mul_swap hom p h.val,dotProduct_comm,
      (hessian_isSymm F h.val).dotProduct_mulVec_comm]
  have qval (h : P) (x : Vec k n) : (H h).toBilin' x x=2*eval x (polar F h.val) := by
    rw [Matrix.toBilin'_apply']
    exact (quadricHessian_spec (cubicPolar_homogeneous hom h.val)).2.2 x
  have zero (h : P) : (H h).toBilin' p p=0 := (qval h p).trans (by
    rw [show eval p (polar F h.val)=0 from point h.property,mul_zero])
  have hs (h : P) : (H h).IsSymm := (hv h).symm ▸ hessian_isSymm F h.val
  have hr (h : P) : (H h).rank≤2 := (hv h).symm ▸ low _ h.property
  have rad (h : P) (s : Vec k n) (hs : s∈S) : A h s=0 := by
    have z (y) (hy : y∈S) : gradientAt F y=0 := funext (sing hy).2
    have van := cubicGradient_add hom h.val s
    rw [z _ (S.add_mem (sub h.property) hs),z _ (sub h.property),z _ hs,zero_add,add_zero] at van
    rw [eqA,Matrix.toBilin'_apply',hv,←van,dotProduct_zero]
  suffices factors : ∃ m : Module.Dual k (Vec k n),m≠0 ∧ S≤m.ker ∧ ∀ h : P,∀ x,m x=0 → (H h).toBilin' x x=0 by
    obtain ⟨m,nz,ker,van⟩ := factors
    have cod := (Module.Dual.finrank_ker_add_one_of_ne_zero nz).trans (finrank_fin_fun k)
    have within := sub.trans ker
    refine ⟨m.ker,cod,within,fun x hx h hh ↦ (sectionVertex_invariant F m.ker cod).2.2 x hx h ⟨within hh,?_⟩⟩
    intro w hw
    have test := van ⟨h,hh⟩ w hw
    rw [qval] at test
    simpa using test
  by_cases two : 2≤finrank k A.range
  · obtain ⟨a,b,ind⟩ := independentImages A two
    have lin : LinearIndependent k ![(H a).toBilin' p,(H b).toBilin' p] := by rwa [←eqA,←eqA]
    obtain ⟨m,mp,fit⟩ := fiveSingleLineFinite_commonFactor H p hs hr zero a b lin
    have factor (h : P) (x : Vec k n) : 2*eval x (polar F h.val)=A h x*m x :=
      (qval h x).symm.trans ((fit h x).trans (by rw [eqA]))
    have an : A a≠0 := ind.ne_zero 0
    obtain ⟨y,active⟩ := (LinearMap.surjective_iff_ne_zero.mpr an) 1
    refine ⟨m,fun z ↦ (two_ne_zero : (2:k)≠0) (mp.symm.trans (DFunLike.congr_fun z p)),?_,fun h x hx ↦ ?_⟩
    · intro s h
      have sum := factor a (y+s)
      rw [singularSpace_radicalPolarShift hom S sing (sub a.property) h,factor,map_add,map_add,rad _ _ h,add_zero,active,one_mul,one_mul] at sum
      exact show m s=0 by linear_combination -sum
    · rw [fit,hx,mul_zero]
  have keq : A.ker=D.ker := by simp only [A,LinearMap.ker_comp,LinearEquiv.ker,Submodule.comap_bot]
  let U := (hessian F p).mulVecLin.ker
  let em : D.ker →ₗ[k] U := (P.subtype.comp D.ker.subtype).codRestrict _ (fun h ↦ h.property)
  have lim := LinearMap.finrank_le_finrank_of_injective (f:=em) (fun x y e ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : U ↦ z.val) e)))
  change finrank k D.ker≤finrank k (hessian F p).mulVecLin.ker at lim
  have rkp := (hessian F p).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun] at rkp
  have rkA := A.finrank_range_add_finrank_ker
  rw [keq] at rkA
  have one : finrank k A.range=1 := by
    rcases big with size|live
    · omega
    by_contra! z
    have null : A.range=⊥ := Submodule.finrank_eq_zero.mp (by omega)
    apply live
    intro h hh
    have val : A ⟨h,hh⟩=0 := (LinearMap.range_eq_bot.mp null) ▸ rfl
    exact show (⟨h,hh⟩:P)∈D.ker from keq ▸ (show (⟨h,hh⟩:P)∈A.ker from val)
  let : Nontrivial A.range := Module.nontrivial_of_finrank_pos (by omega : 0<finrank k A.range)
  obtain ⟨e,ne⟩ := exists_ne (0 : A.range)
  obtain ⟨a,ha⟩ := e.property
  have active : A a≠0 := fun z ↦ ne (Subtype.ext (ha.symm.trans z))
  exact ⟨A a,active,fun s hs ↦ rad a s hs,vanishesOnGradientKernel H p A eqA hs hr zero one a active⟩

end DimensionGrowth
