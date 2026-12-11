/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftRanks
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Choose an active anisotropic tangent point on the original span.
Its orthogonal hyperplane in the span lies in its cubic Hessian
kernel and retains all but one unit of the transverse rank. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [NeZero (2:k)] {n R : ℕ}

private theorem anisotropic_off_covector (S : Submodule k (Vec k n)) (Q : Mat k n) (sym : Q.IsSymm)
    (nonzero : restrictedMatrixRadical Q S≠S) (f : S →ₗ[k] k) (active : f≠0) :
    ∃ s : S, f s≠0 ∧ quad Q s.val≠0 := by
  have plus (v w : Vec k n) : quad Q (v+w)=quad Q v+quad Q w+2*(v ⬝ᵥ Q *ᵥ w) := by
    change (v+w) ⬝ᵥ Q *ᵥ (v+w)=v ⬝ᵥ Q *ᵥ v+w ⬝ᵥ Q *ᵥ w+2*(v ⬝ᵥ Q *ᵥ w)
    simp only [mulVec_add,add_dotProduct,dotProduct_add,sym.dotProduct_mulVec_comm (x:=w) (y:=v)]
    ring
  obtain ⟨s,anis⟩ : ∃ s : S, quad Q s.val≠0 := by
    by_contra! van
    apply nonzero (le_antisymm inf_le_left ?_)
    intro x hx
    apply (mem_restrictedMatrixRadical Q S x).mpr ⟨hx,?_⟩
    intro v hv
    have sum := plus v x
    rw [van ⟨v+x,S.add_mem hv hx⟩,van ⟨v,hv⟩,van ⟨x,hx⟩] at sum
    change v ⬝ᵥ Q *ᵥ x=0
    apply mul_left_cancel₀ (NeZero.ne (2:k))
    linear_combination -sum
  by_cases nz : f s≠0
  · exact ⟨s,nz,anis⟩
  have fs := not_ne_iff.mp nz
  obtain ⟨v,fv⟩ : ∃ v : S, f v≠0 := by
    by_contra! van; exact active (LinearMap.ext van)
  by_cases av : quad Q v.val≠0
  · exact ⟨v,fv,av⟩
  by_cases jump : quad Q (v.val+s.val)≠0
  · exact ⟨v+s,by simpa [fs] using fv,jump⟩
  refine ⟨v-s,by simpa [fs] using fv,?_⟩
  intro zero
  have minus : quad Q (v.val-s.val)=quad Q v.val+quad Q s.val-2*(v.val ⬝ᵥ Q *ᵥ s.val) := by
    change (v.val-s.val) ⬝ᵥ Q *ᵥ (v.val-s.val)=v.val ⬝ᵥ Q *ᵥ v.val+s.val ⬝ᵥ Q *ᵥ s.val-2*(v.val ⬝ᵥ Q *ᵥ s.val)
    simp only [mulVec_sub,sub_dotProduct,dotProduct_sub,sym.dotProduct_mulVec_comm (x:=s.val) (y:=v.val)]
    ring
  have sum := plus v.val s.val
  change quad Q (v.val-s.val)=0 at zero
  rw [not_ne_iff.mp jump,not_ne_iff.mp av] at sum
  rw [zero,not_ne_iff.mp av] at minus
  apply anis
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  linear_combination -(sum+minus)

/-- A tangent centre active on a prescribed nonzero covector can be
chosen with nonzero transverse quadratic value. The hyperplane
orthogonal to it in S is annihilated by its full Hessian. At a
transverse centre the induced form there has rank R−1. -/
theorem normalFlag_activeTangentPencil {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R) (positive : 0<R)
    (f : S →ₗ[k] k) (active : f≠0) :
    ∃ (s : S) (p : Vec k n) (W : Submodule k (Vec k n)),
      f s≠0 ∧ hessian F s.val *ᵥ s.val≠0 ∧ p∉H ∧ W≤(hessian F s.val).mulVecLin.ker ∧
      finrank k (restrictedMatrixRadical (hessian F p) W)+R=finrank k W+1 := by
  obtain ⟨as,_,_,y,Q,ny,sym,hyper,grad,rad,rk⟩ := flag
  have eq : A=restrictedMatrixRadical Q S := SetLike.coe_injective
    (rad.trans (Set.ext fun x ↦ (mem_restrictedMatrixRadical Q S x).symm))
  have proper : restrictedMatrixRadical Q S≠S := by
    intro same
    rw [eq,same] at rk
    omega
  obtain ⟨s,fs,anis⟩ := anisotropic_off_covector S Q sym proper f active
  obtain ⟨j,hj⟩ : ∃ j, y j≠0 := by contrapose! ny; exact funext ny
  let p : Vec k n := Pi.single j 1
  have py : p ⬝ᵥ y≠0 := by simpa [p] using hj
  have outside : p∉H := fun h ↦ py ((dotProduct_comm ..).trans ((Set.ext_iff.mp hyper p).mp h))
  let l := dotProductEquiv k (Fin n) (Q *ᵥ s.val)
  have val (x : Vec k n) : l x=x ⬝ᵥ Q *ᵥ s.val := dotProduct_comm (Q *ᵥ s.val) x
  let W := S ⊓ l.ker
  have ls : l s.val≠0 := (val _).trans_ne anis
  have off : s.val∉W := fun hs ↦ ls hs.2
  have rankW : finrank k W+1=finrank k S := by
    have nz : l.comp S.subtype≠0 := fun h ↦ ls (DFunLike.congr_fun h s)
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero nz
    rwa [LinearMap.ker_comp,←Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype] at h
  have total : W ⊔ k ∙ s.val=S := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem ..).mpr s.property))
    rw [Submodule.finrank_sup_span_singleton off,rankW]
  have orth (x : Vec k n) (hx : x∈W) : s.val ⬝ᵥ Q *ᵥ x=0 :=
    sym.dotProduct_mulVec_comm.trans ((val x).symm.trans hx.2)
  have shifted (u v : Vec k n) (hu : u∈S) (hv : v∈S) :
      u ⬝ᵥ hessian F p *ᵥ v=2*(u ⬝ᵥ Q *ᵥ v)*(p ⬝ᵥ y) := by
    rw [cubicHessian_triple_swap hom,normalGradient_hessianPair hom sym grad hu hv,dotProduct_smul,smul_eq_mul]
  have scaledZero (u v : Vec k n) (hu : u∈S) (hv : v∈S) :
      u ⬝ᵥ hessian F p *ᵥ v=0 ↔ u ⬝ᵥ Q *ᵥ v=0 := by
    rw [shifted u v hu hv]
    simp [mul_eq_zero,py,NeZero.ne (2:k)]
  have newRad : restrictedMatrixRadical (hessian F p) W=A := by
    ext x
    rw [mem_restrictedMatrixRadical,eq,mem_restrictedMatrixRadical]
    constructor
    · rintro ⟨xW,ann⟩
      let g := dotProductEquiv k (Fin n) (Q *ᵥ x)
      have value (v : Vec k n) : g v=v ⬝ᵥ Q *ᵥ x := dotProduct_comm (Q *ᵥ x) v
      have subset : W ⊔ k ∙ s.val ≤ g.ker := sup_le
        (fun v hv ↦ (value v).trans ((scaledZero v x hv.1 xW.1).mp (ann v hv)))
        ((Submodule.span_singleton_le_iff_mem ..).mpr ((value _).trans (orth _ xW)))
      exact ⟨xW.1,fun v hv ↦ (value v).symm.trans (subset (total.symm ▸ hv))⟩
    · rintro ⟨xs,ann⟩
      exact ⟨⟨xs,(val x).trans (sym.dotProduct_mulVec_comm.trans (ann s.val s.property))⟩,
        fun u hu ↦ (scaledZero u x hu.1 xs).mpr (ann u hu.1)⟩
  refine ⟨s,p,W,fs,?_,outside,?_,by rw [newRad,rankW,rk]⟩
  · rw [normalGradient_hessianPair hom sym grad s.property s.property]
    exact smul_ne_zero (mul_ne_zero (NeZero.ne (2:k)) anis) ny
  · intro x hx
    change hessian F s.val *ᵥ x=0
    rw [normalGradient_hessianPair hom sym grad s.property hx.1,orth x hx,mul_zero,zero_smul]

end DimensionGrowth
