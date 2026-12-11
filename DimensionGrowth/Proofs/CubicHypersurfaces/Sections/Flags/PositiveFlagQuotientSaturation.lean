/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.DivisorialCubicSections
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Saturation of the normal flag for a cubic pulled back from an
effective quotient. The singular-dimension comparison uses invariance
under the actual kernel in positive characteristic. -/

public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (3:k)] {n m R d : ℕ}

/-- With the expected singular dimension, the entire quotient kernel
belongs to the span of every normal flag of the prescribed size. If a
kernel vector lay outside that span, the singular points on their sum
would be cut out by a single derivative, contradicting its dimension. -/
theorem normalFlag_quotientKernel_le_span (L : Vec k n →ₗ[k] Vec k m) (G : Poly k m)
    (hom : (linearPullback L G).IsHomogeneous 3) {A S H : Submodule k (Vec k n)}
    (flag : normalFlag (linearPullback L G) A S H R) (size : finrank k S=d+1)
    (dimension : affineDim (singularCone (linearPullback L G))=d) : L.ker≤S := by
  classical
  let F := linearPullback L G
  obtain ⟨_,_,_,y,Q,ny,_,_,grad,_,_⟩ := flag
  obtain ⟨i,ni⟩ : ∃ i,y i≠0 := Function.ne_iff.mp ny
  intro v hv
  by_contra outside
  let D := S ⊔ k ∙ v
  have strict : S<D := lt_of_le_of_ne le_sup_left fun eq ↦ outside
    (eq ▸ (mem_sup_right (Submodule.mem_span_singleton_self v) : v∈D))
  have larger := finrank_lt_finrank_of_lt strict
  let I := vanishingIdeal k (D : Set (Vec k n))
  let M := vanishingIdeal k ({0} : Set (Vec k n))
  let f := pderiv i F
  have atZero : f∈M := by
    apply (mem_vanishingIdeal_singleton_iff _ _).mpr
    change eval 0 f=0
    rw [eval_zero]
    exact (show f.IsHomogeneous 2 from hom.pderiv).coeff_eq_zero (d:=0) (by simp)
  have prime : I.IsPrime := (subspaceIdeal_dimension D (d:=finrank k D-1) (by omega)).1.2.1
  obtain ⟨P,hP,le,cuts,bound⟩ := successiveCuts_dimension M [f]
    (fun g hg ↦ List.mem_singleton.mp hg ▸ atZero) I prime
    (vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr D.zero_mem))
  have inside : zeroLocus k P ⊆ singularCone F := by
    intro x hx
    obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp (show x∈D from
      (subspace_zeroLocus D).le (zeroLocus_anti_mono le hx))
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp ht
    have point (j) : eval (s+a • v) (pderiv j F)=quad Q s*y j := by
      change gradientAt (linearPullback L G) (s+a • v) j=_
      calc
        _ = gradientAt (linearPullback L G) s j := by
          simp only [gradientAt_linearPullback,map_add,map_smul,LinearMap.mem_ker.mp hv,smul_zero,add_zero]
        _ = _ := grad s hs j
    have van := (mul_eq_zero.mp ((point i).symm.trans (hx _ (cuts _ List.mem_cons_self)))).resolve_right ni
    have all (j) : eval (s+a • v) (pderiv j F)=0 := (point j).trans (by rw [van,zero_mul])
    have euler := congrArg (eval (s+a • v)) hom.sum_X_mul_pderiv
    change eval (s+a • v) (∑ i, X i*pderiv i F)=eval (s+a • v) (3 • F) at euler
    simp only [map_sum,map_mul,all,mul_zero,Finset.sum_const_zero,nsmul_eq_mul,Nat.cast_ofNat,map_ofNat] at euler
    exact ⟨(mul_eq_zero.mp euler.symm).resolve_left (NeZero.ne (3:k)),all⟩
  have dP : affineDim (zeroLocus k P)=ringKrullDim (Poly k n ⧸ P) := by
    rw [affineDim,IsPrime.vanishingIdeal_zeroLocus]
  rw [show ringKrullDim (Poly k n ⧸ I)=finrank k D from subspace_affineDim D,←dP] at bound
  have upper : (finrank k D : WithBot ℕ∞) ≤ d+1 := bound.trans (by
    simpa only [F,dimension,List.length_singleton,Nat.cast_one] using
      add_le_add_left (affineDim_mono inside) (1 : WithBot ℕ∞))
  have bad : finrank k D ≤ d+1 := by exact_mod_cast upper
  omega

/-- For singular codimension three the positive-output condition is a
property of the prescribed hyperplane in the effective quotient. All
geometric normal spans above it are automatically saturated. -/
theorem positiveBinaryFlag_surjectiveQuotient_iff [NeZero (2:k)] (L : Vec k n →ₗ[k] Vec k m)
    (onto : Function.Surjective L) (G : Poly k m) (H : Submodule k (Vec k m))
    (hom : (linearPullback L G).IsHomogeneous 3) (size : d+4=n)
    (dimension : affineDim (singularCone (linearPullback L G))=d) :
    positiveBinaryFlag (linearPullback L G) (H.comap L) ↔ positiveBinaryFlag G H := by
  constructor
  · rintro ⟨A,S,R,flag,width,rank,out⟩
    exact positiveBinaryFlag_of_saturatedFlag L onto flag
      (normalFlag_quotientKernel_le_span L G hom flag (by omega) dimension) width rank out
  exact positiveBinaryFlag_surjectivePullback L onto

end DimensionGrowth
