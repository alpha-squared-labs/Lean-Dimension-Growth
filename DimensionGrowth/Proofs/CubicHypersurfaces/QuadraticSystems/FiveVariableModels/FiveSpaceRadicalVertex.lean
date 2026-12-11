/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpacePolarQuotient
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularConeGenerators
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.DivisorialCubicSections
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A normal quadratic flag of maximal singular dimension contains the
full vertex in its quadratic radical, including in the absence of the
geometric polar test. -/

public noncomputable section
open Matrix Module MvPolynomial Submodule
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n : ℕ}

/-- Translating a normal flag by an extra vertex direction would produce
a larger subspace on which a single coordinate derivative cuts out the
singular points. A principal cut cannot drop its dimension by two. -/
theorem normalFlag_vertexInSpan {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} {R d : ℕ} (flag : normalFlag F A S H R)
    (size : finrank k S = d+1) (dim : affineDim (singularCone F) = d) : vertex F ⊆ (S : Set _) := by
  classical
  obtain ⟨_,_,_,y,Q,ny,_,_,gradient,_,_⟩ := flag
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.mp ny
  intro v hv
  by_contra out
  let D := S ⊔ k ∙ v
  have strict : S < D := lt_of_le_of_ne le_sup_left fun same ↦ out
    (same ▸ (mem_sup_right (Submodule.mem_span_singleton_self v) : v ∈ D))
  have larger := finrank_lt_finrank_of_lt strict
  let I := vanishingIdeal k (D : Set (Vec k n))
  let M := vanishingIdeal k ({0} : Set (Vec k n))
  let f := pderiv i F
  have atZero : f ∈ M := by
    apply (mem_vanishingIdeal_singleton_iff _ _).mpr
    change eval 0 f = 0
    rw [eval_zero]
    exact (show f.IsHomogeneous 2 from hom.pderiv).coeff_eq_zero (d := 0) (by simp)
  have prime : I.IsPrime :=
    (subspaceIdeal_dimension D (d := finrank k D-1) (by omega)).1.2.1
  obtain ⟨P,hP,le,cuts,lower⟩ := successiveCuts_dimension M [f]
    (fun g hg ↦ (List.mem_singleton.mp hg) ▸ atZero) I prime
    (vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr D.zero_mem))
  have inside : zeroLocus k P ⊆ singularCone F := by
    intro x hx
    obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp (show x ∈ D from
      (subspace_zeroLocus D).le (zeroLocus_anti_mono le hx))
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ht
    have point (j) : eval (s+c • v) (pderiv j F) = quad Q s * y j :=
      (eval_add_vertex _ (vertex_pderiv F hv j) s c).trans (gradient s hs j)
    have vanish := (mul_eq_zero.mp ((point i).symm.trans (hx _ (cuts _ List.mem_cons_self)))).resolve_right hi
    have zero (j) : eval (s+c • v) (pderiv j F) = 0 := by rw [point,vanish,zero_mul]
    have euler := congrArg (eval (s+c • v)) hom.sum_X_mul_pderiv
    simp only [map_sum,map_mul,zero,mul_zero,Finset.sum_const_zero,nsmul_eq_mul,map_natCast] at euler
    exact ⟨(mul_eq_zero.mp euler.symm).resolve_left (by norm_num),zero⟩
  have dP : affineDim (zeroLocus k P) = ringKrullDim (Poly k n ⧸ P) := by
    rw [affineDim,IsPrime.vanishingIdeal_zeroLocus]
  rw [show ringKrullDim (Poly k n ⧸ I) = finrank k D from subspace_affineDim D,← dP] at lower
  have bd : (finrank k D : WithBot ℕ∞) ≤ d+1 := lower.trans (by
    simpa only [dim,List.length_singleton,Nat.cast_one] using
      add_le_add_left (affineDim_mono inside) (1 : WithBot ℕ∞))
  have bound : finrank k D ≤ d+1 := by exact_mod_cast bd
  omega

/-- Every vertex direction belongs to the radical of the quadratic
form singled out by the gradient. -/
theorem normalFlag_fullVertexInRadical {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} {R d : ℕ} (flag : normalFlag F A S H R)
    (size : finrank k S = d+1) (dim : affineDim (singularCone F) = d) : kernelSpace F ≤ A := by
  have inside := normalFlag_vertexInSpan hom flag size dim
  obtain ⟨_,_,_,y,Q,ny,sym,_,gradient,rad,_⟩ := flag
  apply Submodule.span_le.mpr
  intro v hv
  have hs := inside hv
  change v ∈ (A : Set _)
  rw [rad]
  refine ⟨hs,fun x hx ↦ ?_⟩
  have mapZero : cubicHessianMap F v = 0 := LinearMap.mem_ker.mp ((cubicHessianMap_ker hom).symm ▸ hv)
  have hes : hessian F v = 0 := (cubicHessianMap_apply hom v).symm.trans mapZero
  have pair := normalGradient_hessianPair hom sym gradient hx hs
  rw [cubicHessian_mul_swap hom,hes,zero_mulVec] at pair
  exact (mul_eq_zero.mp ((smul_eq_zero.mp pair.symm).resolve_right ny)).resolve_left (NeZero.ne (2:k))

/-- On a descended radical, the vertex inclusion and the vanishing
of all original partial derivatives hold over the ground field. -/
theorem normalFlag_descendedRadical {K : Type} [Field K] [CharZero K] {F : Poly K n}
    (hom : F.IsHomogeneous 3) (cod : singularCodim F 3) (U : Submodule K (Vec K n))
    {S H : Submodule (Alg K) (Vec (Alg K) n)} {R : ℕ}
    (flag : normalFlag (geometric F) (baseSpace U) S H R) (size : finrank (Alg K) S+3=n) :
    kernelSpace F ≤ U ∧ (U : Set _) ⊆ singularCone F := by
  let ι := algebraMap K (Alg K)
  obtain ⟨d,dim,rank⟩ := cod
  have inc := normalFlag_fullVertexInRadical (hom.map ι) flag (d := d) (by omega) dim
  obtain ⟨aS,_,_,y,Q,_,_,_,gradient,rad,_⟩ := flag
  constructor
  · apply Submodule.span_le.mpr
    intro v hv
    have lifted : extendVec ι v ∈ vertex (geometric F) := by
      change polar (MvPolynomial.map ι F) (extendVec ι v) = 0
      have zero := congrArg (MvPolynomial.map ι) (show polar F v = 0 from hv)
      simpa only [polar,smul_eq_C_mul,map_sum,map_mul,MvPolynomial.map_C,pderiv_map,extendVec,
        Function.comp_apply,map_zero] using zero
    have mem : v ∈ rationalPart (baseSpace U) := inc (Submodule.subset_span lifted)
    exact rationalPart_baseSpace U ▸ mem
  · intro v hv
    have mem : extendVec ι v ∈ baseSpace U := Submodule.subset_span ⟨v,hv,rfl⟩
    have eq := ((Set.ext_iff.mp rad _).mp mem).2 _ (aS mem)
    have zero (j) : eval v (pderiv j F) = 0 := by
      apply ι.injective
      rw [ι.map_zero,MvPolynomial.map_eval,← pderiv_map]
      exact (gradient _ (aS mem) j).trans (by change dot _ _ * _ = _; rw [eq,zero_mul])
    have euler := congrArg (eval v) hom.sum_X_mul_pderiv
    simp only [map_sum,map_mul,zero,mul_zero,Finset.sum_const_zero,nsmul_eq_mul,map_natCast] at euler
    exact ⟨(mul_eq_zero.mp euler.symm).resolve_left (by norm_num),zero⟩

end DimensionGrowth
