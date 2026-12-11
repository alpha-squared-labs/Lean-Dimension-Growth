/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareTwoPointPolars
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalClassCount
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareSingularSpace
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import Mathlib.Algebra.MvPolynomial.Funext

/-! In a large degenerate difference space the common polar factor
contains both the entire cube axis and the original base point. -/
public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

omit [CharZero k] in
private theorem cubeAxis_transverseFrame (T : Submodule k (Vec k n)) (z : Vec k n →ₗ[k] k)
    {p m : Vec k n} (off : p ∉ T) (hm : m ∈ T) (zm : z m = 1) (dim : finrank k T + 2 = n) :
    let S := T ⊓ z.ker
    let W := T ⊔ k ∙ p
    ∃ N : Vec k 3 →ₗ[k] Vec k n,
      N (Pi.single 0 1) = p ∧ N (Pi.single 2 1) = m ∧
      (∀ x ∈ W, ∃ u ∈ S, ∃ t : Vec k 3, t 1 = 0 ∧ x = N t + u) ∧
      ∀ x, ∃ u ∈ S, ∃ t : Vec k 3, x = N t + u := by
  intro S W
  have dw : finrank k W = finrank k T + 1 := Submodule.finrank_sup_span_singleton off
  obtain ⟨v,hv⟩ := SetLike.exists_notMem_of_ne_top W
    (fun eq ↦ by rw [eq,finrank_top,finrank_fin_fun] at dw; omega)
  have top : W ⊔ k ∙ v = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [Submodule.finrank_sup_span_singleton hv,dw,finrank_fin_fun]; omega)
  let N := Fintype.linearCombination k ![p,v,m]
  have val (a b c : k) : N ![a,b,c] = a • p + b • v + c • m := by
    simp [N,Fintype.linearCombination_apply,Fin.sum_univ_three]
  have split (x) (hx : x ∈ W) : ∃ u ∈ S, ∃ a c : k, x = a • p + c • m + u := by
    obtain ⟨w,hw,w',hw',rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw'
    refine ⟨w-z w • m,⟨T.sub_mem hw (T.smul_mem _ hm),?_⟩,a,z w,?_⟩
    · change z (w-z w • m) = 0
      simp [zm]
    · abel
  refine ⟨N,by simp [N,Fintype.linearCombination_apply,Pi.single_apply,ite_smul],
    by simp [N,Fintype.linearCombination_apply,Pi.single_apply,ite_smul],?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,a,c,eq⟩ := split x hx
    exact ⟨u,hu,![a,0,c],rfl,by simpa [val] using eq⟩
  · intro x
    obtain ⟨w,hw,w',hw',rfl⟩ := Submodule.mem_sup.mp (show x ∈ W ⊔ k ∙ v by rw [top]; trivial)
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hw'
    obtain ⟨u,hu,a,c,rfl⟩ := split w hw
    exact ⟨u,hu,![a,b,c],by rw [val]; abel⟩

/-- Over the original field, any difference space of dimension greater
than the vertex dimension plus two forces a common hyperplane whenever
all its polars have rank at most two. The two marked normal lines come
from the nonzero cube and an actual point outside its axis. -/
theorem cubeAxis_largeDifference_commonFactor {F : Poly k n} (cubic : F.IsHomogeneous 3)
    (T : Submodule k (Vec k n)) (z : Vec k n →ₗ[k] k) (κ : k)
    (dim : finrank k T + 2 = n) (unit : ∃ m ∈ T, z m = 1)
    (cube : ∀ x ∈ T, eval x F = κ*(z x)^3)
    (singular : ((T ⊓ z.ker : Submodule k (Vec k n)) : Set _) ⊆ singularCone F)
    {p : Vec k n} (off : p ∉ T) (V : Submodule k (Vec k n)) (sub : V ≤ T ⊓ z.ker)
    (large : finrank k (kernelSpace F) + 3 ≤ finrank k V)
    (low : ∀ h ∈ V, (hessian F h).rank ≤ 2) (atPoint : ∀ h ∈ V, eval p (polar F h) = 0) :
    ∀ h ∈ V, ∀ x ∈ T ⊔ k ∙ p, eval x (polar F h) = 0 := by
  obtain ⟨m,hm,zm⟩ := unit
  obtain ⟨N,first,last,plane,spanAll⟩ := cubeAxis_transverseFrame T z off hm zm dim
  let A := N.toMatrix'
  let g : V →ₗ[k] Mat k 3 := {
    toFun := fun h ↦ Aᵀ * (cubicHessianMap F h.val * A)
    map_add' := fun _ _ ↦ by simp [Matrix.mul_add,Matrix.add_mul]
    map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul,Matrix.smul_mul] }
  have value (h : V) (t : Vec k 3) : t ⬝ᵥ (g h *ᵥ t) = 2 * eval (N t) (polar F h.val) := by
    change t ⬝ᵥ (Aᵀ*(cubicHessianMap F h.val*A)) *ᵥ t = _
    rw [← mulVec_mulVec,← mulVec_mulVec,Matrix.dotProduct_mulVec,vecMul_transpose]
    rw [show A *ᵥ t = N t from N.toMatrix'_mulVec t]
    exact (quadricHessian_spec (cubicPolar_homogeneous cubic h.val)).2.2 (N t)
  have shift (h : V) (u : Vec k n) (hu : u ∈ T ⊓ z.ker) (x : Vec k n) :=
    singularSpace_radicalPolarShift cubic (T ⊓ z.ker) singular (sub h.property) hu x
  have kernel (h : g.ker) : h.val.val ∈ kernelSpace F := by
    apply Submodule.subset_span
    change polar F h.val.val = 0
    apply MvPolynomial.funext
    intro x
    obtain ⟨u,hu,t,rfl⟩ := spanAll x
    rw [shift _ u hu]
    have test := value h.val t
    rw [show g h.val = 0 from h.property,zero_mulVec,dotProduct_zero] at test
    simpa using test.symm
  let embed : g.ker →ₗ[k] kernelSpace F := (V.subtype.comp g.ker.subtype).codRestrict _ kernel
  have small := LinearMap.finrank_le_finrank_of_injective (f:=embed)
    (fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun a : kernelSpace F ↦ a.val) h)))
  have total := g.finrank_range_add_finrank_ker
  have big : 3 ≤ finrank k g.range := by omega
  have atAxis (h : V) : eval m (polar F h.val) = 0 := by
    obtain ⟨f,values,slope⟩ := affineLine_polar_evaluation F m h.val
    have fixed : f = Polynomial.C (κ*(z m)^3) := by
      apply Polynomial.funext
      intro t
      rw [values,cube _ (T.add_mem hm (T.smul_mem t (sub h.property).1)),map_add,map_smul,
        show z h.val = 0 from (sub h.property).2,smul_zero,add_zero,Polynomial.eval_C]
    simpa only [fixed,Polynomial.derivative_C,Polynomial.eval_zero,zero_smul,add_zero] using (slope 0).symm
  have common := twoPoint_singularTernary_commonLine g.range (by
    rintro _ ⟨h,rfl⟩
    change (Aᵀ*(cubicHessianMap F h.val*A))ᵀ = Aᵀ*(cubicHessianMap F h.val*A)
    simp [Matrix.transpose_mul,cubicHessianMap_apply cubic,(hessian_isSymm F h.val).eq,Matrix.mul_assoc])
    (by
      rintro _ ⟨h,rfl⟩
      exact ⟨by simpa [first,atPoint _ h.property] using value h (Pi.single 0 1),
        by simpa [last,atAxis h] using value h (Pi.single 2 1)⟩)
    (by
      rintro _ ⟨h,rfl⟩
      by_contra nz
      have full := Matrix.rank_of_isUnit (g h) (((g h).isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr nz))
      have cap : (g h).rank ≤ (hessian F h.val).rank := by
        change (Aᵀ*(cubicHessianMap F h.val*A)).rank ≤ _
        rw [cubicHessianMap_apply cubic]
        exact (rank_mul_le_right ..).trans (rank_mul_le_left ..)
      have lim := low h.val h.property
      simp only [Fintype.card_fin] at full
      omega) big
  intro h hh x hx
  obtain ⟨u,hu,t,ht,rfl⟩ := plane x hx
  rw [shift ⟨h,hh⟩ u hu]
  have test := (value ⟨h,hh⟩ t).symm.trans (common _ (g.mem_range_self ⟨h,hh⟩) t ht)
  simpa using test

end DimensionGrowth
