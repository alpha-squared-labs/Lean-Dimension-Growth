/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.CubicScrollBlocks
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPolarEvaluation
import Mathlib.LinearAlgebra.Vandermonde

/-! A short block of a scroll contained in the singular cone of a cubic supplies a vertex of the
cubic. This excludes the scroll alternative at degree five in the classification for a spanning
singular component without checking individual partitions. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n r : ℕ}

private def scrollBlockInclusion (a : Fin r → ℕ)
    (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k)) (i : Fin r) :
    Vec k (a i+1) →ₗ[k] Vec k n :=
  L.symm.toLinearMap.comp (LinearMap.single k (fun i ↦ Vec k (a i+1)) i)

private def scrollBlockPoint (a : Fin r → ℕ)
    (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k)) (i : Fin r) (t : k) : Vec k n :=
  scrollBlockInclusion a L i (fun j ↦ t^j.val)

private theorem scrollBlockPoint_span [CharZero k] (a : Fin r → ℕ)
    (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k)) :
    Submodule.span k (Set.range fun it : Fin r × k ↦ scrollBlockPoint a L it.1 it.2) = ⊤ := by
  classical
  let U := Submodule.span k (Set.range fun it : Fin r × k ↦ scrollBlockPoint a L it.1 it.2)
  have block (i : Fin r) (w : Vec k (a i+1)) : scrollBlockInclusion a L i w ∈ U := by
    let t (j : Fin (a i+1)) : k := j.val
    have inj : Function.Injective t := fun x y h ↦ Fin.ext (Nat.cast_injective h)
    have unit : IsUnit (vandermonde t) := (isUnit_iff_isUnit_det _).mpr
      (det_vandermonde_ne_zero_iff.mpr inj).isUnit
    obtain ⟨v,hv⟩ := vecMul_surjective_iff_isUnit.mpr unit w
    have eq : w = ∑ j, v j • (fun b : Fin (a i+1) ↦ t j^b.val) := by
      rw [←hv]
      funext b
      simp [vecMul,dotProduct,vandermonde_apply]
    rw [eq,map_sum]
    exact U.sum_mem fun j _ ↦ by
      rw [map_smul]
      exact U.smul_mem _ (Submodule.subset_span (Set.mem_range_self (⟨i,t j⟩ : Fin r × k)))
  apply top_unique
  intro x _
  have reconstruct : (∑ i, scrollBlockInclusion a L i (L x i)) = x := by
    apply L.injective
    simpa [scrollBlockInclusion] using LinearMap.sum_single_apply (fun i ↦ Vec k (a i+1)) (L x)
  exact reconstruct ▸ U.sum_mem fun i _ ↦ block i (L x i)

/-- If one block has degree at most one, its first coordinate gives a
nonzero cubic vertex. For two distinct base parameters the block vector
at zero is a linear combination of its two fibre vectors. The cubic
Hessian vanishes on pairs from the same singular linear fibre. -/
theorem scroll_shortBlock_vertex [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (a : Fin r → ℕ) (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k))
    (sing : scrollParameters a L ⊆ singularCone F) (i : Fin r) (short : a i ≤ 1) :
    ∃ v : Vec k n, v ≠ 0 ∧ v ∈ vertex F := by
  classical
  let e := scrollBlockPoint a L
  have coords (j : Fin r) (t : k) :
      L (e j t) = Pi.single j (fun b : Fin (a j+1) ↦ t^b.val) := by
    simp [e,scrollBlockPoint,scrollBlockInclusion]
  have fibre (t : k) (u : Vec k r) :
      L.symm (fun j b ↦ u j * t^b.val) ∈ singularCone F := by
    apply sing
    exact ⟨1,t,u,fun j b ↦ by simp⟩
  have gradient (t : k) (u : Vec k r) : gradientAt F (L.symm (fun j b ↦ u j*t^b.val)) = 0 :=
    funext (fibre t u).2
  let weight (j : Fin r) : Vec k r := Pi.single j 1
  have specialize (j : Fin r) (t : k) :
      L.symm (fun h b ↦ weight j h*t^b.val) = e j t := by
    apply L.injective
    rw [L.apply_symm_apply,coords]
    funext h
    by_cases eq : h=j
    · subst h; simp [weight]
    · funext b; simp [weight,Pi.single_eq_of_ne eq]
  have same (j l : Fin r) (t : k) : hessian F (e j t) *ᵥ e l t = 0 := by
    have both := gradient t (weight j + weight l)
    have add : (fun h (b : Fin (a h+1)) ↦ (weight j+weight l) h*t^b.val) =
        (fun h b ↦ weight j h*t^b.val) + (fun h b ↦ weight l h*t^b.val) := by
      funext h b; exact add_mul ..
    rw [add,map_add,specialize,specialize,cubicGradient_add hom,←specialize j,←specialize l,
      gradient,gradient,zero_add,add_zero] at both
    simpa only [specialize] using both
  let v := e i 0
  have nz : v ≠ 0 := by
    intro zero
    change e i 0 = 0 at zero
    have h := congrFun (congrFun ((coords i 0).symm.trans ((congrArg L zero).trans (map_zero L))) i) 0
    simp at h
  have interpolate (s t : k) : (t-s) • v = t • e i s - s • e i t := by
    let J := scrollBlockInclusion a L i
    change (t-s) • J _ = t • J _ - s • J _
    rw [←map_smul,←map_smul,←map_smul,←map_sub]
    apply congrArg J
    funext b
    change (t-s)*0^b.val = t*s^b.val-s*t^b.val
    have degree := b.isLt
    have h : b.val=0 ∨ b.val=1 := by omega
    rcases h with h | h <;> rw [h] <;> simp [mul_comm]
  have pair (j l : Fin r) (s t : k) : v ⬝ᵥ hessian F (e j s) *ᵥ e l t = 0 := by
    by_cases eq : s=t
    · subst t; rw [same,dotProduct_zero]
    have first : e i s ⬝ᵥ hessian F (e j s) *ᵥ e l t = 0 := by
      rw [(hessian_isSymm F _).dotProduct_mulVec_comm,same,dotProduct_zero]
    have second : e i t ⬝ᵥ hessian F (e j s) *ᵥ e l t = 0 := by
      rw [cubicHessian_mul_swap hom,(hessian_isSymm F _).dotProduct_mulVec_comm,same,dotProduct_zero]
    have h := congrArg (fun w ↦ w ⬝ᵥ hessian F (e j s) *ᵥ e l t) (interpolate s t)
    simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul,first,second,mul_zero,sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm eq))
  have vanish (l : Fin r) (t : k) : hessian F v *ᵥ e l t = 0 := by
    apply spanning_dot_eq_zero (scrollBlockPoint_span a L)
    rintro _ ⟨⟨j,s⟩,rfl⟩
    exact (cubicHessian_triple_swap hom v (e j s) (e l t)).trans (pair j l s t)
  have kernel : Submodule.span k (Set.range fun it : Fin r × k ↦ e it.1 it.2) ≤
      (hessian F v).mulVecLin.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨l,t⟩,rfl⟩
    exact vanish l t
  rw [show Submodule.span k (Set.range fun it : Fin r × k ↦ e it.1 it.2) = ⊤
    from scrollBlockPoint_span a L] at kernel
  have zero : (hessian F v).mulVecLin = 0 := LinearMap.ext fun _ ↦ kernel Submodule.mem_top
  refine ⟨v,nz,?_⟩
  change v ∈ (Fintype.linearCombination k (fun j ↦ pderiv j F)).ker
  rw [←cubicHessianMap_ker hom,LinearMap.mem_ker,cubicHessianMap_apply hom]
  exact Matrix.mulVecLin_injective (by simpa using zero)

/-- In affine codimension four and at least eight effective coordinates,
a singular component which is a scroll would force a cubic vertex. -/
theorem spanningSingular_not_scroll [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (full : effective F = n) (high : 8 ≤ n) {S : Set (Vec k n)} (sing : S ⊆ singularCone F)
    (dim : affineDim S = ↑(n-4)) : ¬ scroll S := by
  classical
  rintro ⟨r,a,L,repr⟩
  change S = zeroLocus k (vanishingIdeal k (scrollParameters a L)) at repr
  obtain ⟨width,budget⟩ := scroll_blockDegreeBound (by omega : 4 ≤ n) dim a L repr
  obtain ⟨i,short⟩ : ∃ i, a i ≤ 1 := by
    by_contra! all
    have lower := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin r) _ ↦ (show 2 ≤ a i by have := all i; omega))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at lower
    omega
  obtain ⟨v,nz,hv⟩ := scroll_shortBlock_vertex hom a L
    ((zeroLocus_vanishingIdeal_le _).trans (repr ▸ sing)) i short
  have rank := (vertex_kernel_rank F).2
  rw [full] at rank
  let D := Fintype.linearCombination k (fun j ↦ pderiv j F)
  change n + finrank k D.ker = n at rank
  have trivial : D.ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  change v ∈ D.ker at hv
  rw [trivial] at hv
  exact nz hv

end DimensionGrowth
