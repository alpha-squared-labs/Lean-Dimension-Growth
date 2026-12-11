/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricComponentRank
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! The restriction of a cubic to a codimension-two singular-component
span. At a singular point outside the vertex its polar has rank strictly
below the effective dimension, but a nonzero quadric through an
irreducible spanning set has rank at least three. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n m d : ℕ}

/-- The ambient matrix rank in coordinates of the span itself. -/
theorem spanningQuadric_matrixRank {T : Set (Vec k n)}
    (prime : (vanishingIdeal k T).IsPrime) (span : Submodule.span k T = ⊤)
    (A : Mat k n) (sym : A.IsSymm) (van : ∀ x ∈ T, quad A x = 0)
    (active : ∃ x, quad A x ≠ 0) : 3 ≤ A.rank := by
  obtain ⟨x,nz⟩ := active
  have bound := spanningQuadric_rank T prime A sym van ⟨x,span ▸ Submodule.mem_top,nz⟩
  rw [span,finrank_top,finrank_fin_fun] at bound
  have le : A.mulVecLin.ker ≤ restrictedMatrixRadical A ⊤ := by
    intro v hv
    refine (mem_restrictedMatrixRadical ..).mpr ⟨Submodule.mem_top,fun w _ ↦ ?_⟩
    change w ⬝ᵥ A *ᵥ v = 0
    rw [show A *ᵥ v = 0 from hv,dotProduct_zero]
  have ker := Submodule.finrank_mono le
  have lower : finrank k A.mulVecLin.ker + 3 ≤ n := (Nat.add_le_add_right ker 3).trans bound
  have eq := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at eq
  omega

/-- When the effective dimension is at most three, a cubic singular
along an irreducible spanning set vanishes identically. -/
theorem spanningSingularCubic_zero {F : Poly k n} (hom : F.IsHomogeneous 3)
    {T : Set (Vec k n)} (prime : (vanishingIdeal k T).IsPrime)
    (span : Submodule.span k T = ⊤) (sing : T ⊆ singularCone F)
    (small : effective F ≤ 3) : F = 0 := by
  classical
  let D := Fintype.linearCombination k fun i ↦ pderiv i F
  by_contra nz
  obtain ⟨v,hv,nonvertex⟩ : ∃ v ∈ T, v ∉ D.ker := by
    by_contra! enclosed
    have all : (⊤ : Submodule k (Vec k n)) ≤ D.ker := span ▸ Submodule.span_le.mpr enclosed
    have derivatives (i : Fin n) : pderiv i F = 0 := by
      have eq : polar F (Pi.single i (1:k)) = 0 := all (Submodule.mem_top : Pi.single i 1 ∈ ⊤)
      simpa [polar,Pi.single_apply] using eq
    have euler := hom.sum_X_mul_pderiv
    simp only [derivatives,mul_zero,Finset.sum_const_zero,nsmul_eq_mul] at euler
    exact nz ((mul_eq_zero.mp euler.symm).resolve_left (by norm_num))
  let A := hessian F v
  have subset : D.ker ≤ A.mulVecLin.ker := by
    intro u hu
    have zero : cubicHessianMap F u = 0 := LinearMap.mem_ker.mp ((cubicHessianMap_ker hom).symm ▸ hu)
    change (hessian F v) *ᵥ u = 0
    rw [cubicHessian_mul_swap hom,← cubicHessianMap_apply hom,zero,zero_mulVec]
  have strict : D.ker < A.mulVecLin.ker := lt_of_le_of_ne subset fun eq ↦
    nonvertex (eq ▸ (show v ∈ A.mulVecLin.ker from (cubicHessian_self_zero_iff hom v).mpr (sing hv)))
  have strictRank := Submodule.finrank_lt_finrank_of_lt strict
  have rank := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at rank
  have eff : effective F + finrank k D.ker = n := (vertex_kernel_rank F).2
  have diag (x : Vec k n) : quad A x = 2*eval x (polar F v) := by
    rw [show A = cubicHessianMap F v from (cubicHessianMap_apply hom v).symm]
    exact (quadricHessian_spec (cubicPolar_homogeneous hom v)).2.2 x
  have high := spanningQuadric_matrixRank prime span A (hessian_isSymm F v)
    (fun x hx ↦ by
      rw [diag,eval_polar_eq_dot_gradient,show gradientAt F x = 0 from funext (sing hx).2]
      simp [dot]) (by
        by_contra! van
        apply nonvertex
        change polar F v = 0
        apply MvPolynomial.funext
        intro x
        simpa only [map_zero] using (mul_eq_zero.mp ((diag x).symm.trans (van x))).resolve_left
          (by norm_num : (2:k) ≠ 0))
  omega

/-- On the span, the first partials belong to its quadratic ideal.
The codimension-two Hilbert bound gives at most three effective
variables for the restriction, so it vanishes. -/
theorem codimensionTwoSpan_restriction [IsAlgClosed k] (hilbert : Claim.quadraticIdealOfSpan)
    {F : Poly k n} (hom : F.IsHomogeneous 3) {Z : Set (Vec k n)}
    (component : maxSingularComponent F Z) (dim : affineDim (singularCone F) = d)
    (L : Vec k m →ₗ[k] Vec k n) (J : Vec k n →ₗ[k] Vec k m)
    (inv : ∀ x, J (L x) = x) (image : L '' (L ⁻¹' Z) = Z)
    (span : Submodule.span k (L ⁻¹' Z) = ⊤) (dimension : affineDim (L ⁻¹' Z) = affineDim Z)
    (width : d+2=m) : linearPullback L F = 0 := by
  let T := L ⁻¹' Z
  let f := linearPullback L F
  have prime := prime_linear_preimage component.2.1 inv image
  have closed : closedCone T := by
    refine ⟨Set.Subset.antisymm ?_ (zeroLocus_vanishingIdeal_le _),fun a x hx ↦ ?_⟩
    · intro x hx
      apply component.1.1.le
      intro g hg
      have mem : linearPullback L g ∈ vanishingIdeal k T := fun v hv ↦
        (eval_linearPullback L v g).trans (hg _ hv)
      exact (eval_linearPullback L x g).symm.trans (hx _ mem)
    · change L (a • x) ∈ Z
      rw [map_smul]
      exact component.1.2 a (L x) hx
  have inside : T ⊆ singularCone f := by
    intro x hx
    obtain ⟨zero,grad⟩ := component.2.2.1 hx
    apply (singular_linearPullback_iff L F x).mpr
    exact ⟨zero,fun v _ ↦ by simp [gradientAt,dot,grad]⟩
  have homf : f.IsHomogeneous 3 := homogeneous_linearPullback L hom
  apply spanningSingularCubic_zero homf prime span inside
  have sub : Submodule.span k (Set.range fun i ↦ pderiv i f) ≤
      homogeneousSubmodule (Fin m) k 2 ⊓ (vanishingIdeal k T).restrictScalars k := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨homf.pderiv,fun x hx ↦ (inside hx).2 i⟩
  have bound := hilbert.1 k m 2 T closed prime span (by omega)
    ((dimension.trans (component.2.2.2.trans dim)).trans (congrArg _ (show d = m-2 by omega)))
  exact (Submodule.finrank_mono sub).trans bound

end DimensionGrowth
