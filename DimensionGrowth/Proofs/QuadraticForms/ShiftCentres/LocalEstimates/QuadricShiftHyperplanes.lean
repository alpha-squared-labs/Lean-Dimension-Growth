/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ShiftProperIntersection
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! Hyperplanes removed at the endpoints in the quadric-span count in effective rank at least ten.
If a translate agrees with the original cubic on an entire hyperplane, its quadratic polar has
that hyperplane as a totally isotropic space. This works for each of the actual geometric
hyperplanes, including conjugate ones. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- A translate whose difference vanishes on a whole hyperplane has
Hessian rank at most two. The hyperplane need not contain the shift. -/
theorem cubicHyperplaneTranslation_rank [Infinite k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (J : Submodule k (Vec k n)) (dim : finrank k J+1=n) (h : Vec k n)
    (shift : ∀ x ∈ J, eval (x+h) F=eval x F) : (hessian F h).rank ≤ 2 := by
  let M := hessian F h
  have grad (x : Vec k n) : gradientAt (polar F h) x = M *ᵥ x := by
    have rows := (quadricHessian_spec (cubicPolar_homogeneous hom h)).2.1
    rw [← show cubicHessianMap F h = M from cubicHessianMap_apply hom h]
    ext i
    change eval x (pderiv i (polar F h)) = _
    rw [rows]
    simp [linForm,Matrix.mulVec,dotProduct]
    rfl
  have isotropic (x) (hx : x ∈ J) (z) (hz : z ∈ J) : z ⬝ᵥ M *ᵥ x = 0 := by
    have test := polar_vanishes_on_subspace (translationOnSubspace_polar hom J h shift) hz x hx
    simpa only [eval_polar_eq_dot_gradient,grad,dot,dotProduct] using test
  have rad : restrictedMatrixRadical M ⊤ = M.mulVecLin.ker := by
    ext x
    rw [mem_restrictedMatrixRadical]
    simp only [Submodule.mem_top,true_and,forall_const,LinearMap.mem_ker,Matrix.mulVecLin_apply]
    refine ⟨fun all ↦ funext fun j ↦ ?_,fun zero _ ↦ by simp [zero,dot]⟩
    simpa [dot,Pi.single_apply,dotProduct] using all (Pi.single j 1)
  have cap := restrictedMatrix_isotropicDimension M J ⊤ le_top isotropic
  rw [rad,finrank_top,finrank_fin_fun] at cap
  have rk := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun] at rk
  change finrank k J + finrank k J ≤ n + finrank k M.mulVecLin.ker at cap
  change M.rank + finrank k M.mulVecLin.ker = n at rk
  change M.rank ≤ 2
  omega

/-- The rank tests on displacements cover the complete low-rank locus
by three strata of codimension at least five. -/
theorem cubicLowRank_dimensionOfOppositeTests [Infinite k] (F : Poly k n)
    (E : Set (Vec k n))
    (ranks : ∀ m, codimAtLeast {h | h ∉ E ∧ (hessian F h).rank = m}
      (if Even m then 9-2*m else 7-2*m)) :
    dimAtMost {h | h ∉ E ∧ (hessian F h).rank≤2} (n-5:ℕ) := by
  let S (i : Fin 3) := {h | h ∉ E ∧ (hessian F h).rank=i.val}
  have thin (i : Fin 3) : dimAtMost (S i) (n-5:ℕ) := by
    let j := if Even i.val then 9-2*i.val else 7-2*i.val
    have bound : 5 ≤ j := by fin_cases i <;> decide
    rcases ranks i with empty | ⟨_,low⟩
    · exact Or.inl empty
    · apply dimAtMost_of_affineDim_le
      apply low.trans
      exact_mod_cast Nat.sub_le_sub_left bound n
  apply dimAtMost_subset _ (dimAtMost_iUnion_fin S thin)
  rintro h ⟨out,le⟩
  exact Set.mem_iUnion.mpr ⟨⟨(hessian F h).rank,Nat.lt_succ_of_le le⟩,out,rfl⟩

/-- The rank strata of the opposite-scalar term already give the
codimension-five deletion estimate for every geometric hyperplane. -/
theorem cubicHyperplaneTranslation_codim [Infinite k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (E : Set (Vec k n)) (five : 5 ≤ n)
    (ranks : ∀ m, codimAtLeast {h | h ∉ E ∧ (hessian F h).rank = m}
      (if Even m then 9-2*m else 7-2*m)) (J : Submodule k (Vec k n)) (dim : finrank k J+1=n) :
    codimAtLeast {h | h ∉ E ∧ ∀ x ∈ J, eval (x+h) F=eval x F} 5 := by
  refine Or.inr ⟨five,affineDim_le_of_dimAtMost (dimAtMost_subset ?_ (cubicLowRank_dimensionOfOppositeTests F E ranks))⟩
  exact fun h hs ↦ ⟨hs.1,cubicHyperplaneTranslation_rank hom J dim h hs.2⟩

end DimensionGrowth
