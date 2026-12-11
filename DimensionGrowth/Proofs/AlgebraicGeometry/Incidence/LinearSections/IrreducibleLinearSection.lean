/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.QuotientBoxIntersection
import TauCeti.Algebra.MvPolynomial.Units
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Preservation of irreducibility from a full-degree homogeneous section. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- A linear restriction of a homogeneous form that is irreducible
forces the original form to be irreducible. Both have the same degree. -/
theorem irreducible_of_full_degree_section {k : Type} [Field k] {m n d : ℕ}
    (J : Vec k m →ₗ[k] Vec k n) {F : Poly k n} (hom : F.IsHomogeneous d)
    (irred : Irreducible (linearPullback J F)) : Irreducible F := by
  let φ := linearPullback J
  have nf : F≠0 := fun h ↦ irred.ne_zero (h ▸ map_zero φ)
  have upstairs := hom.totalDegree nf
  have downstairs := (homogeneous_linearPullback J hom).totalDegree irred.ne_zero
  refine ⟨fun unit ↦ irred.not_isUnit (unit.map φ),?_⟩
  intro A B eq
  have top : A*B≠0 := eq ▸ nf
  have bottom : φ A*φ B≠0 := fun h ↦ irred.ne_zero (by rw [eq,map_mul]; exact h)
  have nt := totalDegree_mul_of_isDomain (left_ne_zero_of_mul top) (right_ne_zero_of_mul top)
  have nb := totalDegree_mul_of_isDomain (left_ne_zero_of_mul bottom) (right_ne_zero_of_mul bottom)
  have trans : φ F=φ A*φ B := eq ▸ map_mul φ A B
  rw [← eq,upstairs] at nt
  change (φ F).totalDegree=d at downstairs
  rw [← trans,downstairs] at nb
  have aa := linearPullback_totalDegree_le J A
  have bb := linearPullback_totalDegree_le J B
  change (φ A).totalDegree≤A.totalDegree at aa
  change (φ B).totalDegree≤B.totalDegree at bb
  rcases irred.isUnit_or_isUnit trans with ua|ub
  · have z := (isUnit_iff_totalDegree_eq_zero (left_ne_zero_of_mul bottom)).mp ua
    exact Or.inl ((isUnit_iff_totalDegree_eq_zero (left_ne_zero_of_mul top)).mpr (by omega))
  · have z := (isUnit_iff_totalDegree_eq_zero (right_ne_zero_of_mul bottom)).mp ub
    exact Or.inr ((isUnit_iff_totalDegree_eq_zero (right_ne_zero_of_mul top)).mpr (by omega))

end DimensionGrowth
