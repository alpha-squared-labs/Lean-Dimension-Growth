/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TangentQuadricSections
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.TangentCurveSections
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A finite test for the second fundamental form at a smooth point
of a cubic. If the j-th gradient coordinate is nonzero, the map
h ↦ gⱼh − ⟨g,h⟩eⱼ has image the tangent hyperplane. Testing the
quadratic polar on this image takes a fixed grid, independent of F. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped BigOperators Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def tangentDirectionMap (g : Vec k n) (j : Fin n) : Vec k n →ₗ[k] Vec k n :=
  g j • LinearMap.id - (dotProductEquiv k _ g).smulRight (Pi.single j 1)

theorem tangentDirectionMap_apply (g : Vec k n) (j : Fin n) (h : Vec k n) :
    tangentDirectionMap g j h = g j • h - dot h g • Pi.single j 1 := by
  change g j • h - (g ⬝ᵥ h) • _ = _
  rw [dotProduct_comm g h]
  rfl

theorem tangentDirection_orthogonal (g : Vec k n) (j : Fin n) (h : Vec k n) :
    dot (tangentDirectionMap g j h) g = 0 := by
  rw [tangentDirectionMap_apply]
  change (g j • h - dot h g • Pi.single j 1) ⬝ᵥ g = 0
  rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, single_one_dotProduct]
  change g j * (h ⬝ᵥ g) - (h ⬝ᵥ g) * g j = 0
  ring

/-- The nonzero restriction is witnessed at one of 3ⁿ explicit
tangent vectors. The zero restriction has no such witness. -/
theorem tangentQuadric_tests [CharZero k] (g : Vec k n) (j : Fin n) (hj : g j ≠ 0)
    {Q : Poly k n} (hom : Q.IsHomogeneous 2) :
    (∃ v, dot v g = 0 ∧ eval v Q ≠ 0) ↔
      ∃ u : Fin n → Fin 3, eval (tangentDirectionMap g j (quadraticGridPoint u)) Q ≠ 0 := by
  let D := tangentDirectionMap g j
  constructor
  · rintro ⟨v, hv, nz⟩
    have np : linearPullback D Q ≠ 0 := by
      intro zero
      have vanish : eval (D v) Q = 0 := by rw [← eval_linearPullback, zero, map_zero]
      rw [show D v = g j • v by rw [tangentDirectionMap_apply, hv, zero_smul, sub_zero],
        hom.eval_smul] at vanish
      exact (mul_ne_zero (pow_ne_zero _ hj) nz) vanish
    obtain ⟨u, hu⟩ := boundedQuadraticValue _ np (homogeneous_linearPullback D hom).totalDegree_le
    exact ⟨u, by rwa [eval_linearPullback] at hu⟩
  · exact fun ⟨u, hu⟩ ↦ ⟨_, tangentDirection_orthogonal g j _, hu⟩

/-- Ambient polynomial coordinates of the tangent vector selected
by j and h, with the original point as the only variable. -/
def tangentTestCoords (F : Poly k n) (j : Fin n) (h : Vec k n) (l : Fin n) : Poly k n :=
  pderiv j F * C (h l) -
    (∑ i, C (h i) * pderiv i F) * C ((Pi.single j (1:k) : Vec k n) l)

private theorem tangentTestCoords_value (F : Poly k n) (j : Fin n) (h x : Vec k n) (l : Fin n) :
    eval x (tangentTestCoords F j h l) = tangentDirectionMap (gradientAt F x) j h l := by
  simp [tangentTestCoords, tangentDirectionMap_apply, gradientAt, dot]

private theorem tangentTestCoords_degree {F : Poly k n} (hd : F.totalDegree ≤ 3)
    (j : Fin n) (h : Vec k n) (l : Fin n) : (tangentTestCoords F j h l).totalDegree ≤ 2 := by
  have der (i) : (pderiv i F).totalDegree ≤ 2 := (totalDegree_pderiv_le ..).trans (by omega)
  apply (totalDegree_sub ..).trans (max_le _ _)
  · exact (totalDegree_mul ..).trans (by simp [der])
  · apply (totalDegree_mul ..).trans
    simp only [totalDegree_C, add_zero]
    exact totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul ..).trans (by simp [der])

/-- A degree-five test in the original point for a nonzero second
fundamental form along the selected tangent vector. -/
def tangentPolarTest (F : Poly k n) (j : Fin n) (h : Vec k n) : Poly k n :=
  ∑ i, X i * aeval (tangentTestCoords F j h) (pderiv i F)

theorem tangentPolarTest_value (F : Poly k n) (j : Fin n) (h x : Vec k n) :
    eval x (tangentPolarTest F j h) = eval (tangentDirectionMap (gradientAt F x) j h) (polar F x) := by
  have comp (f : Poly k n) : eval x (aeval (tangentTestCoords F j h) f) =
      eval (tangentDirectionMap (gradientAt F x) j h) f := by
    change aeval (R := k) x (aeval _ f) = _
    rw [comp_aeval_apply]
    simp only [MvPolynomial.aeval_eq_eval, tangentTestCoords_value]
  simp only [tangentPolarTest, map_sum, map_mul, eval_X, polar, smul_eq_C_mul, eval_C, comp]

theorem tangentPolarTest_degree {F : Poly k n} (hd : F.totalDegree ≤ 3) (j : Fin n) (h : Vec k n) :
    (tangentPolarTest F j h).totalDegree ≤ 5 := by
  apply totalDegree_finsetSum_le
  intro i _
  have bd := totalDegree_aeval_le (D := 2) (pderiv i F) (fun l _ ↦ tangentTestCoords_degree hd j h l)
  apply (totalDegree_mul ..).trans
  rw [totalDegree_X]
  have := totalDegree_pderiv_le i F
  omega

theorem tangentPolarTest_homogeneous {F : Poly k n} (hom : F.IsHomogeneous 3) (j : Fin n) (h : Vec k n) :
    (tangentPolarTest F j h).IsHomogeneous 5 := by
  have der (i : Fin n) : (pderiv i F).IsHomogeneous 2 := hom.pderiv
  have coords (l : Fin n) : (tangentTestCoords F j h l).IsHomogeneous 2 := by
    apply IsHomogeneous.sub
    · simpa only [mul_comm] using (der j).C_mul (h l)
    · rw [mul_comm]
      exact (IsHomogeneous.sum _ _ 2 (fun i _ ↦ (der i).C_mul (h i))).C_mul _
  exact IsHomogeneous.sum _ _ 5 fun i _ ↦ (isHomogeneous_X k i).mul ((der i).aeval _ coords)

end DimensionGrowth
