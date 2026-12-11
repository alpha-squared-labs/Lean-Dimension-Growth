/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GaussDifferentials
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! At a point of a cubic valued in a function field, a vanishing
second fundamental form forces the ratios of the gradient entries to
be constants. We differentiate the equation of the hypersurface and
the restriction of its first polar to the actual tangent hyperplane. -/

public noncomputable section
open MvPolynomial
open scoped BigOperators Matrix
namespace DimensionGrowth

variable {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}

theorem gradientAt_map (F : Poly k n) (x : Vec E n) (i : Fin n) :
    gradientAt (map (algebraMap k E) F) x i = aeval x (pderiv i F) := by
  rw [gradientAt, pderiv_map, eval_map]
  rfl

private theorem polarGradient_derivation {F : Poly k n} (hom : F.IsHomogeneous 3)
    (x : Vec E n) (d : Derivation k E E) (i : Fin n) :
    gradientAt (polar (map (algebraMap k E) F) x) (fun l ↦ d (x l)) i =
      d (aeval x (pderiv i F)) := by
  let G := map (algebraMap k E) F
  let v : Vec E n := fun l ↦ d (x l)
  let Q := polar G x
  have hG : G.IsHomogeneous 3 := hom.map _
  have hL : (pderiv i Q).IsHomogeneous 1 := (cubicPolar_homogeneous hG x).pderiv
  change eval v (pderiv i Q) = _
  rw [derivation_aeval_coordinates]
  apply C_injective (Fin n) E
  rw [← polar_homogeneous_one hL v]
  simp only [polar, smul_eq_C_mul, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [show pderiv l (pderiv i Q) = C (eval x (pderiv l (pderiv i G))) from polar_second_derivatives hG x i l]
  simp only [G, pderiv_map, eval_map, aeval_def]
  rfl

theorem gaussRatios_constant_of_flat [IsAlgClosed k] [CharZero k] [Algebra.EssFiniteType k E]
    {F : Poly k n} (hom : F.IsHomogeneous 3) (x : Vec E n) (onF : aeval x F = 0) (j : Fin n)
    (hj : aeval x (pderiv j F) ≠ 0)
    (flat : ∀ v : Vec E n, dot v (gradientAt (map (algebraMap k E) F) x) = 0 →
      eval v (polar (map (algebraMap k E) F) x) = 0) :
    ∀ i : Fin n, ∃ c : k, algebraMap k E c = aeval x (pderiv i F) / aeval x (pderiv j F) := by
  let G := map (algebraMap k E) F
  let g := gradientAt G x
  let Q := polar G x
  let A := tangentDirectionMap g j
  have gj : g j ≠ 0 := by simpa only [g, G, gradientAt_map] using hj
  let : Infinite E := Infinite.of_injective (algebraMap k E) (algebraMap k E).injective
  have vanish : linearPullback A Q = 0 := MvPolynomial.funext fun t ↦ by
    rw [map_zero, eval_linearPullback]; exact flat _ (tangentDirection_orthogonal g j t)
  intro i
  apply functionField_derivation_constants
  intro d
  let v : Vec E n := fun l ↦ d (x l)
  have tang : dot v g = 0 := by
    change (∑ l, d (x l) * gradientAt (map (algebraMap k E) F) x l) = 0
    simp only [gradientAt_map, ← derivation_aeval_coordinates, onF, map_zero]
  let t := (g j)⁻¹ • v
  have atv : A t = v := by
    change A ((g j)⁻¹ • v) = v
    rw [map_smul, show A v = g j • v by rw [tangentDirectionMap_apply, tang, zero_smul, sub_zero],
      inv_smul_smul₀ gj]
  have sing : t ∈ singularCone (linearPullback A Q) := by simp [vanish, singularCone]
  have orth := ((singular_linearPullback_iff A Q t).mp sing).2 _ ⟨Pi.single i 1, rfl⟩
  rw [atv] at orth
  change (A (Pi.single i 1)) ⬝ᵥ (gradientAt Q v) = 0 at orth
  rw [tangentDirectionMap_apply, sub_dotProduct, smul_dotProduct, smul_dotProduct,
    single_one_dotProduct, single_one_dotProduct] at orth
  have di (l : Fin n) : gradientAt Q v l = d (aeval x (pderiv l F)) := polarGradient_derivation hom x d l
  have gi (l : Fin n) : g l = aeval x (pderiv l F) := gradientAt_map F x l
  change g j * gradientAt Q v i - ((Pi.single i 1 : Vec E n) ⬝ᵥ g) * gradientAt Q v j = 0 at orth
  rw [single_one_dotProduct, di, di, gi, gi] at orth
  rw [d.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, orth, mul_zero]

end DimensionGrowth
