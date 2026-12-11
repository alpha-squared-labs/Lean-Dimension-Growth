/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.BinaryCubicOddWeil
import all DimensionGrowth.Proofs.WeilTheory.PolynomialSums.BinaryCubicWeilCoordinates
import Mathlib.Tactic

/-! The part of a quadratic perturbation of a smooth binary cubic
which survives translation is one scalar multiple of its Hessian
determinant. This gives the exact remaining estimate in odd
characteristic, in the variables of the original finite field. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- The determinant of the binary cubic Hessian divided by 36, in
the binomial coefficient convention for the cubic. -/
def binaryCubicHessianQuadratic (a b c d : k) (z : Vec k 2) : k :=
  (a*c-b^2)*(z 0)^2 + (a*d-b*c)*z 0*z 1 + (b*d-c^2)*(z 1)^2

/-- Every actual phase under the original odd-characteristic smoothness
hypotheses is a translate of its original cubic, a Hessian multiple
and an affine function. The translate and the coefficient are in k. -/
theorem binaryCubic_hessianTranslation [Fintype k] (odd : ringChar k ≠ 2)
    (p3 : ringChar k ≠ 3) (F : Poly k 2) (deg : F.totalDegree = 3)
    (smooth : singularCone (atInfinity F) ⊆ {0}) :
    ∃ a b c d : k, homogeneousComponent 3 F =
      C a*X 0^3 + C (3*b)*X 0^2*X 1 + C (3*c)*X 0*X 1^2 + C d*X 1^3 ∧
      binaryCubicDelta a b c d ≠ 0 ∧ ∃ (t : Vec k 2) (u l m w : k), ∀ z : Vec k 2,
        eval (z+t) F = binaryCubicAffinePhase a b c d l m w z +
          u*binaryCubicHessianQuadratic a b c d z := by
  have three : (3:k) ≠ 0 := by
    intro h
    exact p3 ((Nat.dvd_prime_two_le Nat.prime_three (CharP.char_is_prime k (ringChar k)).two_le).mp
      ((CharP.cast_eq_zero_iff k (ringChar k) 3).mp (by exact_mod_cast h)))
  obtain ⟨a, b', c', d, r, s, u, l, m, w, top, values⟩ := binaryCubic_coefficients F deg
  let b := b'/3
  let c := c'/3
  have hb : 3*b = b' := mul_div_cancel₀ _ three
  have hc : 3*c = c' := mul_div_cancel₀ _ three
  rw [← hb, ← hc] at top values
  have disc := binaryCubic_geometricDiscriminant odd F deg smooth a b c d top
  let M : Mat k 3 := !![3*a, 3*b, a*c-b^2; 6*b, 6*c, a*d-b*c; 3*c, 3*d, b*d-c^2]
  have determinant : M.det = -(3^2)*binaryCubicDelta a b c d := by
    simp [M, det_fin_three, binaryCubicDelta]
    ring
  have unit : IsUnit M := (isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr (by
    rw [determinant]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 three)) disc))
  obtain ⟨y, hy⟩ := mulVec_surjective_iff_isUnit.mpr unit ![r, s, u]
  let h := y 0
  let j := y 1
  let τ := y 2
  have first : 3*a*h+3*b*j+(a*c-b^2)*τ = r := by
    simpa [M, mulVec, dotProduct, Fin.sum_univ_three, h, j, τ] using congrFun hy 0
  have cross : 6*b*h+6*c*j+(a*d-b*c)*τ = s := by
    simpa [M, mulVec, dotProduct, Fin.sum_univ_three, h, j, τ] using congrFun hy 1
  have last : 3*c*h+3*d*j+(b*d-c^2)*τ = u := by
    simpa [M, mulVec, dotProduct, Fin.sum_univ_three, h, j, τ] using congrFun hy 2
  let l' := l + 3*(a*h^2+2*b*h*j+c*j^2) - 2*r*h - s*j
  let m' := m + 3*(b*h^2+2*c*h*j+d*j^2) - s*h - 2*u*j
  let w' := binaryCubicValue a (3*b) (3*c) d r s u l m w (-h) (-j)
  refine ⟨a, b, c, d, top, disc, ![-h, -j], τ, l', m', w', fun z ↦ ?_⟩
  rw [values]
  change binaryCubicValue _ _ _ _ _ _ _ _ _ _ (z 0 + -h) (z 1 + -j) = _
  dsimp only [binaryCubicValue, binaryCubicAffinePhase, binaryCubicHessianQuadratic, l', m', w']
  linear_combination -(z 0)^2*first - z 0*z 1*cross - (z 1)^2*last

/-- A bound for the nonzero Hessian multiples suffices for *every*
quadratic perturbation. The zero Hessian multiplier has already
been proved, including when the cubic only separates over an extension. -/
theorem binaryCubic_odd_bound_of_hessianTwists [Fintype k] (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
    (odd : ringChar k ≠ 2) (p3 : ringChar k ≠ 3)
    (twists : ∀ a b c d u l m w : k, binaryCubicDelta a b c d ≠ 0 → u ≠ 0 →
      ‖phaseSum ψ Set.univ (fun z ↦ binaryCubicAffinePhase a b c d l m w z +
          u*binaryCubicHessianQuadratic a b c d z)‖ ≤ 4*residueSize k)
    (F : Poly k 2) (deg : F.totalDegree = 3) (smooth : singularCone (atInfinity F) ⊆ {0}) :
    ‖phaseSum ψ Set.univ (fun z ↦ eval z F)‖ ≤ 4*residueSize k := by
  obtain ⟨a, b, c, d, _, disc, t, u, l, m, w, values⟩ :=
    binaryCubic_hessianTranslation odd p3 F deg smooth
  have translated : phaseSum ψ Set.univ (fun z ↦ eval z F) =
      phaseSum ψ Set.univ (fun z ↦ binaryCubicAffinePhase a b c d l m w z +
        u*binaryCubicHessianQuadratic a b c d z) := by
    simp only [phaseSum, Set.mem_univ, ite_true]
    rw [← Equiv.sum_comp (Equiv.addRight t) (fun z ↦ ψ (eval z F))]
    exact Finset.sum_congr rfl fun z _ ↦ congrArg ψ (values z)
  rw [translated]
  by_cases zero : u = 0
  · simpa only [zero, zero_mul, add_zero] using
      binaryCubic_discriminant_bound ψ nt odd p3 a b c d disc l m w
  exact twists a b c d u l m w disc zero

end DimensionGrowth
