/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBinaryBlock
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-! The binary quadratic coefficients of a homogeneous cubic are linear.
When their determinant vanishes they define a single square direction
over the ground field throughout the parameter space. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- The ratio in the kernel of a rank-one binary pencil is a scalar of
the original field. This also covers an identically zero mixed term. -/
theorem linearBinaryPencil_square {k : Type} [Field k] [CharZero k] {n : ℕ}
    {a b c : Poly k n} (ha : a.IsHomogeneous 1) (hb : b.IsHomogeneous 1) (na : a ≠ 0)
    (disc : b^2-4*a*c = 0) : ∃ t : k, b = C (2*t)*a ∧ c = C (t^2)*a := by
  have degree := ha.totalDegree na
  have prime : Prime a := (irreducible_of_totalDegree_eq_one degree (by
    intro d h
    apply isUnit_iff_ne_zero.mpr
    rintro rfl
    exact na (MvPolynomial.ext a 0 fun j ↦ by simpa using h j))).prime
  have div : a ∣ b^2 := ⟨4*c,by rw [sub_eq_zero.mp disc]; ring⟩
  obtain ⟨r,eq⟩ := prime.dvd_of_dvd_pow div
  have small : r.totalDegree = 0 := by
    by_cases zero : r = 0
    · simp [zero]
    have d := totalDegree_mul_of_isDomain na zero
    have le := hb.totalDegree_le
    rw [eq,d,degree] at le
    omega
  let t := r.coeff 0 / 2
  have scalar : 2*t = r.coeff 0 := by dsimp [t]; field_simp
  have first : b = C (2*t)*a := by rw [eq,scalar,← totalDegree_eq_zero_iff_eq_C.mp small,mul_comm]
  refine ⟨t,first,?_⟩
  have nonzero : (4:Poly k n)*a ≠ 0 := mul_ne_zero (by norm_num) na
  apply mul_left_cancel₀ nonzero
  calc
    _ = b^2 := (sub_eq_zero.mp disc).symm
    _ = _ := by rw [first,map_mul,map_pow,map_ofNat]; ring

/-- After a single shear, the second binary variable occurs linearly.
The base coordinates are those of the given frame. -/
theorem rankOneBinaryBlock_value {m : ℕ} {k : Type} [Field k] {G : Poly k (m+2)}
    {σ : Equiv.Perm (Fin (m+2))} {q : Vec (Poly k m) 6} {t : k}
    (values : ∀ x, eval x G = affineBinaryValue (fun i ↦ eval (binaryBlockBase σ x) (q i)) (x (σ (binaryFirstIndex m))) (x (σ (binarySecondIndex m))))
    (ab : q 1 = C (2*t)*q 0) (ac : q 2 = C (t^2)*q 0) (x : Vec k (m+2)) :
    let z := binaryBlockBase σ x
    let l := x (σ (binaryFirstIndex m))+t*x (σ (binarySecondIndex m))
    eval x G = eval z (q 0)*l^2+eval z (q 3)*l+eval z (q 5)+
      x (σ (binarySecondIndex m))*eval z (q 4-C t*q 3) := by
  dsimp only
  rw [values,affineBinaryValue,ab,ac]
  simp only [map_mul,eval_C,map_sub]
  ring

end DimensionGrowth
