/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Flags
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import Mathlib.Algebra.MvPolynomial.Funext

/-! The original integral-box conclusion of `Claim.invariantVertexSmallHeight` at projective height.
The constant in the section-height hypothesis is fixed before the
short-vector radius and before the choice of equation. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem smallInvariantSection_projective (count : Claim.invariantVertexSmallHeight)
    (K : Type) [Field K] [NumberField K] (n : ℕ) [Nonempty (Fin n)] (D : ℝ) (one : 1 ≤ D) :
    ∃ M ≥ (1 : ℝ), withEpsilon K n (fun F B ↦ ¬singularCodim F 1 ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧ ∃ H E : Submodule K (Vec K n),
        invariantSection F H E ∧ 3 ≤ finrank K E ∧ planeHeight E ≤ D*B^((finrank K E:ℝ)/3)) := by
  let coord := LinearEquiv.refl K (Vec K n)
  obtain ⟨m,hm,transfer⟩ := projectiveBoxInCoordinates coord
  refine ⟨D*m,one_le_mul_of_one_le_of_one_le one hm,?_⟩
  intro η pos
  obtain ⟨c,hc,box⟩ := count K n D η one pos
  let e := (n:ℝ)-2+η
  have mp := zero_lt_one.trans_le hm
  refine ⟨c*m^e,mul_pos hc (Real.rpow_pos_of_pos mp _),?_⟩
  rintro F geo B big ⟨normal,low,free,H,E,inv,dim,small⟩
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have inc : B ≤ m*B := le_mul_of_one_le_left bp.le hm
  have cap : coeffHeight F ≤ D*(m*B)^D := calc
    _ ≤ B^(19/25:ℝ) := low
    _ ≤ B^D := Real.rpow_le_rpow_of_exponent_le bo (by linarith)
    _ ≤ (m*B)^D := Real.rpow_le_rpow bp.le inc (zero_le_one.trans one)
    _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg (mul_nonneg mp.le bp.le) _) one
  have estimate := box F H E (m*B) geo normal (big.trans inc) cap inv dim
    (by rwa [← mul_assoc]) (small.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow bp.le inc (by positivity)) (zero_le_one.trans one)))
  have proj := transfer F geo.1 B bo
  rw [show linearPullback coord.toLinearMap F=F from MvPolynomial.funext fun x ↦ eval_linearPullback _ x F] at proj
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr proj).trans (estimate.2.trans_eq ?_)⟩
  change c*(m*B)^e = c*m^e*B^e
  rw [Real.mul_rpow mp.le bp.le,mul_assoc]

end DimensionGrowth
