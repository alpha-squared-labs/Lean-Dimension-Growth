/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilDifferenceClasses
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRootClassCount
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilActiveClassCount
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Algebra.MvPolynomial.Funext

/-! The original projective count for the regular eight-variable pencil of the regular quotient
count in eight effective variables, with an arbitrary number of original vertex variables. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem regularPencil_rootClassCount (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (large : 10≤n) (D : ℝ) (one : 1≤D) :
    ∃ M≥(1:ℝ), withEpsilon K n (pencilDifferenceClasses D M) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let e := LinearEquiv.refl K (Vec K n)
  obtain ⟨M,hM,transfer⟩ := projectiveBoxInCoordinates e
  have mp := zero_lt_one.trans_le hM
  refine ⟨M,hM,?_⟩
  intro η pos
  obtain ⟨I,hI,images⟩ := pencilRoot_injectiveClassCount lattice flag K n (by omega) D η one pos
  obtain ⟨c,hc,count⟩ := pencilActive_classCount lattice flag K n large D I η one hI pos
  refine ⟨c*M^((n:ℝ)-2+η),by positivity,?_⟩
  rintro F geo B big ⟨eff,cut,free,S,A,sd,van,unique,detect,rad,vert,ad,P,rank,ht⟩
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have scale : B≤M*B := le_mul_of_one_le_left bp.le hM
  have wide : 2≤M*B := big.trans scale
  have coeff : coeffHeight F≤D*(M*B)^D := calc
    _ ≤ B^(19/25:ℝ) := cut
    _ ≤ B^D := Real.rpow_le_rpow_of_exponent_le bo (by linarith)
    _ ≤ (M*B)^D := Real.rpow_le_rpow bp.le scale (zero_le_one.trans one)
    _ ≤ D*(M*B)^D := le_mul_of_one_le_left (Real.rpow_nonneg (bp.le.trans scale) _) one
  have roots : planeHeight (P.secondRadical F)≤D*(M*B)^(finrank K (P.secondRadical F)-2) :=
    ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bp.le scale _) (zero_le_one.trans one))
  have bound := count F S A (M*B) geo eff wide free coeff sd van detect rad.le vert ad
    (fun X within inj ↦ images F S P (M*B) X geo.1 wide free coeff van unique (by omega) roots within (rad ▸ inj))
  have proj := transfer F geo.1 B bo
  have original : linearPullback e.toLinearMap F=F := MvPolynomial.funext fun x ↦ eval_linearPullback _ x F
  rw [original] at proj
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr proj).trans (bound.2.trans_eq ?_)⟩
  rw [Real.mul_rpow mp.le bp.le,mul_assoc]

/-- The eight-variable regular-quotient count uses the same original height for common-radical
reduction and both difference counts. The constant is uniform in the cubic. -/
theorem eightRegularQuotient_of_sixPencil (six : Claim.sixVariableRegularPencil)
    (low : Claim.lowDimensionalCubics) (strong : Claim.strongCoefficientCutoff)
    (ind : Claim.fixedFamilyInduction) (flag : Claim.divisibilityOnFlag) (lin : Claim.resultantCount)
    (boxes : Claim.boxesAndGrid) : Claim.eightVariableRegularQuotient :=
  eightRegularQuotient_of_differenceClasses six low strong ind flag lin boxes
    (fun K _ _ n large _ D one ↦ regularPencil_rootClassCount latticeMinima flag K n large D one)

/-- At positive common-radical dimension the flag and root counts suffice
on their own throughout the low-coefficient short-free range. -/
theorem sixActiveShortFree_of_rootCounts (flag : Claim.divisibilityOnFlag) (lin : Claim.resultantCount)
    (boxes : Claim.boxesAndGrid) : sixActiveShortFreeCount :=
  sixActive_of_highRadical flag lin boxes (sixActive_of_heavyNormal (sixActive_of_differenceClasses
    (fun K _ _ n large _ D one ↦ regularPencil_rootClassCount latticeMinima flag K n large D one)))

end DimensionGrowth
