/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseQuadraticConeActiveCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteGeometricProjective

/-! The finite-base count for four normal variables after counting all original finite-base models
with a geometric binary-square block. -/
public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open EllipticArtinSchreier FiniteBaseQuadricRuling

/-- The remaining four- and five-output small images, with the counted
quadratic cones excluded on the original number-field cubic. -/
def finiteBaseSmallImageOutsideQuadratic : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
  withEpsilon K n (fun F B ↦ (10≤n ∧ 8≤effective F ∧ coeffHeight F<B^(19/25:ℝ) ∧
    ¬(determinantSection (geometric F) 1 ∨ withNormal F 3 (fun f _ ↦ 5≤f)) ∧
    withNormal F 4 (fun f M ↦ 4≤f ∧ f≤5 ∧ M.base.Finite ∧ ¬M.genericallyFinite)) ∧
    ¬geomNormal F 4 4 (fun M ↦ M.base.Finite ∧ M.hasBinarySquareOutputs))

theorem quaternaryFinite_iff_smallImageOutsideQuadratic (good : Claim.goodReduction) (budget : Claim.arithmeticDisplacementBudget)
    (difference : Claim.twoPrimeDifference) (gauss : Claim.quadraticAndScalarSums)
    (base : EtaleData) (ι : Coeff →+* ℂ) (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (small : Claim.basesThroughFive)
    (ground : Claim.descendedSingularPlane) (ternary : Claim.ternaryQuadricsOrRankOneSection)
    (seven : Claim.cubicSevenfolds) (cut : Claim.strongCoefficientCutoff) :
    Claim.finiteFourNormalBase ↔ finiteBaseSmallImageOutsideQuadratic := by
  rw [quaternaryFinite_iff_smallImageRemaining good budget difference gauss base ι orth fourier small ground ternary seven cut]
  constructor
  · intro h K _ _ n
    exact (h K n).monoFamily fun _ _ _ p ↦ p.1
  intro remaining K _ _ n
  refine ((quadraticCone_projective good budget difference gauss base ι orth fourier cut seven small ternary K n).union
    (remaining K n)).monoFamily ?_
  intro F B geo h
  by_cases cone : geomNormal F 4 4 (fun M ↦ M.base.Finite ∧ M.hasBinarySquareOutputs)
  · exact Or.inl cone
  · exact Or.inr ⟨h,cone⟩

end DimensionGrowth
