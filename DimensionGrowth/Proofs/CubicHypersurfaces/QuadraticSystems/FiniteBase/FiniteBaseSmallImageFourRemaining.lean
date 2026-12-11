/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseFiveOutputSmallImage
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseThinEndpointCount
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSmallImageOutsideQuadratic

/-! The full original number-field count on all five-output small images
and the remaining four-output part of `Claim.finiteFourNormalBase`. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth
open EllipticArtinSchreier

section
variable (good : Claim.goodReduction) (budget : Claim.arithmeticDisplacementBudget)
    (difference : Claim.twoPrimeDifference) (gauss : Claim.quadraticAndScalarSums)
    (base : EtaleData) (ι : Coeff →+* ℂ) (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (small : Claim.basesThroughFive)
    (ground : Claim.descendedSingularPlane) (ternary : Claim.ternaryQuadricsOrRankOneSection)
    (seven : Claim.cubicSevenfolds) (cut : Claim.strongCoefficientCutoff)
include good budget difference gauss base ι orth fourier small ternary seven cut

theorem finiteBaseFiveSmallImage_projective (K : Type) [Field K] [NumberField K] (n : ℕ) :
    withEpsilon K n (fun F _ ↦ geomNormal F 4 5 (fun M ↦ M.base.Finite ∧ ¬M.genericallyFinite)) := by
  apply (finiteBaseThinEndpoints_projective good budget difference gauss base ι orth fourier cut seven small ternary
    K 5 n (by decide) (by decide)).monoFamily
  rintro F B geo ⟨M,model,finite,no⟩
  exact ⟨M,model,finite,M.finiteBase_fiveSmallImage_thin finite no⟩

/-- Only four outputs remain, and the exceptional nonopposite parameters
must have dimension greater than five in every four-output presentation. -/
@[expose] def finiteBaseFourSmallImageRemaining : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
  withEpsilon K n (fun F B ↦ (10≤n ∧ 8≤effective F ∧ coeffHeight F<B^(19/25:ℝ) ∧
    ¬(determinantSection (geometric F) 1 ∨ withNormal F 3 (fun f _ ↦ 5≤f)) ∧
    geomNormal F 4 4 (fun M ↦ M.base.Finite ∧ ¬M.genericallyFinite)) ∧
    ¬geomNormal F 4 4 (fun M ↦ M.base.Finite ∧ M.hasBinarySquareOutputs) ∧
    ¬geomNormal F 4 4 (fun M ↦ M.base.Finite ∧ M.thinThreeEndpoints))

include ground in
theorem quaternaryFinite_iff_fourSmallImageRemaining : Claim.finiteFourNormalBase ↔ finiteBaseFourSmallImageRemaining := by
  rw [quaternaryFinite_iff_smallImageOutsideQuadratic good budget difference gauss base ι orth fourier small ground ternary seven cut]
  constructor
  · intro paid K _ _ n
    apply (paid K n).monoFamily
    rintro F B geo ⟨⟨ambient,eff,ht,det,M,model,finite,sm⟩,no,_⟩
    exact ⟨⟨ambient,eff,ht,det,4,M,model,le_rfl,by decide,finite,sm⟩,no⟩
  intro rem K _ _ n
  have five := finiteBaseFiveSmallImage_projective good budget difference gauss base ι orth fourier small ternary seven cut K n
  have thin := finiteBaseThinEndpoints_projective good budget difference gauss base ι orth fourier cut seven small ternary
    K 4 n le_rfl (by decide)
  apply ((five.union thin).union (rem K n)).monoFamily
  rintro F B geo ⟨⟨ambient,eff,ht,det,f,M,model,lo,hi,finite,sm⟩,no⟩
  rcases (show f=4 ∨ f=5 by omega) with rfl|rfl
  · by_cases counted : geomNormal F 4 4 (fun M ↦ M.base.Finite ∧ M.thinThreeEndpoints)
    · exact Or.inl (Or.inr counted)
    exact Or.inr ⟨⟨ambient,eff,ht,det,M,model,finite,sm⟩,no,counted⟩
  exact Or.inl (Or.inl ⟨M,model,finite,sm⟩)

end
end DimensionGrowth
