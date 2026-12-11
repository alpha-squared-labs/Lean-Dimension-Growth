/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFivePrimeBox
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ConicBaseGoodReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixProjective

/-! The sharp five-output estimate of `Claim.skewLinesOrConic` in the original relative height. -/
public noncomputable section
open MvPolynomial NumberField Module
namespace DimensionGrowth.PlaneConicFive
open EllipticArtinSchreier

/-- The count for both positive-rank plane conics. The double-line branch assumes singular
codimension three. Both prime windows use the original equation. -/
private theorem markedSharp (endpoint : Claim.endpointInjection) (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι))
    (budget : Claim.arithmeticDisplacementBudget) (good : Claim.goodReduction)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (s : PlaneConicFiveRankCase) :
    sharp K n (fun F _ ↦ s.marked F) := by
  by_cases fit : 9≤n
  swap
  · refine ⟨1,one_pos,?_⟩
    intro F _ _ _ marked
    obtain ⟨_,⟨L,onto,_⟩,_⟩ := (s.data marked).1
    exact (fit (by simpa [finrank_prod] using LinearMap.finrank_le_finrank_of_surjective onto)).elim
  apply sharp_of_scaledIntegralBoxes K n (fun F ↦ s.marked F)
  · intro F a geo nz marked
    cases s with
    | rankAtLeastTwo => exact geomNormal_cubic_scale geo.1 nz marked
    | singularCodimThree =>
      obtain ⟨⟨d,dim,total⟩,shape⟩ := marked
      have same : singularCone (geometric (a • F))=singularCone (geometric F) := by
        ext x
        simp [singularCone,geometric,smul_eq_C_mul,nz]
      exact ⟨⟨d,same ▸ dim,total⟩,geomNormal_cubic_scale geo.1 nz shape⟩
  obtain ⟨c,cp,p,T,box⟩ := primeBox endpoint base ι orth fourier budget K n fit s
  exact cubicIntegralBox_of_residueEstimate good K n p (fun _ _ F ↦ s.marked F) (3/4) (5/4)
    (by norm_num) (by norm_num) (planeConicFive_reductionCertificate K n s) ⟨c,cp,T,box⟩

/-- The complete five-output clause of `Claim.skewLinesOrConic`. The uniform constant is chosen
before the cubic, conic, vertex and original projective height. -/
theorem fiveOutputSharp (endpoint : Claim.endpointInjection) (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι))
    (budget : Claim.arithmeticDisplacementBudget) (good : Claim.goodReduction)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ geomNormal F 4 5 (fun M ↦ M.vanishesOnPlaneConic 2 ∨
      (singularCodim F 3 ∧ M.vanishesOnPlaneConic 1))) := by
  obtain ⟨A,pos,rankTwo⟩ := markedSharp endpoint base ι orth fourier budget good K n .rankAtLeastTwo
  obtain ⟨D,_,doubleLine⟩ := markedSharp endpoint base ι orth fourier budget good K n .singularCodimThree
  refine ⟨max A D,pos.trans_le (le_max_left ..),?_⟩
  rintro F geo B big ⟨M,pres,conic | ⟨cod,conic⟩⟩
  · exact (rankTwo F geo B big ⟨M,pres,conic⟩).weaken
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · exact (doubleLine F geo B big ⟨cod,M,pres,conic⟩).weaken
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

end DimensionGrowth.PlaneConicFive
