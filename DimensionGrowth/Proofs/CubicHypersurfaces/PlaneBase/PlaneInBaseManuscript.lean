/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseTwoPrimeBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseOriginalNonopposite
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseNonzeroCentreRows

/-! The count with a plane in the base at the original projective height. The single transform
uses `Claim.nonsplitOrthogonality` on the Hessian open. The two parts of the nonopposite sum use
`Claim.cubicRatio` and the top-degree twist estimate on the same residue grid. -/
public noncomputable section
namespace DimensionGrowth

theorem planeInBase_of_manuscriptInputs (base : EtaleData) (ι : EllipticArtinSchreier.Coeff →+* ℂ)
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι))
    (betti : Claim.uniformBetti (base.withGeometricRanks ι)) (top : Claim.topDegreeTwists)
    (ratio : Claim.cubicRatio (base.withGeometricRanks ι))
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (good : Claim.goodReduction) (gauss : Claim.quadraticAndScalarSums)
    (budget : Claim.displacementBudget) (small : Claim.basesThroughFive) : Claim.planeInBase := by
  apply planeInBase_of_rankEightPrimeBox good small
  apply planeBase_rankEightPrimeBox_of_nonoppositeRows (planeBase_originalSingle base ι orth) gauss budget.2
  intro n fit
  obtain ⟨p,b,A,_,rows⟩ := planeBase_originalNonoppositeRows_of_ratio ratio trace betti
    (planeBase_nonzeroCentreRows top) n
  refine ⟨p,b,max 1 A,planeBase_originalNonoppositeTable n,le_max_left ..,
    planeBase_originalNonoppositeThird fit,?_⟩
  intro k _ _ G char geo cod shape ψ nt
  obtain ⟨S,geom,cover⟩ := rows k char G geo cod shape ψ nt
  refine ⟨S,geom,?_⟩
  intro z
  obtain ⟨a,ha,hit,bound⟩ := cover z
  exact ⟨a,ha,hit,bound.trans (mul_le_mul_of_nonneg_right (le_max_right ..)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩

end DimensionGrowth
