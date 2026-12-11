/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.SkewResidualOppositeRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.SkewResidualSegreRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelSinglePairTheorem

/-! The original two-prime integral box for the four-output skew-line
family of `Claim.skewLinesOrConic`, with the singular vertex unrestricted. -/

public noncomputable section
open NumberField
namespace DimensionGrowth
open EllipticArtinSchreier

/-- At the small prime the cubic only needs to stay nonzero. At the
large prime both skew lines may be defined over an extension. -/
theorem twoSkew_primeBox (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : EndpointOrthogonality.OpenEndpointOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι))
    (budget : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    EightVariableFamilyPrimeBox (fun _ _ _ F ↦ geomNormal F 4 4 (fun M ↦ twoSkew M.base)) K n := by
  obtain ⟨p,b,C,pos,data⟩ := twoSkew_jointOpenRows base ι orth fourier
  obtain ⟨d,opposite⟩ := twoSkew_originalOppositeRows n
  exact eightVariable_box_of_jointOpenEndpoints _ (fun _ _ _ _ _ ↦ twoSkew_residueQuotient)
    _ segreNonopposite_quarter p b C pos data budget difference K n d opposite

end DimensionGrowth
