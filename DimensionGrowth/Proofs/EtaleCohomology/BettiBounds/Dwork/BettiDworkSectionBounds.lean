/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkTorusDegree

/-! The original geometric BETTI ranks follow from the flag construction
using the proved arithmetic degree bound for all pure toric phases. -/
@[expose] public noncomputable section
namespace DimensionGrowth
open BettiPhaseGraph EllipticArtinSchreier

theorem uniformBetti_of_dworkSectionFlags (seed : EtaleData) (ι : Coeff →+* ℂ)
    (input : (∀ d, 2 ≤ d → NonseparatedToricFredholm d) ∧ AmbientSectionFlagInput ι) :
    Claim.uniformBetti ((seed.withBettiGraphRanks ι).withGeometricRanks ι) :=
  uniformBetti_of_pureToricSectionFlags seed ι
    ⟨fun d hd ↦ pureToricDegrees_of_fredholm hd (input.1 d hd),input.2⟩

theorem uniformBetti_of_dworkOperatorSpectrum (seed : EtaleData) (ι : Coeff →+* ℂ)
    (input : (∀ d, 2 ≤ d → NonseparatedDworkSpectrum d) ∧ AmbientSectionFlagInput ι) :
    Claim.uniformBetti ((seed.withBettiGraphRanks ι).withGeometricRanks ι) :=
  uniformBetti_of_dworkSectionFlags seed ι
    ⟨fun d hd ↦ nonseparatedFredholm_of_dworkSpectrum d (input.1 d hd),input.2⟩

/-- On the geometric rank realization the arithmetic bound is unconditional.
Only the restriction and Frobenius data for the actual section flags enter. -/
theorem uniformBetti_of_geometricSectionFlags (seed : EtaleData) (ι : Coeff →+* ℂ)
    (flags : AmbientSectionFlagInput ι) :
    Claim.uniformBetti ((seed.withBettiGraphRanks ι).withGeometricRanks ι) :=
  uniformBetti_of_pureToricSectionFlags seed ι ⟨dworkNonseparatedPureTorusDegrees,flags⟩

end DimensionGrowth
