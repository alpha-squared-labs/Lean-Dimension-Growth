/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricComplexSignature
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphRankModel
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricConstructibleTopSupport
public import DimensionGrowth.DependencyTypes

/-! The geometric Fourier complexes, graph ranks and local étale inferences share one realization. -/
public noncomputable section
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (seed : EtaleData) (ι : Coeff →+* ℂ)
local notation "graph" s:arg => ((EtaleData.withBettiGraphRanks s ι).withGeometricRanks ι)
local notation "G" => graph (seed.withGeometricFourier ι)
local notation "E" => graph seed

/-- The Fourier action on the same realization carrying compact graph ranks. -/
theorem geometricGraphFourier_iff (k : Type) [Field k] [Fintype k] (m : ℕ)
    (ψ : AddChar k ℂ) (L : (G).complex k m) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) :
    ((G).perverse ((G).fourier ψ L) ↔ (G).perverse L) ∧
    ((G).simplePerverse ((G).fourier ψ L) ↔ (G).simplePerverse L) :=
  withGeometricFourier_preserves k m ι seed ψ odd nt L

/-- Installing the geometric complex fields preserves every simultaneous
obligation, including the two implications with a Fourier premise. -/
theorem geometricGraphFourier_obligations (h : EtaleObligations (E)) : EtaleObligations (G) :=
  { h with
    perverseFourierInput := ⟨h.perverseFourierInput.1,h.perverseFourierInput.2.1,
      fun k _ _ m ψ L odd nt ↦
        let cmp := geometricGraphFourier_iff seed ι k m ψ L odd nt
        ⟨cmp.1.mpr,cmp.2.mpr⟩,h.perverseFourierInput.2.2.2⟩
    scalarDilation := fun betti katz _ trace ↦ h.scalarDilation betti katz h.perverseFourierInput trace
    fourierSupport := fun top _ ↦ h.fourierSupport top h.perverseFourierInput }

end DimensionGrowth.Fourier
