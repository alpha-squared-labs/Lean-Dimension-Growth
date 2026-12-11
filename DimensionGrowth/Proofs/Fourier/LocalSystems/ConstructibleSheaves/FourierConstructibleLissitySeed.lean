/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleSignedLissityWitness

/-! Record lissity witnessed by the relative signed tower of the original
constructible fibre in the same realization used for its geometric ranks. -/
@[expose] public noncomputable section
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (seed : EtaleData) (ι : Coeff →+* ℂ)

def withConstructibleSignedLissity : EtaleData :=
  { seed with lisse := fun A ψ i U ↦ ConstructibleSignedCompactLissity ι ψ A i U ∨ seed.lisse A ψ i U }

local notation "realize" x:arg => (EtaleData.withGeometricRanks (EtaleData.withBettiGraphRanks x ι) ι)

theorem constructibleSignedLissity_rank {k : Type} [Field k] [Fintype k] {p n : ℕ} (A : Phase k p n)
    (ψ : AddChar k ℂ) (z : Vec (Alg k) p) (i : ℕ) :
    (realize (withConstructibleSignedLissity seed ι)).rank A ψ z i = (realize seed).rank A ψ z i := rfl

theorem constructibleSignedLissity_trace :
    Claim.traceAndWeights (realize (withConstructibleSignedLissity seed ι)) ↔ Claim.traceAndWeights (realize seed) := by
  simp only [Claim.traceAndWeights,constructibleSignedLissity_rank]
  rfl

end DimensionGrowth.Fourier
