/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierRealization
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierOrdinarySupport

/-! Assemble FOURIER with the unconditional ordinary rank-support
estimate on the same realization as the other three clauses. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier
universe v u
attribute [local instance] NormalizedHeartComparison.category NormalizedHeartComparison.preadditive
  NormalizedHeartComparison.zero NormalizedHeartComparison.shift NormalizedHeartComparison.additiveShift
  NormalizedHeartComparison.triangulated NormalizedHeartComparison.commShift
  NormalizedHeartComparison.triangulatedFunctor NormalizedHeartComparison.exactFunctor

/-- The remaining inputs for the shared realization are the bounded
lisse stratification, the normalized equivalence on its perverse heart,
and the curve conductor comparison. -/
theorem perverseFourierInput_of_ordinarySupport (base : EtaleData) (ι : Coeff →+* ℂ)
    (dense : GenericLisseModels (base.withGeometricRanks ι))
    (heart : ∀ (k : Type) [Field k] [Fintype k] (m : ℕ) (ψ : AddChar k ℂ),
      ringChar k ≠ 2 → ψ ≠ 1 → Nonempty (NormalizedHeartComparison.{v,u} (base.withGeometricRanks ι) k m ψ))
    (curves : IntegralCurveDescentModels (base.withGeometricRanks ι)) :
    Claim.perverseFourierInput (base.withGeometricRanks ι) := by
  let E := base.withGeometricRanks ι
  refine ⟨uniformStrata_of_generic E (genericLissePieces_of_models E dense),?_,?_,
    fun _ _ _ _ L odd ↦ curveFormula_of_monodromyModels (monodromyModels_of_descentModels curves) L odd⟩
  · intro k _ _ p n m T ψ odd ⟨b,size⟩ fib nt z e d dim
    exact T.weightedDomain_rankCodimension size z base ι ψ odd nt fib e d dim
  · intro k _ _ m ψ L odd nt
    obtain ⟨N⟩ := heart k m ψ odd nt
    exact preservesPerverse E ψ N.t N.transform N.realize N.heart N.simple N.comparison L

end DimensionGrowth.Fourier
