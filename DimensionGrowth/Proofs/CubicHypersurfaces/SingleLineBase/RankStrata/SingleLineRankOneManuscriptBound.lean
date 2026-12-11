/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneGeometricRows
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityManuscriptOrthogonality

/-! The mixed rank-one quadric branch of `Claim.singleLineSurfaceImage` uses only original Zariski
opens in `Claim.nonsplitOrthogonality`. -/
public noncomputable section
namespace DimensionGrowth.SingleLineRankOneQuadric
open EllipticArtinSchreier

theorem sharpOfOpenOrthogonality (good : Claim.goodReduction) (H : EtaleData)
    (bound : EndpointOrthogonality.OpenEndpointOrthogonality H) (fourier : Claim.fourierSupport H)
    (fibre : GeometricFibreRanks H) :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      sharp K n (fun F _ ↦ singularCodim F 3 ∧ presentation (geometric F)) := by
  refine sharpOfOriginalRows good (originalRows_of_openGeometricEndpoint ?_)
  intro a
  obtain ⟨r,m,mp,estimate⟩ := EndpointOrthogonality.eightPairedEstimate_of_open bound a
  obtain ⟨C,d,p,pos,rows⟩ := geometricNonoppositeRows_of_pairEstimate H fourier fibre a m mp
  refine ⟨C,d,max p r,pos,?_⟩
  intro k _ _ high E outputs mask size _ closed ψ nt
  exact rows k ((le_max_left ..).trans_lt high) E outputs mask size ψ nt
    (estimate k ((le_max_right ..).trans_lt high) E size closed ψ nt)

theorem sharpOfManuscriptOrthogonality (good : Claim.goodReduction) (base : EtaleData) (ι : Coeff →+* ℂ)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι))
    (betti : Claim.uniformBetti (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      sharp K n (fun F _ ↦ singularCodim F 3 ∧ presentation (geometric F)) :=
  sharpOfOpenOrthogonality good _ (EndpointOrthogonality.manuscriptNonsplitOrthogonality base ι curves trace betti)
    fourier (geometricRanks_fibre base ι)

end DimensionGrowth.SingleLineRankOneQuadric
