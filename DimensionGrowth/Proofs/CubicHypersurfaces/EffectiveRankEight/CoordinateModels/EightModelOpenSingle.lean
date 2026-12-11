/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOpenOrthogonality
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometricAmplitude
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSingleIncidence
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryEndpoints

/-! The two single transforms in eight effective variables over the original finite field, using
`Claim.nonsplitOrthogonality` on Zariski-open endpoint domains. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth
open EllipticArtinSchreier

/-- A single common constant bounds both eight-variable models. The
free coordinates and the quadrics may be given over the algebraic
closure. The bound uses the actual reduced phase at every frequency. -/
theorem eightModel_singleTransforms_of_open (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : EndpointOrthogonality.OpenEndpointOrthogonality (base.withGeometricRanks ι)) (b : ℕ) :
    ∃ (p : ℕ) (C : ℝ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p<ringChar k →
      (∀ (E : Endpoint k 8 4 4), complexity E.openSet b → algebraicSet E.openSetᶜ →
        (∀ x, (fun i ↦ eval x (E.H i))=segreFourValues x) →
        (∀ x∈E.normalOpen, segreFourValues x≠0) →
        ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ l, ‖E.original ψ 0 l false‖≤C*residueSize k^5) ∧
      (∀ (E : Endpoint k 8 5 3) (ind : LinearIndependent (Alg k) E.H),
        complexity E.openSet b → algebraicSet E.openSetᶜ →
        (∀ x∈E.normalOpen, (endpointNormalForms E ind).mapValue x≠0) →
        ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ l, ‖E.original ψ 0 l false‖≤C*residueSize k^5) := by
  obtain ⟨p,C,pos,estimate⟩ := orth b
  refine ⟨max p 2,C,pos,?_⟩
  intro k _ _ high
  have good := (le_max_left ..).trans_lt high
  have odd : ringChar k≠2 := by omega
  constructor
  · intro E size mask tensor avoid ψ nt l
    have dim := singleEndpoint_reduced_dimension E l 2 (trilinear_singleEndpoint_dimension E tensor size avoid _)
    have bound := estimate k good 8 4 4 E size.1 size mask ψ 0 l false 4 nt
      (fun j hj ↦ E.geometricRanks_reduced_above_dimension 0 l false ⟨b,size⟩ base odd ι ψ dim hj)
    norm_num at bound
    exact bound
  · intro E ind size mask avoid ψ nt l
    have dim := singleEndpoint_reduced_dimension E l 1
      (fiveTernary_singleEndpoint_dimension E (by decide) ind size avoid _)
    have bound := estimate k good 8 5 3 E size.1 size mask ψ 0 l false 2 nt
      (fun j hj ↦ E.geometricRanks_reduced_above_dimension 0 l false ⟨b,size⟩ base odd ι ψ dim hj)
    norm_num at bound
    exact bound

end DimensionGrowth
