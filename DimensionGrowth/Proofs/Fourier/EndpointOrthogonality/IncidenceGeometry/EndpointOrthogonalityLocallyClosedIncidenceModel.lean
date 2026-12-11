/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityIncidenceLocalization
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointScalarRankBound

/-! Locally closed models of the scalar section that preserve the reduced incidence. -/
@[expose] public noncomputable section
namespace DimensionGrowth
open EndpointOrthogonality EllipticArtinSchreier

def Endpoint.HasLocallyClosedIncidenceModel {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t)
    (h l : Vec k n) (pair : Bool) (b : ℕ) : Prop :=
  ∃ (S : Set (Vec (Alg k) n)) (stable : ∀ (σ : Alg k ≃ₐ[k] Alg k) x, extendVec σ.toRingHom x ∈ S ↔ x ∈ S)
    (period : ∀ w ∈ endpointGaloisHull E, ∀ x, x+w ∈ S ↔ x ∈ S),
    let T := E.withPeriodicMask S stable period
    complexity S b ∧ LocallyClosedMask (T.scalarZeroSection ⁻¹' T.originalScalarDomain h pair) ∧
    (T.reduced h l pair).domain 0 = (E.reduced h l pair).domain 0

theorem Endpoint.incidenceModel_of_locallyClosedSection {k : Type} [Field k] {n f t b : ℕ} (E : Endpoint k n f t)
    (h l : Vec k n) (pair : Bool) (size : complexity E.openSet b)
    (loc : LocallyClosedMask (E.scalarZeroSection ⁻¹' E.originalScalarDomain h pair)) :
    E.HasLocallyClosedIncidenceModel h l pair b := by
  let T := E.withPeriodicMask E.openSet E.descent (endpointGaloisHull_mask E)
  refine ⟨E.openSet,E.descent,endpointGaloisHull_mask E,size,loc,?_⟩
  exact (T.displacedIncidence_self h l pair).symm.trans (E.displacedIncidence_self h l pair)

end DimensionGrowth
