/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointConjugateFreePlanes
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointSmallBase

/-! Ground-field marked data at a good prime for the count for a geometric singular plane. The
second geometric singular plane can be individually rational at this prime. -/
public noncomputable section
open Module
namespace DimensionGrowth.SixPolarBinaryModel

/-- Every original coordinate passes through the same surjection. The two
ground subspaces mark the intersection and the span of the geometric planes. -/
@[expose] def residuePlanePair {k : Type} [Field k] {n : ℕ} (F : Poly k n) : Prop :=
  ∃ (Q : Vec k n →ₗ[k] Vec k 10) (E : Endpoint k 10 6 4) (indep : LinearIndependent (Alg k) E.H),
    Function.Surjective Q ∧ F=linearPullback Q E.F ∧ (endpointNormalForms E indep).genericallyFinite ∧
      ∃ (V : Submodule (Alg k) (Vec (Alg k) 10)) (I J : Submodule k (Vec k 10)),
        (V : Set _)⊆singularCone (geometric E.F) ∧ baseSpace I=geometricEndpointFreePlane E⊓V ∧
        baseSpace J=geometricEndpointFreePlane E⊔V ∧ finrank k I=5 ∧ finrank k J=7

end DimensionGrowth.SixPolarBinaryModel
