/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityProgressionOfMovingComponents
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFrobeniusInvariantSubvarieties
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFrobeniusInvariantSubvarieties

/-! A geometric obstruction forced by failure of arithmetic growth at
one of the remaining nonsplit constructible endpoints. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.EndpointOrthogonality
open EllipticArtinSchreier
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ}
local notation "Ω" => Alg k
local notation "Φ" => FiniteField.frobeniusAlgEquivOfAlgebraic k (Alg k)

/-- A Frobenius-invariant geometric prime, above the required grid
dimension, whose closed locus meets the original scalar mask densely. -/
def largeInvariantSubvariety (E : Endpoint k n f t) (h : Vec k n) (pair : Bool) (u : ℕ) : Prop :=
  let S := E.originalScalarDomain h pair
  ∃ J : Ideal (Poly Ω (2+n)), J.IsPrime ∧ J.comap (MvPolynomial.map (Φ).symm.toRingHom)=J ∧
    vanishingIdeal Ω (S ∩ zeroLocus Ω J)=J ∧ (↑(f+u/2 : ℕ) : WithBot ℕ∞) < ringKrullDim (Poly Ω (2+n) ⧸ J)

/-- Failure of growth for the actual polynomials would force a
positive-dimensional invariant subvariety above f+floor(u/2). -/
theorem largeInvariantSubvariety_of_noProgression (E : Endpoint k n f t) (h l : Vec k n) (pair : Bool)
    (u : ℕ) (ψ : AddChar k ℂ) (no : ¬ E.HasProgressionTraceBound ψ h l pair u) :
    largeInvariantSubvariety E h pair u := by
  classical
  by_contra none
  apply no
  apply originalProgression_of_integralGrowth
  apply polynomialProgression_of_invariantSubvarietyCutoff
  · exact fun g x ↦ (E.originalScalarPhase_definedOver h l pair g 0 x).1
  · intro J prime fixed dense
    exact le_of_not_gt (fun high ↦ none ⟨J,prime,fixed,dense,high⟩)

end DimensionGrowth.EndpointOrthogonality
