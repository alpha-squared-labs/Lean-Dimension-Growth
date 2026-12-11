/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityScalarFramePolynomialCoordinates
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityFreeParameterCoordinateRing

/-! The actual reduced closure used to define the original geometric rank
is a free affine space over the reduced closure of its parameter mask. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality
set_option quotPrecheck false
variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t) (h l : Vec k n) (pair : Bool)
local notation "Ω" => Alg k
local notation "origSet" => E.originalScalarDomain h pair
local notation "baseSet" => E.scalarZeroSection ⁻¹' (origSet)
local notation "reduceBase" => Ideal.Quotient.mk (vanishingIdeal Ω (baseSet))
local notation "paramHom" => (MvPolynomial.map (σ := Fin f) (reduceBase)).comp E.scalarFramePolynomialEquiv.toRingHom

/-- The kernel of the actual polynomial-coordinate map is the vanishing
ideal on the original domain, including the closed dormant scalar. -/
theorem originalScalarCoordinateKernel :
    RingHom.ker (paramHom) = vanishingIdeal Ω (origSet) := by
  ext P
  change MvPolynomial.map (reduceBase) (E.scalarFramePolynomialEquiv P) = 0 ↔ _
  rw [freePolynomial_zero_iff]
  have mem (a : Vec Ω f) (z : Vec Ω (t+2)) :
      E.scalarLift a z ∈ (origSet) ↔ z ∈ (baseSet) :=
    (E.scalarLift_domain h (0 : Vec k n) pair a z).trans (E.scalarLift_domain h 0 pair 0 z).symm
  constructor
  · intro H x hx
    let y := E.scalarFrameEquiv.symm x
    let a : Vec Ω f := front y
    let z : Vec Ω (t+2) := back y
    have eq : E.scalarLift a z = x := (E.scalarFrameEquiv_append a z).symm.trans
      ((congrArg E.scalarFrameEquiv (show Fin.append a z = y from Fin.append_castAdd_natAdd)).trans (E.scalarFrameEquiv.apply_symm_apply x))
    exact eq ▸ (E.scalarFramePolynomial_eval P a z).symm.trans (H z ((mem a z).mp (eq.symm ▸ hx)) a)
  · intro H z hz a
    exact (E.scalarFramePolynomial_eval P a z).trans (H _ ((mem a z).mpr hz))

/-- The coordinate ring in the geometric-rank definition agrees with the
free polynomial ring over the coordinate ring of the actual base support. -/
def originalScalarCoordinateRing :
    fourierComponentRing (origSet) ≃+* Poly (fourierComponentRing (baseSet)) f :=
  (Ideal.quotEquivOfEq (E.originalScalarCoordinateKernel h pair).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := (paramHom)) ((MvPolynomial.map_surjective (reduceBase)
      Ideal.Quotient.mk_surjective).comp E.scalarFramePolynomialEquiv.surjective))

theorem originalScalarCoordinateRing_mk (P : Poly Ω (2+n)) :
    E.originalScalarCoordinateRing h pair (Ideal.Quotient.mk (vanishingIdeal Ω (origSet)) P) =
      MvPolynomial.map (reduceBase) (E.scalarFramePolynomialEquiv P) := by
  change RingHom.quotientKerEquivOfSurjective (f := (paramHom))
    ((MvPolynomial.map_surjective (reduceBase) Ideal.Quotient.mk_surjective).comp E.scalarFramePolynomialEquiv.surjective)
    ((Ideal.quotEquivOfEq (E.originalScalarCoordinateKernel h pair).symm)
      (Ideal.Quotient.mk (vanishingIdeal Ω (origSet)) P)) = _
  rw [Ideal.quotEquivOfEq_mk,RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

/-- The equation of the original coefficient goes to the entire linear
free-variable phase under the same ring isomorphism. -/
theorem originalScalarCoordinateRing_phase :
    E.originalScalarCoordinateRing h pair
      (Ideal.Quotient.mk (vanishingIdeal Ω (origSet)) (geometric (E.originalScalarPolynomial h l))) =
      MvPolynomial.map (reduceBase) (E.freeVariablePolynomial h l) := by
  rw [E.originalScalarCoordinateRing_mk,E.scalarFramePolynomial_phase]

end DimensionGrowth.Endpoint
