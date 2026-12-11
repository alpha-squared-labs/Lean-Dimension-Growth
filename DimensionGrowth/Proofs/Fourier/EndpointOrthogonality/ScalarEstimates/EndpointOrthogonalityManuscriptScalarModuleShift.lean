/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityDisplacedScalarMasks
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointOpenCompactModules

/-! Free-coordinate integration for the geometric rank modules of the open endpoint and its
residual incidence, including empty domains and nonaffine opens. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t) (h l : Vec k n) (pair : Bool)
    (size : ∃ b, complexity E.openSet b) (mask : algebraicSet E.openSetᶜ)
    (loc : LocallyClosedMask E.openSet)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
local notation "orig" d:arg => E.originalScalarCompactModule h l pair size odd ι ψ d
local notation "res" d:arg => E.reducedScalarCompactModule h l pair size odd ι ψ d
include curves nt in
/-- Local closedness of the scalar zero-section domain at this one displacement
already identifies the compact modules in every degree. -/
theorem scalarCompactShift_of_locallyClosedSection
    (sectionMask : LocallyClosedMask (E.scalarZeroSection ⁻¹' E.originalScalarDomain h pair)) :
    (∀ d < 2*f, IsZero (orig d)) ∧ ∀ q, Nonempty (orig (2*f+q) ≅ res q) := by
  have shifted := E.displacedScalarCompactShift h h l pair size curves odd ι ψ nt sectionMask
  simpa only [displacedOriginalCompactModule,originalScalarCompactModule,
    displacedReducedCompactModule,displacedIncidence_self,reducedScalarCompactModule] using shifted

include loc curves nt in
/-- Free-coordinate shift for every locally closed endpoint mask. -/
theorem locallyClosedScalarCompactShift :
    (∀ d < 2*f, IsZero (orig d)) ∧ ∀ q, Nonempty (orig (2*f+q) ≅ res q) :=
  E.scalarCompactShift_of_locallyClosedSection h l pair size curves odd ι ψ nt
    (E.scalarSection_locallyClosed h pair loc)

include mask curves nt in
theorem manuscriptScalarCompactShift :
    (∀ d < 2*f, IsZero (orig d)) ∧ ∀ q, Nonempty (orig (2*f+q) ≅ res q) :=
  E.locallyClosedScalarCompactShift h l pair size (locallyClosedMask_of_open mask) curves odd ι ψ nt

include size curves odd nt in
theorem geometricRankShift_of_locallyClosedSection
    (sectionMask : LocallyClosedMask (E.scalarZeroSection ⁻¹' E.originalScalarDomain h pair))
    (base : EtaleData) (q : ℕ) :
    (base.withGeometricRanks ι).rank (E.originalScalarPhase h l pair) ψ 0 (2*f+q) =
      (base.withGeometricRanks ι).rank (E.reduced h l pair) ψ 0 q := by
  let e := ((E.scalarCompactShift_of_locallyClosedSection h l pair size curves odd ι ψ nt sectionMask).2 q).some
  exact (E.geometricRanks_originalScalar h l pair size base odd ι ψ _).trans
    (e.toLinearEquiv.finrank_eq.trans (E.geometricRanks_reducedScalar h l pair size base odd ι ψ q).symm)

include size loc curves odd nt in
/-- The shifted equality in the rank interface used by the endpoint
proof, with a locally closed mask and a fixed coefficient embedding. -/
theorem locallyClosedGeometricRankShift (base : EtaleData) (q : ℕ) :
    (base.withGeometricRanks ι).rank (E.originalScalarPhase h l pair) ψ 0 (2*f+q) =
      (base.withGeometricRanks ι).rank (E.reduced h l pair) ψ 0 q :=
  E.geometricRankShift_of_locallyClosedSection h l pair size curves odd ι ψ nt
    (E.scalarSection_locallyClosed h pair loc) base q

include size mask curves odd nt in
theorem manuscriptGeometricRankShift (base : EtaleData) (q : ℕ) :
    (base.withGeometricRanks ι).rank (E.originalScalarPhase h l pair) ψ 0 (2*f+q) =
      (base.withGeometricRanks ι).rank (E.reduced h l pair) ψ 0 q :=
  E.locallyClosedGeometricRankShift h l pair size (locallyClosedMask_of_open mask) curves odd ι ψ nt base q

end DimensionGrowth.Endpoint
