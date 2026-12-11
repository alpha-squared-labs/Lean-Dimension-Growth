/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityConstructibleDenseInterior
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityLocallyClosedIncidenceModel

/-! Transfer of the highest free-coordinate shift through equality of the
two affine closures. The replacement is allowed to depend on the frequency. -/

public noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EndpointOrthogonality EllipticArtinSchreier
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ}

/-- At the last cutoff below twice the incidence dimension, a locally
closed scalar section can represent both closures even if it changes their
point sets. Only existence of a finite complexity for the replacement is
needed for this comparison of geometric modules. -/
def Endpoint.HasTopClosureModel (E : Endpoint k n f t) (h l : Vec k n) (pair : Bool) (u : ℕ) : Prop :=
  ∃ (e : ℕ) (S : Set (Vec (Alg k) n))
    (stable : ∀ (σ : Alg k ≃ₐ[k] Alg k) x, extendVec σ.toRingHom x ∈ S ↔ x ∈ S)
    (period : ∀ w ∈ endpointGaloisHull E, ∀ x, x+w ∈ S ↔ x ∈ S),
    let T := E.withPeriodicMask S stable period
    u+1 = 2*(e+1) ∧ (∃ b, complexity S b) ∧
    LocallyClosedMask (T.scalarZeroSection ⁻¹' T.originalScalarDomain h pair) ∧
    dimAtMost (E.originalScalarDomain h pair) (↑(f+(e+1) : ℕ)) ∧
    dimAtMost ((E.reduced h l pair).domain 0) (↑(e+1 : ℕ)) ∧
    vanishingIdeal (Alg k) (E.originalScalarDomain h pair) = vanishingIdeal (Alg k) (T.originalScalarDomain h pair) ∧
    vanishingIdeal (Alg k) ((E.reduced h l pair).domain 0) = vanishingIdeal (Alg k) ((T.reduced h l pair).domain 0)

/-- The high-degree implication needed by `Claim.nonsplitOrthogonality` holds at every such cutoff. -/
theorem Endpoint.compactVanishing_of_topClosureModel (E : Endpoint k n f t) (h l : Vec k n) (pair : Bool)
    (size : ∃ b, complexity E.openSet b) (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (u : ℕ) (model : E.HasTopClosureModel h l pair u)
    (cutoff : ∀ i > u, Module.finrank Coeff (E.reducedScalarCompactModule h l pair size odd ι ψ i) = 0) :
    ∀ i > 2*f+u, Module.finrank Coeff (E.originalScalarCompactModule h l pair size odd ι ψ i) = 0 := by
  obtain ⟨e,S,stable,period,degree,cx,loc,dimO,dimR,sameO,sameR⟩ := model
  let T := E.withPeriodicMask S stable period
  intro i high
  by_cases beyond : 2*(f+(e+1)) < i
  · have zero := geometricPolynomialCompactModule_above_dimension _ (geometric (E.originalScalarPolynomial h l))
      (E.scalarDomain_constructible h pair size) odd ι ψ dimO beyond
    have : Subsingleton (E.originalScalarCompactModule h l pair size odd ι ψ i) := ModuleCat.isZero_iff_subsingleton.mp zero
    exact Module.finrank_zero_of_subsingleton
  · have top : i = 2*(f+e+1) := by omega
    have dim' : affineDim (E.originalScalarDomain h pair) ≤ (f+e+1 : ℕ) := by
      simpa only [Nat.add_assoc] using affineDim_le_of_dimAtMost dimO
    let a := (geometricPolynomialCompactModule_top_of_sameClosure _ _ (geometric (E.originalScalarPolynomial h l))
      (E.scalarDomain_constructible h pair size) (T.scalarDomain_constructible h pair cx) sameO odd ι ψ (f+e) dim').some
    let b := (geometricPolynomialCompactModule_top_of_sameClosure _ _ (E.scalarSlicePolynomial h l 0)
      (E.reducedDomain_constructible h l pair size) (T.reducedDomain_constructible h l pair cx) sameR odd ι ψ e
      (affineDim_le_of_dimAtMost dimR)).some
    let shift := ((T.scalarCompactShift_of_locallyClosedSection h l pair cx properCurveBaseChange odd ι ψ nt loc).2
      (2*(e+1))).some
    rw [top]
    calc
      _ = Module.finrank Coeff (T.originalScalarCompactModule h l pair cx odd ι ψ (2*(f+e+1))) := a.toLinearEquiv.finrank_eq
      _ = Module.finrank Coeff (T.reducedScalarCompactModule h l pair cx odd ι ψ (2*(e+1))) := by
        rw [show 2*(f+e+1) = 2*f+2*(e+1) by omega]
        exact shift.toLinearEquiv.finrank_eq
      _ = _ := b.toLinearEquiv.finrank_eq.symm.trans (cutoff _ (by omega))

end DimensionGrowth
