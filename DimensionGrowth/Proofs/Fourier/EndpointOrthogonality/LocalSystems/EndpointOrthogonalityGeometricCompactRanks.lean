/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.GeometricPolynomialCompactModule
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointReducedPhaseBounds
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointScalarRankBound
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointScalarRankBound

/-! The free-space integration comparison of `Claim.nonsplitOrthogonality` on two specified compact
modules on the original geometric masks. Both coefficient towers use the
same fixed character of the ground field, also for nonsplit frames. -/

@[expose] public noncomputable section
open CategoryTheory MvPolynomial Module
namespace DimensionGrowth
open EllipticArtinSchreier
namespace Endpoint
variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t) (h l : Vec k n) (pair : Bool)

variable [Fintype k] (mask : ∃ b, complexity E.openSet b)

include mask in
omit [Fintype k] in
theorem scalarDomain_constructible : ∃ c, complexity (E.originalScalarDomain h pair) c := by
  obtain ⟨b,hb⟩ := mask
  obtain ⟨B,size⟩ := originalScalarPhase_bounded n b
  exact Phase.nullaryDomain_constructible (size k f t E h 0 pair hb)

include mask in
omit [Fintype k] in
theorem reducedDomain_constructible : ∃ c, complexity ((E.reduced h l pair).domain 0) c := by
  obtain ⟨b,hb⟩ := mask
  obtain ⟨B,size⟩ := reduced_bounded n f t b
  exact Phase.nullaryDomain_constructible (size k E h l pair hb)

def originalScalarCompactModule (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :=
  geometricPolynomialCompactModule (E.originalScalarDomain h pair) (geometric (E.originalScalarPolynomial h l))
    (E.scalarDomain_constructible h pair mask) odd ι ψ i

def reducedScalarCompactModule (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :=
  geometricPolynomialCompactModule ((E.reduced h l pair).domain 0) (E.scalarSlicePolynomial h l 0)
    (E.reducedDomain_constructible h l pair mask) odd ι ψ i

theorem geometricRanks_originalScalar (base : EtaleData) (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ)
    (ψ : AddChar k ℂ) (i : ℕ) :
    (base.withGeometricRanks ι).rank (E.originalScalarPhase h l pair) ψ 0 i =
      finrank Coeff (E.originalScalarCompactModule h l pair mask odd ι ψ i) :=
  geometricRanks_polynomial _ _ _ base odd ι ψ i

theorem geometricRanks_reducedScalar (base : EtaleData) (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ)
    (ψ : AddChar k ℂ) (i : ℕ) :
    (base.withGeometricRanks ι).rank (E.reduced h l pair) ψ 0 i =
      finrank Coeff (E.reducedScalarCompactModule h l pair mask odd ι ψ i) :=
  (congrArg (fun A : Phase k 0 (t+2) ↦ (base.withGeometricRanks ι).rank A ψ 0 i)
    (E.reduced_eq_scalarPolynomial h l pair)).trans (geometricRanks_polynomial _ _ _ base odd ι ψ i)

end Endpoint

/-- Geometric compact integration suffices before making any Frobenius or
Tate identification on the geometric coefficient modules. -/
def EndpointCompactModuleShift (ι : Coeff →+* ℂ) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (n f t : ℕ) (E : Endpoint k n f t) (h l : Vec k n)
    (pair : Bool) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2), ψ ≠ 1 →
      ∀ (mask : ∃ b, complexity E.openSet b) (i : ℕ), Nonempty
        (E.originalScalarCompactModule h l pair mask odd ι ψ (2*f+i) ≅ E.reducedScalarCompactModule h l pair mask odd ι ψ i)

theorem geometricRanks_freeRankShift (base : EtaleData) (ι : Coeff →+* ℂ) (shift : EndpointCompactModuleShift ι) :
    EndpointFreeRankShift (base.withGeometricRanks ι) := by
  intro k _ _ n f t E h l pair ψ odd nt mask i
  exact (E.geometricRanks_originalScalar h l pair mask base odd ι ψ (2*f+i)).trans
    ((shift k n f t E h l pair ψ odd nt mask i).some.toLinearEquiv.finrank_eq.trans
      (E.geometricRanks_reducedScalar h l pair mask base odd ι ψ i).symm)

end DimensionGrowth
