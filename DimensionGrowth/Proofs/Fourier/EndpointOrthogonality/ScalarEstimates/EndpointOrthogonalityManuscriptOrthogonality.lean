/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityManuscriptScalarModuleShift
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointScalarRankBound

/-! The normalized endpoint exponential-sum estimate for locally closed masks on the common
geometric realization of étale ranks. -/
public noncomputable section
namespace DimensionGrowth.EndpointOrthogonality
open EllipticArtinSchreier

/-- Full rank cutoff at a fixed displacement when the zero-section domain is locally closed. -/
theorem sectionNonsplitOrthogonality (base : EtaleData) (ι : Coeff →+* ℂ)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι))
    (betti : Claim.uniformBetti (base.withGeometricRanks ι)) (b : ℕ) :
    ∃ (p₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (k : Type) [Field k] [Fintype k],
      p₀ < ringChar k → ∀ (n f t : ℕ) (E : Endpoint k n f t), n ≤ b → complexity E.openSet b →
      ∀ (ψ : AddChar k ℂ) (h l : Vec k n) (pair : Bool) (u : ℕ), ψ ≠ 1 →
        LocallyClosedMask (E.scalarZeroSection ⁻¹' E.originalScalarDomain h pair) →
        (∀ i > u, (base.withGeometricRanks ι).rank (E.reduced h l pair) ψ 0 i = 0) →
        ‖E.original ψ h l pair‖ ≤ C * residueSize k ^ ((f:ℝ) - (if pair then 2 else 1) + u/2) := by
  obtain ⟨p,C,pos,bound⟩ := nonsplitOrthogonality_at_shiftedEndpoints _ trace betti b
  refine ⟨p,C,pos,?_⟩
  intro k _ _ good n f t E arity size ψ h l pair u nt mask
  exact bound k good n f t E arity size ψ h l pair u nt
    (fun odd ↦ E.geometricRankShift_of_locallyClosedSection h l pair ⟨b,size⟩ curves odd ι ψ nt mask base)

/-- The frame may be geometric. The normalized sum, both scalars and the
trace bound use the original finite field. The constant and threshold
depend on the complexity bound before any endpoint or character is chosen. -/
theorem locallyClosedNonsplitOrthogonality (base : EtaleData) (ι : Coeff →+* ℂ)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι))
    (betti : Claim.uniformBetti (base.withGeometricRanks ι)) (b : ℕ) :
    ∃ (p₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (k : Type) [Field k] [Fintype k],
      p₀ < ringChar k → ∀ (n f t : ℕ) (E : Endpoint k n f t), n ≤ b → complexity E.openSet b →
      LocallyClosedMask E.openSet → ∀ (ψ : AddChar k ℂ) (h l : Vec k n) (pair : Bool) (u : ℕ), ψ ≠ 1 →
        (∀ i > u, (base.withGeometricRanks ι).rank (E.reduced h l pair) ψ 0 i = 0) →
        ‖E.original ψ h l pair‖ ≤ C * residueSize k ^ ((f:ℝ) - (if pair then 2 else 1) + u/2) := by
  obtain ⟨p,C,pos,bound⟩ := sectionNonsplitOrthogonality base ι curves trace betti b
  refine ⟨p,C,pos,?_⟩
  intro k _ _ good n f t E arity size mask ψ h l pair u nt
  exact bound k good n f t E arity size ψ h l pair u nt (E.scalarSection_locallyClosed h pair mask)

theorem manuscriptNonsplitOrthogonality (base : EtaleData) (ι : Coeff →+* ℂ)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι))
    (betti : Claim.uniformBetti (base.withGeometricRanks ι)) (b : ℕ) :
    ∃ (p₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (k : Type) [Field k] [Fintype k],
      p₀ < ringChar k → ∀ (n f t : ℕ) (E : Endpoint k n f t), n ≤ b → complexity E.openSet b →
      algebraicSet E.openSetᶜ → ∀ (ψ : AddChar k ℂ) (h l : Vec k n) (pair : Bool) (u : ℕ), ψ ≠ 1 →
        (∀ i > u, (base.withGeometricRanks ι).rank (E.reduced h l pair) ψ 0 i = 0) →
        ‖E.original ψ h l pair‖ ≤ C * residueSize k ^ ((f:ℝ) - (if pair then 2 else 1) + u/2) := by
  obtain ⟨p,C,pos,estimate⟩ := locallyClosedNonsplitOrthogonality base ι curves trace betti b
  exact ⟨p,C,pos,fun k _ _ good n f t E arity size mask ↦
    estimate k good n f t E arity size (locallyClosedMask_of_open mask)⟩

end DimensionGrowth.EndpointOrthogonality
