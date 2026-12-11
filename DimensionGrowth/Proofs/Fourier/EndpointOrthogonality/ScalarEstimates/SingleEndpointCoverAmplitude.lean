/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityConstructiblePairEstimate
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointManuscriptSupport

/-! Character-independent frequency support for the single transform on
bounded constructible masks, and the four-normal estimate in `Claim.fourNormalSingle`. -/

@[expose] public noncomputable section
namespace DimensionGrowth
open EllipticArtinSchreier

/-- Empty single incidence forces exact cancellation on any bounded
constructible mask, in every odd characteristic, without a Betti bound. -/
theorem Endpoint.singleOriginal_zero_of_empty_incidence {k : Type} [Field k] [Fintype k] {n f t : ℕ}
    (E : Endpoint k n f t) (base : EtaleData) (ι : Coeff →+* ℂ)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι)) (odd : ringChar k ≠ 2)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (l : Vec k n) (size : ∃ b, complexity E.openSet b)
    (empty : ¬ (singleEndpointIncidence E
      (normalCovector E.frame (extendVec (algebraMap k (Alg k)) l))).Nonempty) :
    E.original ψ 0 l false = 0 :=
  E.original_zero_of_empty_constructible_incidence base ι curves trace odd ψ nt 0 l false size
    (fun ⟨z,hz⟩ ↦ empty ⟨_,((singleEndpoint_reduced_mem E l z).mp hz).1⟩)

/-- For arbitrary bounded constructible masks, a single geometric support
works for all nontrivial characters. Its codimension is at least f-t, and
each frequency of incidence dimension at most d costs at most q^(f-1+d). -/
theorem singleEndpoint_constructible_frequencySupport (base : EtaleData) (ι : Coeff →+* ℂ)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι))
    (betti : Claim.uniformBetti (base.withGeometricRanks ι)) (f t b : ℕ) :
    ∃ (C : ℝ) (p₀ B : ℕ), ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (E : Endpoint k (f+t) f t), complexity E.openSet b →
      ∃ S : Set (Vec (Alg k) (f+t)), complexity S B ∧ codimAtLeast S (f-t) ∧
      ∀ (ψ : AddChar k ℂ), ψ ≠ 1 → ∀ l : Vec k (f+t),
        (¬geomGrid S l → E.original ψ 0 l false = 0) ∧
        ∀ d : ℕ, dimAtMost (singleEndpointIncidence E
          (normalCovector E.frame (extendVec (algebraMap k (Alg k)) l))) d →
          ‖E.original ψ 0 l false‖ ≤ C * residueSize k ^ ((f:ℝ)-1+d) := by
  obtain ⟨p,C,_,estimate⟩ := Endpoint.constructibleEndpoint_dimension_bound base ι curves trace betti (f+t) b
  obtain ⟨B,support⟩ := singleEndpoint_supportGeometry f t
  refine ⟨C,max p 2,B,?_⟩
  intro k _ _ large E size
  obtain ⟨S,cx,codim,frequency⟩ := support k E
  refine ⟨S,cx,codim,?_⟩
  intro ψ nt l
  constructor
  · intro outside
    exact E.singleOriginal_zero_of_empty_incidence base ι curves trace (by omega) ψ nt l ⟨b,size⟩
      (fun h ↦ outside (frequency _ h))
  · intro d dim
    exact estimate k (lt_of_le_of_lt (le_max_left ..) large) f t E size ψ nt 0 l false d
      (singleEndpoint_reduced_dimension E l d dim)

/-- The single-endpoint transform for four normal variables on every bounded constructible mask
over the original field. -/
theorem fourNormalSingle_of_locallyClosedSources (base : EtaleData) (ι : Coeff →+* ℂ)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι))
    (betti : Claim.uniformBetti (base.withGeometricRanks ι)) : Claim.fourNormalSingle := by
  intro f b
  obtain ⟨C,p,B,estimate⟩ := singleEndpoint_constructible_frequencySupport base ι curves trace betti f 4 b
  refine ⟨C,p,B,?_⟩
  intro k _ _ large E ψ nt size fibre
  obtain ⟨S,cx,codim,at_frequency⟩ := estimate k large E size
  refine ⟨S,cx,codim,fun l ↦ ⟨?_,(at_frequency ψ nt l).1⟩⟩
  have exponent : (f:ℝ)-1+((2:ℕ):ℝ) = ((f+1:ℕ):ℝ) := by push_cast; ring
  simpa only [exponent,Real.rpow_natCast] using (at_frequency ψ nt l).2 2 (fibre _)

end DimensionGrowth
