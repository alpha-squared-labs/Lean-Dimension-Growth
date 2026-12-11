/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityReducedRankSplitGrowth
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalitySingleDegreeTraceDescent
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalitySpatialLevelWithoutPeriodicCompletion
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointProgressionBound

/-! Descend the reduced rank cutoff when at most the next degree of the
original compact module can contribute above the target radius. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth.EndpointOrthogonality
open EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ}

/-- Given the actual reduced rank cutoff, it suffices to prove the
original cutoff with a loss of one degree. Weights and the common sign
in that last degree recover the exact target for the arithmetic traces. -/
theorem originalProgression_of_oneDegreeCutoff (base : EtaleData) (ι : Coeff →+* ℂ)
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι)) (E : Endpoint k n f t)
    (h l : Vec k n) (pair : Bool) (cx : ∃ b, complexity E.openSet b)
    (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) (u : ℕ)
    (red : ∀ i > u, Module.finrank Coeff (E.reducedScalarCompactModule h l pair cx odd ι ψ i) = 0)
    (orig : ∀ i > 2*f+u+1, Module.finrank Coeff (E.originalScalarCompactModule h l pair cx odd ι ψ i) = 0) :
    E.HasProgressionTraceBound ψ h l pair u := by
  classical
  let A := E.originalScalarPhase h l pair
  let H := (base.withBettiGraphRanks ι).withGeometricRanks ι
  let C := ∑ i ∈ Finset.range (2*(2+n)+1), H.rank A ψ 0 i
  refine ⟨1,0,C,by decide,Nat.cast_nonneg _,fun r _ L _ _ _ _ j deg ↦ ?_⟩
  by_cases hit : (E.originalScalarDomain h pair).Nonempty
  · obtain ⟨m,D,hm,hd,grow⟩ := originalSplitGrowth_of_reducedCutoff base ι trace E h l pair cx ψ odd nt u red
    obtain ⟨b,mask⟩ := cx
    obtain ⟨B,size⟩ := Endpoint.originalScalarPhase_bounded n b
    have rate : ((2*f+u:ℕ):ℝ)/2 = (f:ℝ)+(u:ℝ)/2 := by push_cast; ring
    rw [←deg,←rate]
    apply polynomialPhase_allTraces_of_oneDegreeSplitGrowth base ι _ _ ψ odd nt
      (scalarDomain_infinite_of_nonempty E h pair hit) (E.originalScalarPhase_definedOver h l pair)
      (size k f t E h l pair mask) (2*f+u) _ m hm 1 D hd _ L j
    · intro i hi
      exact (E.geometricRanks_originalScalar h l pair ⟨b,mask⟩ (base.withBettiGraphRanks ι) odd ι ψ i).trans (orig i hi)
    · intro s hs
      obtain ⟨F,degree,est⟩ := grow s hs
      exact ⟨F.carrier,inferInstance,inferInstance,inferInstance,F.embedding,degree,rate.symm ▸ est⟩
  · have empty : E.originalScalarDomain h pair = ∅ := Set.not_nonempty_iff_eq_empty.mp hit
    rw [Endpoint.originalScalarPhase,polynomialPhase_extensionSum,empty]
    simp only [Set.mem_empty_iff_false,ite_false,Finset.sum_const_zero,norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _)

/-- A reduced support of dimension at most floor((u+2)/2) yields
the original arithmetic bound for every odd characteristic. In particular
all constructible reduced curves are covered even at cutoff zero. -/
theorem originalProgression_of_reducedSupportDimension (base : EtaleData) (ι : Coeff →+* ℂ)
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι)) (E : Endpoint k n f t)
    (h l : Vec k n) (pair : Bool) (cx : ∃ b, complexity E.openSet b)
    (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) (u : ℕ)
    (dim : dimAtMost ((E.reduced h l pair).domain 0) (↑((u+2)/2 : ℕ)))
    (cut : ∀ i > u, Module.finrank Coeff (E.reducedScalarCompactModule h l pair cx odd ι ψ i) = 0) :
    E.HasProgressionTraceBound ψ h l pair u := by
  apply originalProgression_of_oneDegreeCutoff base ι trace E h l pair cx ψ odd nt u cut
  intro i hi
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (show 2*f ≤ i by omega)
  have d := affineDim_le_of_dimAtMost dim
  rw [show (u+2)/2=u/2+1 by omega] at d
  exact (E.scalarCompactShift_of_supportDimension h l pair cx (u/2) d odd ι ψ nt q (by omega)).some.toLinearEquiv.finrank_eq.trans
    (cut q (by omega))

end DimensionGrowth.EndpointOrthogonality
