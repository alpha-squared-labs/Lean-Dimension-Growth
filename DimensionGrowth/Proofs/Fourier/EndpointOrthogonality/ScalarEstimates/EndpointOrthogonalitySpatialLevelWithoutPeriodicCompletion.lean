/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityDetectableSpatialLevelFrequency
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalitySpatialPeriodicCompletion
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFrobeniusInvariantSubvarieties

/-! Failure of the `Claim.nonsplitOrthogonality` progression trace bound forces a scalar level
with a nonzero trace over some finite extension. That same level admits
no periodic completion within its weighted dimension budget. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.EndpointOrthogonality
open EllipticArtinSchreier
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ}
local notation "Ω" => Alg k
local notation "Φ" => FiniteField.frobeniusAlgEquivOfAlgebraic k (Alg k)

/-- Failure on the same level, including all admissible periodic
completions, with the weight of that specific scalar term. -/
def spatialLevelWithoutPeriodicCompletion (E : Endpoint k n f t) (h l : Vec k n) (pair : Bool)
    (u : ℕ) (ψ : AddChar k ℂ) : Prop :=
  let d := f+u/2
  ∃ T ∈ scalarLevelTerms E h pair, let S := scalarLevelSet E h pair T.2.2
    extendVec (algebraMap k Ω) l∈coordinateAnnihilator (spatialPeriods S) ∧
    (¬ ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [FiniteDimensional k L] (j : L →ₐ[k] Ω),
      extensionSum (polynomialPhase S (linForm l)) j ψ 0=0) ∧
    (d<T.2.1 ∨ ∃ J : Ideal (Poly Ω n), J.IsPrime ∧ J.comap (MvPolynomial.map (Φ).symm.toRingHom)=J ∧
      vanishingIdeal Ω (S∩zeroLocus Ω J)=J ∧ (↑(d-T.2.1 : ℕ) : WithBot ℕ∞)<ringKrullDim (Poly Ω n ⧸ J)) ∧
    (∀ e : ℕ,T.2.1+e≤d → ¬spatialPeriodicCompletion S l e)

theorem spatialLevelWithoutPeriodicCompletion_of_noProgression (E : Endpoint k n f t) (h l : Vec k n)
    (pair : Bool) (u : ℕ) (ψ : AddChar k ℂ) (nt : ψ≠1) (no : ¬E.HasProgressionTraceBound ψ h l pair u) :
    spatialLevelWithoutPeriodicCompletion E h l pair u ψ := by
  classical
  let d := f+u/2
  by_contra none
  apply no
  apply originalProgression_of_periodicCompletions E h l pair u ψ nt
  intro T member
  let S := scalarLevelSet E h pair T.2.2
  by_cases zero : ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [FiniteDimensional k L] (j : L →ₐ[k] Ω),
      extensionSum (polynomialPhase S (linForm l)) j ψ 0=0
  · exact Or.inl zero
  have orth : extendVec (algebraMap k Ω) l∈coordinateAnnihilator (spatialPeriods S) := by
    by_contra off
    apply zero
    intro L _ _ _ _ j
    exact spatialTrace_zero_of_line S l (spatialLineCancellation_of_frequency_outside S
      (scalarLevelSet_invariant E h pair T.2.2) l off) j ψ nt
  by_cases rescued : ∃ e : ℕ,T.2.1+e≤d ∧ spatialPeriodicCompletion S l e
  · obtain ⟨e,le,good⟩ := rescued
    exact Or.inr ⟨e,le,Or.inr good⟩
  have stuck (e : ℕ) (fits : T.2.1+e≤d) : ¬spatialPeriodicCompletion S l e :=
    fun good ↦ rescued ⟨e,fits,good⟩
  have small : T.2.1≤d := le_of_not_gt fun high ↦ none ⟨T,member,orth,zero,Or.inl high,stuck⟩
  refine Or.inr ⟨d-T.2.1,by change T.2.1+(d-T.2.1)≤d;omega,Or.inl ?_⟩
  intro J prime fixed dense
  exact le_of_not_gt fun high ↦ none ⟨T,member,orth,zero,Or.inr ⟨J,prime,fixed,dense,high⟩,stuck⟩

end DimensionGrowth.EndpointOrthogonality
