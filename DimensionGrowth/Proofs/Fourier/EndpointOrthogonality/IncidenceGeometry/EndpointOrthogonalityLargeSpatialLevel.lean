/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityScalarLevelProgression
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFrobeniusInvariantSubvarieties

/-! A necessary spatial witness for the residual nonsplit endpoint,
including cutoffs smaller than a scalar weight. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.EndpointOrthogonality
open EllipticArtinSchreier
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ}
local notation "Ω" => Alg k
local notation "Φ" => FiniteField.frobeniusAlgEquivOfAlgebraic k (Alg k)

/-- At a nonempty spatial level, its scalar weight exceeds the whole
budget or the level meets a sufficiently large invariant variety densely. -/
def largeSpatialLevel (E : Endpoint k n f t) (h : Vec k n) (pair : Bool) (u : ℕ) : Prop :=
  let d := f+u/2
  ∃ T ∈ scalarLevelTerms E h pair, let S := scalarLevelSet E h pair T.2.2
    S≠∅ ∧ (d < T.2.1 ∨ ∃ J : Ideal (Poly Ω n), J.IsPrime ∧ J.comap (MvPolynomial.map (Φ).symm.toRingHom) = J ∧
      vanishingIdeal Ω (S ∩ zeroLocus Ω J)=J ∧ (↑(d-T.2.1 : ℕ) : WithBot ℕ∞) < ringKrullDim (Poly Ω n ⧸ J))

theorem largeSpatialLevel_of_noProgression (E : Endpoint k n f t) (h l : Vec k n) (pair : Bool)
    (u : ℕ) (ψ : AddChar k ℂ) (nt : ψ≠1) (no : ¬ E.HasProgressionTraceBound ψ h l pair u) :
    largeSpatialLevel E h pair u := by
  classical
  let d := f+u/2
  by_contra none
  apply no
  apply originalProgression_of_scalarLevelCutoff E h l pair u ψ nt
  intro T member
  by_cases empty : scalarLevelSet E h pair T.2.2=∅
  · exact Or.inl empty
  have w : T.2.1≤d := le_of_not_gt fun high ↦ none ⟨T,member,empty,Or.inl high⟩
  refine Or.inr ⟨d-T.2.1,by change T.2.1+(d-T.2.1)≤d; omega,?_⟩
  intro J prime fixed dense
  exact le_of_not_gt (fun high ↦ none ⟨T,member,empty,Or.inr ⟨J,prime,fixed,dense,high⟩⟩)

end DimensionGrowth.EndpointOrthogonality
