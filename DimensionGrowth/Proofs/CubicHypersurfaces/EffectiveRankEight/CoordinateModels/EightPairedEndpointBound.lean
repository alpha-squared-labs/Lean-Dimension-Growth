/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOpenOrthogonality
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The two-scalar estimate used by the four-normal-variable row calculations. -/
public section
namespace DimensionGrowth.EndpointOrthogonality

/-- The four free coordinates contribute four to the exponent and the
two normalized nonopposite scalars subtract two. -/
@[expose] def EightPairedEstimate (H : EtaleData) {k : Type} [Field k] [Fintype k]
    (E : Endpoint k 8 4 4) (ψ : AddChar k ℂ) (C : ℝ) : Prop :=
  ∀ (h l : Vec k 8) (u : ℕ), (∀ j > u, H.rank (E.reduced h l true) ψ 0 j = 0) →
    ‖E.original ψ h l true‖ ≤ C * residueSize k ^ (2+(u:ℝ)/2)

theorem eightPairedEstimate_of_open {H : EtaleData} (bound : OpenEndpointOrthogonality H) (a : ℕ) :
    ∃ (p : ℕ) (C : ℝ), 0 < C ∧ ∀ (k : Type) [Field k] [Fintype k], p < ringChar k →
      ∀ (E : Endpoint k 8 4 4), complexity E.openSet a → algebraicSet E.openSetᶜ →
      ∀ ψ : AddChar k ℂ, ψ ≠ 1 → EightPairedEstimate H E ψ C := by
  obtain ⟨p,C,pos,est⟩ := bound (max 8 a)
  refine ⟨p,C,pos,?_⟩
  intro k _ _ high E size mask ψ nt h l u cut
  simpa only [ite_true,Nat.cast_ofNat,show (4:ℝ)-2=2 by norm_num] using
    est k high 8 4 4 E (le_max_left ..) (size.enlarge (le_max_right ..)) mask ψ h l true u nt cut

theorem eightPairedEstimate_of_nonsplit {H : EtaleData} (bound : Claim.nonsplitOrthogonality H) (a : ℕ) :
    ∃ (p : ℕ) (C : ℝ), 0 < C ∧ ∀ (k : Type) [Field k] [Fintype k], p < ringChar k →
      ∀ (E : Endpoint k 8 4 4), complexity E.openSet a → algebraicSet E.openSetᶜ →
      ∀ ψ : AddChar k ℂ, ψ ≠ 1 → EightPairedEstimate H E ψ C :=
  eightPairedEstimate_of_open bound a

end DimensionGrowth.EndpointOrthogonality
