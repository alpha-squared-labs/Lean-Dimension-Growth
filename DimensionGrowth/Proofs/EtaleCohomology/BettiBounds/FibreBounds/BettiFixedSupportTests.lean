/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiChosenCutTests

/-! The existing additive selector depends only on its geometric
support. Its polynomial tests can be chosen before all phases. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
namespace DimensionGrowth.ConstructiblePhaseModel
open BettiPhaseGraph FourierConstructibleCurve
variable {k : Type} [Field k] {n : ℕ} {S : Set (Vec (Alg k) n)}
variable {u v : Vec (Alg k) n → Alg k}

theorem locus_eq_of_same_support (M : ConstructiblePhaseModel (k := k) S u)
    (N : ConstructiblePhaseModel (k := k) S v) : M.locus = N.locus := by
  apply Set.Subset.antisymm
  · exact fourierSchemeDomain_subset_of_closedPoints S M.constructible N.constructible
      (fun x h ↦ (N.membership x).mpr ((M.membership x).mp h))
  · exact fourierSchemeDomain_subset_of_closedPoints S N.constructible M.constructible
      (fun x h ↦ (M.membership x).mpr ((N.membership x).mp h))

/-- Equality of the actual functors selected in the shared realization,
for possibly different phase functions on the same support. -/
theorem cut_eq_of_same_support (M : ConstructiblePhaseModel (k := k) S u)
    (N : ConstructiblePhaseModel (k := k) S v) : M.cut = N.cut := by
  have h := locus_eq_of_same_support M N
  cases M
  cases N
  cases h
  rfl

/-- For the original additive realization the polynomial tests precede
all phase functions once the support and the base field
are fixed. -/
theorem fixedSupport_polynomialTests (S : Set (Vec (Alg k) n)) :
    ∃ t : Finset (Poly (Alg k) n), ∀ (v : Vec (Alg k) n → Alg k)
      (M : ConstructiblePhaseModel (k := k) S v),
      decidesCut (vanishingIdeal (Alg k) S) (𝟙 (Spec (.of (fourierComponentRing S)))) M.cut t := by
  classical
  by_cases h : ∃ u : Vec (Alg k) n → Alg k, Nonempty (ConstructiblePhaseModel (k := k) S u)
  · obtain ⟨u, ⟨N⟩⟩ := h
    obtain ⟨t, ht⟩ := N.cut_has_polynomialTests
    exact ⟨t, fun _ M ↦ (cut_eq_of_same_support N M) ▸ ht⟩
  · exact ⟨∅, fun v M ↦ (h ⟨v, ⟨M⟩⟩).elim⟩

end DimensionGrowth.ConstructiblePhaseModel
