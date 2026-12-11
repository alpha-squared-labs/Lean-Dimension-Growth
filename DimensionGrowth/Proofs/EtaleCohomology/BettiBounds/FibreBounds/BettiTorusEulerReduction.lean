/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiCoordinateTorusTrace
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAmbientSectionBounds
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The numerical passage from toric Euler degrees to the affine input in
Katz's section argument. Each bound is for the same polynomial and twist
over every extension, and is uniform in the ground field. -/
@[expose] public noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

def TorusEulerDegrees (d : ℕ) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (ψ : AddChar k ℂ), ψ≠1 → ringChar k≠2 →
    ∀ (D : ℕ), D<ringChar k → ∀ (J : Type) [Fintype J], Fintype.card J=d →
      ∀ (f : MvPolynomial J k) (u : Option J), f.totalDegree≤D →
        PhaseEulerDegreeBound (torusExtensionTrace ψ f u) ((if u.isSome then D+2 else D)^d)

private theorem subsetDegrees (d c : ℕ) : ∑ s : Finset (Fin d),c^s.card=(c+1)^d := by
  simpa using (Finset.prod_add_one (s:=(univ : Finset (Fin d))) (f:=fun _ ↦ c)).symm

theorem affineEulerDegrees_of_tori (d : ℕ) (torus : ∀ t≤d,TorusEulerDegrees t) : HigherAffineEulerDegrees d := by
  intro k _ _ ψ nt odd D large f u deg
  let C := if u.isSome then D+2 else D
  have bound (s : Finset (Fin d)) : PhaseEulerDegreeBound (coordinateTorusTrace ψ f u s) (C^s.card) := by
    have small := (coordinateSection_degree s f).trans deg
    have t := torus s.card (by simpa using s.card_le_univ) k ψ nt odd D large s (by simp)
    cases u with
    | none => exact t _ none small
    | some j =>
      by_cases hj : j∈s
      · simpa [coordinateTorusTrace,C,hj] using t _ (some ⟨j,hj⟩) small
      · simpa [coordinateTorusTrace,hj] using PhaseEulerDegreeBound.zero.congr_pos (T:=0) (fun _ ↦ rfl) (Nat.zero_le (C^s.card))
  rw [affineExtensionTrace_eq_tori]
  have result := PhaseEulerDegreeBound.sum univ (coordinateTorusTrace ψ f u) (fun s ↦ C^s.card) (fun s _ ↦ bound s)
  rw [subsetDegrees] at result
  cases u <;> simpa [C,sectionDegreeBase,Nat.add_assoc] using result

end DimensionGrowth.BettiPhaseGraph
