/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.GeometricPolynomialCompactModule

/-! Compact cohomology of a polynomial phase with a polynomial unit on a constructible domain. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth
open EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n : ℕ}
variable (S : Set (Vec (Alg k) n)) (P Q : Poly (Alg k) n) (cx : ∃ b, complexity S b)
  (nz : ∀ x ∈ S, eval x Q ≠ 0) (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ)
  (ψ : AddChar k ℂ) (i : ℕ)

omit [Fintype k] in
theorem inhabited_of_nontrivialUnit (nt : ¬ ∀ x ∈ S, eval x Q = 1) : S.Nonempty := by
  by_contra! empty
  exact nt (by simp [empty])

def geometricWeightedPolynomialCompactModule : ModuleCat.{0} Coeff := by
  classical
  exact if one : ∀ x ∈ S, eval x Q = 1 then geometricPolynomialCompactModule S P cx odd ι ψ i
    else
      let pt := inhabited_of_nontrivialUnit S Q one
      (polynomialConstructibleModel S P cx pt).signCompactModule (polynomialConstructibleModel S Q cx pt) nz odd ι ψ i

end DimensionGrowth
