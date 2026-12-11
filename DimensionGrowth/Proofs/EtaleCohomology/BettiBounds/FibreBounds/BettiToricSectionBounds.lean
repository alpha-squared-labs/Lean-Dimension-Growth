/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiSmallTorusDegrees

/-! Only positive-dimensional coordinate tori of dimension at least two
remain in the arithmetic input to the geometric section flags. -/
@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth
open BettiPhaseGraph EllipticArtinSchreier

theorem uniformBetti_of_toricSectionFlags (seed : EtaleData) (ι : Coeff →+* ℂ)
    (inputs : (∀ d, 2≤d → TorusEulerDegrees d) ∧
      ∀ (m n e : ℕ), 0 < m → ∀ (k : Type) [Field k] [Fintype k] (ψ : AddChar k ℂ),
      e+1 < ringChar k → ringChar k≠2 → ψ≠1 →
      ∀ (L : IntermediateField k (Alg k)) [FiniteDimensional k L] [Fintype L],
        AdditiveSectionFlags ι ψ L (m:=m) (n:=n) 1 (e+1) ∧
          ∀ j : Fin m,SignedSectionFlags ι ψ L (n:=n) (MvPolynomial.X j) (e+1)) :
    Claim.uniformBetti ((seed.withBettiGraphRanks ι).withGeometricRanks ι) := by
  obtain ⟨torus,flags⟩ := inputs
  refine uniformBetti_of_sectionFlags seed ι ⟨fun d _ ↦ affineEulerDegrees_of_tori d (fun t _ ↦ ?_),flags⟩
  rcases Nat.lt_or_ge t 2 with low | high
  · interval_cases t
    · exact pointTorus_eulerDegree
    · exact lineTorus_eulerDegree
  · exact torus t high

end DimensionGrowth
