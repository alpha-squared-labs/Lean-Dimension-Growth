/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricRankRealization

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAmbientHyperplaneReduction
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionClosedAdditive
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionClosedMarked
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidencePivotExcisionFinite

/-! The uniform compact Betti bound on the shared geometric ranks. The
finite hyperplane can depend on the phase, its finite field of definition,
and its marked coordinate. The resulting rank bound depends only on the
complexity of the original family. -/
public noncomputable section
namespace DimensionGrowth
open BettiIncidenceBaseChange BettiPhaseGraph EllipticArtinSchreier

/-- A single finite hyperplane gives all the complementary-degree
inequalities for an additive phase or a phase with one quadratic twist. -/
theorem BettiPhaseGraph.arithmeticHyperplaneRanks {k : Type} [Field k] [Fintype k]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (D : ℕ) :
    ArithmeticHyperplaneRanks ι ψ odd D := by
  have pivots {d : ℕ} (s : FinitePhaseSection k D (d+1)) :
      ProjectivePivotExcisionAt (AlgebraicClosure s.field) d 2 :=
    binaryProjectivePivotExcision _ d ((Algebra.ringChar_eq k (AlgebraicClosure s.field)) ▸ odd)
  apply arithmeticHyperplaneRanks_of_closedSections ι ψ odd D
  · intro d _ s _
    exact additiveClosedSection_of_pivots ι ψ s 0 _ odd (pivots s)
  · intro d hd s v x c _
    exact markedClosedSection_of_pivots ι ψ s 0 _ v ⟨0, hd⟩ _ x odd (pivots s)

/-- Katz's uniform bound for the geometric compact ranks used in the
reference realization, independently of its other operations. -/
theorem uniformBetti_geometricRanks (seed : EtaleData) (ι : Coeff →+* ℂ) :
    Claim.uniformBetti ((seed.withBettiGraphRanks ι).withGeometricRanks ι) :=
  uniformBetti_of_hyperplaneRanks seed ι fun _ _ _ ψ e odd _ _ ↦
    arithmeticHyperplaneRanks ι ψ odd (e+1)

/-- The public realization uses these compact ranks for every bounded phase.

Arithmetic hyperplane sections give rank inequalities for additive phases and phases with
one quadratic twist. The proof uses fixed 2-adic coefficients above a characteristic threshold
depending on the complexity bound. Theorem 12 allows a varying auxiliary coefficient prime.

N. M. Katz, *Sums of Betti numbers in arbitrary characteristic* (2001), Theorem 12. -/
theorem referenceEtale_uniformBetti : Claim.uniformBetti referenceEtale :=
  uniformBetti_geometricRanks referenceEtaleGraphSeed geometricCoefficientEmbedding

end DimensionGrowth
